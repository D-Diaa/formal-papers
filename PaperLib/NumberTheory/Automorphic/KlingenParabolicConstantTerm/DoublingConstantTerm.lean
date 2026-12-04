module

public import PaperLib.NumberTheory.Automorphic.KlingenParabolicConstantTerm.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Gindikin–Karpelevich Shifted L-Ratios, Garrett Doubling Embedding, and `p`-adic Divisibility

Unramified local and global Langlands–Shahidi shifted L-ratios for the Klingen parabolic subgroup
`Q_1 ≤ U(n, n)` (with exact rank-1 Gindikin–Karpelevich `tsum` shell integrals and smooth `n = 1`
degeneration), the explicit Garrett–Shimura–Hsieh doubling isometry and embedding
`U(n, n) × U(n - r, n - r) →* U(2n - r, 2n - r)` with exact Siegel-parabolic intersection and
modular-character compatibility, the doubling pullback integral and Klingen equivariance, and
Petersson-normalized `p`-adic divisibility criteria for Klingen constant terms, proved strictly
from standard Lean axioms.

## Main definitions

- `localEulerFactor`, `localStandardLFactor`, `localCentralLFactor`, `localKlingenLRatio`:
  local unramified Euler factors and shifted Klingen L-ratios.
- `partialStandardL`, `partialCentralL`, `partialKlingenLRatio`, `globalStandardL`,
  `globalCentralL`, `globalKlingenLRatio`: finite partial and global Euler products and L-ratios.
- `directSumEquiv`, `directSumMat`, `directSumUnitaryEmbed`: orthogonal direct-sum embedding
  `U(n, n) × U(m, m) →* U(n + m, n + m)`.
- `swapHalfEquiv`, `skewFlipMatrix`, `doublingForm`: sign-flip involution and skew-Hermitian form
  `J_n ⊕ (-J_m)`.
- `doublingIsometry`, `doublingDiagSubspace`, `doublingEmbedding`: explicit Garrett–Shimura–Hsieh
  doubling isometry, diagonal maximal isotropic subspace, and doubling homomorphism.
- `doublingPullback`, `peterssonInner`, `doublingZetaSection`: doubling pullback integral,
  Petersson inner product, and doubling zeta section.
- `IsPadicIntegral`, `PadicDivides`: `p`-adic integrality and divisibility predicates on `ℚ`.

## Main results

- `gindikinKarpelevich_root_tsum`, `localKlingenLRatio_eq_prod_gindikinKarpelevich`,
  `localKlingenLRatio_eq_central_when_n_eq_one`, `localKlingenLRatio_quad_char`: rank-1
  Gindikin–Karpelevich shell integrals, `n = 1` degeneration, and quadratic-character reduction.
- `partialIntertwining_eq_klingenLRatio_mul_normalized`, `hasProd_localKlingenLRatio_compl`,
  `globalIntertwining_eq_klingenLRatio_mul_normalized`, `globalKlingenLRatio_n_eq_one`:
  finite and global intertwining product factorizations.
- `doublingIsometry_preserves_form`, `doublingIsometry_maps_diag_to_siegel`,
  `doublingEmbedding_injective`: form preservation, isotropic polarization, and injectivity.
- `doublingEmbedding_mem_siegelParabolic_iff_block3`, `leviProj_eq_of_block3`,
  `doublingEmbedding_mem_siegelParabolic_iff`, `siegelLeviDet_doublingEmbedding`,
  `siegelModChar_doublingEmbedding_eq_klingenModChar`: exact Siegel-parabolic intersection,
  Levi recovery, and modular-character compatibility.
- `peterssonInner_self_re_nonneg`, `doublingZetaSection_left_klingenParabolic`,
  `doublingZetaSection_left_klingenParabolic_of_equivariant`,
  `doublingPullback_eq_klingenEisenstein_finset`, `doublingPullback_eq_klingenEisenstein`:
  Petersson positivity, Klingen equivariance, and pullback unfolding.
- `klingen_constantTerm_padicDivides`, `klingen_constantTerm_period_divides`: `p`-adic
  divisibility criteria for Petersson-normalized Klingen constant terms.

## References

- W. Casselman and J. A. Shalika, *The unramified principal series of p-adic groups. II. The
  Whittaker function*, Compositio Math. (1980).
- S. Böcherer, *Über die Fourier-Jacobi-Entwicklung Siegelscher Eisensteinreihen II*, Math. Z.
  189 (1985), 81–110, doi:10.1007/bf01246946.
- I. Piatetski-Shapiro and S. Rallis, *L-functions for the classical groups*, Lecture Notes in
  Math., Springer (1987), 1–52, doi:10.1007/bfb0078126.
- C. Moeglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press (1995), doi:10.1017/cbo9780511470905.
- G. Shimura, *Eisenstein series and zeta functions on symplectic groups*, Invent. Math. 119
  (1995), 539–584, doi:10.1007/bf01245192.
- A. Saha, *Pullbacks of Eisenstein series from GU(3, 3) and critical L-values for
  GSp(4) × GL(2)*, Pacific J. Math. 246 (2010), 435–486, doi:10.2140/pjm.2010.246.435.
- F. Shahidi, *Eisenstein Series and Automorphic L-Functions*, Colloquium Publications 58,
  American Mathematical Society (2010), doi:10.1090/coll/058.
- G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Mathematical Surveys and
  Monographs 82, American Mathematical Society (2010), doi:10.1090/surv/082.
- M.-L. Hsieh, *Eisenstein congruence on unitary groups and Iwasawa main conjectures for CM
  fields*, J. Amer. Math. Soc. 27 (2014), 753–862, doi:10.1090/s0894-0347-2014-00786-4.
-/

public section
open Matrix MeasureTheory
open scoped BigOperators
namespace PaperLib.NumberTheory.Automorphic.UnitaryKlingen

/-! ### 1. Gindikin–Karpelevich Local Root-Integrals and Shifted Klingen L-Ratios -/
section ShiftedLRatios
/-- The local unramified Euler factor `L_v(s, α) = (1 - α q^{-s})⁻¹`. -/
noncomputable def localEulerFactor (q : ℝ) (α s : ℂ) : ℂ := (1 - α * (q : ℂ) ^ (-s))⁻¹
theorem localEulerFactor_def (q : ℝ) (α s : ℂ) :
    localEulerFactor q α s = (1 - α * (q : ℂ) ^ (-s))⁻¹ := by rfl
@[simp] theorem localEulerFactor_zero (q : ℝ) (s : ℂ) :
    localEulerFactor q 0 s = 1 := by simp [localEulerFactor_def]
theorem localEulerFactor_ne_zero {q : ℝ} {α s : ℂ} (h : 1 - α * (q : ℂ) ^ (-s) ≠ 0) :
    localEulerFactor q α s ≠ 0 := inv_ne_zero h
theorem localEulerFactor_ne_zero_of_norm_lt_one {q : ℝ} {α s : ℂ}
    (h : ‖α * (q : ℂ) ^ (-s)‖ < 1) : localEulerFactor q α s ≠ 0 :=
  localEulerFactor_ne_zero fun h0 ↦ by
    have h1 : α * (q : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at h; exact lt_irrefl 1 h
@[simp] theorem localEulerFactor_ratio (q : ℝ) (α s : ℂ) :
    localEulerFactor q α s / localEulerFactor q α (s + 1) =
      (1 - α * (q : ℂ) ^ (-(s + 1))) / (1 - α * (q : ℂ) ^ (-s)) := by
  rw [localEulerFactor_def, localEulerFactor_def, div_eq_mul_inv, inv_inv, mul_comm, div_eq_mul_inv]
/-- Genuine rank-1 Gindikin–Karpelevich local shell-integral identity: summing the spherical
shells `q^{k+1}(1 - q⁻¹) (α q^{-(s+1)})^{k+1}` over `k : ℕ` yields `L_v(s, α) / L_v(s + 1, α)`. -/
theorem gindikinKarpelevich_root_tsum {q : ℝ} (hq : 1 < q) {α s : ℂ}
    (h : ‖α * (q : ℂ) ^ (-s)‖ < 1) :
    1 + ∑' k : ℕ, ((q : ℂ) ^ (k + 1) * (1 - (q : ℂ)⁻¹)) * (α * (q : ℂ) ^ (-(s + 1))) ^ (k + 1) =
      localEulerFactor q α s / localEulerFactor q α (s + 1) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by linarith)
  have hpow : (q : ℂ) ^ (-(s + 1)) = (q : ℂ) ^ (-s) * (q : ℂ)⁻¹ := by
    rw [show -(s + 1) = -s + (-1 : ℂ) by ring, Complex.cpow_add _ _ hq0, Complex.cpow_neg_one]
  set z : ℂ := α * (q : ℂ) ^ (-s)
  have hqz : (q : ℂ) * (α * (q : ℂ) ^ (-(s + 1))) = z := by
    rw [hpow]; calc (q : ℂ) * (α * ((q : ℂ) ^ (-s) * (q : ℂ)⁻¹))
        = ((q : ℂ) * (q : ℂ)⁻¹) * (α * (q : ℂ) ^ (-s)) := by ring
      _ = z := by rw [mul_inv_cancel₀ hq0, one_mul]
  have hterm : ∀ k : ℕ, ((q : ℂ) ^ (k + 1) * (1 - (q : ℂ)⁻¹)) *
      (α * (q : ℂ) ^ (-(s + 1))) ^ (k + 1) = ((1 - (q : ℂ)⁻¹) * z) * z ^ k := fun k ↦ by
    calc ((q : ℂ) ^ (k + 1) * (1 - (q : ℂ)⁻¹)) * (α * (q : ℂ) ^ (-(s + 1))) ^ (k + 1)
        = (1 - (q : ℂ)⁻¹) * ((q : ℂ) * (α * (q : ℂ) ^ (-(s + 1)))) ^ (k + 1) := by
            rw [mul_pow]; ring
      _ = ((1 - (q : ℂ)⁻¹) * z) * z ^ k := by rw [hqz, pow_succ']; ring
  simp_rw [hterm]
  rw [tsum_mul_left, (hasSum_geometric_of_norm_lt_one h).tsum_eq, localEulerFactor_ratio, hpow]
  have h1z : 1 - z ≠ 0 := fun h0 ↦ by
    have h1 : z = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at h; exact lt_irrefl 1 h
  change 1 + (1 - (q : ℂ)⁻¹) * z * (1 - z)⁻¹ = (1 - α * ((q : ℂ) ^ (-s) * (q : ℂ)⁻¹)) / (1 - z)
  rw [show α * ((q : ℂ) ^ (-s) * (q : ℂ)⁻¹) = z * (q : ℂ)⁻¹ by ring]
  field_simp [h1z]; ring
/-- Local unramified Klingen standard L-factor `L_v(s, π × χ)` of degree `2(n - 1)`. -/
noncomputable def localStandardLFactor (n : ℕ) (q : ℝ) (satake : Fin (2 * (n - 1)) → ℂ)
    (χv s : ℂ) : ℂ := ∏ j : Fin (2 * (n - 1)), localEulerFactor q (satake j * χv) s
theorem localStandardLFactor_def (n : ℕ) (q : ℝ) (satake : Fin (2 * (n - 1)) → ℂ) (χv s : ℂ) :
    localStandardLFactor n q satake χv s =
      ∏ j : Fin (2 * (n - 1)), localEulerFactor q (satake j * χv) s := by rfl
@[simp] theorem localStandardLFactor_one (q : ℝ) (satake : Fin (2 * (1 - 1)) → ℂ) (χv s : ℂ) :
    localStandardLFactor 1 q satake χv s = 1 := by simp [localStandardLFactor_def]
/-- Local unramified central (Hecke/Asai) L-factor `L_v(t, χ₀ ω^{2n - 2})`. -/
noncomputable def localCentralLFactor (n : ℕ) (q : ℝ) (χ₀v ωv t : ℂ) : ℂ :=
  localEulerFactor q (χ₀v * ωv ^ (2 * n - 2)) t
theorem localCentralLFactor_def (n : ℕ) (q : ℝ) (χ₀v ωv t : ℂ) :
    localCentralLFactor n q χ₀v ωv t = localEulerFactor q (χ₀v * ωv ^ (2 * n - 2)) t := by rfl
@[simp] theorem localCentralLFactor_one (q : ℝ) (χ₀v ωv t : ℂ) :
    localCentralLFactor 1 q χ₀v ωv t = localEulerFactor q χ₀v t := by simp [localCentralLFactor_def]
/-- Local unramified Klingen shifted L-ratio
`[L_v(s, π × χ) L_v(2s, χ₀ ω^{2n-2})] / [L_v(s + 1, π × χ) L_v(2s + 1, χ₀ ω^{2n-2})]`. -/
noncomputable def localKlingenLRatio (n : ℕ) (q : ℝ) (satake : Fin (2 * (n - 1)) → ℂ)
    (χv χ₀v ωv s : ℂ) : ℂ :=
  (localStandardLFactor n q satake χv s * localCentralLFactor n q χ₀v ωv (2 * s)) /
    (localStandardLFactor n q satake χv (s + 1) * localCentralLFactor n q χ₀v ωv (2 * s + 1))
theorem localKlingenLRatio_def (n : ℕ) (q : ℝ) (satake : Fin (2 * (n - 1)) → ℂ)
    (χv χ₀v ωv s : ℂ) :
    localKlingenLRatio n q satake χv χ₀v ωv s =
      (localStandardLFactor n q satake χv s * localCentralLFactor n q χ₀v ωv (2 * s)) /
        (localStandardLFactor n q satake χv (s + 1) *
          localCentralLFactor n q χ₀v ωv (2 * s + 1)) := by rfl
/-- The local Klingen shifted L-ratio equals the product of the `2(n - 1)` short-root
Gindikin–Karpelevich `tsum`s times the single long-root central Gindikin–Karpelevich `tsum`. -/
theorem localKlingenLRatio_eq_prod_gindikinKarpelevich {n : ℕ} {q : ℝ} (hq : 1 < q)
    {satake : Fin (2 * (n - 1)) → ℂ} {χv χ₀v ωv s : ℂ}
    (hstd : ∀ j : Fin (2 * (n - 1)), ‖satake j * χv * (q : ℂ) ^ (-s)‖ < 1)
    (hcent : ‖χ₀v * ωv ^ (2 * n - 2) * (q : ℂ) ^ (-(2 * s))‖ < 1) :
    (∏ j : Fin (2 * (n - 1)),
        (1 + ∑' k : ℕ, ((q : ℂ) ^ (k + 1) * (1 - (q : ℂ)⁻¹)) *
          ((satake j * χv) * (q : ℂ) ^ (-(s + 1))) ^ (k + 1))) *
      (1 + ∑' k : ℕ, ((q : ℂ) ^ (k + 1) * (1 - (q : ℂ)⁻¹)) *
        ((χ₀v * ωv ^ (2 * n - 2)) * (q : ℂ) ^ (-(2 * s + 1))) ^ (k + 1)) =
      localKlingenLRatio n q satake χv χ₀v ωv s := by
  have h1 : ∀ j : Fin (2 * (n - 1)),
      1 + ∑' k : ℕ, ((q : ℂ) ^ (k + 1) * (1 - (q : ℂ)⁻¹)) *
          ((satake j * χv) * (q : ℂ) ^ (-(s + 1))) ^ (k + 1) =
        localEulerFactor q (satake j * χv) s / localEulerFactor q (satake j * χv) (s + 1) :=
    fun j ↦ gindikinKarpelevich_root_tsum hq (hstd j)
  have h2 := gindikinKarpelevich_root_tsum hq hcent
  simp_rw [h1]
  rw [Finset.prod_div_distrib, h2, div_mul_div_comm, localKlingenLRatio_def,
    localStandardLFactor_def, localStandardLFactor_def, localCentralLFactor_def,
    localCentralLFactor_def]
/-- Smooth degenerate `n = 1` reduction: `localKlingenLRatio` reduces identically to
`L_v(2s, χ₀) / L_v(2s + 1, χ₀)`. -/
theorem localKlingenLRatio_eq_central_when_n_eq_one (q : ℝ)
    (satake : Fin (2 * (1 - 1)) → ℂ) (χv χ₀v ωv s : ℂ) :
    localKlingenLRatio 1 q satake χv χ₀v ωv s =
      localEulerFactor q χ₀v (2 * s) / localEulerFactor q χ₀v (2 * s + 1) := by
  simp [localKlingenLRatio_def]
/-- For a quadratic character (`ω_v^2 = 1`), the twist `ω_v^{2n - 2}` is trivial for all `n`. -/
theorem localKlingenLRatio_quad_char (n : ℕ) (q : ℝ) (satake : Fin (2 * (n - 1)) → ℂ)
    (χv χ₀v : ℂ) {ωv : ℂ} (hω : ωv ^ 2 = 1) (s : ℂ) :
    ωv ^ (2 * n - 2) = 1 ∧
      localKlingenLRatio n q satake χv χ₀v ωv s =
        (localStandardLFactor n q satake χv s * localEulerFactor q χ₀v (2 * s)) /
          (localStandardLFactor n q satake χv (s + 1) * localEulerFactor q χ₀v (2 * s + 1)) := by
  have hpow : ωv ^ (2 * n - 2) = 1 := by
    rw [show 2 * n - 2 = 2 * (n - 1) by omega, pow_mul, hω, one_pow]
  exact ⟨hpow, by simp [localKlingenLRatio_def, localCentralLFactor_def, hpow]⟩
section GlobalPartialProducts
variable {Place : Type*}
/-- Finite partial standard Euler product `L_T(s, π × χ)` over a finite set of places `T`. -/
noncomputable def partialStandardL (T : Finset Place) (n : ℕ) (q : Place → ℝ)
    (satake : Place → Fin (2 * (n - 1)) → ℂ) (χ : Place → ℂ) (s : ℂ) : ℂ :=
  ∏ v ∈ T, localStandardLFactor n (q v) (satake v) (χ v) s
theorem partialStandardL_def (T : Finset Place) (n : ℕ) (q : Place → ℝ)
    (satake : Place → Fin (2 * (n - 1)) → ℂ) (χ : Place → ℂ) (s : ℂ) :
    partialStandardL T n q satake χ s =
      ∏ v ∈ T, localStandardLFactor n (q v) (satake v) (χ v) s := by rfl
/-- Finite partial central Euler product `L_T(t, χ₀ ω^{2n - 2})`. -/
noncomputable def partialCentralL (T : Finset Place) (n : ℕ) (q : Place → ℝ)
    (χ₀ ω : Place → ℂ) (t : ℂ) : ℂ := ∏ v ∈ T, localCentralLFactor n (q v) (χ₀ v) (ω v) t
theorem partialCentralL_def (T : Finset Place) (n : ℕ) (q : Place → ℝ)
    (χ₀ ω : Place → ℂ) (t : ℂ) :
    partialCentralL T n q χ₀ ω t = ∏ v ∈ T, localCentralLFactor n (q v) (χ₀ v) (ω v) t := by rfl
/-- Finite partial Klingen shifted L-ratio over `T`. -/
noncomputable def partialKlingenLRatio (T : Finset Place) (n : ℕ) (q : Place → ℝ)
    (satake : Place → Fin (2 * (n - 1)) → ℂ) (χ χ₀ ω : Place → ℂ) (s : ℂ) : ℂ :=
  (partialStandardL T n q satake χ s * partialCentralL T n q χ₀ ω (2 * s)) /
    (partialStandardL T n q satake χ (s + 1) * partialCentralL T n q χ₀ ω (2 * s + 1))
theorem partialKlingenLRatio_def (T : Finset Place) (n : ℕ) (q : Place → ℝ)
    (satake : Place → Fin (2 * (n - 1)) → ℂ) (χ χ₀ ω : Place → ℂ) (s : ℂ) :
    partialKlingenLRatio T n q satake χ χ₀ ω s =
      (partialStandardL T n q satake χ s * partialCentralL T n q χ₀ ω (2 * s)) /
        (partialStandardL T n q satake χ (s + 1) *
          partialCentralL T n q χ₀ ω (2 * s + 1)) := by rfl
theorem partialKlingenLRatio_eq_prod_local (T : Finset Place) (n : ℕ) (q : Place → ℝ)
    (satake : Place → Fin (2 * (n - 1)) → ℂ) (χ χ₀ ω : Place → ℂ) (s : ℂ) :
    partialKlingenLRatio T n q satake χ χ₀ ω s =
      ∏ v ∈ T, localKlingenLRatio n (q v) (satake v) (χ v) (χ₀ v) (ω v) s := by
  simp only [partialKlingenLRatio_def, partialStandardL_def, partialCentralL_def,
    localKlingenLRatio_def, Finset.prod_div_distrib, Finset.prod_mul_distrib]
/-- Finite-product intertwining factorization over `S ∪ T` with `Disjoint S T`. -/
theorem partialIntertwining_eq_klingenLRatio_mul_normalized [DecidableEq Place]
    {S T : Finset Place} (hST : Disjoint S T) (n : ℕ) (q : Place → ℝ)
    (satake : Place → Fin (2 * (n - 1)) → ℂ) (χ χ₀ ω : Place → ℂ) (s : ℂ)
    {M Mnorm : Place → ℂ} (hS : ∀ v ∈ S, M v = Mnorm v)
    (hT : ∀ v ∈ T, M v = localKlingenLRatio n (q v) (satake v) (χ v) (χ₀ v) (ω v) s * Mnorm v)
    (hT1 : ∀ v ∈ T, Mnorm v = 1) :
    ∏ v ∈ S ∪ T, M v = partialKlingenLRatio T n q satake χ χ₀ ω s * ∏ v ∈ S, Mnorm v := by
  have hMT : ∏ v ∈ T, M v = ∏ v ∈ T, localKlingenLRatio n (q v) (satake v) (χ v) (χ₀ v) (ω v) s :=
    Finset.prod_congr rfl fun v hv ↦ by rw [hT v hv, hT1 v hv, mul_one]
  rw [Finset.prod_union hST, Finset.prod_congr rfl hS, hMT,
    ← partialKlingenLRatio_eq_prod_local, mul_comm]
/-- Global partial standard Euler product `L^S(s, π × χ)` as an infinite `tprod` over `v ∉ S`. -/
noncomputable def globalStandardL (S : Finset Place) (n : ℕ) (q : Place → ℝ)
    (satake : Place → Fin (2 * (n - 1)) → ℂ) (χ : Place → ℂ) (s : ℂ) : ℂ :=
  ∏' v : {v : Place // v ∉ S}, localStandardLFactor n (q v.1) (satake v.1) (χ v.1) s
theorem globalStandardL_def (S : Finset Place) (n : ℕ) (q : Place → ℝ)
    (satake : Place → Fin (2 * (n - 1)) → ℂ) (χ : Place → ℂ) (s : ℂ) :
    globalStandardL S n q satake χ s =
      ∏' v : {v : Place // v ∉ S}, localStandardLFactor n (q v.1) (satake v.1) (χ v.1) s := by rfl
/-- Global partial central Euler product `L^S(t, χ₀ ω^{2n - 2})` over `v ∉ S`. -/
noncomputable def globalCentralL (S : Finset Place) (n : ℕ) (q : Place → ℝ)
    (χ₀ ω : Place → ℂ) (t : ℂ) : ℂ :=
  ∏' v : {v : Place // v ∉ S}, localCentralLFactor n (q v.1) (χ₀ v.1) (ω v.1) t
theorem globalCentralL_def (S : Finset Place) (n : ℕ) (q : Place → ℝ)
    (χ₀ ω : Place → ℂ) (t : ℂ) :
    globalCentralL S n q χ₀ ω t =
      ∏' v : {v : Place // v ∉ S}, localCentralLFactor n (q v.1) (χ₀ v.1) (ω v.1) t := by rfl
/-- Global partial Klingen shifted L-ratio `L^S(s, π×χ) L^S(2s, χ₀ω^{2n-2}) / [...]`. -/
noncomputable def globalKlingenLRatio (S : Finset Place) (n : ℕ) (q : Place → ℝ)
    (satake : Place → Fin (2 * (n - 1)) → ℂ) (χ χ₀ ω : Place → ℂ) (s : ℂ) : ℂ :=
  (globalStandardL S n q satake χ s * globalCentralL S n q χ₀ ω (2 * s)) /
    (globalStandardL S n q satake χ (s + 1) * globalCentralL S n q χ₀ ω (2 * s + 1))
theorem globalKlingenLRatio_def (S : Finset Place) (n : ℕ) (q : Place → ℝ)
    (satake : Place → Fin (2 * (n - 1)) → ℂ) (χ χ₀ ω : Place → ℂ) (s : ℂ) :
    globalKlingenLRatio S n q satake χ χ₀ ω s =
      (globalStandardL S n q satake χ s * globalCentralL S n q χ₀ ω (2 * s)) /
        (globalStandardL S n q satake χ (s + 1) *
          globalCentralL S n q χ₀ ω (2 * s + 1)) := by rfl
/-- Convergence of the infinite product of local Klingen L-ratios over `v ∉ S`. -/
theorem hasProd_localKlingenLRatio_compl (S : Finset Place) (n : ℕ) (q : Place → ℝ)
    (satake : Place → Fin (2 * (n - 1)) → ℂ) (χ χ₀ ω : Place → ℂ) (s : ℂ) {a₁ a₂ b₁ b₂ : ℂ}
    (ha₁ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localStandardLFactor n (q v.1) (satake v.1) (χ v.1) s) a₁)
    (ha₂ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localCentralLFactor n (q v.1) (χ₀ v.1) (ω v.1) (2 * s)) a₂)
    (hb₁ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localStandardLFactor n (q v.1) (satake v.1) (χ v.1) (s + 1)) b₁)
    (hb₂ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localCentralLFactor n (q v.1) (χ₀ v.1) (ω v.1) (2 * s + 1)) b₂)
    (hb₁0 : b₁ ≠ 0) (hb₂0 : b₂ ≠ 0) :
    HasProd (fun v : {v : Place // v ∉ S} ↦
        localKlingenLRatio n (q v.1) (satake v.1) (χ v.1) (χ₀ v.1) (ω v.1) s)
      (globalKlingenLRatio S n q satake χ χ₀ ω s) := by
  have hdiv := (ha₁.mul ha₂).div₀ (hb₁.mul hb₂) (mul_ne_zero hb₁0 hb₂0)
  rw [globalKlingenLRatio_def, globalStandardL_def, globalStandardL_def, globalCentralL_def,
    globalCentralL_def, ha₁.tprod_eq, ha₂.tprod_eq, hb₁.tprod_eq, hb₂.tprod_eq]
  simpa only [localKlingenLRatio_def] using hdiv
/-- Global infinite-product intertwining factorization over all places `v : Place`. -/
theorem globalIntertwining_eq_klingenLRatio_mul_normalized (S : Finset Place) (n : ℕ)
    (q : Place → ℝ) (satake : Place → Fin (2 * (n - 1)) → ℂ) (χ χ₀ ω : Place → ℂ) (s : ℂ)
    {M Mnorm : Place → ℂ} (hS : ∀ v ∈ S, M v = Mnorm v)
    (hcompl : ∀ v ∉ S, M v = localKlingenLRatio n (q v) (satake v) (χ v) (χ₀ v) (ω v) s * Mnorm v)
    (hcompl1 : ∀ v ∉ S, Mnorm v = 1) {a₁ a₂ b₁ b₂ : ℂ}
    (ha₁ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localStandardLFactor n (q v.1) (satake v.1) (χ v.1) s) a₁)
    (ha₂ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localCentralLFactor n (q v.1) (χ₀ v.1) (ω v.1) (2 * s)) a₂)
    (hb₁ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localStandardLFactor n (q v.1) (satake v.1) (χ v.1) (s + 1)) b₁)
    (hb₂ : HasProd (fun v : {v : Place // v ∉ S} ↦
      localCentralLFactor n (q v.1) (χ₀ v.1) (ω v.1) (2 * s + 1)) b₂)
    (hb₁0 : b₁ ≠ 0) (hb₂0 : b₂ ≠ 0) :
    HasProd M (globalKlingenLRatio S n q satake χ χ₀ ω s * ∏ v ∈ S, Mnorm v) ∧
      ∏' v : Place, M v = globalKlingenLRatio S n q satake χ χ₀ ω s * ∏ v ∈ S, Mnorm v := by
  let U : Set Place := (S : Set Place)
  have hS_prod : HasProd (M ∘ (↑) : U → ℂ) (∏ v ∈ S, Mnorm v) := by
    let eS : {x // x ∈ S} ≃ U := Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe.symm
    have h1 : HasProd (fun v : {x // x ∈ S} ↦ M v.1) (∏ v : {x // x ∈ S}, M v.1) :=
      hasProd_fintype _
    rw [Finset.prod_coe_sort S M, Finset.prod_congr rfl hS] at h1; exact (eS.hasProd_iff).mp h1
  have hC_prod : HasProd (M ∘ (↑) : (Uᶜ : Set Place) → ℂ)
      (globalKlingenLRatio S n q satake χ χ₀ ω s) := by
    have hraw := hasProd_localKlingenLRatio_compl S n q satake χ χ₀ ω s ha₁ ha₂ hb₁ hb₂ hb₁0 hb₂0
    let e : {v : Place // v ∉ S} ≃ (Uᶜ : Set Place) := Equiv.subtypeEquivRight fun v ↦ by simp [U]
    have hfn : (M ∘ (↑) : (Uᶜ : Set Place) → ℂ) ∘ e = fun v : {v : Place // v ∉ S} ↦
        localKlingenLRatio n (q v.1) (satake v.1) (χ v.1) (χ₀ v.1) (ω v.1) s := by
      ext ⟨v, hv⟩; change M v = _; rw [hcompl v hv, hcompl1 v hv, mul_one]
    exact (e.hasProd_iff).mp (hfn ▸ hraw)
  have hall : HasProd M (globalKlingenLRatio S n q satake χ χ₀ ω s * ∏ v ∈ S, Mnorm v) := by
    rw [mul_comm]; exact hS_prod.mul_compl hC_prod
  exact ⟨hall, hall.tprod_eq⟩
/-- Smooth global `n = 1` degeneration to `L^S(2s, χ₀) / L^S(2s + 1, χ₀)`. -/
theorem globalKlingenLRatio_n_eq_one (S : Finset Place) (q : Place → ℝ)
    (satake : Place → Fin (2 * (1 - 1)) → ℂ) (χ χ₀ ω : Place → ℂ) (s : ℂ) :
    globalKlingenLRatio S 1 q satake χ χ₀ ω s =
      (∏' v : {v : Place // v ∉ S}, localEulerFactor (q v.1) (χ₀ v.1) (2 * s)) /
        (∏' v : {v : Place // v ∉ S}, localEulerFactor (q v.1) (χ₀ v.1) (2 * s + 1)) := by
  simp [globalKlingenLRatio_def, globalStandardL_def, globalCentralL_def]
end GlobalPartialProducts
end ShiftedLRatios

/-! ### 2. Direct Orthogonal Sum, Sign-Flip, Doubling Isometry, and Siegel Intersection -/
section DoublingEmbedding
variable {K : Type*} [CommRing K]
local notation "J_" => splitSkewForm K
local notation "A_" => antiDiagMat K
omit [CommRing K] in
private lemma submatrix_equiv_inj {α β : Type*} (e₁ e₂ : α ≃ β) {M N : Matrix β β K}
    (h : M.submatrix e₁ e₂ = N.submatrix e₁ e₂) : M = N := by
  ext i j; rw [← e₁.apply_symm_apply i, ← e₂.apply_symm_apply j]
  exact congrFun (congrFun h (e₁.symm i)) (e₂.symm j)
/-- Index equivalence placing `Fin (2*n)` on the outer `(n, n)` indices and `Fin (2*m)` on the
middle `2m` indices of `Fin (2*(n + m))`. -/
def directSumEquiv (n m : ℕ) : Fin (2 * n) ⊕ Fin (2 * m) ≃ Fin (2 * (n + m)) where
  toFun | .inl i => if i.1 < n then ⟨i.1, by omega⟩ else ⟨i.1 + 2 * m, by omega⟩
        | .inr j => ⟨n + j.1, by omega⟩
  invFun k := if h1 : k.1 < n then .inl ⟨k.1, by omega⟩
    else if h2 : k.1 < n + 2 * m then .inr ⟨k.1 - n, by omega⟩ else .inl ⟨k.1 - 2 * m, by omega⟩
  left_inv x := by
    rcases x with i | j
    · by_cases hi : i.1 < n; · simp [hi]
      · simp only [hi, ↓reduceIte, show ¬ i.1 + 2 * m < n by omega,
          show ¬ i.1 + 2 * m < n + 2 * m by omega, ↓reduceDIte]; congr 1; ext; dsimp; omega
    · simp only [show ¬ n + j.1 < n by omega, show n + j.1 < n + 2 * m by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv k := by
    by_cases h1 : k.1 < n; · simp [h1]
    · by_cases h2 : k.1 < n + 2 * m
      · simp only [h1, h2, ↓reduceDIte]; ext; dsimp; omega
      · simp only [h1, h2, ↓reduceDIte, show ¬ k.1 - 2 * m < n by omega, ↓reduceIte]
        ext; dsimp; omega
private lemma splitSkewForm_submatrix_directSumEquiv (n m : ℕ) :
    (J_ (n + m)).submatrix (directSumEquiv n m) (directSumEquiv n m) =
      Matrix.fromBlocks (J_ n) 0 0 (J_ m) := by
  ext x y; rcases x with i | i <;> rcases y with j | j <;>
    simp only [submatrix_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, directSumEquiv, Equiv.coe_fn_mk, splitSkewForm_apply]
  · by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;> simp only [hi, hj, ↓reduceIte]
    · split_ifs <;> first | rfl | omega
    · simp [show i.1 < n + m by omega,
        show (i.1 + (j.1 + 2 * m) = 2 * (n + m) - 1) ↔ (i.1 + j.1 = 2 * n - 1) by omega]
    · simp [show ¬ i.1 + 2 * m < n + m by omega,
        show (i.1 + 2 * m + j.1 = 2 * (n + m) - 1) ↔ (i.1 + j.1 = 2 * n - 1) by omega]
    · split_ifs <;> first | rfl | omega
  · by_cases hi : i.1 < n <;> simp only [hi, ↓reduceIte] <;> split_ifs <;> first | rfl | omega
  · by_cases hj : j.1 < n <;> simp only [hj, ↓reduceIte] <;> split_ifs <;> first | rfl | omega
  · simp [show (n + i.1 < n + m) ↔ (i.1 < m) by omega,
      show (n + i.1 + (n + j.1) = 2 * (n + m) - 1) ↔ (i.1 + j.1 = 2 * m - 1) by omega]
/-- Block direct-sum matrix placing `M` on the outer `(n, n)` indices and `N` on the middle `2m`. -/
def directSumMat {n m : ℕ} (M : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (N : Matrix (Fin (2 * m)) (Fin (2 * m)) K) : Matrix (Fin (2 * (n + m))) (Fin (2 * (n + m))) K :=
  (Matrix.fromBlocks M 0 0 N).submatrix (directSumEquiv n m).symm (directSumEquiv n m).symm
theorem directSumMat_submatrix {n m : ℕ} (M : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (N : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    (directSumMat M N).submatrix (directSumEquiv n m) (directSumEquiv n m) =
      Matrix.fromBlocks M 0 0 N := by ext x y; simp [directSumMat]
private lemma directSumMat_one (n m : ℕ) :
    directSumMat (K := K) (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
      (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) K) = 1 :=
  submatrix_equiv_inj (directSumEquiv n m) (directSumEquiv n m) (by
    rw [directSumMat_submatrix, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv])
private lemma directSumMat_mul {n m : ℕ} (M₁ M₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (N₁ N₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    directSumMat M₁ N₁ * directSumMat M₂ N₂ = directSumMat (M₁ * M₂) (N₁ * N₂) :=
  submatrix_equiv_inj (directSumEquiv n m) (directSumEquiv n m) (by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (directSumEquiv n m), directSumMat_submatrix,
      directSumMat_submatrix, directSumMat_submatrix, Matrix.fromBlocks_multiply]; simp)
private lemma starMat_directSumMat (σ : K →+* K) {n m : ℕ}
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) K) (N : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    starMat σ (directSumMat M N) = directSumMat (starMat σ M) (starMat σ N) := by
  ext i j; simp only [starMat_apply, directSumMat, submatrix_apply]
  rcases (directSumEquiv n m).symm i with a | a <;>
    rcases (directSumEquiv n m).symm j with b | b <;> simp
/-- Direct orthogonal-sum embedding `U(n, n) × U(m, m) →* U(n + m, n + m)`. -/
def directSumUnitaryEmbed (σ : K →+* K) (n m : ℕ) :
    splitUnitaryGroup σ n × splitUnitaryGroup σ m →* splitUnitaryGroup σ (n + m) where
  toFun p :=
    let gGL : GL (Fin (2 * (n + m))) K :=
      ⟨directSumMat p.1.1.val p.2.1.val, directSumMat p.1.1.inv p.2.1.inv,
        by rw [directSumMat_mul, p.1.1.val_inv, p.2.1.val_inv, directSumMat_one],
        by rw [directSumMat_mul, p.1.1.inv_val, p.2.1.inv_val, directSumMat_one]⟩
    ⟨gGL, by
      rw [mem_splitUnitaryGroup_iff]
      refine submatrix_equiv_inj (directSumEquiv n m) (directSumEquiv n m) ?_
      rw [← Matrix.submatrix_mul_equiv _ _ _ (directSumEquiv n m),
        ← Matrix.submatrix_mul_equiv _ _ _ (directSumEquiv n m),
        splitSkewForm_submatrix_directSumEquiv]
      change (starMat σ (directSumMat p.1.1.val p.2.1.val)).submatrix _ _ * _ *
        (directSumMat p.1.1.val p.2.1.val).submatrix _ _ = _
      rw [starMat_directSumMat, directSumMat_submatrix, directSumMat_submatrix,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
        mem_splitUnitaryGroup_iff.mp p.1.2, mem_splitUnitaryGroup_iff.mp p.2.2]⟩
  map_one' := Subtype.ext (Units.ext (directSumMat_one n m))
  map_mul' _ _ := Subtype.ext (Units.ext (directSumMat_mul _ _ _ _).symm)
theorem directSumUnitaryEmbed_submatrix (σ : K →+* K) (n m : ℕ)
    (g : splitUnitaryGroup σ n) (h : splitUnitaryGroup σ m) :
    (directSumUnitaryEmbed σ n m (g, h)).1.val.submatrix
      (directSumEquiv n m) (directSumEquiv n m) = Matrix.fromBlocks g.1.val 0 0 h.1.val :=
  directSumMat_submatrix g.1.val h.1.val
theorem directSumUnitaryEmbed_injective (σ : K →+* K) (n m : ℕ) :
    Function.Injective (directSumUnitaryEmbed σ n m) := by
  rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ heq
  have hmat := congrArg (fun x : splitUnitaryGroup σ (n + m) ↦
    x.1.val.submatrix (directSumEquiv n m) (directSumEquiv n m)) heq
  rw [directSumUnitaryEmbed_submatrix, directSumUnitaryEmbed_submatrix] at hmat
  exact Prod.ext
    (Subtype.ext (Units.ext (by ext i j; simpa using congrFun (congrFun hmat (.inl i)) (.inl j))))
    (Subtype.ext (Units.ext (by ext i j; simpa using congrFun (congrFun hmat (.inr i)) (.inr j))))
/-- The involution `i ↦ i + m (mod 2m)` swapping the top `m` and bottom `m` blocks of `Fin (2m)`. -/
def swapHalfEquiv (m : ℕ) : Fin (2 * m) ≃ Fin (2 * m) where
  toFun i := if h : i.1 < m then ⟨i.1 + m, by omega⟩ else ⟨i.1 - m, by have := i.2; omega⟩
  invFun i := if h : i.1 < m then ⟨i.1 + m, by omega⟩ else ⟨i.1 - m, by have := i.2; omega⟩
  left_inv i := by
    have hi := i.2; by_cases h : i.1 < m
    · simp only [h, ↓reduceDIte, show ¬ i.1 + m < m by omega]; ext; dsimp; omega
    · simp only [h, ↓reduceDIte, show i.1 - m < m by omega]; ext; dsimp; omega
  right_inv i := by
    have hi := i.2; by_cases h : i.1 < m <;>
      exact Fin.ext (by simp only [h, ↓reduceDIte,
        show ¬ i.1 + m < m by omega, show i.1 - m < m by omega]; omega)
private lemma swapHalfEquiv_involutive (m : ℕ) (i : Fin (2 * m)) :
    swapHalfEquiv m (swapHalfEquiv m i) = i := (swapHalfEquiv m).left_inv i
variable (K) in
/-- The sign-flip matrix `S_m` swapping top and bottom `m`-blocks: `S_m^* J_m S_m = -J_m`. -/
def skewFlipMatrix (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  Matrix.of fun i j ↦ if swapHalfEquiv m i = j then 1 else 0
variable (K) in
theorem skewFlipMatrix_def (m : ℕ) :
    skewFlipMatrix K m = Matrix.of fun i j ↦ if swapHalfEquiv m i = j then 1 else 0 := by rfl
@[simp] theorem skewFlipMatrix_apply (m : ℕ) (i j : Fin (2 * m)) :
    skewFlipMatrix K m i j = if swapHalfEquiv m i = j then 1 else 0 := by rfl
@[simp] theorem skewFlipMatrix_mul_self (m : ℕ) : skewFlipMatrix K m * skewFlipMatrix K m = 1 := by
  ext i j; simp only [Matrix.mul_apply, skewFlipMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (swapHalfEquiv m i) (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
  simp only [↓reduceIte, one_mul, swapHalfEquiv_involutive]
@[simp] theorem starMat_skewFlipMatrix (σ : K →+* K) (m : ℕ) :
    starMat σ (skewFlipMatrix K m) = skewFlipMatrix K m := by
  ext i j; simp only [starMat_apply, skewFlipMatrix_apply]
  have heq : (swapHalfEquiv m j = i) ↔ (swapHalfEquiv m i = j) :=
    ⟨fun h ↦ h ▸ swapHalfEquiv_involutive m j, fun h ↦ h ▸ swapHalfEquiv_involutive m i⟩
  simp only [heq]; split_ifs <;> simp
theorem skewFlipMatrix_conj_splitSkewForm (σ : K →+* K) (m : ℕ) :
    starMat σ (skewFlipMatrix K m) * J_ m * skewFlipMatrix K m = -J_ m := by
  rw [starMat_skewFlipMatrix]; ext i j
  simp only [Matrix.mul_apply, skewFlipMatrix_apply, Matrix.neg_apply]
  rw [Finset.sum_eq_single (swapHalfEquiv m j) (fun k _ hk ↦ by
      have hne : swapHalfEquiv m k ≠ j := fun h ↦ hk (by rw [← swapHalfEquiv_involutive m k, h])
      simp [hne]) (by simp)]
  simp only [swapHalfEquiv_involutive, ↓reduceIte, mul_one]
  rw [Finset.sum_eq_single (swapHalfEquiv m i) (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
  simp only [↓reduceIte, one_mul, splitSkewForm_apply, swapHalfEquiv, Equiv.coe_fn_mk]
  have hi2 := i.2; have hj2 := j.2
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m <;> simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
  · split_ifs <;> first | rfl | omega | simp
  · simp only [show ¬ i.1 + m < m by omega, ↓reduceIte,
      show (i.1 + m + (j.1 - m) = 2 * m - 1) ↔ (i.1 + j.1 = 2 * m - 1) by omega]; split_ifs <;> simp
  · simp only [show i.1 - m < m by omega, ↓reduceIte,
      show (i.1 - m + (j.1 + m) = 2 * m - 1) ↔ (i.1 + j.1 = 2 * m - 1) by omega]; split_ifs <;> simp
  · split_ifs <;> first | omega | simp
variable (K) in
/-- The doubling skew-Hermitian form `J_n ⊕ (-J_m)` on `K^{2(n+m)}`. -/
def doublingForm (n m : ℕ) :
    Matrix (Fin (2 * (n + m))) (Fin (2 * (n + m))) K :=
  directSumMat (splitSkewForm K n) (-splitSkewForm K m)
theorem doublingForm_eq_flip_conj (σ : K →+* K) (n m : ℕ) :
    starMat σ (directSumMat (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) K) (skewFlipMatrix K m)) *
        J_ (n + m) * directSumMat 1 (skewFlipMatrix K m) = doublingForm K n m :=
  submatrix_equiv_inj (directSumEquiv n m) (directSumEquiv n m) (by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (directSumEquiv n m),
      ← Matrix.submatrix_mul_equiv _ _ _ (directSumEquiv n m),
      starMat_directSumMat, directSumMat_submatrix, directSumMat_submatrix,
      splitSkewForm_submatrix_directSumEquiv, doublingForm, directSumMat_submatrix,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have hf := skewFlipMatrix_conj_splitSkewForm (K := K) σ m
    rw [starMat_skewFlipMatrix] at hf; simp [starMat_one, hf])
/-! #### Explicit 4-Block Garrett–Shimura–Hsieh Doubling Isometry -/
private abbrev SrcIdx (n r : ℕ) := (Fin r ⊕ Fin (2 * (n - r))) ⊕ (Fin r ⊕ Fin (2 * (n - r)))
private abbrev TgtIdx (n r : ℕ) := (Fin r ⊕ Fin (2 * (n - r))) ⊕ (Fin (2 * (n - r)) ⊕ Fin r)
private def srcEquiv {n r : ℕ} (hr : r ≤ n) : SrcIdx n r ≃ Fin (2 * (n + (n - r))) where
  toFun
    | .inl (.inl i) => directSumEquiv n (n - r) (.inl (block3Equiv hr (.inl i)))
    | .inl (.inr j) => directSumEquiv n (n - r) (.inl (block3Equiv hr (.inr (.inl j))))
    | .inr (.inl k) => directSumEquiv n (n - r) (.inl (block3Equiv hr (.inr (.inr k))))
    | .inr (.inr l) => directSumEquiv n (n - r) (.inr l)
  invFun x := match (directSumEquiv n (n - r)).symm x with
    | .inl a => match (block3Equiv hr).symm a with
      | .inl i => .inl (.inl i) | .inr (.inl j) => .inl (.inr j) | .inr (.inr k) => .inr (.inl k)
    | .inr l => .inr (.inr l)
  left_inv x := by rcases x with (i | j) | (k | l) <;> simp
  right_inv x := by
    dsimp only; have h := (directSumEquiv n (n - r)).apply_symm_apply x
    cases hx : (directSumEquiv n (n - r)).symm x with
    | inl a =>
      rw [hx] at h; dsimp only; have ha := (block3Equiv hr).apply_symm_apply a
      cases hb : (block3Equiv hr).symm a with
      | inl i => rw [hb] at ha; dsimp only; rw [ha, h]
      | inr bc => cases bc with
        | inl j => rw [hb] at ha; dsimp only; rw [ha, h]
        | inr k => rw [hb] at ha; dsimp only; rw [ha, h]
    | inr l => rw [hx] at h; exact h
private def tgtEquiv {n r : ℕ} (hr : r ≤ n) : TgtIdx n r ≃ Fin (2 * (n + (n - r))) where
  toFun | .inl (.inl i) => ⟨i.1, by omega⟩ | .inl (.inr j) => ⟨r + j.1, by omega⟩
        | .inr (.inl j) => ⟨(n + (n - r)) + j.1, by omega⟩
        | .inr (.inr i) => ⟨(n + (n - r)) + 2 * (n - r) + i.1, by omega⟩
  invFun k := if h1 : k.1 < r then .inl (.inl ⟨k.1, h1⟩)
    else if h2 : k.1 < n + (n - r) then .inl (.inr ⟨k.1 - r, by omega⟩)
    else if h3 : k.1 < (n + (n - r)) + 2 * (n - r) then .inr (.inl ⟨k.1 - (n + (n - r)), by omega⟩)
    else .inr (.inr ⟨k.1 - ((n + (n - r)) + 2 * (n - r)), by omega⟩)
  left_inv x := by
    rcases x with (i | j) | (j | i)
    · simp [i.2]
    · simp only [show ¬ r + j.1 < r by omega, show r + j.1 < n + (n - r) by omega, ↓reduceDIte]
      congr 2; ext; dsimp; omega
    · simp only [show ¬ n + (n - r) + j.1 < r by omega,
        show ¬ n + (n - r) + j.1 < n + (n - r) by omega,
        show n + (n - r) + j.1 < n + (n - r) + 2 * (n - r) by omega, ↓reduceDIte]
      congr 2; ext; dsimp; omega
    · simp only [show ¬ n + (n - r) + 2 * (n - r) + i.1 < r by omega,
        show ¬ n + (n - r) + 2 * (n - r) + i.1 < n + (n - r) by omega,
        show ¬ n + (n - r) + 2 * (n - r) + i.1 < n + (n - r) + 2 * (n - r) by omega, ↓reduceDIte]
      congr 2; ext; dsimp; omega
  right_inv k := by
    by_cases h1 : k.1 < r; · simp [h1]
    · by_cases h2 : k.1 < n + (n - r)
      · simp only [h1, h2, ↓reduceDIte]; ext; dsimp; omega
      · by_cases h3 : k.1 < (n + (n - r)) + 2 * (n - r) <;>
          exact Fin.ext (by simp only [h1, h2, h3, ↓reduceDIte]; omega)
private lemma tgtEquiv_fst_lt {n r : ℕ} (hr : r ≤ n) (x : Fin r ⊕ Fin (2 * (n - r))) :
    (tgtEquiv hr (.inl x)).1 < n + (n - r) := by rcases x with i | j <;> (simp [tgtEquiv]; omega)
private lemma tgtEquiv_snd_ge {n r : ℕ} (hr : r ≤ n) (x : Fin (2 * (n - r)) ⊕ Fin r) :
    n + (n - r) ≤ (tgtEquiv hr (.inr x)).1 := by
  rcases x with j | i
  · simp [tgtEquiv]
  · simp [tgtEquiv]; omega
private lemma splitSkewForm_submatrix_tgtEquiv {n r : ℕ} (hr : r ≤ n) :
    (J_ (n + (n - r))).submatrix (tgtEquiv hr) (tgtEquiv hr) =
      Matrix.fromBlocks 0 (Matrix.fromBlocks 0 (A_ r) (A_ (2 * (n - r))) 0)
        (Matrix.fromBlocks 0 (-A_ (2 * (n - r))) (-A_ r) 0) 0 := by
  ext x y; rcases x with (i | i) | (i | i) <;> rcases y with (j | j) | (j | j) <;>
    simp only [submatrix_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, tgtEquiv, Equiv.coe_fn_mk,
      splitSkewForm_apply, antiDiagMat_apply] <;> have hi := i.2 <;> have hj := j.2 <;>
    try (split_ifs <;> first | rfl | omega)
  · simp only [show i.1 < n + (n - r) by omega, ↓reduceIte,
      show (i.1 + (n + (n - r) + 2 * (n - r) + j.1) = 2 * (n + (n - r)) - 1) ↔ (i.rev = j) by
        rw [Fin.ext_iff, Fin.val_rev]; omega]
  · simp only [show r + i.1 < n + (n - r) by omega, ↓reduceIte,
      show (r + i.1 + (n + (n - r) + j.1) = 2 * (n + (n - r)) - 1) ↔ (i.rev = j) by
        rw [Fin.ext_iff, Fin.val_rev]; omega]
  · simp only [show ¬ n + (n - r) + i.1 < n + (n - r) by omega, ↓reduceIte,
      show (n + (n - r) + i.1 + (r + j.1) = 2 * (n + (n - r)) - 1) ↔ (i.rev = j) by
        rw [Fin.ext_iff, Fin.val_rev]; omega]; split_ifs <;> simp
  · simp only [show ¬ n + (n - r) + 2 * (n - r) + i.1 < n + (n - r) by omega, ↓reduceIte,
      show (n + (n - r) + 2 * (n - r) + i.1 + j.1 = 2 * (n + (n - r)) - 1) ↔ (i.rev = j) by
        rw [Fin.ext_iff, Fin.val_rev]; omega]; split_ifs <;> simp
private lemma doublingForm_submatrix_srcEquiv {n r : ℕ} (hr : r ≤ n) :
    (doublingForm K n (n - r)).submatrix (srcEquiv hr) (srcEquiv hr) =
      Matrix.fromBlocks (Matrix.fromBlocks 0 0 0 (J_ (n - r))) (Matrix.fromBlocks (A_ r) 0 0 0)
        (Matrix.fromBlocks (-A_ r) 0 0 0) (Matrix.fromBlocks 0 0 0 (-J_ (n - r))) := by
  ext x y; rcases x with (i | i) | (i | i) <;> rcases y with (j | j) | (j | j) <;>
    simp [doublingForm, directSumMat, srcEquiv, splitSkewForm_eq_block3Mat hr]
private lemma sigma_inv_unit {σ : K →+* K} {u : Kˣ} (hu : σ (u : K) = (u : K)) :
    σ (u⁻¹ : Kˣ) = (u⁻¹ : Kˣ) := by
  have hp : σ (u⁻¹ : Kˣ) * (u : K) = 1 := by rw [← hu, ← map_mul, Units.inv_mul, map_one]
  rw [← mul_one (σ (u⁻¹ : Kˣ)), ← Units.mul_inv u, ← mul_assoc, hp, one_mul]
private noncomputable def halfK (h2 : IsUnit (2 : K)) : K := (h2.unit⁻¹ : Kˣ)
private lemma two_mul_halfK (h2 : IsUnit (2 : K)) : (2 : K) * halfK h2 = 1 := by
  change (h2.unit : K) * (h2.unit⁻¹ : Kˣ) = 1; rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
private lemma halfK_add_halfK (h2 : IsUnit (2 : K)) : halfK h2 + halfK h2 = 1 := by
  rw [← two_mul, two_mul_halfK h2]
private lemma sigma_halfK (σ : K →+* K) (h2 : IsUnit (2 : K)) : σ (halfK h2) = halfK h2 :=
  sigma_inv_unit (by rw [IsUnit.unit_spec]; exact map_ofNat σ 2)
private noncomputable def doubValBlk {n r : ℕ} (h2 : IsUnit (2 : K)) :
    Matrix (TgtIdx n r) (SrcIdx n r) K :=
  let h := halfK h2; let m := n - r
  Matrix.fromBlocks
    (Matrix.fromBlocks 1 0 0 (h • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) K)))
    (Matrix.fromBlocks 0 0 0 (h • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) K)))
    (Matrix.fromBlocks 0 (A_ (2 * m) * J_ m) 0 0) (Matrix.fromBlocks 0 (-(A_ (2 * m) * J_ m)) 1 0)
private noncomputable def doubInvBlk {n r : ℕ} (h2 : IsUnit (2 : K)) :
    Matrix (SrcIdx n r) (TgtIdx n r) K :=
  let B : Matrix (Fin (2 * (n - r))) (Fin (2 * (n - r))) K :=
    (-halfK h2) • (J_ (n - r) * A_ (2 * (n - r)))
  Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 1) (Matrix.fromBlocks 0 0 B 0)
    (Matrix.fromBlocks 0 0 0 1) (Matrix.fromBlocks 0 1 (-B) 0)
private lemma doubValBlk_mul_doubInvBlk {n r : ℕ} (h2 : IsUnit (2 : K)) :
    doubValBlk (K := K) (n := n) (r := r) h2 * doubInvBlk (K := K) (n := n) (r := r) h2 = 1 := by
  have hAJ : A_ (2 * (n - r)) * J_ (n - r) * (J_ (n - r) * A_ (2 * (n - r))) = -1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (J_ (n - r)) (J_ (n - r)),
      splitSkewForm_mul_self, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, antiDiagMat_mul_self]
  rw [show (1 : Matrix (TgtIdx n r) (TgtIdx n r) K) =
    Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 1) 0 0 (Matrix.fromBlocks 1 0 0 1) by
      simp [Matrix.fromBlocks_one]]
  simp only [doubValBlk, doubInvBlk, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_zero, neg_zero,
    smul_neg, neg_smul, neg_neg, hAJ, add_neg_cancel, neg_add_cancel]
  rw [← add_smul, halfK_add_halfK h2, one_smul]; simp
private lemma doubInvBlk_mul_doubValBlk {n r : ℕ} (h2 : IsUnit (2 : K)) :
    doubInvBlk (K := K) (n := n) (r := r) h2 * doubValBlk (K := K) (n := n) (r := r) h2 = 1 := by
  have hJA : J_ (n - r) * A_ (2 * (n - r)) * (A_ (2 * (n - r)) * J_ (n - r)) = -1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A_ (2 * (n - r))) (A_ (2 * (n - r))),
      antiDiagMat_mul_self, Matrix.one_mul, splitSkewForm_mul_self]
  rw [show (1 : Matrix (SrcIdx n r) (SrcIdx n r) K) =
    Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 1) 0 0 (Matrix.fromBlocks 1 0 0 1) by
      simp [Matrix.fromBlocks_one]]
  simp only [doubValBlk, doubInvBlk, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_zero, neg_zero,
    smul_neg, neg_smul, neg_neg, hJA, add_neg_cancel]
  rw [← add_smul, halfK_add_halfK h2, one_smul]; simp
private lemma starMat_fromBlocks (σ : K →+* K) {a b c d : Type*}
    (M₁₁ : Matrix a c K) (M₁₂ : Matrix a d K) (M₂₁ : Matrix b c K) (M₂₂ : Matrix b d K) :
    starMat σ (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) =
      Matrix.fromBlocks (starMat σ M₁₁) (starMat σ M₂₁) (starMat σ M₁₂) (starMat σ M₂₂) := by
  ext x y; rcases x with i | i <;> rcases y with j | j <;> simp [starMat_apply]
/-- The explicit Garrett–Shimura–Hsieh doubling isometry `γ ∈ GL_{2(2n - r)}(K)`. -/
noncomputable def doublingIsometry {n r : ℕ} (hr : r ≤ n) (h2 : IsUnit (2 : K)) :
    GL (Fin (2 * (n + (n - r)))) K where
  val := (doubValBlk (K := K) (n := n) (r := r) h2).submatrix (tgtEquiv hr).symm (srcEquiv hr).symm
  inv := (doubInvBlk (K := K) (n := n) (r := r) h2).submatrix (srcEquiv hr).symm (tgtEquiv hr).symm
  val_inv := submatrix_equiv_inj (tgtEquiv hr) (tgtEquiv hr) (by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (srcEquiv hr), Matrix.submatrix_one_equiv]
    simpa [Matrix.submatrix_submatrix] using
      doubValBlk_mul_doubInvBlk (K := K) (n := n) (r := r) h2)
  inv_val := submatrix_equiv_inj (srcEquiv hr) (srcEquiv hr) (by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (tgtEquiv hr), Matrix.submatrix_one_equiv]
    simpa [Matrix.submatrix_submatrix] using
      doubInvBlk_mul_doubValBlk (K := K) (n := n) (r := r) h2)
/-- The doubling isometry satisfies `γ^* J_{2n - r} γ = J_n ⊕ (-J_{n - r})`. -/
theorem doublingIsometry_preserves_form (σ : K →+* K) {n r : ℕ} (hr : r ≤ n)
    (h2 : IsUnit (2 : K)) :
    starMat σ (doublingIsometry (K := K) hr h2).val * J_ (n + (n - r)) *
        (doublingIsometry (K := K) hr h2).val = doublingForm K n (n - r) := by
  set γ := doublingIsometry (K := K) hr h2
  suffices hinv : starMat σ γ.inv * doublingForm K n (n - r) * γ.inv = J_ (n + (n - r)) by
    have h1 : starMat σ γ.val * starMat σ γ.inv = 1 := by
      rw [← starMat_mul, γ.inv_val, starMat_one]
    calc starMat σ γ.val * J_ (n + (n - r)) * γ.val
        = (starMat σ γ.val * starMat σ γ.inv) * doublingForm K n (n - r) * (γ.inv * γ.val) := by
            rw [← hinv]; simp only [Matrix.mul_assoc]
      _ = doublingForm K n (n - r) := by rw [h1, γ.inv_val, Matrix.one_mul, Matrix.mul_one]
  refine submatrix_equiv_inj (tgtEquiv hr) (tgtEquiv hr) ?_
  rw [← Matrix.submatrix_mul_equiv _ _ _ (srcEquiv hr),
    ← Matrix.submatrix_mul_equiv _ _ _ (srcEquiv hr),
    doublingForm_submatrix_srcEquiv hr, splitSkewForm_submatrix_tgtEquiv hr]
  have hstar : (starMat σ γ.inv).submatrix (tgtEquiv hr) (srcEquiv hr) =
      starMat σ (doubInvBlk (K := K) (n := n) (r := r) h2) := by
    ext x y; simp [γ, doublingIsometry, starMat_apply]
  have hval : γ.inv.submatrix (srcEquiv hr) (tgtEquiv hr) =
      doubInvBlk (K := K) (n := n) (r := r) h2 := by ext x y; simp [γ, doublingIsometry]
  rw [hstar, hval]
  have hBstar : starMat σ (halfK h2 • (J_ (n - r) * A_ (2 * (n - r)))) =
      -(halfK h2 • (A_ (2 * (n - r)) * J_ (n - r))) := by
    rw [starMat_smul, sigma_halfK σ h2, starMat_mul, starMat_antiDiagMat, starMat_splitSkewForm,
      Matrix.mul_neg, smul_neg]
  have hJJ : J_ (n - r) * (J_ (n - r) * A_ (2 * (n - r))) = -A_ (2 * (n - r)) := by
    rw [← Matrix.mul_assoc, splitSkewForm_mul_self, Matrix.neg_mul, Matrix.one_mul]
  have hAJJ : A_ (2 * (n - r)) * J_ (n - r) * J_ (n - r) = -A_ (2 * (n - r)) := by
    rw [Matrix.mul_assoc, splitSkewForm_mul_self, Matrix.mul_neg, Matrix.mul_one]
  simp only [doubInvBlk, starMat_fromBlocks, starMat_zero, starMat_one, starMat_neg, neg_smul,
    hBstar, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_zero, neg_zero, smul_neg, neg_neg,
    hJJ, hAJJ, add_neg_cancel]
  rw [← add_smul, ← neg_add, ← add_smul, halfK_add_halfK h2, one_smul]; simp
variable (K) in
/-- The diagonal maximal isotropic subspace `L_diag = X_r ⊕ Δ(W_{n-r}) ≤ K^{2(2n-r)}`. -/
def doublingDiagSubspace {n r : ℕ} (hr : r ≤ n) :
    Submodule K (Fin (2 * (n + (n - r))) → K) where
  carrier := {v | (∀ k : Fin r, v (srcEquiv hr (.inr (.inl k))) = 0) ∧
    (∀ j : Fin (2 * (n - r)), v (srcEquiv hr (.inl (.inr j))) = v (srcEquiv hr (.inr (.inr j))))}
  add_mem' ha hb := ⟨fun k ↦ by simp [ha.1 k, hb.1 k], fun j ↦ by simp [ha.2 j, hb.2 j]⟩
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  smul_mem' c _ ha := ⟨fun k ↦ by simp [ha.1 k], fun j ↦ by simp [ha.2 j]⟩
/-- The doubling isometry maps `L_diag = X_r ⊕ Δ(W_{n-r})` bijectively onto the standard Siegel
isotropic subspace `X_{2n - r}`. -/
theorem doublingIsometry_maps_diag_to_siegel {n r : ℕ} (hr : r ≤ n) (h2 : IsUnit (2 : K))
    (v : Fin (2 * (n + (n - r))) → K) :
    v ∈ doublingDiagSubspace K hr ↔
      (doublingIsometry (K := K) hr h2).val *ᵥ v ∈
        stdIsotropicSubspace K (n + (n - r)) (n + (n - r)) le_rfl := by
  set γ := doublingIsometry (K := K) hr h2
  rw [mem_stdIsotropicSubspace_iff le_rfl]
  have hmulVec (x : TgtIdx n r) : (γ.val *ᵥ v) (tgtEquiv hr x) =
      (doubValBlk (K := K) (n := n) (r := r) h2 *ᵥ (v ∘ srcEquiv hr)) x := by
    simp only [mulVec, dotProduct, γ, doublingIsometry]
    rw [← Equiv.sum_comp (srcEquiv hr)]; exact Finset.sum_congr rfl fun y _ ↦ by simp
  have hbot (y : Fin (2 * (n - r)) ⊕ Fin r) : (γ.val *ᵥ v) (tgtEquiv hr (.inr y)) =
      match y with
      | .inl j => ((A_ (2 * (n - r)) * J_ (n - r)) *ᵥ
          (fun l ↦ v (srcEquiv hr (.inl (.inr l))) - v (srcEquiv hr (.inr (.inr l))))) j
      | .inr k => v (srcEquiv hr (.inr (.inl k))) := by
    rw [hmulVec]; cases y with
    | inl j =>
      simp only [doubValBlk, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec,
        Sum.elim_inr, Sum.elim_inl, add_zero, zero_add, Pi.add_apply, Pi.neg_apply,
        Function.comp_def]
      rw [← sub_eq_add_neg, ← Pi.sub_apply, ← Matrix.mulVec_sub]; rfl
    | inr k => simp [doubValBlk, Matrix.fromBlocks_mulVec, Function.comp_def]
  constructor
  · rintro ⟨hk, hj⟩ i hi
    cases hx : (tgtEquiv hr).symm i with
    | inl x => have hlt := tgtEquiv_fst_lt hr x; rw [← hx, Equiv.apply_symm_apply] at hlt; omega
    | inr y =>
      rw [show i = tgtEquiv hr (.inr y) by rw [← hx, Equiv.apply_symm_apply], hbot y]
      cases y with
      | inl j =>
        have h0 : (fun l ↦ v (srcEquiv hr (.inl (.inr l))) - v (srcEquiv hr (.inr (.inr l)))) = 0 :=
          funext fun l ↦ sub_eq_zero.mpr (hj l)
        rw [h0, Matrix.mulVec_zero]; rfl
      | inr k => exact hk k
  · intro hstd
    have hker (y : Fin (2 * (n - r)) ⊕ Fin r) : (γ.val *ᵥ v) (tgtEquiv hr (.inr y)) = 0 :=
      hstd _ (tgtEquiv_snd_ge hr y)
    refine ⟨fun k ↦ by simpa [hbot (.inr k)] using hker (.inr k), fun j ↦ ?_⟩
    have hv0 : (A_ (2 * (n - r)) * J_ (n - r)) *ᵥ
        (fun l ↦ v (srcEquiv hr (.inl (.inr l))) - v (srcEquiv hr (.inr (.inr l)))) = 0 :=
      funext fun l ↦ by simpa [hbot (.inl l)] using hker (.inl l)
    have hmul := congrArg (fun w ↦ (-J_ (n - r) * A_ (2 * (n - r))) *ᵥ w) hv0
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.mul_assoc (A_ (2 * (n - r))) (A_ (2 * (n - r))), antiDiagMat_mul_self,
      Matrix.one_mul, Matrix.neg_mul, splitSkewForm_mul_self, neg_neg, Matrix.one_mulVec] at hmul
    exact sub_eq_zero.mp (by simpa using congrFun hmul j)
/-- The Garrett–Shimura–Hsieh doubling embedding
`ι_{n, n-r} : U(n, n) × U(n - r, n - r) →* U(2n - r, 2n - r)`. -/
noncomputable def doublingEmbedding (σ : K →+* K) {n r : ℕ} (hr : r ≤ n) (h2 : IsUnit (2 : K)) :
    splitUnitaryGroup σ n × splitUnitaryGroup σ (n - r) →*
      splitUnitaryGroup σ (n + (n - r)) where
  toFun p :=
    let γ := doublingIsometry (K := K) hr h2
    let D := (directSumUnitaryEmbed σ n (n - r) p).1
    have hD : starMat σ D.val * doublingForm K n (n - r) * D.val = doublingForm K n (n - r) :=
      submatrix_equiv_inj (directSumEquiv n (n - r)) (directSumEquiv n (n - r)) (by
        rw [← Matrix.submatrix_mul_equiv _ _ _ (directSumEquiv n (n - r)),
          ← Matrix.submatrix_mul_equiv _ _ _ (directSumEquiv n (n - r)),
          doublingForm, directSumMat_submatrix]
        change (starMat σ (directSumMat p.1.1.val p.2.1.val)).submatrix _ _ * _ *
          (directSumMat p.1.1.val p.2.1.val).submatrix _ _ = _
        rw [starMat_directSumMat, directSumMat_submatrix, directSumMat_submatrix,
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg,
          Matrix.neg_mul, neg_zero, mem_splitUnitaryGroup_iff.mp p.1.2,
          mem_splitUnitaryGroup_iff.mp p.2.2])
    have hγ : starMat σ γ.val * J_ (n + (n - r)) * γ.val = doublingForm K n (n - r) :=
      doublingIsometry_preserves_form σ hr h2
    have hγinv : starMat σ γ.inv * doublingForm K n (n - r) * γ.inv = J_ (n + (n - r)) := by
      have h1 : starMat σ γ.inv * starMat σ γ.val = 1 := by
        rw [← starMat_mul, γ.val_inv, starMat_one]
      calc starMat σ γ.inv * doublingForm K n (n - r) * γ.inv
          = (starMat σ γ.inv * starMat σ γ.val) * J_ (n + (n - r)) * (γ.val * γ.inv) := by
              rw [← hγ]; simp only [Matrix.mul_assoc]
        _ = J_ (n + (n - r)) := by rw [h1, γ.val_inv, Matrix.one_mul, Matrix.mul_one]
    ⟨γ * D * γ⁻¹, by
      rw [mem_splitUnitaryGroup_iff]
      change starMat σ (γ.val * D.val * γ.inv) * J_ (n + (n - r)) * (γ.val * D.val * γ.inv) = _
      rw [starMat_mul, starMat_mul]
      calc starMat σ γ.inv * (starMat σ D.val * starMat σ γ.val) * J_ (n + (n - r)) *
              (γ.val * D.val * γ.inv)
          = starMat σ γ.inv * (starMat σ D.val *
              (starMat σ γ.val * J_ (n + (n - r)) * γ.val) * D.val) * γ.inv := by
                simp only [Matrix.mul_assoc]
        _ = J_ (n + (n - r)) := by rw [hγ, hD, hγinv]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' p₁ p₂ := Subtype.ext (by simp [map_mul, mul_assoc])
theorem doublingEmbedding_injective (σ : K →+* K) {n r : ℕ} (hr : r ≤ n) (h2 : IsUnit (2 : K)) :
    Function.Injective (doublingEmbedding σ hr h2) := by
  intro p₁ p₂ heq
  apply directSumUnitaryEmbed_injective σ n (n - r)
  have h1 : doublingIsometry (K := K) hr h2 * (directSumUnitaryEmbed σ n (n - r) p₁).1 *
      (doublingIsometry (K := K) hr h2)⁻¹ =
      doublingIsometry (K := K) hr h2 * (directSumUnitaryEmbed σ n (n - r) p₂).1 *
      (doublingIsometry (K := K) hr h2)⁻¹ := congrArg Subtype.val heq
  exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))

/-! #### Explicit 4-Block Matrix of `doublingEmbedding` and Siegel-Parabolic Intersection -/
private lemma directSumMat_submatrix_srcEquiv {n r : ℕ} (hr : r ≤ n)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (h : Matrix (Fin (2 * (n - r))) (Fin (2 * (n - r))) K)
    {a0 a1 a2 a3 a4 a5 a6 a7 a8} (hg : g = block3Mat hr a0 a1 a2 a3 a4 a5 a6 a7 a8) :
    (directSumMat g h).submatrix (srcEquiv hr) (srcEquiv hr) =
      Matrix.fromBlocks (Matrix.fromBlocks a0 a1 a3 a4) (Matrix.fromBlocks a2 0 a5 0)
        (Matrix.fromBlocks a6 a7 0 0) (Matrix.fromBlocks a8 0 0 h) := by
  subst hg; ext x y; rcases x with (i | i) | (i | i) <;> rcases y with (j | j) | (j | j) <;>
    simp [directSumMat, srcEquiv]
private lemma doublingEmbedding_submatrix_tgtEquiv (σ : K →+* K) {n r : ℕ} (hr : r ≤ n)
    (h2 : IsUnit (2 : K)) (g : splitUnitaryGroup σ n) (h : splitUnitaryGroup σ (n - r))
    {a0 a1 a2 a3 a4 a5 a6 a7 a8} (hg : g.1.val = block3Mat hr a0 a1 a2 a3 a4 a5 a6 a7 a8) :
    (doublingEmbedding σ hr h2 (g, h)).1.val.submatrix (tgtEquiv hr) (tgtEquiv hr) =
      let m := n - r; let half := halfK h2
      let B : Matrix (Fin (2 * m)) (Fin (2 * m)) K := (-half) • (J_ m * A_ (2 * m))
      Matrix.fromBlocks
        (Matrix.fromBlocks a0 a1 (half • a3) (half • a4 + half • h.1.val))
        (Matrix.fromBlocks (a1 * B) a2 (half • (a4 * B) + -(half • (h.1.val * B))) (half • a5))
        (Matrix.fromBlocks (A_ (2 * m) * J_ m * a3)
          (A_ (2 * m) * J_ m * a4 + -(A_ (2 * m) * J_ m * h.1.val)) a6 a7)
        (Matrix.fromBlocks (A_ (2 * m) * J_ m * a4 * B + A_ (2 * m) * J_ m * h.1.val * B)
          (A_ (2 * m) * J_ m * a5) (a7 * B) a8) := by
  change ((doublingIsometry (K := K) hr h2).val * directSumMat g.1.val h.1.val *
    (doublingIsometry (K := K) hr h2).inv).submatrix (tgtEquiv hr) (tgtEquiv hr) = _
  rw [← Matrix.submatrix_mul_equiv _ _ _ (srcEquiv hr),
    ← Matrix.submatrix_mul_equiv _ _ _ (srcEquiv hr)]
  have h1 : (doublingIsometry (K := K) hr h2).val.submatrix (tgtEquiv hr) (srcEquiv hr) =
      doubValBlk h2 := by ext x y; simp [doublingIsometry]
  have h2' : (doublingIsometry (K := K) hr h2).inv.submatrix (srcEquiv hr) (tgtEquiv hr) =
      doubInvBlk h2 := by ext x y; simp [doublingIsometry]
  rw [h1, h2', directSumMat_submatrix_srcEquiv hr g.1.val h.1.val hg]
  simp only [doubValBlk, doubInvBlk, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_zero,
    smul_neg, neg_smul, neg_neg, Matrix.mul_assoc]
omit [CommRing K] in
private lemma eq_block3Mat_local {n r : ℕ} (hr : r ≤ n) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) K) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8, M = block3Mat hr a0 a1 a2 a3 a4 a5 a6 a7 a8 := by
  refine ⟨Matrix.of fun i j ↦ M (block3Equiv hr (.inl i)) (block3Equiv hr (.inl j)),
    Matrix.of fun i j ↦ M (block3Equiv hr (.inl i)) (block3Equiv hr (.inr (.inl j))),
    Matrix.of fun i j ↦ M (block3Equiv hr (.inl i)) (block3Equiv hr (.inr (.inr j))),
    Matrix.of fun i j ↦ M (block3Equiv hr (.inr (.inl i))) (block3Equiv hr (.inl j)),
    Matrix.of fun i j ↦ M (block3Equiv hr (.inr (.inl i))) (block3Equiv hr (.inr (.inl j))),
    Matrix.of fun i j ↦ M (block3Equiv hr (.inr (.inl i))) (block3Equiv hr (.inr (.inr j))),
    Matrix.of fun i j ↦ M (block3Equiv hr (.inr (.inr i))) (block3Equiv hr (.inl j)),
    Matrix.of fun i j ↦ M (block3Equiv hr (.inr (.inr i))) (block3Equiv hr (.inr (.inl j))),
    Matrix.of fun i j ↦ M (block3Equiv hr (.inr (.inr i))) (block3Equiv hr (.inr (.inr j))), ?_⟩
  ext i j; rw [← (block3Equiv hr).apply_symm_apply i, ← (block3Equiv hr).apply_symm_apply j]
  rcases (block3Equiv hr).symm i with _ | (_ | _) <;>
    rcases (block3Equiv hr).symm j with _ | (_ | _) <;> simp
/-- Block-matrix characterization of the Siegel-parabolic intersection `ι(g, h) ∈ P_Siegel`,
requiring only `IsUnit (2 : K)`. -/
theorem doublingEmbedding_mem_siegelParabolic_iff_block3 (σ : K →+* K) {n r : ℕ} (hr : r ≤ n)
    (h2 : IsUnit (2 : K)) (g : splitUnitaryGroup σ n) (h : splitUnitaryGroup σ (n - r)) :
    doublingEmbedding σ hr h2 (g, h) ∈
        klingenParabolic σ (n + (n - r)) (n + (n - r)) le_rfl ↔
      ∃ (a : GL (Fin r) K) (b : Matrix (Fin r) (Fin (2 * (n - r))) K)
        (c : Matrix (Fin r) (Fin r) K) (d : Matrix (Fin (2 * (n - r))) (Fin r) K),
        g.1.val = block3Mat hr a.val b c 0 h.1.val d 0 0 (antiDiagStarInv σ a) := by
  have hmem_iff (M : splitUnitaryGroup σ (n + (n - r))) :
      M ∈ klingenParabolic σ (n + (n - r)) (n + (n - r)) le_rfl ↔
        ∀ (y : Fin (2 * (n - r)) ⊕ Fin r) (x : Fin r ⊕ Fin (2 * (n - r))),
          M.1.val (tgtEquiv hr (.inr y)) (tgtEquiv hr (.inl x)) = 0 := by
    rw [mem_klingenParabolic_iff le_rfl]
    refine ⟨fun hM y x ↦ ?_, fun h0 v hv ↦ ?_⟩
    · have hv : Pi.single (tgtEquiv hr (.inl x)) (1 : K) ∈
          stdIsotropicSubspace K (n + (n - r)) (n + (n - r)) le_rfl := by
        rw [mem_stdIsotropicSubspace_iff le_rfl]; intro j hj
        refine Pi.single_eq_of_ne (fun hjeq ↦ ?_) _
        have hlt := tgtEquiv_fst_lt hr x; rw [← hjeq] at hlt; omega
      simpa [Matrix.mulVec_single] using (mem_stdIsotropicSubspace_iff le_rfl).mp (hM _ hv)
        (tgtEquiv hr (.inr y)) (tgtEquiv_snd_ge hr y)
    · rw [mem_stdIsotropicSubspace_iff le_rfl] at hv ⊢; intro i hi
      rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : n + (n - r) ≤ j.1; · simp [hv j hj]
      · cases hi' : (tgtEquiv hr).symm i with
        | inl x => have := tgtEquiv_fst_lt hr x; rw [← hi', Equiv.apply_symm_apply] at this; omega
        | inr y => cases hj' : (tgtEquiv hr).symm j with
          | inr z =>
            have := tgtEquiv_snd_ge hr z; rw [← hj', Equiv.apply_symm_apply] at this; omega
          | inl x =>
            rw [show i = tgtEquiv hr (.inr y) by rw [← hi', Equiv.apply_symm_apply],
              show j = tgtEquiv hr (.inl x) by rw [← hj', Equiv.apply_symm_apply],
              h0 y x, zero_mul]
  rw [hmem_iff]
  constructor
  · intro h0
    rcases eq_block3Mat_local hr g.1.val with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, hg⟩
    have hsub := doublingEmbedding_submatrix_tgtEquiv σ hr h2 g h hg
    have hbl (y : Fin (2 * (n - r)) ⊕ Fin r) (x : Fin r ⊕ Fin (2 * (n - r))) :
        ((doublingEmbedding σ hr h2 (g, h)).1.val.submatrix (tgtEquiv hr) (tgtEquiv hr))
          (.inr y) (.inl x) = 0 := h0 y x
    rw [hsub] at hbl
    have hcancel {k : ℕ} {X : Matrix (Fin (2 * (n - r))) (Fin k) K}
        (hX : A_ (2 * (n - r)) * J_ (n - r) * X = 0) : X = 0 := calc
      X = (-J_ (n - r) * (A_ (2 * (n - r)) * A_ (2 * (n - r))) * J_ (n - r)) * X := by
            rw [antiDiagMat_mul_self, Matrix.mul_one, Matrix.neg_mul, splitSkewForm_mul_self,
              neg_neg, Matrix.one_mul]
      _ = (-J_ (n - r) * A_ (2 * (n - r))) * (A_ (2 * (n - r)) * J_ (n - r) * X) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hX, Matrix.mul_zero]
    have ha3 : a3 = 0 := hcancel (by ext i j; simpa using hbl (.inl i) (.inl j))
    have ha4 : a4 = h.1.val := sub_eq_zero.mp (hcancel (by
      rw [Matrix.mul_sub, sub_eq_zero]
      exact add_neg_eq_zero.mp (by ext i j; simpa using hbl (.inl i) (.inr j))))
    have ha6 : a6 = 0 := by ext i j; simpa using hbl (.inr i) (.inl j)
    have hgQ : g ∈ klingenParabolic σ n r hr := by
      rw [mem_klingenParabolic_iff hr]; intro v hv
      rw [mem_stdIsotropicSubspace_iff hr] at hv ⊢; intro i hi
      rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : r ≤ j.1; · simp [hv j hj]
      · have hj_eq : j = block3Equiv hr (.inl ⟨j.1, by omega⟩) := Fin.ext rfl
        have hgi : g.1.val i j = 0 := by
          rw [hg, hj_eq]
          cases hi' : (block3Equiv hr).symm i with
          | inl u =>
            have := congrArg Fin.val ((block3Equiv hr).apply_symm_apply i)
            rw [hi', block3Equiv_inl_val] at this; omega
          | inr bc =>
            rw [show i = block3Equiv hr (.inr bc) by rw [← hi', Equiv.apply_symm_apply]]
            cases bc with | inl u => simp [ha3] | inr u => simp [ha6]
        simp [hgi]
    rcases (mem_klingenParabolic_iff_block3 hr).mp hgQ with ⟨a, h', b, c, d, hgb⟩
    have hh' : h' = h := Subtype.ext (Units.ext (by
      ext i j
      have h1 := congrFun (congrFun (hg.symm.trans hgb)
        (block3Equiv hr (.inr (.inl i)))) (block3Equiv hr (.inr (.inl j)))
      simpa [ha4] using h1.symm))
    exact ⟨a, b, c, d, hh' ▸ hgb⟩
  · rintro ⟨a, b, c, d, hg⟩ y x
    have hval := congrFun (congrFun (doublingEmbedding_submatrix_tgtEquiv σ hr h2 g h hg)
      (.inr y)) (.inl x)
    rcases y with i | i <;> rcases x with j | j <;> simpa using hval

/-! #### Recovering `leviProj` from Block Matrices -/
private lemma block3_diag_unique {n r : ℕ} (hr : r ≤ n)
    {a₁ a₂ : Matrix (Fin r) (Fin r) K} {h₁ h₂ : Matrix (Fin (2 * (n - r))) (Fin (2 * (n - r))) K}
    {b₁ c₁ d₁ f₁ b₂ c₂ d₂ f₂}
    (heq : block3Mat hr a₁ b₁ c₁ 0 h₁ d₁ 0 0 f₁ = block3Mat hr a₂ b₂ c₂ 0 h₂ d₂ 0 0 f₂) :
    a₁ = a₂ ∧ h₁ = h₂ :=
  ⟨by ext i j; simpa using congrFun (congrFun heq (block3Equiv hr (.inl i)))
        (block3Equiv hr (.inl j)),
   by ext i j; simpa using congrFun (congrFun heq (block3Equiv hr (.inr (.inl i))))
        (block3Equiv hr (.inr (.inl j)))⟩

/-- Recovery of `leviProj σ hr q` from the 3×3 block upper-triangular form of `q` over any
commutative ring `K` with involutive `σ`. -/
theorem leviProj_eq_of_block3 {σ : K →+* K} (hσ : Function.Involutive σ) {n r : ℕ} (hr : r ≤ n)
    (q : klingenParabolic σ n r hr)
    {a : GL (Fin r) K} {h : splitUnitaryGroup σ (n - r)}
    {b : Matrix (Fin r) (Fin (2 * (n - r))) K} {c : Matrix (Fin r) (Fin r) K}
    {d : Matrix (Fin (2 * (n - r))) (Fin r) K}
    (hq : q.1.1.val = block3Mat hr a.val b c 0 h.1.val d 0 0 (antiDiagStarInv σ a)) :
    leviProj σ hr q = (a, h) := by
  rcases (klingenParabolic_levi_unipotent_factor σ hσ hr q).exists with ⟨⟨⟨a', h'⟩, u⟩, hfac⟩
  have hu_mem : u.1 ∈ (leviProj σ hr).ker := by rw [← unipotentRadical_def σ hr]; exact u.2
  rcases (mem_unipotentRadical_iff_block3 σ hr).mp hu_mem with ⟨bu, cu, du, hu⟩
  have hprod : q.1.1.val = block3Mat hr a'.val (a'.val * bu) (a'.val * cu) 0 h'.1.val
      (h'.1.val * du) 0 0 (antiDiagStarInv σ a') := by
    have hval := congrArg (fun x : klingenParabolic σ n r hr ↦ x.1.1.val) hfac
    rw [hval, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, leviEmbed_val, hu, block3Mat_mul]
    simp
  have hd := block3_diag_unique hr (hprod.symm.trans hq)
  have hlp := congrArg (leviProj σ hr) hfac
  have hu_ker : leviProj σ hr u.1 = 1 := MonoidHom.mem_ker.mp (unipotentRadical_def σ hr ▸ u.2)
  rw [map_mul, leviProj_comp_leviEmbed, hu_ker, mul_one] at hlp
  exact hlp.trans (Prod.ext (Units.ext hd.1) (Subtype.ext (Units.ext hd.2)))

/-- Exact Garrett–Shimura–Hsieh Siegel-parabolic intersection theorem:
`ι(g, h) ∈ P_Siegel ↔ ∃ hg : g ∈ Q_r, (leviProj ⟨g, hg⟩).2 = h`. -/
theorem doublingEmbedding_mem_siegelParabolic_iff {σ : K →+* K} (hσ : Function.Involutive σ)
    {n r : ℕ} (hr : r ≤ n) (h2 : IsUnit (2 : K))
    (g : splitUnitaryGroup σ n) (h : splitUnitaryGroup σ (n - r)) :
    doublingEmbedding σ hr h2 (g, h) ∈
        klingenParabolic σ (n + (n - r)) (n + (n - r)) le_rfl ↔
      ∃ hg : g ∈ klingenParabolic σ n r hr, (leviProj σ hr ⟨g, hg⟩).2 = h := by
  rw [doublingEmbedding_mem_siegelParabolic_iff_block3 σ hr h2 g h]; constructor
  · rintro ⟨a, b, c, d, hg⟩
    have hgQ : g ∈ klingenParabolic σ n r hr :=
      (mem_klingenParabolic_iff_block3 hr).mpr ⟨a, h, b, c, d, hg⟩
    exact ⟨hgQ, by rw [leviProj_eq_of_block3 hσ hr ⟨g, hgQ⟩ hg]⟩
  · rintro ⟨hgQ, hh⟩
    rcases (mem_klingenParabolic_iff_block3 hr).mp hgQ with ⟨a, h', b, c, d, hg⟩
    have hh' : h' = h := by rw [← hh, leviProj_eq_of_block3 hσ hr ⟨g, hgQ⟩ hg]
    exact ⟨a, b, c, d, hh' ▸ hg⟩

private def topBlockEquiv {n r : ℕ} (hr : r ≤ n) :
    Fin r ⊕ Fin (2 * (n - r)) ≃ Fin (n + (n - r)) where
  toFun | .inl i => ⟨i.1, by omega⟩ | .inr j => ⟨r + j.1, by omega⟩
  invFun k := if h1 : k.1 < r then .inl ⟨k.1, h1⟩ else .inr ⟨k.1 - r, by omega⟩
  left_inv x := by
    rcases x with i | j; · simp [i.2]
    · simp only [show ¬ r + j.1 < r by omega, ↓reduceDIte]; congr 1; ext; dsimp; omega
  right_inv k := by
    by_cases h1 : k.1 < r; · simp [h1]
    · simp only [h1, ↓reduceDIte]; ext; dsimp; omega

/-- Determinant of the Siegel Levi `GL_{2n - r}` component of `ι(q, (leviProj q).2)` equals
`det(a) * det(h)`. -/
theorem siegelLeviDet_doublingEmbedding {σ : K →+* K} (hσ : Function.Involutive σ)
    {n r : ℕ} (hr : r ≤ n) (h2 : IsUnit (2 : K))
    (q : klingenParabolic σ n r hr) :
    let h := (leviProj σ hr q).2
    let hmem : doublingEmbedding σ hr h2 (q.1, h) ∈
        klingenParabolic σ (n + (n - r)) (n + (n - r)) le_rfl :=
      (doublingEmbedding_mem_siegelParabolic_iff hσ hr h2 q.1 h).mpr ⟨q.2, rfl⟩
    ((leviProj σ le_rfl ⟨doublingEmbedding σ hr h2 (q.1, h), hmem⟩).1.det : K) =
      ((leviProj σ hr q).1.det : K) * (h.1.det : K) := by
  intro h hmem; set N := n + (n - r)
  set qS : klingenParabolic σ N N le_rfl := ⟨doublingEmbedding σ hr h2 (q.1, h), hmem⟩
  rcases (mem_klingenParabolic_iff_block3 hr).mp q.2 with ⟨a, h', b, c, d, hq⟩
  have hlp_q : leviProj σ hr q = (a, h') := leviProj_eq_of_block3 hσ hr q hq
  have ha_eq : (leviProj σ hr q).1 = a := congrArg Prod.fst hlp_q
  have hh_eq : h = h' := congrArg Prod.snd hlp_q
  rcases (mem_klingenParabolic_iff_block3 le_rfl).mp hmem with ⟨A_S, h_S, bS, cS, dS, hqS⟩
  rw [leviProj_eq_of_block3 hσ le_rfl qS hqS, ha_eq, hh_eq]
  change A_S.val.det = a.val.det * h'.1.val.det
  have hsub := doublingEmbedding_submatrix_tgtEquiv σ hr h2 q.1 h' hq
  have hA_sub : A_S.val.submatrix (topBlockEquiv hr) (topBlockEquiv hr) =
      Matrix.fromBlocks a.val b 0 h'.1.val := by
    ext x y
    have hx : block3Equiv (le_rfl : N ≤ N) (.inl (topBlockEquiv hr x)) = tgtEquiv hr (.inl x) :=
      by rcases x with i | j <;> exact Fin.ext rfl
    have hy : block3Equiv (le_rfl : N ≤ N) (.inl (topBlockEquiv hr y)) = tgtEquiv hr (.inl y) :=
      by rcases y with i | j <;> exact Fin.ext rfl
    have h1 : A_S.val (topBlockEquiv hr x) (topBlockEquiv hr y) =
        qS.1.1.val (tgtEquiv hr (.inl x)) (tgtEquiv hr (.inl y)) := by
      rw [← hx, ← hy, hqS, block3Mat_apply_inl_inl]
    have h2' : qS.1.1.val (tgtEquiv hr (.inl x)) (tgtEquiv hr (.inl y)) =
        ((doublingEmbedding σ hr h2 (q.1, h')).1.val.submatrix (tgtEquiv hr) (tgtEquiv hr))
          (.inl x) (.inl y) := by simp [qS, hh_eq]
    rw [Matrix.submatrix_apply, h1, h2', hsub]
    rcases x with i | i <;> rcases y with j | j <;> simp [← add_smul, halfK_add_halfK h2]
  rw [← Matrix.det_submatrix_equiv_self (topBlockEquiv hr) A_S.val, hA_sub,
    Matrix.det_fromBlocks_zero₂₁]

/-- Exact modular-character compatibility: `δ_{P_Siegel}(ι(q, (leviProj q).2)) = δ_{Q_r}(q)`. -/
theorem siegelModChar_doublingEmbedding_eq_klingenModChar {σ : K →+* K}
    (hσ : Function.Involutive σ) {n r : ℕ} (hr : r ≤ n) (h2 : IsUnit (2 : K))
    {absNorm : K → ℝ} (h1 : absNorm 1 = 1) (hmul : ∀ x y, absNorm (x * y) = absNorm x * absNorm y)
    (hnonneg : ∀ x, 0 ≤ absNorm x) (hσ_norm : ∀ x, absNorm (σ x) = absNorm x)
    (q : klingenParabolic σ n r hr) :
    let h := (leviProj σ hr q).2
    let hmem : doublingEmbedding σ hr h2 (q.1, h) ∈
        klingenParabolic σ (n + (n - r)) (n + (n - r)) le_rfl :=
      (doublingEmbedding_mem_siegelParabolic_iff hσ hr h2 q.1 h).mpr ⟨q.2, rfl⟩
    klingenModChar le_rfl absNorm ⟨doublingEmbedding σ hr h2 (q.1, h), hmem⟩ =
      klingenModChar hr absNorm q := by
  intro h hmem
  have hdet := siegelLeviDet_doublingEmbedding hσ hr h2 q
  have hnorm_h : absNorm (h.1.det : K) = 1 := by
    have hsq : absNorm (h.1.det : K) * absNorm (h.1.det : K) = 1 := calc
      absNorm (h.1.det : K) * absNorm (h.1.det : K)
          = absNorm (σ (h.1.det : K)) * absNorm (h.1.det : K) := by rw [hσ_norm]
      _ = absNorm (σ (h.1.det : K) * (h.1.det : K)) := (hmul _ _).symm
      _ = 1 := by rw [det_mul_sigma_det_eq_one h.2, h1]
    nlinarith [hnonneg (h.1.det : K)]
  rw [klingenModChar_def, klingenModChar_def, hdet, hmul, hnorm_h, mul_one]; congr 1; omega
end DoublingEmbedding

/-! ### 3. Doubling Pullback Integral, Petersson Normalization, and `p`-adic Divisibility -/
section DoublingPullbackAndPadic
section PullbackIntegral
variable {K : Type*} [CommRing K] {σ : K →+* K}
local notation "U_" => splitUnitaryGroup σ

/-- The Garrett–Shimura–Hsieh doubling pullback integral
`∫_{U(n-r, n-r)} E_Siegel(ι(g, h)) conj(φ(h)) dh`. -/
noncomputable def doublingPullback {n r : ℕ} (hr : r ≤ n) (h2 : IsUnit (2 : K))
    [MeasurableSpace (U_ (n - r))] (μm : Measure (U_ (n - r)))
    (E_siegel : U_ (n + (n - r)) → ℂ) (φ : U_ (n - r) → ℂ) (g : U_ n) : ℂ :=
  ∫ h, E_siegel (doublingEmbedding σ hr h2 (g, h)) * starRingEnd ℂ (φ h) ∂μm
theorem doublingPullback_def {n r : ℕ} (hr : r ≤ n) (h2 : IsUnit (2 : K))
    [MeasurableSpace (U_ (n - r))] (μm : Measure (U_ (n - r)))
    (E_siegel : U_ (n + (n - r)) → ℂ) (φ : U_ (n - r) → ℂ) (g : U_ n) :
    doublingPullback hr h2 μm E_siegel φ g =
      ∫ h, E_siegel (doublingEmbedding σ hr h2 (g, h)) * starRingEnd ℂ (φ h) ∂μm := by rfl

/-- The Petersson inner product `⟨φ₁, φ₂⟩ = ∫_{U(m, m)} φ₁(h) conj(φ₂(h)) dh`. -/
noncomputable def peterssonInner {m : ℕ} {mU : MeasurableSpace (U_ m)}
    (μm : @Measure (U_ m) mU) (φ₁ φ₂ : U_ m → ℂ) : ℂ := ∫ h, φ₁ h * starRingEnd ℂ (φ₂ h) ∂μm
theorem peterssonInner_def {m : ℕ} {mU : MeasurableSpace (U_ m)}
    (μm : @Measure (U_ m) mU) (φ₁ φ₂ : U_ m → ℂ) :
    peterssonInner μm φ₁ φ₂ = ∫ h, φ₁ h * starRingEnd ℂ (φ₂ h) ∂μm := by rfl
@[simp] theorem peterssonInner_zero_left {m : ℕ} {mU : MeasurableSpace (U_ m)}
    (μm : @Measure (U_ m) mU) (φ : U_ m → ℂ) : peterssonInner μm 0 φ = 0 := by
  simp [peterssonInner_def]
@[simp] theorem peterssonInner_zero_right {m : ℕ} {mU : MeasurableSpace (U_ m)}
    (μm : @Measure (U_ m) mU) (φ : U_ m → ℂ) : peterssonInner μm φ 0 = 0 := by
  simp [peterssonInner_def]
theorem peterssonInner_smul_left {m : ℕ} {mU : MeasurableSpace (U_ m)}
    (μm : @Measure (U_ m) mU) (c : ℂ) (φ₁ φ₂ : U_ m → ℂ) :
    peterssonInner μm (fun h ↦ c * φ₁ h) φ₂ = c * peterssonInner μm φ₁ φ₂ := by
  simp only [peterssonInner_def, mul_assoc, integral_const_mul]
theorem peterssonInner_smul_right {m : ℕ} {mU : MeasurableSpace (U_ m)}
    (μm : @Measure (U_ m) mU) (c : ℂ) (φ₁ φ₂ : U_ m → ℂ) :
    peterssonInner μm φ₁ (fun h ↦ c * φ₂ h) = starRingEnd ℂ c * peterssonInner μm φ₁ φ₂ := by
  rw [peterssonInner_def, peterssonInner_def, ← integral_const_mul]
  congr 1; ext h; rw [map_mul]; ring
theorem peterssonInner_conj_symm {m : ℕ} {mU : MeasurableSpace (U_ m)}
    (μm : @Measure (U_ m) mU) (φ₁ φ₂ : U_ m → ℂ) :
    starRingEnd ℂ (peterssonInner μm φ₁ φ₂) = peterssonInner μm φ₂ φ₁ := by
  rw [peterssonInner_def, peterssonInner_def, ← integral_conj]; congr 1; ext h; simp [mul_comm]
/-- Positivity of the Petersson self-pairing: `0 ≤ Re ⟨φ, φ⟩` unconditionally. -/
theorem peterssonInner_self_re_nonneg {m : ℕ} {mU : MeasurableSpace (U_ m)}
    (μm : @Measure (U_ m) mU) (φ : U_ m → ℂ) : 0 ≤ (peterssonInner μm φ φ).re := by
  rw [peterssonInner_def]
  have h_eq : (fun h ↦ φ h * starRingEnd ℂ (φ h)) =
      (fun h ↦ ((Complex.normSq (φ h) : ℝ) : ℂ)) := funext fun h ↦ Complex.mul_conj (φ h)
  rw [h_eq, show (∫ h, ((Complex.normSq (φ h) : ℝ) : ℂ) ∂μm) =
      ((∫ h, Complex.normSq (φ h) ∂μm : ℝ) : ℂ) from integral_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun h ↦ Complex.normSq_nonneg (φ h)

/-- The doubling zeta section `Z(g; Φ, φ) = ∫_{U(n-r, n-r)} Φ(ι(g, h)) conj(φ(h)) dh`. -/
noncomputable def doublingZetaSection {n r : ℕ} (hr : r ≤ n) (h2 : IsUnit (2 : K))
    [MeasurableSpace (U_ (n - r))] (μm : Measure (U_ (n - r)))
    (Φ : U_ (n + (n - r)) → ℂ) (φ : U_ (n - r) → ℂ) (g : U_ n) : ℂ :=
  ∫ h, Φ (doublingEmbedding σ hr h2 (g, h)) * starRingEnd ℂ (φ h) ∂μm
theorem doublingZetaSection_def {n r : ℕ} (hr : r ≤ n) (h2 : IsUnit (2 : K))
    [MeasurableSpace (U_ (n - r))] (μm : Measure (U_ (n - r)))
    (Φ : U_ (n + (n - r)) → ℂ) (φ : U_ (n - r) → ℂ) (g : U_ n) :
    doublingZetaSection hr h2 μm Φ φ g =
      ∫ h, Φ (doublingEmbedding σ hr h2 (g, h)) * starRingEnd ℂ (φ h) ∂μm := by rfl

/-- Exact Klingen equivariance of the doubling zeta section under left translation by `q ∈ Q_r`. -/
theorem doublingZetaSection_left_klingenParabolic (hσ : Function.Involutive σ)
    {n r : ℕ} (hr : r ≤ n) (h2 : IsUnit (2 : K))
    [MeasurableSpace (U_ (n - r))] [MeasurableMul (U_ (n - r))]
    (μm : Measure (U_ (n - r))) [μm.IsMulLeftInvariant]
    {absNorm : K → ℝ} (h1 : absNorm 1 = 1) (hmul : ∀ x y, absNorm (x * y) = absNorm x * absNorm y)
    (hnonneg : ∀ x, 0 ≤ absNorm x) (hσ_norm : ∀ x, absNorm (σ x) = absNorm x)
    (χ_S : Kˣ →* ℂ) (w : ℂ) {Φ : U_ (n + (n - r)) → ℂ}
    (hΦ : ∀ (p : klingenParabolic σ (n + (n - r)) (n + (n - r)) le_rfl) (x : U_ (n + (n - r))),
      Φ (p.1 * x) = χ_S (leviProj σ le_rfl p).1.det *
        (klingenModChar le_rfl absNorm p : ℂ) ^ w * Φ x)
    (φ : U_ (n - r) → ℂ) (q : klingenParabolic σ n r hr) (g : U_ n) :
    doublingZetaSection hr h2 μm Φ φ (q.1 * g) =
      χ_S (leviProj σ hr q).1.det * χ_S (leviProj σ hr q).2.1.det *
        (klingenModChar hr absNorm q : ℂ) ^ w *
        doublingZetaSection hr h2 μm Φ (fun h' ↦ φ ((leviProj σ hr q).2 * h')) g := by
  set h₀ := (leviProj σ hr q).2
  have hmem : doublingEmbedding σ hr h2 (q.1, h₀) ∈
      klingenParabolic σ (n + (n - r)) (n + (n - r)) le_rfl :=
    (doublingEmbedding_mem_siegelParabolic_iff hσ hr h2 q.1 h₀).mpr ⟨q.2, rfl⟩
  let qS : klingenParabolic σ (n + (n - r)) (n + (n - r)) le_rfl :=
    ⟨doublingEmbedding σ hr h2 (q.1, h₀), hmem⟩
  have hdet : (leviProj σ le_rfl qS).1.det = (leviProj σ hr q).1.det * h₀.1.det :=
    Units.ext (siegelLeviDet_doublingEmbedding hσ hr h2 q)
  have hmod : klingenModChar le_rfl absNorm qS = klingenModChar hr absNorm q :=
    siegelModChar_doublingEmbedding_eq_klingenModChar hσ hr h2 h1 hmul hnonneg hσ_norm q
  rw [doublingZetaSection_def, doublingZetaSection_def, ← integral_const_mul,
    ← MeasureTheory.integral_mul_left_eq_self
      (fun h ↦ Φ (doublingEmbedding σ hr h2 (q.1 * g, h)) * starRingEnd ℂ (φ h)) h₀]
  congr 1; ext h'
  have hprod : doublingEmbedding σ hr h2 (q.1 * g, h₀ * h') =
      qS.1 * doublingEmbedding σ hr h2 (g, h') := by
    change doublingEmbedding σ hr h2 ((q.1, h₀) * (g, h')) = _; rw [map_mul]
  rw [hprod, hΦ qS _, hdet, map_mul, hmod]; ring

/-- Scalar Klingen equivariance specialization when `φ` transforms on the left under `h₀` by
`χ_S(det h₀)`. -/
theorem doublingZetaSection_left_klingenParabolic_of_equivariant (hσ : Function.Involutive σ)
    {n r : ℕ} (hr : r ≤ n) (h2 : IsUnit (2 : K))
    [MeasurableSpace (U_ (n - r))] [MeasurableMul (U_ (n - r))]
    (μm : Measure (U_ (n - r))) [μm.IsMulLeftInvariant]
    {absNorm : K → ℝ} (h1 : absNorm 1 = 1) (hmul : ∀ x y, absNorm (x * y) = absNorm x * absNorm y)
    (hnonneg : ∀ x, 0 ≤ absNorm x) (hσ_norm : ∀ x, absNorm (σ x) = absNorm x)
    (χ_S : Kˣ →* ℂ) (w : ℂ) {Φ : U_ (n + (n - r)) → ℂ}
    (hΦ : ∀ (p : klingenParabolic σ (n + (n - r)) (n + (n - r)) le_rfl) (x : U_ (n + (n - r))),
      Φ (p.1 * x) = χ_S (leviProj σ le_rfl p).1.det *
        (klingenModChar le_rfl absNorm p : ℂ) ^ w * Φ x)
    {φ : U_ (n - r) → ℂ} {q : klingenParabolic σ n r hr}
    (hφ : ∀ h', χ_S (leviProj σ hr q).2.1.det *
      starRingEnd ℂ (φ ((leviProj σ hr q).2 * h')) = starRingEnd ℂ (φ h')) (g : U_ n) :
    doublingZetaSection hr h2 μm Φ φ (q.1 * g) =
      χ_S (leviProj σ hr q).1.det * (klingenModChar hr absNorm q : ℂ) ^ w *
        doublingZetaSection hr h2 μm Φ φ g := by
  rw [doublingZetaSection_left_klingenParabolic hσ hr h2 μm h1 hmul hnonneg hσ_norm χ_S w hΦ
    φ q g]
  have hsimp : χ_S (leviProj σ hr q).2.1.det *
      doublingZetaSection hr h2 μm Φ (fun h' ↦ φ ((leviProj σ hr q).2 * h')) g =
      doublingZetaSection hr h2 μm Φ φ g := by
    rw [doublingZetaSection_def, doublingZetaSection_def, ← integral_const_mul]
    congr 1; ext h'; rw [← hφ h']; ring
  calc χ_S (leviProj σ hr q).1.det * χ_S (leviProj σ hr q).2.1.det *
        (klingenModChar hr absNorm q : ℂ) ^ w *
        doublingZetaSection hr h2 μm Φ (fun h' ↦ φ ((leviProj σ hr q).2 * h')) g
      = χ_S (leviProj σ hr q).1.det * (klingenModChar hr absNorm q : ℂ) ^ w *
        (χ_S (leviProj σ hr q).2.1.det *
          doublingZetaSection hr h2 μm Φ (fun h' ↦ φ ((leviProj σ hr q).2 * h')) g) := by ring
    _ = _ := by rw [hsimp]

/-- Finite-truncation Garrett–Shimura–Hsieh doubling pullback unfolding theorem. -/
theorem doublingPullback_eq_klingenEisenstein_finset {ι : Type*} (Γ : Finset ι)
    {n r : ℕ} (hr : r ≤ n) (h2 : IsUnit (2 : K)) [MeasurableSpace (U_ (n - r))]
    (μm : Measure (U_ (n - r))) {E_siegel E_neg Φ : U_ (n + (n - r)) → ℂ} {φ : U_ (n - r) → ℂ}
    {rep : ι → U_ n} {g : U_ n}
    (hdecomp : ∀ h, E_siegel (doublingEmbedding σ hr h2 (g, h)) =
      (∑ γ ∈ Γ, Φ (doublingEmbedding σ hr h2 (rep γ * g, h))) +
        E_neg (doublingEmbedding σ hr h2 (g, h)))
    (hint : ∀ γ ∈ Γ, Integrable (fun h ↦
      Φ (doublingEmbedding σ hr h2 (rep γ * g, h)) * starRingEnd ℂ (φ h)) μm)
    (hint_neg : Integrable (fun h ↦
      E_neg (doublingEmbedding σ hr h2 (g, h)) * starRingEnd ℂ (φ h)) μm)
    (hcusp : ∫ h, E_neg (doublingEmbedding σ hr h2 (g, h)) * starRingEnd ℂ (φ h) ∂μm = 0) :
    doublingPullback hr h2 μm E_siegel φ g =
      ∑ γ ∈ Γ, doublingZetaSection hr h2 μm Φ φ (rep γ * g) := by
  rw [doublingPullback_def]
  have hfin : ∀ (S : Finset ι), (∀ γ ∈ S, Integrable (fun h ↦
      Φ (doublingEmbedding σ hr h2 (rep γ * g, h)) * starRingEnd ℂ (φ h)) μm) →
      Integrable (fun h ↦ ∑ γ ∈ S,
        Φ (doublingEmbedding σ hr h2 (rep γ * g, h)) * starRingEnd ℂ (φ h)) μm ∧
      (∫ h, ∑ γ ∈ S, Φ (doublingEmbedding σ hr h2 (rep γ * g, h)) * starRingEnd ℂ (φ h) ∂μm) =
        ∑ γ ∈ S, doublingZetaSection hr h2 μm Φ φ (rep γ * g) := by
    classical
    intro S; induction S using Finset.induction_on with
    | empty => intro _; exact ⟨by simp, by simp⟩
    | insert a s ha ih =>
      intro hs; have ha_int := hs a (Finset.mem_insert_self a s)
      have hs_ih := ih fun γ hγ ↦ hs γ (Finset.mem_insert_of_mem hγ)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hs_ih.1,
        by rw [integral_add ha_int hs_ih.1, hs_ih.2, doublingZetaSection_def]⟩
  rcases hfin Γ hint with ⟨hsum_int, hsum_eq⟩
  have heq : (fun h ↦ E_siegel (doublingEmbedding σ hr h2 (g, h)) * starRingEnd ℂ (φ h)) =
      (fun h ↦ (∑ γ ∈ Γ, Φ (doublingEmbedding σ hr h2 (rep γ * g, h)) * starRingEnd ℂ (φ h)) +
        E_neg (doublingEmbedding σ hr h2 (g, h)) * starRingEnd ℂ (φ h)) :=
    funext fun h ↦ by rw [hdecomp h, add_mul, Finset.sum_mul]
  rw [heq, integral_add hsum_int hint_neg, hcusp, add_zero, hsum_eq]

/-- Infinite-series Garrett–Shimura–Hsieh doubling pullback unfolding theorem (`tsum` form). -/
theorem doublingPullback_eq_klingenEisenstein {ι : Type*} [Countable ι]
    {n r : ℕ} (hr : r ≤ n) (h2 : IsUnit (2 : K)) [MeasurableSpace (U_ (n - r))]
    (μm : Measure (U_ (n - r))) {E_siegel E_neg Φ : U_ (n + (n - r)) → ℂ} {φ : U_ (n - r) → ℂ}
    {rep : ι → U_ n} {g : U_ n}
    (hdecomp : ∀ h, E_siegel (doublingEmbedding σ hr h2 (g, h)) =
      (∑' γ : ι, Φ (doublingEmbedding σ hr h2 (rep γ * g, h))) +
        E_neg (doublingEmbedding σ hr h2 (g, h)))
    (hint : ∀ γ : ι, Integrable (fun h ↦
      Φ (doublingEmbedding σ hr h2 (rep γ * g, h)) * starRingEnd ℂ (φ h)) μm)
    (hsum : Summable fun γ : ι ↦
      ∫ h, ‖Φ (doublingEmbedding σ hr h2 (rep γ * g, h)) * starRingEnd ℂ (φ h)‖ ∂μm)
    (hint_main : Integrable (fun h ↦
      ∑' γ : ι, Φ (doublingEmbedding σ hr h2 (rep γ * g, h)) * starRingEnd ℂ (φ h)) μm)
    (hint_neg : Integrable (fun h ↦
      E_neg (doublingEmbedding σ hr h2 (g, h)) * starRingEnd ℂ (φ h)) μm)
    (hcusp : ∫ h, E_neg (doublingEmbedding σ hr h2 (g, h)) * starRingEnd ℂ (φ h) ∂μm = 0) :
    doublingPullback hr h2 μm E_siegel φ g =
      ∑' γ : ι, doublingZetaSection hr h2 μm Φ φ (rep γ * g) := by
  rw [doublingPullback_def]
  have heq : (fun h ↦ E_siegel (doublingEmbedding σ hr h2 (g, h)) * starRingEnd ℂ (φ h)) =
      (fun h ↦ (∑' γ : ι, Φ (doublingEmbedding σ hr h2 (rep γ * g, h)) * starRingEnd ℂ (φ h)) +
        E_neg (doublingEmbedding σ hr h2 (g, h)) * starRingEnd ℂ (φ h)) :=
    funext fun h ↦ by rw [hdecomp h, add_mul, ← tsum_mul_right]
  rw [heq, integral_add hint_main hint_neg, hcusp, add_zero,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum]; rfl
end PullbackIntegral

/-! #### `p`-adic Integrality and Divisibility of Petersson-Normalized Constant Terms -/
section PadicDivisibility
/-- A rational number `x` is `p`-adically integral if `x = 0` or `0 ≤ v_p(x)`. -/
def IsPadicIntegral (p : ℕ) (x : ℚ) : Prop := x = 0 ∨ 0 ≤ padicValRat p x
theorem isPadicIntegral_def (p : ℕ) (x : ℚ) :
    IsPadicIntegral p x ↔ x = 0 ∨ 0 ≤ padicValRat p x := by rfl
/-- `p^m` divides `x ∈ ℚ` in `ℤ_{(p)}` if `x = 0` or `m ≤ v_p(x)`. -/
def PadicDivides (p m : ℕ) (x : ℚ) : Prop := x = 0 ∨ (m : ℤ) ≤ padicValRat p x
theorem padicDivides_def (p m : ℕ) (x : ℚ) :
    PadicDivides p m x ↔ x = 0 ∨ (m : ℤ) ≤ padicValRat p x := by rfl
@[simp] theorem isPadicIntegral_zero (p : ℕ) : IsPadicIntegral p 0 := Or.inl rfl
@[simp] theorem isPadicIntegral_one (p : ℕ) : IsPadicIntegral p 1 := Or.inr (by simp)
@[simp] theorem padicDivides_zero (p m : ℕ) : PadicDivides p m 0 := Or.inl rfl
theorem padicDivides_zero_iff (p : ℕ) (x : ℚ) : PadicDivides p 0 x ↔ IsPadicIntegral p x := by
  simp [padicDivides_def, isPadicIntegral_def]
theorem isPadicIntegral_neg {p : ℕ} {x : ℚ} (hx : IsPadicIntegral p x) :
    IsPadicIntegral p (-x) :=
  hx.imp (fun h ↦ by simp [h]) (fun h ↦ by simpa using h)
theorem padicDivides_of_le {p m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {x : ℚ} (hx : PadicDivides p m₂ x) :
    PadicDivides p m₁ x :=
  hx.imp_right fun h ↦ le_trans (Int.ofNat_le.mpr hm) h
theorem padicDivides_mul_of_isPadicIntegral {p m : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : PadicDivides p m x) (hy : IsPadicIntegral p y) : PadicDivides p m (x * y) := by
  rcases eq_or_ne x 0 with rfl | hx0; · exact Or.inl (by simp)
  rcases eq_or_ne y 0 with rfl | hy0; · exact Or.inl (by simp)
  have h1 := hx.resolve_left hx0; have h2 := hy.resolve_left hy0
  exact Or.inr (by rw [padicValRat.mul hx0 hy0]; omega)
theorem isPadicIntegral_mul {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : IsPadicIntegral p x) (hy : IsPadicIntegral p y) : IsPadicIntegral p (x * y) :=
  (padicDivides_zero_iff p _).mp
    (padicDivides_mul_of_isPadicIntegral ((padicDivides_zero_iff p x).mpr hx) hy)
theorem padicDivides_add {p m : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : PadicDivides p m x) (hy : PadicDivides p m y) : PadicDivides p m (x + y) := by
  rw [padicDivides_def] at hx hy ⊢
  by_cases hxy : x + y = 0; · exact Or.inl hxy
  rcases hx with rfl | hx; · simpa using hy
  rcases hy with rfl | hy; · simpa using Or.inr hx
  exact Or.inr (le_trans (le_min hx hy) (padicValRat.min_le_padicValRat_add hxy))
theorem isPadicIntegral_add {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : IsPadicIntegral p x) (hy : IsPadicIntegral p y) : IsPadicIntegral p (x + y) :=
  (padicDivides_zero_iff p _).mp (padicDivides_add ((padicDivides_zero_iff p x).mpr hx)
    ((padicDivides_zero_iff p y).mpr hy))
theorem padicDivides_of_eq_mul_div {p m : ℕ} [Fact p.Prime] {c a b u : ℚ}
    (hc : c = a / b * u) (hb : b ≠ 0) (hu : IsPadicIntegral p u)
    (hval : a = 0 ∨ padicValRat p b + (m : ℤ) ≤ padicValRat p a) : PadicDivides p m c := by
  rw [hc]; refine padicDivides_mul_of_isPadicIntegral ?_ hu
  rcases eq_or_ne a 0 with rfl | ha; · exact Or.inl (by simp)
  exact Or.inr (by rw [padicValRat.div ha hb]; linarith [hval.resolve_left ha])
/-- Petersson-normalized Klingen constant-term `p`-adic divisibility theorem. -/
theorem klingen_constantTerm_padicDivides {p m : ℕ} [Fact p.Prime]
    {C_const L_val period M_loc : ℚ} (hfact : C_const = (L_val / period) * M_loc)
    (hM : IsPadicIntegral p M_loc) (hL : PadicDivides p m (L_val / period)) :
    PadicDivides p m C_const := hfact ▸ padicDivides_mul_of_isPadicIntegral hL hM
/-- Period-valuation congruence form: if `period ≠ 0`, `M_loc` is `p`-integral, and
`v_p(L_val) ≥ v_p(period) + m`, then `p^m ∣ (L_val / period) * M_loc`. -/
theorem klingen_constantTerm_period_divides {p m : ℕ} [Fact p.Prime]
    {L_val period M_loc : ℚ} (hper : period ≠ 0) (hM : IsPadicIntegral p M_loc)
    (hval : L_val = 0 ∨ padicValRat p period + (m : ℤ) ≤ padicValRat p L_val) :
    PadicDivides p m ((L_val / period) * M_loc) := padicDivides_of_eq_mul_div rfl hper hM hval
/-- Concrete numerical sharpness witness (`p = 5`, `m = 2`). -/
private theorem padicDivides_five_sq_witness :
    let L_val : ℚ := 75 / 7; let period : ℚ := 3 / 11; let M_loc : ℚ := 13 / 17
    PadicDivides 5 2 ((L_val / period) * M_loc) ∧
      ¬ PadicDivides 5 3 ((L_val / period) * M_loc) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcalc : ((75 / 7 : ℚ) / (3 / 11) * (13 / 17)) = (5 : ℚ) ^ (2 : ℕ) * (143 / 119 : ℚ) := by
    norm_num
  have h143 : padicValRat 5 (143 : ℚ) = 0 := by
    rw [show (143 : ℚ) = ((143 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide)]; rfl
  have h119 : padicValRat 5 (119 : ℚ) = 0 := by
    rw [show (119 : ℚ) = ((119 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide)]; rfl
  have hunit : padicValRat 5 (143 / 119 : ℚ) = 0 := by
    rw [padicValRat.div (by norm_num) (by norm_num), h143, h119, sub_zero]
  have hval : padicValRat 5 ((75 / 7 : ℚ) / (3 / 11) * (13 / 17)) = 2 := by
    rw [hcalc, padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow (5 : ℚ),
      show padicValRat 5 (5 : ℚ) = 1 from padicValRat.self (p := 5) (by decide), hunit]; norm_num
  refine ⟨Or.inr (by rw [hval]; norm_num), ?_⟩
  rintro (h0 | h3)
  · norm_num at h0
  · rw [hval] at h3; omega
end PadicDivisibility
end DoublingPullbackAndPadic
end PaperLib.NumberTheory.Automorphic.UnitaryKlingen
end
