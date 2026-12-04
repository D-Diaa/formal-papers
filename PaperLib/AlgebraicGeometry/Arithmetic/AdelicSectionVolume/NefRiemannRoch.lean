/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume.ArithmeticVolumeFunction
public import PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume.BirationalInvariance
public import PaperLib.AlgebraicGeometry.Positivity.AsymptoticCohomology
public import PaperLib.AlgebraicGeometry.Positivity.Cones
public import PaperLib.AlgebraicGeometry.Positivity.VolumeLipschitz
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections

/-!
# Asymptotic Nef Riemann–Roch, Volume Identification, and Nakai–Siu Numerical Criteria

This module extends `ArithmeticVolumeFunction`, `BirationalInvariance`, and `Positivity` with
asymptotic Riemann–Roch for nef line bundles, geometric and arithmetic volume identification with
top self-intersection numbers, Siu's nef difference inequality, and Nakai–Moishezon / Kleiman
numerical intersection criteria, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `IsNefCohomologyAsymptotic`: cohomological asymptotic signature of a nef line-bundle class
  (finite cohomology, Snapper–Kleiman polynomial Euler-characteristic expansion
  $\chi_{\le d}(X, L^{\otimes m}) = \frac{I}{d!} m^d + O(m^{d-1})$, and Fujita-type higher
  cohomology bound $h^q(X, L^{\otimes m}) = O(m^{d-1})$ for $1 \le q \le d$).
- `nef_asymptotic_riemannRoch`: asymptotic Riemann–Roch for nef line bundles yielding
  $h^0(X, L^{\otimes m}) = \frac{(L^d)}{d!} m^d + O(m^{d-1})$, $h^q(X, L^{\otimes m}) = o(m^d)$
  for $1 \le q \le d$, $(L^d) \ge 0$, and $d!\, h^0(X, L^{\otimes m}) / m^d \to (L^d)$.
- `volume_eq_topIntersection_of_nef`: volume identification $\mathrm{vol}_{k,d}(X, L) = (L^d)$ for
  nef line bundles, together with `isBig_iff_topIntersection_pos_of_nef`.
- `IsNefRankAsymptotic`, `geomVol_eq_topIntersection_of_isNefRankAsymptotic`,
  `arakelovVol_twistMetric_eq_topIntersection_shift`,
  `arakelovVol_birational_eq_of_nef_conductorMultiplier`: adelic section-ring volume
  identification, metric-twist slope law, and birational invariance for nef bundles.
- `siu_volume_difference_lower_bound`, `siu_isBig_of_topIntersection_gt`: Siu's nef difference
  volume bound $\mathrm{vol}(F - G) \ge (F^d) - d (F^{d-1} \cdot G)$ and numerical bigness
  criterion via effective Cartier telescoping.
- `CycleIntersectionPairing`, `IsNefIntersectionPairing`, `IsNakaiPositive`, `IsNumericallyNef`,
  `nakai_positive_add_smul_of_nef`, `isNumericallyNef_iff_forall_pos_nakaiPositive`,
  `nakai_moishezon_kleiman_interior_iff`: Nakai–Moishezon and Kleiman numerical intersection
  criteria.
- Concrete realizations on $\mathbb{P}^d_k$, $\mathbb{P}^1_{\mathbb{Z}} \times
  \mathbb{P}^1_{\mathbb{Z}}$, and drop-one sharpness results.

## References

- R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete, vol. 48, Springer, Berlin, 2004, Chapters 1–2, ISBN 978-3-540-22533-1,
  DOI `10.1007/978-3-642-18808-4`, MR2095471.
- Y.-T. Siu, *An effective Matsusaka big theorem*, Ann. Inst. Fourier **43** (1993), 1387–1405,
  MR1275204.
- Y. Nakai, *A criterion of an ample sheaf on a projective scheme*, Amer. J. Math. **85** (1963),
  14–26, MR0151461.
- B. G. Moishezon, *A criterion for projectivity of complete algebraic abstract varieties*,
  Izv. Akad. Nauk SSSR Ser. Mat. **28** (1964), 179–224, MR0160782.
- S. L. Kleiman, *Toward a numerical theory of ampleness*, Ann. of Math. (2) **84** (1966),
  293–344, MR0206009.
-/

public section

open AlgebraicGeometry CategoryTheory Filter Topology TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.AdelicSectionVolume PaperLib.AlgebraicGeometry.LineBundleClass
open scoped BigOperators ENNReal NNReal Asymptotics TensorProduct

namespace PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume

/-! ### Section 1: Asymptotic Nef Riemann–Roch and Volume Identification -/

section NefRiemannRoch

universe u

/-- Cohomological asymptotic signature of a nef line-bundle class `L` on a `d`-dimensional
`k`-scheme `X` with top self-intersection `topInt`:
1. every positive tensor power `L ^ m` has finite `q`-th cohomology for `q ≤ d`;
2. the truncated Euler characteristic satisfies the Snapper–Kleiman expansion
   `χ_{≤ d}(X, L ^ m) = (topInt / d!) * m ^ d + O(m ^ (d - 1))`;
3. every higher cohomology group (`1 ≤ q ≤ d`) satisfies the Fujita–Kleiman bound
   `h^q(X, L ^ m) = O(m ^ (d - 1))`. -/
def IsNefCohomologyAsymptotic (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (d : ℕ) (L : LineBundleClass X) (topInt : ℝ) : Prop :=
  (∀ m : ℕ, 0 < m → ∀ q ≤ d, FiniteCohomology k q (L ^ m)) ∧
  (∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ m : ℕ, 1 ≤ m →
    |((L ^ m).eulerCharThrough k d : ℝ) -
        topInt / (d.factorial : ℝ) * (m : ℝ) ^ d| ≤ Cχ * (m : ℝ) ^ (d - 1)) ∧
  (∀ q : ℕ, 1 ≤ q → q ≤ d → ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ m : ℕ, 1 ≤ m →
    (cohomologyFinrank k q (L ^ m) : ℝ) ≤ Cq * (m : ℝ) ^ (d - 1))

/-- Definitional unfolding of `IsNefCohomologyAsymptotic`. -/
theorem isNefCohomologyAsymptotic_def (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (d : ℕ) (L : LineBundleClass X) (topInt : ℝ) :
    IsNefCohomologyAsymptotic k d L topInt =
      ((∀ m : ℕ, 0 < m → ∀ q ≤ d, FiniteCohomology k q (L ^ m)) ∧
      (∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ m : ℕ, 1 ≤ m →
        |((L ^ m).eulerCharThrough k d : ℝ) -
            topInt / (d.factorial : ℝ) * (m : ℝ) ^ d| ≤ Cχ * (m : ℝ) ^ (d - 1)) ∧
      (∀ q : ℕ, 1 ≤ q → q ≤ d → ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ m : ℕ, 1 ≤ m →
        (cohomologyFinrank k q (L ^ m) : ℝ) ≤ Cq * (m : ℝ) ^ (d - 1))) := by
  rfl

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Characterization of `IsNefCohomologyAsymptotic`. -/
theorem isNefCohomologyAsymptotic_iff (d : ℕ) (L : LineBundleClass X) (topInt : ℝ) :
    IsNefCohomologyAsymptotic k d L topInt ↔
      (∀ m : ℕ, 0 < m → ∀ q ≤ d, FiniteCohomology k q (L ^ m)) ∧
      (∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ m : ℕ, 1 ≤ m →
        |((L ^ m).eulerCharThrough k d : ℝ) -
            topInt / (d.factorial : ℝ) * (m : ℝ) ^ d| ≤ Cχ * (m : ℝ) ^ (d - 1)) ∧
      (∀ q : ℕ, 1 ≤ q → q ≤ d → ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ m : ℕ, 1 ≤ m →
        (cohomologyFinrank k q (L ^ m) : ℝ) ≤ Cq * (m : ℝ) ^ (d - 1)) :=
  Iff.rfl

private lemma pow_pred_div_pow_eq_inv {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ((m : ℝ) ^ (d - 1)) / ((m : ℝ) ^ d) = 1 / (m : ℝ) := by
  obtain ⟨d', rfl⟩ : ∃ d' : ℕ, d = d' + 1 := ⟨d - 1, by omega⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Nat.add_sub_cancel, pow_succ]
  field_simp [hm_ne]

private lemma tendsto_const_mul_pow_pred_div_pow {d : ℕ} (hd : 1 ≤ d) (C : ℝ) :
    Tendsto (fun m : ℕ ↦ C * (m : ℝ) ^ (d - 1) / ((m : ℝ) ^ d)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m : ℕ ↦ C / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine h0.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  dsimp only
  rw [mul_div_assoc, pow_pred_div_pow_eq_inv hd hm, mul_one_div]

private lemma eulerCharThrough_sub_h0_eq_sum_higher (d : ℕ) (a : LineBundleClass X) :
    (a.eulerCharThrough k d : ℝ) - (cohomologyFinrank k 0 a : ℝ) =
      ∑ q ∈ Finset.Ico 1 (d + 1), (-1 : ℝ) ^ q * (cohomologyFinrank k q a : ℝ) := by
  rw [LineBundleClass.eulerCharThrough_def]
  push_cast
  have hsplit : Finset.range (d + 1) = insert 0 (Finset.Ico 1 (d + 1)) := by
    ext q
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp), pow_zero, one_mul]
  ring

/-- Convenience constructor for `IsNefCohomologyAsymptotic` when all higher cohomology groups
`H^q(X, L ^ m)` (`1 ≤ q ≤ d`, `m ≥ 1`) vanish identically and `h^0` satisfies the asymptotic
polynomial expansion `(topInt / d!) m^d + O(m^{d-1})`. -/
theorem isNefCohomologyAsymptotic_of_vanishing_higher {d : ℕ} {L : LineBundleClass X}
    {topInt : ℝ}
    (hfin : ∀ m : ℕ, 0 < m → ∀ q ≤ d, FiniteCohomology k q (L ^ m))
    (hvan : ∀ m : ℕ, 1 ≤ m → ∀ q : ℕ, 1 ≤ q → q ≤ d → cohomologyFinrank k q (L ^ m) = 0)
    (hh0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      |(cohomologyFinrank k 0 (L ^ m) : ℝ) -
          topInt / (d.factorial : ℝ) * (m : ℝ) ^ d| ≤ C * (m : ℝ) ^ (d - 1)) :
    IsNefCohomologyAsymptotic k d L topInt := by
  obtain ⟨C, hC0, hC⟩ := hh0
  refine ⟨hfin, ⟨C, hC0, fun m hm ↦ ?_⟩, fun q hq1 hqd ↦ ⟨0, le_rfl, fun m hm ↦ ?_⟩⟩
  · have hsum0 :
        ∑ q ∈ Finset.Ico 1 (d + 1), (-1 : ℝ) ^ q * (cohomologyFinrank k q (L ^ m) : ℝ) = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        rw [Finset.mem_Ico] at hq
        rw [hvan m hm q hq.1 (by omega), Nat.cast_zero, mul_zero]
    have hchi : ((L ^ m).eulerCharThrough k d : ℝ) = (cohomologyFinrank k 0 (L ^ m) : ℝ) := by
      have hsub := eulerCharThrough_sub_h0_eq_sum_higher (k := k) d (L ^ m)
      rw [hsum0] at hsub
      linarith
    rw [hchi]
    exact hC m hm
  · rw [hvan m hm q hq1 hqd, Nat.cast_zero, zero_mul]

/-- Under `IsNefCohomologyAsymptotic`, the normalized truncated Euler characteristic converges to
the top self-intersection number `topInt`. -/
theorem tendsto_eulerCharThrough_div_pow_of_isNefCohomologyAsymptotic {d : ℕ} (hd : 1 ≤ d)
    {L : LineBundleClass X} {topInt : ℝ} (hL : IsNefCohomologyAsymptotic k d L topInt) :
    Tendsto
      (fun m : ℕ ↦ (d.factorial : ℝ) * ((L ^ m).eulerCharThrough k d : ℝ) / ((m : ℝ) ^ d))
      atTop (𝓝 topInt) := by
  obtain ⟨_, ⟨Cχ, hCχ0, hCχ⟩, _⟩ := hL
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := ne_of_gt hfac_pos
  have hdiff : Tendsto
      (fun m : ℕ ↦
        (d.factorial : ℝ) * ((L ^ m).eulerCharThrough k d : ℝ) / ((m : ℝ) ^ d) - topInt)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_mul_pow_pred_div_pow hd ((d.factorial : ℝ) * Cχ))
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hm_pos d
    have hrew :
        (d.factorial : ℝ) * ((L ^ m).eulerCharThrough k d : ℝ) / ((m : ℝ) ^ d) - topInt =
          (d.factorial : ℝ) * (((L ^ m).eulerCharThrough k d : ℝ) -
            topInt / (d.factorial : ℝ) * (m : ℝ) ^ d) / ((m : ℝ) ^ d) := by
      field_simp [hfac_ne, ne_of_gt hmd_pos]
    rw [Real.norm_eq_abs, hrew, abs_div, abs_mul, abs_of_pos hfac_pos, abs_of_pos hmd_pos]
    have hbound := mul_le_mul_of_nonneg_left (hCχ m hm) (le_of_lt hfac_pos)
    calc
      (d.factorial : ℝ) * |((L ^ m).eulerCharThrough k d : ℝ) -
            topInt / (d.factorial : ℝ) * (m : ℝ) ^ d| / (m : ℝ) ^ d
          ≤ (d.factorial : ℝ) * (Cχ * (m : ℝ) ^ (d - 1)) / (m : ℝ) ^ d :=
            div_le_div_of_nonneg_right hbound (le_of_lt hmd_pos)
      _ = (d.factorial : ℝ) * Cχ * (m : ℝ) ^ (d - 1) / (m : ℝ) ^ d := by ring
  simpa using hdiff.add (tendsto_const_nhds (x := topInt))

/-- Higher cohomology vanishing at degree `d` for nef bundles: for every `1 ≤ q ≤ d`,
`h^q(X, L ^ m) / m ^ d → 0`, `h^q(X, L ^ m) = o(m ^ d)`, and the degree-`d` asymptotic cohomology
invariant vanishes. -/
theorem higherCohomology_isLittleO_of_isNefCohomologyAsymptotic {d : ℕ} (hd : 1 ≤ d)
    {L : LineBundleClass X} {topInt : ℝ} (hL : IsNefCohomologyAsymptotic k d L topInt)
    {q : ℕ} (hq1 : 1 ≤ q) (hqd : q ≤ d) :
    Tendsto (fun m : ℕ ↦ (cohomologyFinrank k q (L ^ m) : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 0) ∧
      (fun m : ℕ ↦ (cohomologyFinrank k q (L ^ m) : ℝ)) =o[atTop] (fun m : ℕ ↦ (m : ℝ) ^ d) ∧
      L.asymptoticCohomology k d q = 0 := by
  obtain ⟨_, _, hhigh⟩ := hL
  obtain ⟨Cq, _, hCq⟩ := hhigh q hq1 hqd
  have htend :
      Tendsto (fun m : ℕ ↦ (cohomologyFinrank k q (L ^ m) : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun m ↦ div_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (Nat.cast_nonneg _) _)) ?_ (tendsto_const_mul_pow_pred_div_pow hd Cq)
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact div_le_div_of_nonneg_right (hCq m hm) (pow_nonneg (Nat.cast_nonneg _) _)
  have ho :
      (fun m : ℕ ↦ (cohomologyFinrank k q (L ^ m) : ℝ)) =o[atTop] (fun m : ℕ ↦ (m : ℝ) ^ d) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hev := (tendsto_order.mp htend).2 c hc
    filter_upwards [hev, eventually_ge_atTop 1] with m hm_lt hm1
    have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos hmd_pos]
    exact le_of_lt ((div_lt_iff₀ hmd_pos).mp hm_lt)
  have hvan_asymp : L.asymptoticCohomology k d q = 0 := by
    rw [LineBundleClass.asymptoticCohomology_def,
      LineBundleClass.ennrealAsymptoticCohomology_eq_zero_of_tendsto_zero htend,
      ENNReal.toReal_zero]
  exact ⟨htend, ho, hvan_asymp⟩

/-- **Asymptotic Riemann–Roch for the Nef Cohomological Signature** (cf. Lazarsfeld, *Positivity in
Algebraic Geometry I*, Theorem 1.4.40 / Corollary 1.4.41): for a line-bundle class `L` satisfying
the nef cohomological asymptotic signature `IsNefCohomologyAsymptotic k d L topInt` on a
`d`-dimensional `k`-scheme (`d ≥ 1`):
1. `|h^0(X, L ^ m) - (topInt / d!) * m ^ d| ≤ C * m ^ (d - 1)` for all `m ≥ 1`;
2. `h^0(X, L ^ m) - (topInt / d!) * m ^ d = O(m ^ (d - 1))`;
3. `h^q(X, L ^ m) = o(m ^ d)` for every `1 ≤ q ≤ d`;
4. `0 ≤ topInt`;
5. `d! * h^0(X, L ^ m) / m ^ d → topInt`. -/
theorem nef_asymptotic_riemannRoch {d : ℕ} (hd : 1 ≤ d) {L : LineBundleClass X} {topInt : ℝ}
    (hL : IsNefCohomologyAsymptotic k d L topInt) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      |(cohomologyFinrank k 0 (L ^ m) : ℝ) -
          topInt / (d.factorial : ℝ) * (m : ℝ) ^ d| ≤ C * (m : ℝ) ^ (d - 1)) ∧
    ((fun m : ℕ ↦ (cohomologyFinrank k 0 (L ^ m) : ℝ) -
        topInt / (d.factorial : ℝ) * (m : ℝ) ^ d) =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (d - 1))) ∧
    (∀ q : ℕ, 1 ≤ q → q ≤ d →
      (fun m : ℕ ↦ (cohomologyFinrank k q (L ^ m) : ℝ)) =o[atTop] (fun m : ℕ ↦ (m : ℝ) ^ d)) ∧
    0 ≤ topInt ∧
    Tendsto (fun m : ℕ ↦ (d.factorial : ℝ) * (cohomologyFinrank k 0 (L ^ m) : ℝ) / ((m : ℝ) ^ d))
      atTop (𝓝 topInt) := by
  obtain ⟨hfin, ⟨Cχ, hCχ0, hCχ⟩, hhigh⟩ := hL
  classical
  have hchoose : ∀ q : ℕ, ∃ Cq : ℝ, 0 ≤ Cq ∧
      (1 ≤ q → q ≤ d → ∀ m : ℕ, 1 ≤ m →
        (cohomologyFinrank k q (L ^ m) : ℝ) ≤ Cq * (m : ℝ) ^ (d - 1)) := fun q ↦ by
    by_cases hq : 1 ≤ q ∧ q ≤ d
    · obtain ⟨Cq, hCq0, hCq⟩ := hhigh q hq.1 hq.2
      exact ⟨Cq, hCq0, fun _ _ ↦ hCq⟩
    · exact ⟨0, le_rfl, fun h1 h2 ↦ False.elim (hq ⟨h1, h2⟩)⟩
  choose Cq hCq0 hCq using hchoose
  set Csum : ℝ := ∑ q ∈ Finset.Ico 1 (d + 1), Cq q with hCsum_def
  have hCsum0 : 0 ≤ Csum := Finset.sum_nonneg fun q _ ↦ hCq0 q
  have hC_bound : ∀ m : ℕ, 1 ≤ m →
      |(cohomologyFinrank k 0 (L ^ m) : ℝ) -
          topInt / (d.factorial : ℝ) * (m : ℝ) ^ d| ≤ (Cχ + Csum) * (m : ℝ) ^ (d - 1) := by
    intro m hm
    have hsplit :
        (cohomologyFinrank k 0 (L ^ m) : ℝ) - topInt / (d.factorial : ℝ) * (m : ℝ) ^ d =
          (((L ^ m).eulerCharThrough k d : ℝ) - topInt / (d.factorial : ℝ) * (m : ℝ) ^ d) -
            ∑ q ∈ Finset.Ico 1 (d + 1),
              (-1 : ℝ) ^ q * (cohomologyFinrank k q (L ^ m) : ℝ) := by
      have h := eulerCharThrough_sub_h0_eq_sum_higher (k := k) d (L ^ m)
      linarith
    have hsum_abs :
        |∑ q ∈ Finset.Ico 1 (d + 1),
            (-1 : ℝ) ^ q * (cohomologyFinrank k q (L ^ m) : ℝ)| ≤
          Csum * (m : ℝ) ^ (d - 1) := by
      calc
        |∑ q ∈ Finset.Ico 1 (d + 1),
              (-1 : ℝ) ^ q * (cohomologyFinrank k q (L ^ m) : ℝ)|
            ≤ ∑ q ∈ Finset.Ico 1 (d + 1),
                |(-1 : ℝ) ^ q * (cohomologyFinrank k q (L ^ m) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ q ∈ Finset.Ico 1 (d + 1), (cohomologyFinrank k q (L ^ m) : ℝ) := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ ∑ q ∈ Finset.Ico 1 (d + 1), Cq q * (m : ℝ) ^ (d - 1) := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              rw [Finset.mem_Ico] at hq
              exact hCq q hq.1 (by omega) m hm
        _ = Csum * (m : ℝ) ^ (d - 1) := by rw [← Finset.sum_mul, hCsum_def]
    calc
      |(cohomologyFinrank k 0 (L ^ m) : ℝ) - topInt / (d.factorial : ℝ) * (m : ℝ) ^ d|
          ≤ |((L ^ m).eulerCharThrough k d : ℝ) - topInt / (d.factorial : ℝ) * (m : ℝ) ^ d| +
              |∑ q ∈ Finset.Ico 1 (d + 1),
                (-1 : ℝ) ^ q * (cohomologyFinrank k q (L ^ m) : ℝ)| := by
            rw [hsplit]
            exact abs_sub _ _
      _ ≤ Cχ * (m : ℝ) ^ (d - 1) + Csum * (m : ℝ) ^ (d - 1) :=
            add_le_add (hCχ m hm) hsum_abs
      _ = (Cχ + Csum) * (m : ℝ) ^ (d - 1) := by ring
  have hbigO :
      (fun m : ℕ ↦ (cohomologyFinrank k 0 (L ^ m) : ℝ) -
          topInt / (d.factorial : ℝ) * (m : ℝ) ^ d) =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (d - 1)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Cχ + Csum, (eventually_ge_atTop 1).mono fun m hm ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (a := (m : ℝ) ^ (d - 1)) (pow_nonneg (Nat.cast_nonneg m) (d - 1))]
    exact hC_bound m hm
  have hchi := tendsto_eulerCharThrough_div_pow_of_isNefCohomologyAsymptotic hd
    ⟨hfin, ⟨Cχ, hCχ0, hCχ⟩, hhigh⟩
  have hvan : ∀ q, 1 ≤ q → q ≤ d →
      Tendsto (fun m : ℕ ↦ (cohomologyFinrank k q (L ^ m) : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 0) :=
    fun q hq1 hqd ↦
      (higherCohomology_isLittleO_of_isNefCohomologyAsymptotic hd
        ⟨hfin, ⟨Cχ, hCχ0, hCχ⟩, hhigh⟩ hq1 hqd).1
  have harr := LineBundleClass.asymptoticRiemannRoch_of_higher_tendsto_zero hd hfin hchi hvan
  refine ⟨⟨Cχ + Csum, add_nonneg hCχ0 hCsum0, hC_bound⟩, hbigO,
    fun q hq1 hqd ↦
      (higherCohomology_isLittleO_of_isNefCohomologyAsymptotic hd
        ⟨hfin, ⟨Cχ, hCχ0, hCχ⟩, hhigh⟩ hq1 hqd).2.1,
    harr.2.1, harr.1⟩

/-- **Volume Identification under the Nef Cohomological Signature**: for every line-bundle class `L`
satisfying `IsNefCohomologyAsymptotic k d L topInt` on a `d`-dimensional `k`-scheme (`d ≥ 1`), the
asymptotic volume equals `topInt`: `vol_{k,d}(X, L) = topInt`. -/
theorem volume_eq_topIntersection_of_nef {d : ℕ} (hd : 1 ≤ d) {L : LineBundleClass X}
    {topInt : ℝ} (hL : IsNefCohomologyAsymptotic k d L topInt) :
    volume k d L = topInt := by
  have hchi := tendsto_eulerCharThrough_div_pow_of_isNefCohomologyAsymptotic hd hL
  have hvan : ∀ q, 1 ≤ q → q ≤ d →
      Tendsto (fun m : ℕ ↦ (cohomologyFinrank k q (L ^ m) : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 0) :=
    fun q hq1 hqd ↦ (higherCohomology_isLittleO_of_isNefCohomologyAsymptotic hd hL hq1 hqd).1
  exact (LineBundleClass.asymptoticRiemannRoch_of_higher_tendsto_zero hd hL.1 hchi hvan).2.2.2.1

/-- Bounded section growth for nef line-bundle classes. -/
theorem hasBoundedSectionGrowth_of_isNefCohomologyAsymptotic {d : ℕ} (hd : 1 ≤ d)
    {L : LineBundleClass X} {topInt : ℝ} (hL : IsNefCohomologyAsymptotic k d L topInt) :
    HasBoundedSectionGrowth k d L := by
  have hchi := tendsto_eulerCharThrough_div_pow_of_isNefCohomologyAsymptotic hd hL
  have hvan : ∀ q, 1 ≤ q → q ≤ d →
      Tendsto (fun m : ℕ ↦ (cohomologyFinrank k q (L ^ m) : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 0) :=
    fun q hq1 hqd ↦ (higherCohomology_isLittleO_of_isNefCohomologyAsymptotic hd hL hq1 hqd).1
  exact (LineBundleClass.asymptoticRiemannRoch_of_higher_tendsto_zero hd hL.1 hchi hvan).2.2.1

/-- Extended volume identification `vol^∞_{k,d}(X, L) = ENNReal.ofReal (L^d)` for nef bundles. -/
theorem ennrealVolume_eq_ofReal_topIntersection_of_nef {d : ℕ} (hd : 1 ≤ d)
    {L : LineBundleClass X} {topInt : ℝ} (hL : IsNefCohomologyAsymptotic k d L topInt) :
    ennrealVolume k d L = ENNReal.ofReal topInt := by
  rw [← volume_eq_topIntersection_of_nef hd hL]
  exact (hasBoundedSectionGrowth_of_isNefCohomologyAsymptotic hd hL).ofReal_volume_eq.symm

/-- **Bigness Criterion under the Nef Cohomological Signature**: a line-bundle class `L`
satisfying `IsNefCohomologyAsymptotic k d L topInt` on a `d`-dimensional `k`-scheme (`d ≥ 1`) is
big if and only if `topInt` is strictly positive. -/
theorem isBig_iff_topIntersection_pos_of_nef {d : ℕ} (hd : 1 ≤ d) {L : LineBundleClass X}
    {topInt : ℝ} (hL : IsNefCohomologyAsymptotic k d L topInt) :
    IsBig k d L ↔ 0 < topInt := by
  have hchi := tendsto_eulerCharThrough_div_pow_of_isNefCohomologyAsymptotic hd hL
  have hvan : ∀ q, 1 ≤ q → q ≤ d →
      Tendsto (fun m : ℕ ↦ (cohomologyFinrank k q (L ^ m) : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 0) :=
    fun q hq1 hqd ↦ (higherCohomology_isLittleO_of_isNefCohomologyAsymptotic hd hL hq1 hqd).1
  exact (LineBundleClass.asymptoticRiemannRoch_of_higher_tendsto_zero hd hL.1 hchi hvan).2.2.2.2

end NefRiemannRoch

/-! ### Section 2: Adelic Graded Section Rings, Metric-Twist Slope, and Birational Invariance -/

section AdelicNefBridge

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Asymptotic Riemann–Roch rank expansion for an `AdelicGradedSectionRing`:
`rank(R_m) = (topInt / d!) * m ^ d + O(m ^ (d - 1))`. -/
def IsNefRankAsymptotic (d : ℕ) (R : AdelicGradedSectionRing A) (topInt : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
    |(R.rank m : ℝ) - topInt / (d.factorial : ℝ) * (m : ℝ) ^ d| ≤ C * (m : ℝ) ^ (d - 1)

/-- Definitional unfolding of `IsNefRankAsymptotic`. -/
theorem isNefRankAsymptotic_def (d : ℕ) (R : AdelicGradedSectionRing A) (topInt : ℝ) :
    IsNefRankAsymptotic d R topInt =
      (∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
        |(R.rank m : ℝ) - topInt / (d.factorial : ℝ) * (m : ℝ) ^ d| ≤ C * (m : ℝ) ^ (d - 1)) := by
  rfl

/-- Characterization of `IsNefRankAsymptotic`. -/
theorem isNefRankAsymptotic_iff (d : ℕ) (R : AdelicGradedSectionRing A) (topInt : ℝ) :
    IsNefRankAsymptotic d R topInt ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
        |(R.rank m : ℝ) - topInt / (d.factorial : ℝ) * (m : ℝ) ^ d| ≤ C * (m : ℝ) ^ (d - 1) :=
  Iff.rfl

/-- Transferring `IsNefCohomologyAsymptotic` of a scheme-theoretic line bundle `L` to
`IsNefRankAsymptotic` of an `AdelicGradedSectionRing` whose degree-`m` rank equals
`h^0_k(X, L ^ m)` for all `m ≥ 1`. -/
theorem isNefRankAsymptotic_of_rank_eq_cohomologyFinrank {k : Type*} [Field k]
    {X : Scheme} [X.Over (Spec (.of k))] {d : ℕ} (hd : 1 ≤ d) {L : LineBundleClass X}
    {topInt : ℝ} (hL : IsNefCohomologyAsymptotic k d L topInt)
    (R : AdelicGradedSectionRing A)
    (hrank : ∀ m : ℕ, 1 ≤ m → R.rank m = cohomologyFinrank k 0 (L ^ m)) :
    IsNefRankAsymptotic d R topInt := by
  obtain ⟨⟨C, hC0, hC⟩, _⟩ := nef_asymptotic_riemannRoch hd hL
  refine ⟨C, hC0, fun m hm ↦ ?_⟩
  rw [hrank m hm]
  exact hC m hm

/-- Normalized rank limit for an `AdelicGradedSectionRing` satisfying `IsNefRankAsymptotic`. -/
theorem tendsto_rank_mul_factorial_div_pow_of_isNefRankAsymptotic {d : ℕ} (hd : 1 ≤ d)
    {R : AdelicGradedSectionRing A} {topInt : ℝ} (hR : IsNefRankAsymptotic d R topInt) :
    Tendsto (fun m : ℕ ↦ (R.rank m : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d)) atTop (𝓝 topInt) ∧
      0 ≤ topInt := by
  obtain ⟨C, _, hC⟩ := hR
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := ne_of_gt hfac_pos
  have hdiff : Tendsto
      (fun m : ℕ ↦ (R.rank m : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d) - topInt) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_mul_pow_pred_div_pow hd ((d.factorial : ℝ) * C))
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
    have hrew :
        (R.rank m : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d) - topInt =
          (d.factorial : ℝ) * ((R.rank m : ℝ) - topInt / (d.factorial : ℝ) * (m : ℝ) ^ d) /
            ((m : ℝ) ^ d) := by
      field_simp [hfac_ne, ne_of_gt hmd_pos]
    rw [Real.norm_eq_abs, hrew, abs_div, abs_mul, abs_of_pos hfac_pos, abs_of_pos hmd_pos]
    calc
      (d.factorial : ℝ) * |(R.rank m : ℝ) - topInt / (d.factorial : ℝ) * (m : ℝ) ^ d| /
            (m : ℝ) ^ d
          ≤ (d.factorial : ℝ) * (C * (m : ℝ) ^ (d - 1)) / (m : ℝ) ^ d :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC m hm) (le_of_lt hfac_pos))
              (le_of_lt hmd_pos)
      _ = (d.factorial : ℝ) * C * (m : ℝ) ^ (d - 1) / (m : ℝ) ^ d := by ring
  have htend :
      Tendsto (fun m : ℕ ↦ (R.rank m : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d))
        atTop (𝓝 topInt) := by
    simpa using hdiff.add (tendsto_const_nhds (x := topInt))
  have hnonneg : 0 ≤ topInt :=
    ge_of_tendsto' htend fun m ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg (Nat.cast_nonneg _) _)
  exact ⟨htend, hnonneg⟩

/-- Extended geometric volume of a nef `AdelicGradedSectionRing`:
`ennrealGeomVol d R = ENNReal.ofReal topInt` (and hence finite). -/
theorem ennrealGeomVol_eq_ofReal_of_isNefRankAsymptotic {d : ℕ} (hd : 1 ≤ d)
    {R : AdelicGradedSectionRing A} {topInt : ℝ} (hR : IsNefRankAsymptotic d R topInt) :
    ennrealGeomVol d R = ENNReal.ofReal topInt :=
  ennrealGeomVol_eq_of_tendsto
    (tendsto_rank_mul_factorial_div_pow_of_isNefRankAsymptotic hd hR).1

/-- Geometric volume identification for a nef `AdelicGradedSectionRing`:
`geomVol d R = topInt`. -/
theorem geomVol_eq_topIntersection_of_isNefRankAsymptotic {d : ℕ} (hd : 1 ≤ d)
    {R : AdelicGradedSectionRing A} {topInt : ℝ} (hR : IsNefRankAsymptotic d R topInt) :
    geomVol d R = topInt := by
  have ⟨htend, h0⟩ := tendsto_rank_mul_factorial_div_pow_of_isNefRankAsymptotic hd hR
  rw [geomVol_def, ennrealGeomVol_eq_of_tendsto htend, ENNReal.toReal_ofReal h0]

/-- **Metric-Twist Slope Formula for Nef Adelic Section Rings**: for a `χ`-tight nef
`AdelicGradedSectionRing` with top self-intersection `topInt` and controlled distortion, twisting
the metric by `c ≥ 0` shifts the arithmetic volume by `(d + 1) * c * topInt`. -/
theorem arakelovVol_twistMetric_eq_topIntersection_shift {d : ℕ} (hd : 1 ≤ d)
    {R : AdelicGradedSectionRing A} {topInt : ℝ} (hR : IsNefRankAsymptotic d R topInt)
    (hdist : HasControlledDistortion d R) (hr : ∀ᶠ m : ℕ in atTop, 1 ≤ R.rank m)
    (hfin : ennrealArakelovVol d R ≠ ⊤) (hchi_ne_bot : erealArakelovChiVol d R ≠ ⊥)
    (hchi_eq : arakelovChiVol d R = arakelovVol d R) {c : ℝ} (hc : 0 ≤ c) :
    arakelovVol d (R.twistMetric c) = arakelovVol d R + ((d + 1 : ℕ) : ℝ) * c * topInt := by
  have ⟨htend, h0⟩ := tendsto_rank_mul_factorial_div_pow_of_isNefRankAsymptotic hd hR
  have h := arakelovVol_twistMetric_eq_of_chiVol_eq h0 htend hdist hr hfin hchi_ne_bot hchi_eq hc
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- **Birational Invariance of Arithmetic Volume for Nef Bundles (Conductor-Multiplier Case)**:
because `IsNefRankAsymptotic d R₁ topInt` forces finite geometric volume `ennrealGeomVol d R₁ ≠ ⊤`,
any birational pullback morphism admitting a conductor multiplier preserves `arakelovVol`. -/
theorem arakelovVol_birational_eq_of_nef_conductorMultiplier {d : ℕ} (hd : 1 ≤ d)
    {R₁ : AdelicGradedSectionRing A} {R₂ : AdelicGradedSectionRing B}
    {topInt : ℝ} (hR₁ : IsNefRankAsymptotic d R₁ topInt)
    (φ : BirationalPullbackMorphism R₁ R₂) (hcond : HasConductorMultiplier φ) :
    arakelovVol d R₂ = arakelovVol d R₁ := by
  have hfin : ennrealGeomVol d R₁ ≠ ⊤ := by
    rw [ennrealGeomVol_eq_ofReal_of_isNefRankAsymptotic hd hR₁]
    exact ENNReal.ofReal_ne_top
  exact arakelovVol_eq_of_conductorMultiplier d φ hcond hfin

/-- **Birational Invariance of Arithmetic Volume for Nef Bundles (Bounded-Index Case)**:
under `IsNefRankAsymptotic d R₁ topInt`, any birational pullback morphism with subexponential
quotient index preserves `arakelovVol`. -/
theorem arakelovVol_birational_eq_of_nef_boundedConductorIndex {d : ℕ} (hd : 1 ≤ d)
    {R₁ : AdelicGradedSectionRing A} {R₂ : AdelicGradedSectionRing B}
    {topInt : ℝ} (hR₁ : IsNefRankAsymptotic d R₁ topInt)
    (φ : BirationalPullbackMorphism R₁ R₂) (hidx : HasBoundedConductorIndex d φ) :
    arakelovVol d R₂ = arakelovVol d R₁ := by
  have hfin : ennrealGeomVol d R₁ ≠ ⊤ := by
    rw [ennrealGeomVol_eq_ofReal_of_isNefRankAsymptotic hd hR₁]
    exact ENNReal.ofReal_ne_top
  exact arakelovVol_eq_of_boundedConductorIndex d φ hidx hfin

/-- **Birational Invariance of Top Self-Intersection**: if two nef adelic section rings have
eventually equal section ranks (e.g., along a surjective birational pullback), their top
self-intersection numbers agree. -/
theorem topIntersection_birational_eq_of_rank_eq {d : ℕ} (hd : 1 ≤ d)
    {R₁ : AdelicGradedSectionRing A} {R₂ : AdelicGradedSectionRing B}
    {topInt₁ topInt₂ : ℝ} (hR₁ : IsNefRankAsymptotic d R₁ topInt₁)
    (hR₂ : IsNefRankAsymptotic d R₂ topInt₂) (heq : ∀ᶠ m : ℕ in atTop, R₁.rank m = R₂.rank m) :
    topInt₁ = topInt₂ := by
  have h1 := (tendsto_rank_mul_factorial_div_pow_of_isNefRankAsymptotic hd hR₁).1
  have h2 := (tendsto_rank_mul_factorial_div_pow_of_isNefRankAsymptotic hd hR₂).1
  have h1' : Tendsto (fun m : ℕ ↦ (R₂.rank m : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d))
      atTop (𝓝 topInt₁) :=
    h1.congr' (heq.mono fun m hm ↦ by rw [hm])
  exact tendsto_nhds_unique h1' h2

end AdelicNefBridge

/-! ### Section 3: Siu's Nef Difference Inequality and Numerical Bigness Criterion -/

section SiuInequality

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- **Siu's Nef Difference Volume Bound** (Siu 1993; Lazarsfeld, *Positivity I*, Theorem 2.2.15):
let `F, G ∈ Pic(X)` on a `d`-dimensional `k`-scheme (`d ≥ 1`), where `G = [I]⁻¹` for an effective
Cartier divisor `D = V(I) ↪ X`. Assume `F` satisfies `IsNefCohomologyAsymptotic k d F topF`,
and the restricted sections along `D` satisfy the uniform Cartier-slice bound
`∑_{j < m} h^0_k(D, (F^m · G^{-j})|_D) ≤ (mixedFG / (d - 1)!) * m^d + C_D * m^{d - 1}` for all
sufficiently large `m`. Then
`topF - d * mixedFG ≤ vol_{k,d}(X, F · G⁻¹)` whenever `F · G⁻¹` has finite extended volume. -/
theorem siu_volume_difference_lower_bound {d : ℕ} (hd : 1 ≤ d) {F : LineBundleClass X}
    {topF mixedFG : ℝ} (hF : IsNefCohomologyAsymptotic k d F topF)
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hfinD : ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ j < m,
      FiniteCohomology k 0 (LineBundleClass.pullback I.subschemeι
        (F ^ m * LineBundleClass.mk hI.toInvertibleSheaf ^ j)))
    (hslice : ∃ (CD : ℝ) (M₁ : ℕ), 0 ≤ CD ∧ ∀ m ≥ M₁,
      (∑ j ∈ Finset.range m,
        (cohomologyFinrank k 0 (LineBundleClass.pullback I.subschemeι
          (F ^ m * LineBundleClass.mk hI.toInvertibleSheaf ^ j)) : ℝ)) ≤
        mixedFG / ((d - 1).factorial : ℝ) * (m : ℝ) ^ d + CD * (m : ℝ) ^ (d - 1))
    (hfin_diff : ennrealVolume k d (F * LineBundleClass.mk hI.toInvertibleSheaf) ≠ ⊤) :
    topF - (d : ℝ) * mixedFG ≤ volume k d (F * LineBundleClass.mk hI.toInvertibleSheaf) := by
  obtain ⟨M₀, hM₀⟩ := hfinD
  obtain ⟨CD, M₁, hCD0, hCD⟩ := hslice
  set a : LineBundleClass X := F * LineBundleClass.mk hI.toInvertibleSheaf
  have hfac_eq : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
    obtain ⟨d', rfl⟩ : ∃ d' : ℕ, d = d' + 1 := ⟨d - 1, by omega⟩
    simp [Nat.factorial_succ]
  have hfac_pred_ne : ((d - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - 1))
  have hstep : ∀ᶠ m : ℕ in atTop,
      (d.factorial : ℝ) * (cohomologyFinrank k 0 (F ^ m) : ℝ) / ((m : ℝ) ^ d) -
          ((d : ℝ) * mixedFG + (d.factorial : ℝ) * CD * (m : ℝ) ^ (d - 1) / ((m : ℝ) ^ d)) ≤
        (d.factorial : ℝ) * (cohomologyFinrank k 0 (a ^ m) : ℝ) / ((m : ℝ) ^ d) := by
    filter_upwards [eventually_ge_atTop (max 1 (max M₀ M₁))] with m hm
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
    have hm0 : M₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have hmM1 : M₁ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
    have htele : cohomologyFinrank k 0 (F ^ m) ≤
        cohomologyFinrank k 0 (a ^ m) +
          ∑ j ∈ Finset.range m,
            cohomologyFinrank k 0 (LineBundleClass.pullback I.subschemeι
              (F ^ m * LineBundleClass.mk hI.toInvertibleSheaf ^ j)) := by
      have hpow_sub : ∀ j < m,
          a ^ m * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ ^ (j + 1) =
            F ^ m * LineBundleClass.mk hI.toInvertibleSheaf ^ (m - 1 - j) := by
        intro j hj
        simp only [a, mul_pow]
        rw [mul_assoc]
        congr 1
        conv_lhs => rw [show m = (m - 1 - j) + (j + 1) by omega]
        rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, mul_one]
      have hfin_pow : ∀ j < m,
          FiniteCohomology k 0
            (a ^ m * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ ^ (j + 1)) := by
        intro j hj
        rw [hpow_sub j hj]
        have hstep_fin : ∀ r ≤ m,
            FiniteCohomology k 0 (F ^ m * LineBundleClass.mk hI.toInvertibleSheaf ^ r) := by
          intro r hr
          induction r with
          | zero => simpa using hF.1 m (by omega) 0 (Nat.zero_le d)
          | succ r ih =>
            refine finiteCohomology_zero_of_mul_inv_of_isEffectiveCartier hI ?_
            have hrw :
                F ^ m * LineBundleClass.mk hI.toInvertibleSheaf ^ (r + 1) *
                    (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
                  F ^ m * LineBundleClass.mk hI.toInvertibleSheaf ^ r := by
              rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
            rw [hrw]
            exact ih (by omega)
        exact hstep_fin (m - 1 - j) (by omega)
      have hfinD' : ∀ j < m,
          FiniteCohomology k 0 (LineBundleClass.pullback I.subschemeι
            (a ^ m * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ ^ (j + 1))) := by
        intro j hj
        rw [hpow_sub j hj]
        exact hM₀ m hm0 (m - 1 - j) (by omega)
      have hraw :=
        cohomologyFinrank_zero_mul_inv_pow_le_sum_of_isEffectiveCartier hI (a ^ m) m hfin_pow hfinD'
      have hcancel : a ^ m * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ ^ m = F ^ m := by
        rw [show a ^ m * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ ^ m =
            (F * LineBundleClass.mk hI.toInvertibleSheaf *
              (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) ^ m from (mul_pow _ _ m).symm,
          mul_inv_cancel_right]
      rw [hcancel] at hraw
      have hsum_rev :
          ∑ j ∈ Finset.range m,
              cohomologyFinrank k 0 (LineBundleClass.pullback I.subschemeι
                (a ^ m * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ ^ (j + 1))) =
            ∑ j ∈ Finset.range m,
              cohomologyFinrank k 0 (LineBundleClass.pullback I.subschemeι
                (F ^ m * LineBundleClass.mk hI.toInvertibleSheaf ^ j)) := by
        refine Finset.sum_bij (fun j _ ↦ m - 1 - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
          (fun j hj ↦ ?_) (fun j hj ↦ ?_)
        · rw [Finset.mem_range] at hj ⊢; omega
        · rw [Finset.mem_range] at hj₁ hj₂; omega
        · rw [Finset.mem_range] at hj
          exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · rw [Finset.mem_range] at hj
          rw [hpow_sub j hj]
      rwa [hsum_rev] at hraw
    have hteleR : (cohomologyFinrank k 0 (F ^ m) : ℝ) ≤
        (cohomologyFinrank k 0 (a ^ m) : ℝ) +
          ∑ j ∈ Finset.range m,
            (cohomologyFinrank k 0 (LineBundleClass.pullback I.subschemeι
              (F ^ m * LineBundleClass.mk hI.toInvertibleSheaf ^ j)) : ℝ) := by
      exact_mod_cast htele
    have hslice_m := hCD m hmM1
    have hmul_slice :
        (d.factorial : ℝ) * (mixedFG / ((d - 1).factorial : ℝ) * (m : ℝ) ^ d +
            CD * (m : ℝ) ^ (d - 1)) / ((m : ℝ) ^ d) =
          (d : ℝ) * mixedFG + (d.factorial : ℝ) * CD * (m : ℝ) ^ (d - 1) / ((m : ℝ) ^ d) := by
      rw [hfac_eq]
      field_simp [hfac_pred_ne, ne_of_gt hmd_pos]
    have hcomb :
        (cohomologyFinrank k 0 (F ^ m) : ℝ) -
            (mixedFG / ((d - 1).factorial : ℝ) * (m : ℝ) ^ d + CD * (m : ℝ) ^ (d - 1)) ≤
          (cohomologyFinrank k 0 (a ^ m) : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg d.factorial)) (le_of_lt hmd_pos)
    have hsplit_div :
        (d.factorial : ℝ) * ((cohomologyFinrank k 0 (F ^ m) : ℝ) -
            (mixedFG / ((d - 1).factorial : ℝ) * (m : ℝ) ^ d + CD * (m : ℝ) ^ (d - 1))) /
            ((m : ℝ) ^ d) =
          (d.factorial : ℝ) * (cohomologyFinrank k 0 (F ^ m) : ℝ) / ((m : ℝ) ^ d) -
            (d.factorial : ℝ) * (mixedFG / ((d - 1).factorial : ℝ) * (m : ℝ) ^ d +
              CD * (m : ℝ) ^ (d - 1)) / ((m : ℝ) ^ d) := by ring
    rw [hsplit_div, hmul_slice] at hdiv
    exact hdiv
  have hlhs_tend :
      Tendsto (fun m : ℕ ↦
          (d.factorial : ℝ) * (cohomologyFinrank k 0 (F ^ m) : ℝ) / ((m : ℝ) ^ d) -
            ((d : ℝ) * mixedFG + (d.factorial : ℝ) * CD * (m : ℝ) ^ (d - 1) / ((m : ℝ) ^ d)))
        atTop (𝓝 (topF - (d : ℝ) * mixedFG)) := by
    have hF_tend := (nef_asymptotic_riemannRoch hd hF).2.2.2.2
    have herr := tendsto_const_mul_pow_pred_div_pow hd ((d.factorial : ℝ) * CD)
    simpa using hF_tend.sub ((tendsto_const_nhds (x := (d : ℝ) * mixedFG)).add herr)
  by_cases hpos : topF - (d : ℝ) * mixedFG ≤ 0
  · exact le_trans hpos (volume_nonneg k d a)
  · push Not at hpos
    have hofReal_le : ENNReal.ofReal (topF - (d : ℝ) * mixedFG) ≤ ennrealVolume k d a := by
      have hev_enn : ∀ᶠ m : ℕ in atTop,
          ENNReal.ofReal ((d.factorial : ℝ) * (cohomologyFinrank k 0 (F ^ m) : ℝ) / ((m : ℝ) ^ d) -
            ((d : ℝ) * mixedFG + (d.factorial : ℝ) * CD * (m : ℝ) ^ (d - 1) / ((m : ℝ) ^ d))) ≤
          (cohomologyFinrank k 0 (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) := by
        filter_upwards [hstep, eventually_ge_atTop 1] with m hm h1
        have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
        have hcast :
            (cohomologyFinrank k 0 (a ^ m) : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) =
              ENNReal.ofReal
                ((d.factorial : ℝ) * (cohomologyFinrank k 0 (a ^ m) : ℝ) / ((m : ℝ) ^ d)) := by
          rw [ENNReal.ofReal_div_of_pos hmd_pos, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
            ENNReal.ofReal_pow (Nat.cast_nonneg m), ENNReal.ofReal_natCast, mul_comm]
        rw [hcast]
        exact ENNReal.ofReal_le_ofReal hm
      rw [LineBundleClass.ennrealVolume_def]
      have hlhs_enn :
          Tendsto (fun m : ℕ ↦
              ENNReal.ofReal
                ((d.factorial : ℝ) * (cohomologyFinrank k 0 (F ^ m) : ℝ) / ((m : ℝ) ^ d) -
                  ((d : ℝ) * mixedFG +
                    (d.factorial : ℝ) * CD * (m : ℝ) ^ (d - 1) / ((m : ℝ) ^ d))))
            atTop (𝓝 (ENNReal.ofReal (topF - (d : ℝ) * mixedFG))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp hlhs_tend
      rw [← hlhs_enn.limsup_eq]
      exact Filter.limsup_le_limsup hev_enn
    have := ENNReal.toReal_mono hfin_diff hofReal_le
    rwa [ENNReal.toReal_ofReal (le_of_lt hpos), ← LineBundleClass.volume_def] at this

/-- **Siu's Numerical Bigness Criterion**: under the Cartier-slice hypotheses of
`siu_volume_difference_lower_bound` on an integral `k`-scheme `X`, if `(F^d) > d * (F^{d-1} · G)`
and `G = [I]⁻¹` admits a nonzero global section, then `F · G⁻¹` is big of dimension `d`. -/
theorem siu_isBig_of_topIntersection_gt [IsIntegral X] {d : ℕ} (hd : 1 ≤ d)
    {F : LineBundleClass X} {topF mixedFG : ℝ} (hF : IsNefCohomologyAsymptotic k d F topF)
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hG_sec : ((LineBundleClass.mk hI.toInvertibleSheaf)⁻¹).HasNonzeroSection)
    (hfinD : ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ j < m,
      FiniteCohomology k 0 (LineBundleClass.pullback I.subschemeι
        (F ^ m * LineBundleClass.mk hI.toInvertibleSheaf ^ j)))
    (hslice : ∃ (CD : ℝ) (M₁ : ℕ), 0 ≤ CD ∧ ∀ m ≥ M₁,
      (∑ j ∈ Finset.range m,
        (cohomologyFinrank k 0 (LineBundleClass.pullback I.subschemeι
          (F ^ m * LineBundleClass.mk hI.toInvertibleSheaf ^ j)) : ℝ)) ≤
        mixedFG / ((d - 1).factorial : ℝ) * (m : ℝ) ^ d + CD * (m : ℝ) ^ (d - 1))
    (hgt : (d : ℝ) * mixedFG < topF) :
    IsBig k d (F * LineBundleClass.mk hI.toInvertibleSheaf) := by
  set a : LineBundleClass X := F * LineBundleClass.mk hI.toInvertibleSheaf
  have hFbdd : HasBoundedSectionGrowth k d F :=
    hasBoundedSectionGrowth_of_isNefCohomologyAsymptotic hd hF
  have ha_eq : a * (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = F := by
    simp only [a, mul_assoc, mul_inv_cancel, mul_one]
  have habdd : HasBoundedSectionGrowth k d a :=
    (LineBundleClass.volume_le_of_mul_exists_ne_zero
      (he := hG_sec) (hae := ha_eq.symm ▸ hFbdd)).1
  have hvol_ge := siu_volume_difference_lower_bound hd hF hI hfinD hslice habdd.ennrealVolume_ne_top
  rw [LineBundleClass.isBig_iff_volume_pos]
  exact ⟨habdd, by linarith⟩

end SiuInequality

/-! ### Section 4: Nakai–Moishezon and Kleiman Nef Numerical Intersection Criteria -/

section NakaiMoishezonCriteria

/-- Pure-data algebraic cycle intersection pairing on a real Néron–Severi space `E` indexed by a
family `ι` of positive-dimensional closed subvarieties, carrying dimension `dim`, ambient
dimension `topDeg`, self-intersection form `topForm v x = (x^{\dim v} · v)`, and mixed
intersection form `mixedForm v j x y = (x^j · y^{\dim v - j} · v)`. -/
structure CycleIntersectionPairing (E : Type*) (ι : Type*) where
  /-- Dimension `\dim v` of each subvariety index `v : ι`. -/
  dim : ι → ℕ
  /-- Ambient variety dimension `d`. -/
  topDeg : ℕ
  /-- Self-intersection number `(x^{\dim v} · v)`. -/
  topForm : ι → E → ℝ
  /-- Mixed intersection number `(x^j · y^{\dim v - j} · v)`. -/
  mixedForm : ι → ℕ → E → E → ℝ

/-- Algebraic and positivity axioms of a Nakai–Kleiman cycle intersection pairing (separated as a
pure `Prop` predicate from the data structure `CycleIntersectionPairing`). -/
structure IsNefIntersectionPairing {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    (P : CycleIntersectionPairing E ι) : Prop where
  /-- Positive ambient dimension `1 ≤ d`. -/
  topDeg_pos : 1 ≤ P.topDeg
  /-- Positive subvariety dimension `1 ≤ \dim v`. -/
  dim_pos : ∀ v : ι, 1 ≤ P.dim v
  /-- Dimension bound `\dim v ≤ d`. -/
  dim_le : ∀ v : ι, P.dim v ≤ P.topDeg
  /-- Multilinear binomial expansion for `((x + t y)^{\dim v} · v)`. -/
  binomial_add : ∀ (v : ι) (x y : E) (t : ℝ),
    P.topForm v (x + t • y) =
      ∑ j ∈ Finset.range (P.dim v + 1),
        ((Nat.choose (P.dim v) j : ℕ) : ℝ) * t ^ (P.dim v - j) * P.mixedForm v j x y
  /-- Endpoint `j = \dim v` recovers `(x^{\dim v} · v)`. -/
  mixedForm_top : ∀ (v : ι) (x y : E), P.mixedForm v (P.dim v) x y = P.topForm v x
  /-- Endpoint `j = 0` recovers `(y^{\dim v} · v)`. -/
  mixedForm_zero : ∀ (v : ι) (x y : E), P.mixedForm v 0 x y = P.topForm v y
  /-- Kleiman nonnegativity of mixed intersection numbers of nef classes. -/
  mixedForm_nonneg : ∀ (v : ι) (x y : E),
    (∀ w : ι, 0 ≤ P.topForm w x) → (∀ w : ι, 0 ≤ P.topForm w y) →
      ∀ j ≤ P.dim v, 0 ≤ P.mixedForm v j x y
  /-- Positive degree-`\dim v` homogeneity of `topForm`. -/
  homog : ∀ (v : ι) (x : E) {c : ℝ}, 0 ≤ c → P.topForm v (c • x) = c ^ (P.dim v) * P.topForm v x

/-- Nakai–Moishezon strict numerical positivity on all positive-dimensional subvarieties. -/
def IsNakaiPositive {E : Type*} {ι : Type*} (P : CycleIntersectionPairing E ι) (x : E) : Prop :=
  ∀ v : ι, 0 < P.topForm v x

/-- Definitional unfolding of `IsNakaiPositive`. -/
theorem isNakaiPositive_def {E : Type*} {ι : Type*} (P : CycleIntersectionPairing E ι) (x : E) :
    IsNakaiPositive P x = (∀ v : ι, 0 < P.topForm v x) := by rfl

/-- Characterization of `IsNakaiPositive`. -/
theorem isNakaiPositive_iff {E : Type*} {ι : Type*} (P : CycleIntersectionPairing E ι) (x : E) :
    IsNakaiPositive P x ↔ ∀ v : ι, 0 < P.topForm v x := Iff.rfl

/-- Numerical nefness on all positive-dimensional subvarieties: `(x^{\dim v} · v) ≥ 0`. -/
def IsNumericallyNef {E : Type*} {ι : Type*} (P : CycleIntersectionPairing E ι) (x : E) : Prop :=
  ∀ v : ι, 0 ≤ P.topForm v x

/-- Definitional unfolding of `IsNumericallyNef`. -/
theorem isNumericallyNef_def {E : Type*} {ι : Type*} (P : CycleIntersectionPairing E ι) (x : E) :
    IsNumericallyNef P x = (∀ v : ι, 0 ≤ P.topForm v x) := by rfl

/-- Characterization of `IsNumericallyNef`. -/
theorem isNumericallyNef_iff {E : Type*} {ι : Type*} (P : CycleIntersectionPairing E ι) (x : E) :
    IsNumericallyNef P x ↔ ∀ v : ι, 0 ≤ P.topForm v x := Iff.rfl

/-- Every Nakai-positive class is numerically nef. -/
theorem IsNakaiPositive.isNumericallyNef {E : Type*} {ι : Type*}
    {P : CycleIntersectionPairing E ι} {x : E} (hx : IsNakaiPositive P x) :
    IsNumericallyNef P x :=
  fun v ↦ le_of_lt (hx v)

/-- **Binomial Lower Bound for Nef + Ample Perturbations**: if `x` and `y` are numerically nef,
then for every `t ≥ 0` and every subvariety `v`,
`((x + t y)^{\dim v} · v) ≥ (x^{\dim v} · v) + t^{\dim v} (y^{\dim v} · v)`. -/
theorem topForm_add_smul_ge_of_nef {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    {P : CycleIntersectionPairing E ι} (hP : IsNefIntersectionPairing P) {x y : E}
    (hx : IsNumericallyNef P x) (hy : IsNumericallyNef P y) {t : ℝ} (ht : 0 ≤ t) (v : ι) :
    P.topForm v x + t ^ (P.dim v) * P.topForm v y ≤ P.topForm v (x + t • y) := by
  rw [hP.binomial_add v x y t]
  have hdv : 1 ≤ P.dim v := hP.dim_pos v
  have hmem0 : (0 : ℕ) ∈ Finset.range (P.dim v + 1) := Finset.mem_range.mpr (by omega)
  have hmemd : P.dim v ∈ Finset.range (P.dim v + 1) := Finset.mem_range.mpr (by omega)
  have hne : (0 : ℕ) ≠ P.dim v := by omega
  have hsub : ({0, P.dim v} : Finset ℕ) ⊆ Finset.range (P.dim v + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> assumption
  have hnonneg : ∀ j ∈ Finset.range (P.dim v + 1),
      0 ≤ ((Nat.choose (P.dim v) j : ℕ) : ℝ) * t ^ (P.dim v - j) * P.mixedForm v j x y := by
    intro j hj
    have hjle : j ≤ P.dim v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _))
      (hP.mixedForm_nonneg v x y hx hy j hjle)
  have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ hnonneg j hj
  rw [Finset.sum_pair hne] at hpair
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, hP.mixedForm_zero,
    Nat.choose_self, Nat.sub_self, pow_zero, mul_one, hP.mixedForm_top] at hpair
  linarith

/-- **Nakai–Moishezon Perturbation Theorem**: adding any positive multiple `ε • a` of a
Nakai-positive class `a` to a numerically nef class `x` yields a Nakai-positive class. -/
theorem nakai_positive_add_smul_of_nef {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    {P : CycleIntersectionPairing E ι} (hP : IsNefIntersectionPairing P) {x a : E}
    (hx : IsNumericallyNef P x) (ha : IsNakaiPositive P a) {ε : ℝ} (hε : 0 < ε) :
    IsNakaiPositive P (x + ε • a) := by
  intro v
  have hge := topForm_add_smul_ge_of_nef hP hx ha.isNumericallyNef (le_of_lt hε) v
  have hpos : 0 < ε ^ (P.dim v) * P.topForm v a := mul_pos (pow_pos hε _) (ha v)
  linarith [hx v]

/-- Continuity of the self-intersection form `ε ↦ ((x + ε a)^{\dim v} · v)` as `ε → 0`. -/
theorem tendsto_topForm_add_smul_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    {P : CycleIntersectionPairing E ι} (hP : IsNefIntersectionPairing P) (x a : E) (v : ι) :
    Tendsto (fun ε : ℝ ↦ P.topForm v (x + ε • a)) (𝓝 0) (𝓝 (P.topForm v x)) := by
  have heq : (fun ε : ℝ ↦ P.topForm v (x + ε • a)) =
      fun ε : ℝ ↦ ∑ j ∈ Finset.range (P.dim v + 1),
        ((Nat.choose (P.dim v) j : ℕ) : ℝ) * ε ^ (P.dim v - j) * P.mixedForm v j x a :=
    funext fun ε ↦ hP.binomial_add v x a ε
  rw [heq]
  have hcont : Continuous (fun ε : ℝ ↦ ∑ j ∈ Finset.range (P.dim v + 1),
      ((Nat.choose (P.dim v) j : ℕ) : ℝ) * ε ^ (P.dim v - j) * P.mixedForm v j x a) := by
    fun_prop
  have hval : (∑ j ∈ Finset.range (P.dim v + 1),
      ((Nat.choose (P.dim v) j : ℕ) : ℝ) * (0 : ℝ) ^ (P.dim v - j) * P.mixedForm v j x a) =
      P.topForm v x := by
    rw [Finset.sum_eq_single (P.dim v)]
    · simp [hP.mixedForm_top]
    · intro j hj hne
      have hjlt : j < P.dim v := by
        have := Finset.mem_range.mp hj
        omega
      have hpos : P.dim v - j ≠ 0 := by omega
      rw [zero_pow hpos, mul_zero, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  simpa [hval] using hcont.tendsto 0

/-- **Kleiman–Nakai Limit Characterization of Nefness** (Lazarsfeld, *Positivity I*,
Theorem 1.4.23 / Proposition 1.4.28): in the presence of a Nakai-positive class `a`, a class `x`
is numerically nef if and only if `x + ε • a` is Nakai-positive for every `ε > 0`. -/
theorem isNumericallyNef_iff_forall_pos_nakaiPositive {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} {P : CycleIntersectionPairing E ι} (hP : IsNefIntersectionPairing P)
    {a : E} (ha : IsNakaiPositive P a) (x : E) :
    IsNumericallyNef P x ↔ ∀ ε : ℝ, 0 < ε → IsNakaiPositive P (x + ε • a) := by
  constructor
  · intro hx ε hε
    exact nakai_positive_add_smul_of_nef hP hx ha hε
  · intro hpos v
    have htend : Tendsto (fun n : ℕ ↦ P.topForm v (x + ((1 : ℝ) / ((n : ℝ) + 1)) • a))
        atTop (𝓝 (P.topForm v x)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (tendsto_topForm_add_smul_zero hP x a v).comp h0
    refine ge_of_tendsto' htend fun n ↦ le_of_lt (hpos ((1 : ℝ) / ((n : ℝ) + 1))
      (by positivity) v)

/-- Convex-cone closure of numerically nef classes: sums and nonnegative multiples remain nef. -/
theorem isNumericallyNef_add {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    {P : CycleIntersectionPairing E ι} (hP : IsNefIntersectionPairing P) {x y : E}
    (hx : IsNumericallyNef P x) (hy : IsNumericallyNef P y) :
    IsNumericallyNef P (x + y) := by
  intro v
  have hge := topForm_add_smul_ge_of_nef hP hx hy zero_le_one v
  rw [one_smul, one_pow, one_mul] at hge
  linarith [hx v, hy v]

/-- Positive homogeneity of numerical nefness. -/
theorem isNumericallyNef_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    {P : CycleIntersectionPairing E ι} (hP : IsNefIntersectionPairing P) {x : E}
    (hx : IsNumericallyNef P x) {c : ℝ} (hc : 0 ≤ c) :
    IsNumericallyNef P (c • x) := fun v ↦ by
  rw [hP.homog v x hc]
  exact mul_nonneg (pow_nonneg hc _) (hx v)

/-- **Kleiman–Nakai Interior Criterion and Nef-Perturbation Stability on Real Néron–Severi Spaces**:
when the real numerical pairing is jointly continuous and the Mori cone `moriCone b S` admits a
compact radial cross-section `B`, a class `x` lies in `interior (nefCone b S)` iff it pairs
strictly positively with every nonzero `γ ∈ moriCone b S`; moreover, any such interior class lies
in `nefCone b S` and shifts every nef class `y ∈ nefCone b S` into `interior (nefCone b S)` for
every `ε > 0`. -/
theorem nakai_moishezon_kleiman_interior_iff {L M : Type*} [AddCommGroup L] [AddCommGroup M]
    (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ) {S : Set M}
    [TopologicalSpace (ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient b)]
    [IsTopologicalAddGroup (ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient b)]
    [ContinuousSMul ℝ (ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient b)]
    [TopologicalSpace (ℝ ⊗[ℤ] TauCeti.RightNumericalQuotient b)]
    (hp_cont : Continuous fun q :
        (ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient b) × (ℝ ⊗[ℤ] TauCeti.RightNumericalQuotient b) ↦
        (TauCeti.numericalPairing b).baseChangePairing ℝ q.1 q.2)
    {B : Set (ℝ ⊗[ℤ] TauCeti.RightNumericalQuotient b)} (hB_comp : IsCompact B)
    (hB_sub : ∀ w ∈ B, w ∈ TauCeti.moriCone b S ∧ w ≠ 0)
    (hB_slice : ∀ γ ∈ TauCeti.moriCone b S, γ ≠ 0 → ∃ c : ℝ, 0 < c ∧ c • γ ∈ B)
    (x : ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient b) :
    (x ∈ interior (TauCeti.nefCone b S : Set (ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient b)) ↔
      ∀ γ ∈ TauCeti.moriCone b S, γ ≠ 0 →
        0 < (TauCeti.numericalPairing b).baseChangePairing ℝ x γ) ∧
    (x ∈ interior (TauCeti.nefCone b S : Set (ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient b)) →
      x ∈ TauCeti.nefCone b S ∧
      ∀ y ∈ TauCeti.nefCone b S, ∀ ε : ℝ, 0 < ε →
        y + ε • x ∈
          interior (TauCeti.nefCone b S : Set (ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient b))) := by
  have hiff := TauCeti.mem_interior_nefCone_iff b hp_cont hB_comp hB_sub hB_slice x
  refine ⟨hiff, fun hx ↦ ⟨interior_subset hx, fun y hy ε hε ↦ ?_⟩⟩
  have hεx : ε • x ∈
      interior (TauCeti.nefCone b S : Set (ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient b)) := by
    rw [TauCeti.mem_interior_nefCone_iff b hp_cont hB_comp hB_sub hB_slice]
    intro γ hγ hγ0
    have hpos := hiff.mp hx γ hγ hγ0
    simpa [LinearMap.map_smul, smul_eq_mul] using mul_pos hε hpos
  have hadd :=
    PointedCone.add_mem_interior_of_mem_closure (TauCeti.nefCone b S) hεx (subset_closure hy)
  simpa [add_comm] using hadd

end NakaiMoishezonCriteria

/-! ### Section 5: Concrete Ground Realizations and Sharpness Counterexamples -/

section ConcreteRealizations

universe u

private lemma prod_shift_sub_pow_bound (a : ℕ) :
    ∀ e : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      (∏ j ∈ Finset.range e, ((m * a + 1 + j : ℕ) : ℝ)) - ((m * a : ℕ) : ℝ) ^ e ≤
        C * (m : ℝ) ^ (e - 1) ∧
      ((m * a : ℕ) : ℝ) ^ e ≤ ∏ j ∈ Finset.range e, ((m * a + 1 + j : ℕ) : ℝ) := by
  intro e
  induction e with
  | zero =>
    refine ⟨0, le_rfl, fun m _ ↦ ?_⟩
    simp
  | succ e ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    let C' : ℝ := (a : ℝ) * C + ((e + 1 : ℕ) : ℝ) * ((a + e + 1 : ℕ) : ℝ) ^ e
    have hC'0 : 0 ≤ C' := by positivity
    refine ⟨C', hC'0, fun m hm ↦ ?_⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have ⟨hupper, hlower⟩ := hC m hm
    have hprod_le :
        (∏ j ∈ Finset.range e, ((m * a + 1 + j : ℕ) : ℝ)) ≤
          ((a + e + 1 : ℕ) : ℝ) ^ e * (m : ℝ) ^ e := by
      have hcard : ((a + e + 1 : ℕ) : ℝ) ^ e * (m : ℝ) ^ e =
          ∏ _j ∈ Finset.range e, (((a + e + 1 : ℕ) : ℝ) * (m : ℝ)) := by
        rw [Finset.prod_const, Finset.card_range, mul_pow]
      rw [hcard]
      have hle_fin : ∀ r : ℕ, r ≤ e →
          ∏ j ∈ Finset.range r, ((m * a + 1 + j : ℕ) : ℝ) ≤
            ∏ _j ∈ Finset.range r, (((a + e + 1 : ℕ) : ℝ) * (m : ℝ)) := by
        intro r hr
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          refine mul_le_mul (ihr (by omega)) ?_ (Nat.cast_nonneg _)
            (Finset.prod_nonneg fun _ _ ↦ by positivity)
          have hrR : (r : ℝ) ≤ (e : ℝ) := by exact_mod_cast (show r ≤ e by omega)
          push_cast
          nlinarith
      exact hle_fin e le_rfl
    have hstep_lower :
        ((m * a : ℕ) : ℝ) ^ (e + 1) ≤
          ∏ j ∈ Finset.range (e + 1), ((m * a + 1 + j : ℕ) : ℝ) := by
      rw [Finset.prod_range_succ, pow_succ]
      refine mul_le_mul hlower ?_ (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      exact_mod_cast (show m * a ≤ m * a + 1 + e by omega)
    refine ⟨?_, hstep_lower⟩
    rw [Finset.prod_range_succ, pow_succ]
    have hsplit :
        (∏ j ∈ Finset.range e, ((m * a + 1 + j : ℕ) : ℝ)) * ((m * a + 1 + e : ℕ) : ℝ) -
            ((m * a : ℕ) : ℝ) ^ e * ((m * a : ℕ) : ℝ) =
          ((m * a : ℕ) : ℝ) * ((∏ j ∈ Finset.range e, ((m * a + 1 + j : ℕ) : ℝ)) -
              ((m * a : ℕ) : ℝ) ^ e) +
            ((e + 1 : ℕ) : ℝ) * (∏ j ∈ Finset.range e, ((m * a + 1 + j : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hsplit]
    have h1 :
        ((m * a : ℕ) : ℝ) * ((∏ j ∈ Finset.range e, ((m * a + 1 + j : ℕ) : ℝ)) -
            ((m * a : ℕ) : ℝ) ^ e) ≤ (a : ℝ) * C * (m : ℝ) ^ e := by
      cases e with
      | zero =>
        simp only [Finset.range_zero, Finset.prod_empty, pow_zero, sub_self, mul_zero]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg a) hC0) zero_le_one
      | succ e' =>
        have hmul := mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg (m * a))
        calc
          ((m * a : ℕ) : ℝ) * ((∏ j ∈ Finset.range (e' + 1), ((m * a + 1 + j : ℕ) : ℝ)) -
                ((m * a : ℕ) : ℝ) ^ (e' + 1))
              ≤ ((m * a : ℕ) : ℝ) * (C * (m : ℝ) ^ (e' + 1 - 1)) := hmul
          _ = (a : ℝ) * C * (m : ℝ) ^ (e' + 1) := by
                simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_mul]; ring
    have h2 :
        ((e + 1 : ℕ) : ℝ) * (∏ j ∈ Finset.range e, ((m * a + 1 + j : ℕ) : ℝ)) ≤
          ((e + 1 : ℕ) : ℝ) * ((a + e + 1 : ℕ) : ℝ) ^ e * (m : ℝ) ^ e := by
      calc
        ((e + 1 : ℕ) : ℝ) * (∏ j ∈ Finset.range e, ((m * a + 1 + j : ℕ) : ℝ))
            ≤ ((e + 1 : ℕ) : ℝ) * (((a + e + 1 : ℕ) : ℝ) ^ e * (m : ℝ) ^ e) :=
              mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
        _ = ((e + 1 : ℕ) : ℝ) * ((a + e + 1 : ℕ) : ℝ) ^ e * (m : ℝ) ^ e := by ring
    simp only [Nat.add_sub_cancel, C']
    linarith

/-- Every nonnegative twisting sheaf `O_{ℙ^d}(a)` (`a : ℕ`, `d ≥ 1`) on `ℙ^d_k` satisfies
`IsNefCohomologyAsymptotic k d` with top self-intersection `(a : ℝ) ^ d`. -/
theorem isNefCohomologyAsymptotic_projTwistingClass (k : Type u) [Field k] {M : Type u}
    [AddCommMonoid M] [Module k M] {κ : Type*} [Fintype κ] (b : Module.Basis κ k M)
    {d : ℕ} (hd : 1 ≤ d) (hκ : Fintype.card κ = d + 1) (a : ℕ) :
    IsNefCohomologyAsymptotic k d (LineBundleClass.projTwistingClass k M (a : ℤ))
      ((a : ℝ) ^ d) := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨C, hC0, hC⟩ := prod_shift_sub_pow_bound a d
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  refine isNefCohomologyAsymptotic_of_vanishing_higher
    (fun m _ q _ ↦ LineBundleClass.projTwistingClass_pow k M (a : ℤ) m ▸
      LineBundleClass.finiteCohomology_projTwistingClass k b hd hκ ((m : ℤ) * (a : ℤ)) q)
    (fun m _ q hq1 _ ↦ ?_)
    ⟨C / (d.factorial : ℝ), div_nonneg hC0 (le_of_lt hfac_pos), fun m hm ↦ ?_⟩
  · have hmn : -(Fintype.card κ : ℤ) < (m : ℤ) * (a : ℤ) := by
      have : (0 : ℤ) ≤ (m : ℤ) * (a : ℤ) := mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg a)
      omega
    have := b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt hmn (by omega : 0 < q)
    rw [LineBundleClass.projTwistingClass_pow, LineBundleClass.projTwistingClass_def,
      LineBundleClass.cohomologyFinrank_mk]
    exact Module.finrank_zero_of_subsingleton
  · rw [LineBundleClass.projTwistingClass_pow,
      show (m : ℤ) * (a : ℤ) = ((m * a : ℕ) : ℤ) by push_cast; rfl,
      LineBundleClass.projTwistingClass_def, LineBundleClass.cohomologyFinrank_mk]
    have hrk := TauCeti.SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf (m * a) b
    rw [hκ] at hrk
    change |(Module.finrank k (Scheme.Modules.Cohomology
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M)
          ((m * a : ℕ) : ℤ)) 0) : ℝ) -
        (a : ℝ) ^ d / (d.factorial : ℝ) * (m : ℝ) ^ d| ≤
      C / (d.factorial : ℝ) * (m : ℝ) ^ (d - 1)
    rw [hrk]
    have hnum_nat : (d + 1).multichoose (m * a) * d.factorial =
        ∏ j ∈ Finset.range d, (m * a + 1 + j) := by
      rw [Nat.multichoose_eq, mul_comm,
        show d + 1 + m * a - 1 = m * a + 1 + d - 1 by omega,
        ← Nat.choose_symm_of_eq_add (by omega : m * a + 1 + d - 1 = d + m * a),
        ← Nat.ascFactorial_eq_factorial_mul_choose', Nat.ascFactorial_eq_prod_range]
    have hnum : (((d + 1).multichoose (m * a) : ℝ)) * (d.factorial : ℝ) =
        ∏ j ∈ Finset.range d, ((m * a + 1 + j : ℕ) : ℝ) := by
      exact_mod_cast hnum_nat
    have ⟨hup, hlo⟩ := hC m hm
    have hpow_eq : ((m * a : ℕ) : ℝ) ^ d = (a : ℝ) ^ d * (m : ℝ) ^ d := by
      rw [Nat.cast_mul, mul_pow, mul_comm]
    have hrew :
        (((d + 1).multichoose (m * a) : ℝ)) - (a : ℝ) ^ d / (d.factorial : ℝ) * (m : ℝ) ^ d =
          ((∏ j ∈ Finset.range d, ((m * a + 1 + j : ℕ) : ℝ)) - ((m * a : ℕ) : ℝ) ^ d) /
            (d.factorial : ℝ) := by
      rw [hpow_eq, ← hnum]
      field_simp [ne_of_gt hfac_pos]
    rw [hrew, abs_div, abs_of_pos hfac_pos, abs_of_nonneg (sub_nonneg.mpr hlo), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hup (le_of_lt hfac_pos)

/-- Volume evaluation on `ℙ^d_k` deduced directly from `volume_eq_topIntersection_of_nef`:
`vol_{k,d}(ℙ^d_k, O(a)) = a ^ d` for every `a : ℕ` and `d ≥ 1`. -/
theorem volume_projTwistingClass_eq_topIntersection (k : Type u) [Field k] {M : Type u}
    [AddCommMonoid M] [Module k M] {κ : Type*} [Fintype κ] (b : Module.Basis κ k M)
    {d : ℕ} (hd : 1 ≤ d) (hκ : Fintype.card κ = d + 1) (a : ℕ) :
    volume k d (LineBundleClass.projTwistingClass k M (a : ℤ)) = (a : ℝ) ^ d :=
  volume_eq_topIntersection_of_nef hd (isNefCohomologyAsymptotic_projTwistingClass k b hd hκ a)

/-- Concrete evaluation on `ℙ²_ℚ`: `vol_{ℚ,2}(ℙ²_ℚ, O(2)) = 4`. -/
theorem volume_projPlane_two_rat :
    volume ℚ 2 (LineBundleClass.projTwistingClass ℚ (Fin 3 → ℚ) 2) = 4 := by
  have h := volume_projTwistingClass_eq_topIntersection ℚ (Pi.basisFun ℚ (Fin 3))
    (d := 2) (by omega) (by simp) 2
  norm_num at h
  exact h

/-- Drop-one sharpness: the trivial nef bundle `O_{ℙ²}(0)` has top self-intersection `0` and is
NOT big, showing strict positivity `(L^d) > 0` cannot be weakened to `≥ 0`. -/
theorem not_isBig_projPlane_trivial_rat :
    ¬ IsBig ℚ 2 (LineBundleClass.projTwistingClass ℚ (Fin 3 → ℚ) 0) := by
  have hnef : IsNefCohomologyAsymptotic ℚ 2
      (LineBundleClass.projTwistingClass ℚ (Fin 3 → ℚ) 0) 0 := by
    simpa using isNefCohomologyAsymptotic_projTwistingClass ℚ (Pi.basisFun ℚ (Fin 3))
      (d := 2) (by omega) (by simp) 0
  rw [isBig_iff_topIntersection_pos_of_nef (by omega) hnef]
  norm_num

/-- Drop-one sharpness: the anti-ample bundle `O_{ℙ¹}(-1)` on `ℙ¹_ℚ` fails
`IsNefCohomologyAsymptotic ℚ 1` for every `topInt : ℝ` because `h¹(ℙ¹_ℚ, O(-m)) = m - 1` is
unbounded (whereas `O_{ℙ¹}(1)` satisfies it at `topInt = 1`), showing higher-cohomology bounds
cannot be dropped. -/
theorem not_isNefCohomologyAsymptotic_projLine_neg_one_rat :
    ∀ topInt : ℝ, ¬ IsNefCohomologyAsymptotic ℚ 1
      (LineBundleClass.projTwistingClass ℚ (Fin 2 → ℚ) (-1)) topInt := by
  intro topInt ⟨_, _, hhigh⟩
  obtain ⟨C₁, _, hC₁⟩ := hhigh 1 le_rfl le_rfl
  set m : ℕ := Nat.ceil (max C₁ 0) + 2 with hm_def
  have hbound := hC₁ m (by omega)
  simp only [Nat.sub_self, pow_zero, mul_one] at hbound
  have hfin : cohomologyFinrank ℚ 1
      ((LineBundleClass.projTwistingClass ℚ (Fin 2 → ℚ) (-1)) ^ m) = m - 1 := by
    rw [LineBundleClass.projTwistingClass_pow, show (m : ℤ) * (-1) = -(m : ℤ) by ring,
      LineBundleClass.projTwistingClass_def, LineBundleClass.cohomologyFinrank_mk,
      (Pi.basisFun ℚ (Fin 2)).finrank_cohomology_top_twistingSheaf (-(m : ℤ)) (n := 0) (by simp)]
    let e : Fin (m - 1) ≃ TauCeti.SymmetricAlgebra.negativeExponents (Fin 2) (-(m : ℤ)) :=
      { toFun := fun j ↦ ⟨![-((j.1 + 1 : ℕ) : ℤ), -((m - 1 - j.1 : ℕ) : ℤ)],
          TauCeti.SymmetricAlgebra.mem_negativeExponents.mpr
            ⟨by rw [Fin.sum_univ_two]; simp; omega,
             fun i ↦ by fin_cases i <;> (dsimp; omega)⟩⟩
        invFun := fun f ↦ ⟨(-(f.1 0) - 1).toNat, by
          have ⟨hs, hn⟩ := TauCeti.SymmetricAlgebra.mem_negativeExponents.mp f.2
          rw [Fin.sum_univ_two] at hs; have := hn 0; have := hn 1; omega⟩
        left_inv := fun j ↦ Fin.ext (by dsimp; omega)
        right_inv := fun f ↦ Subtype.ext <| funext fun i ↦ by
          have ⟨hs, hn⟩ := TauCeti.SymmetricAlgebra.mem_negativeExponents.mp f.2
          rw [Fin.sum_univ_two] at hs; have := hn 0; have := hn 1
          fin_cases i <;> dsimp <;> omega }
    rw [← Nat.card_congr e, Nat.card_fin]
  rw [hfin] at hbound
  have hceil : C₁ ≤ (Nat.ceil (max C₁ 0) : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
  have hmR : ((m - 1 : ℕ) : ℝ) = (Nat.ceil (max C₁ 0) : ℝ) + 1 := by rw [hm_def]; push_cast; ring
  linarith

/-- Concrete arithmetic surface realization: `projProductWeilRing` modeling `O(1, 1)` on
`ℙ¹_ℤ × ℙ¹_ℤ` satisfies `IsNefRankAsymptotic` in dimension `d = 2` with top self-intersection
`(L^2) = 2`. -/
theorem projProductWeilRing_isNefRankAsymptotic :
    IsNefRankAsymptotic 2 projProductWeilRing 2 := by
  refine ⟨3, by norm_num, fun m hm ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  simp only [projProductWeilRing_rank, Nat.factorial, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  norm_num
  have hrew : ((m : ℝ) + 1) * ((m : ℝ) + 1) - (m : ℝ) ^ 2 = 2 * (m : ℝ) + 1 := by ring
  rw [hrew, abs_of_nonneg (by linarith)]
  linarith

/-- Geometric volume of `projProductWeilRing` deduced from `IsNefRankAsymptotic`:
`geomVol 2 projProductWeilRing = 2`. -/
theorem projProductWeilRing_geomVol_eq_two :
    geomVol 2 projProductWeilRing = 2 :=
  geomVol_eq_topIntersection_of_isNefRankAsymptotic (by omega)
    projProductWeilRing_isNefRankAsymptotic

/-- Concrete Nakai–Kleiman cycle intersection pairing on `NS(ℙ¹ × ℙ¹)_ℝ ≃ ℝ × ℝ`, indexed by
`Option Bool` (`none` = surface `X`, `some false` = fiber `F₁`, `some true` = fiber `F₂`). -/
def prodSurfacePairing : CycleIntersectionPairing (ℝ × ℝ) (Option Bool) where
  dim v := match v with | none => 2 | some _ => 1
  topDeg := 2
  topForm v x := match v with
    | none => 2 * x.1 * x.2
    | some false => x.2
    | some true => x.1
  mixedForm v j x y := match v with
    | none => match j with
      | 0 => 2 * y.1 * y.2
      | 1 => x.1 * y.2 + x.2 * y.1
      | _ => 2 * x.1 * x.2
    | some false => match j with
      | 0 => y.2
      | _ => x.2
    | some true => match j with
      | 0 => y.1
      | _ => x.1

/-- Ambient dimension of `prodSurfacePairing` is `2`. -/
@[simp]
theorem prodSurfacePairing_topDeg : prodSurfacePairing.topDeg = 2 := by rfl

/-- Dimension of the surface cycle in `prodSurfacePairing` is `2`. -/
@[simp]
theorem prodSurfacePairing_dim_none : prodSurfacePairing.dim none = 2 := by rfl

/-- Dimension of each fiber curve in `prodSurfacePairing` is `1`. -/
@[simp]
theorem prodSurfacePairing_dim_some (b : Bool) : prodSurfacePairing.dim (some b) = 1 := by rfl

/-- Top self-intersection formula on `ℙ¹ × ℙ¹`: `((a, b)^2) = 2 a b`. -/
@[simp]
theorem prodSurfacePairing_topForm_none (x : ℝ × ℝ) :
    prodSurfacePairing.topForm none x = 2 * x.1 * x.2 := by rfl

/-- Intersection with the first fiber `F₁`: `((a, b) · F₁) = b`. -/
@[simp]
theorem prodSurfacePairing_topForm_false (x : ℝ × ℝ) :
    prodSurfacePairing.topForm (some false) x = x.2 := by rfl

/-- Intersection with the second fiber `F₂`: `((a, b) · F₂) = a`. -/
@[simp]
theorem prodSurfacePairing_topForm_true (x : ℝ × ℝ) :
    prodSurfacePairing.topForm (some true) x = x.1 := by rfl

/-- Mixed intersection bilinear form on `ℙ¹ × ℙ¹`: `((a, b) · (c, d)) = a d + b c`. -/
@[simp]
theorem prodSurfacePairing_mixedForm_none_one (x y : ℝ × ℝ) :
    prodSurfacePairing.mixedForm none 1 x y = x.1 * y.2 + x.2 * y.1 := by rfl

/-- `prodSurfacePairing` satisfies all Nakai–Kleiman cycle intersection axioms. -/
theorem isNefIntersectionPairing_prodSurfacePairing :
    IsNefIntersectionPairing prodSurfacePairing where
  topDeg_pos := by change 1 ≤ 2; omega
  dim_pos v := by cases v <;> simp [prodSurfacePairing]
  dim_le v := by cases v <;> simp [prodSurfacePairing]
  binomial_add v x y t := by
    cases v with
    | none =>
      simp only [prodSurfacePairing, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      norm_num
      ring
    | some b =>
      cases b <;>
      · simp only [prodSurfacePairing, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        norm_num
        ring
  mixedForm_top v x y := by
    cases v with
    | none => rfl
    | some b => cases b <;> rfl
  mixedForm_zero v x y := by
    cases v with
    | none => rfl
    | some b => cases b <;> rfl
  mixedForm_nonneg v x y hx hy j hj := by
    have hx1 : 0 ≤ x.1 := hx (some true)
    have hx2 : 0 ≤ x.2 := hx (some false)
    have hy1 : 0 ≤ y.1 := hy (some true)
    have hy2 : 0 ≤ y.2 := hy (some false)
    cases v with
    | none =>
      have hj2 : j ≤ 2 := hj
      match j with
      | 0 => change 0 ≤ 2 * y.1 * y.2; positivity
      | 1 => change 0 ≤ x.1 * y.2 + x.2 * y.1; positivity
      | _ + 2 => change 0 ≤ 2 * x.1 * x.2; positivity
    | some b =>
      cases b with
      | false =>
        match j with
        | 0 => exact hy2
        | _ + 1 => exact hx2
      | true =>
        match j with
        | 0 => exact hy1
        | _ + 1 => exact hx1
  homog v x {c} _ := by
    cases v with
    | none =>
      simp only [prodSurfacePairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    | some b =>
      cases b <;>
      · simp only [prodSurfacePairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, pow_one]

/-- Nakai positivity on `ℙ¹ × ℙ¹` is equivalent to `0 < x.1 ∧ 0 < x.2`. -/
theorem isNakaiPositive_prodSurfacePairing_iff (x : ℝ × ℝ) :
    IsNakaiPositive prodSurfacePairing x ↔ 0 < x.1 ∧ 0 < x.2 := by
  constructor
  · intro h
    exact ⟨h (some true), h (some false)⟩
  · rintro ⟨h1, h2⟩ v
    cases v with
    | none => simp only [prodSurfacePairing_topForm_none]; positivity
    | some b => cases b <;> simpa

/-- Numerical nefness on `ℙ¹ × ℙ¹` is equivalent to `0 ≤ x.1 ∧ 0 ≤ x.2`. -/
theorem isNumericallyNef_prodSurfacePairing_iff (x : ℝ × ℝ) :
    IsNumericallyNef prodSurfacePairing x ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 := by
  constructor
  · intro h
    exact ⟨h (some true), h (some false)⟩
  · rintro ⟨h1, h2⟩ v
    cases v with
    | none => simp only [prodSurfacePairing_topForm_none]; positivity
    | some b => cases b <;> simpa

/-- Sharpness of Nakai positivity vs nefness on `ℙ¹ × ℙ¹`: the fiber class `(1, 0)` is numerically
nef, yet fails Nakai positivity because its top self-intersection vanishes; adding any `ε > 0`
multiple of `(1, 1)` immediately restores Nakai positivity. -/
theorem prodSurface_fiber_nef_not_nakaiPositive :
    IsNumericallyNef prodSurfacePairing (1, 0) ∧
      ¬ IsNakaiPositive prodSurfacePairing (1, 0) ∧
      ∀ ε : ℝ, 0 < ε → IsNakaiPositive prodSurfacePairing ((1, 0) + ε • (1, 1)) := by
  have hnef : IsNumericallyNef prodSurfacePairing (1, 0) :=
    (isNumericallyNef_prodSurfacePairing_iff (1, 0)).mpr ⟨by norm_num, le_rfl⟩
  have hnot : ¬ IsNakaiPositive prodSurfacePairing (1, 0) := by
    rw [isNakaiPositive_prodSurfacePairing_iff]
    norm_num
  have hamp : IsNakaiPositive prodSurfacePairing (1, 1) :=
    (isNakaiPositive_prodSurfacePairing_iff (1, 1)).mpr ⟨by norm_num, by norm_num⟩
  exact ⟨hnef, hnot, fun ε hε ↦
    nakai_positive_add_smul_of_nef isNefIntersectionPairing_prodSurfacePairing hnef hamp hε⟩

/-- Concrete evaluation of Siu's numerical inequality `(F^2) > 2 (F · G)` on `ℙ¹ × ℙ¹`:
for `F = (3, 3)` and `G = (1, 1)`, `(F^2) - 2 (F · G) = 18 - 12 = 6 > 0` yields
`((F - G)^2) = ((2, 2)^2) = 8 ≥ 6`, whereas for `F = (1, 1)` and `G = (1, 1)`,
`(F^2) - 2 (F · G) = 2 - 4 = -2` and `((F - G)^2) = 0`. -/
theorem prodSurface_siu_threshold_evaluation :
    prodSurfacePairing.topForm none (3, 3) -
        2 * prodSurfacePairing.mixedForm none 1 (3, 3) (1, 1) = 6 ∧
      prodSurfacePairing.topForm none ((3, 3) - (1, 1)) = 8 ∧
      prodSurfacePairing.topForm none (1, 1) -
        2 * prodSurfacePairing.mixedForm none 1 (1, 1) (1, 1) = -2 ∧
      prodSurfacePairing.topForm none ((1, 1) - (1, 1)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [prodSurfacePairing] <;> norm_num

end ConcreteRealizations

end PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume
