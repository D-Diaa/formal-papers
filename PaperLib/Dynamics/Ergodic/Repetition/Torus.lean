module

public import PaperLib.Dynamics.Ergodic.Repetition.Basic
public import PaperLib.Dynamics.NilfactorGowers.Nilmanifold
public import PaperLib.Dynamics.Torus.SkewShift
public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable

import PaperLib.Dynamics.NilfactorGowers.SkewProduct
import PaperLib.Dynamics.Torus.KroneckerApprox
import PaperLib.NumberTheory.DiophantineApproximation.Metric.DenseScaleSieve
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Repetition Properties of Torus Translations and Two-Torus Skew Shifts

This module establishes the global, metric, and topological repetition properties of irrational
translations on `UnitAddTorus` and of the two-torus skew-shift homeomorphism
`T_α(ω₁, ω₂) = (ω₁ + [2α], ω₂ + ω₁)`, following Boshernitzan--Damanik (2008):

1. **Ergodic torus translations (`UnitAddTorus`)**: isometric right translations
   (`PaperLib.UnitAddTorus.isometry_addRight`) and global/metric/topological repetition under
   modulo-`ℤ` non-resonance and `ℚ`-linear independence of `Fin.cons (1 : ℝ) θ`
   (`PaperLib.UnitAddTorus.hasGlobalRepetition_add_torusMk_of_isNonResonantModZ`,
   `PaperLib.UnitAddTorus.hasGlobalRepetition_add_torusMk_of_linearIndependent`,
   `PaperLib.UnitAddTorus.hasTopologicalRepetition_add_torusMk_of_linearIndependent`).
2. **Badly approximable numbers on `ℝ` and `UnitAddCircle`**: characterization of
   `TauCeti.BadlyApproximable` and `TauCeti.markovConstant` via `UnitAddCircle` norms
   (`PaperLib.Dynamics.markovConstant_eq_liminf_norm_unitAddCircle`,
   `PaperLib.Dynamics.badlyApproximable_iff_liminf_norm_unitAddCircle_pos`,
   `PaperLib.Dynamics.badlyApproximable_norm_unitAddCircle_tfae`,
   `PaperLib.Dynamics.not_badlyApproximable_iff_exists_seq`) and full-measure vanishing on `ℝ` and
   `UnitAddCircle` (`PaperLib.Dynamics.volume_badlyApproximable_eq_zero`,
   `PaperLib.Dynamics.haarAddCircle_badlyApproximable_eq_zero`,
   `PaperLib.Dynamics.ae_not_badlyApproximable_unitAddCircle`).
3. **Two-torus skew shift (`PaperLib.Dynamics.torusTwoSkewShift`)**: definition on
   `UnitAddCircle × UnitAddCircle`, topological conjugacy with `UnitAddTorus.skewShift 2`,
   explicit integer-power orbit formula (`PaperLib.Dynamics.torusTwoSkewShift_zpow_apply`),
   ergodicity for irrational `α` (`PaperLib.Dynamics.ergodic_torusTwoSkewShift`), the four-way
   equivalence (`List.TFAE`) between `¬ TauCeti.BadlyApproximable α`, `GRP`, `MRP`, and `TRP`
   (`PaperLib.Dynamics.torusTwoSkewShift_repetition_tfae`), and concrete positive and negative
   witnesses at `√2` and Liouville's constant `liouvilleNumber 2`.

## Main definitions

- `PaperLib.Dynamics.torusTwoSkewShift`.

## Main results

- `PaperLib.UnitAddTorus.isometry_addRight`,
  `PaperLib.UnitAddTorus.hasGlobalRepetition_add_torusMk_of_isNonResonantModZ`,
  `PaperLib.UnitAddTorus.hasTopologicalRepetition_add_torusMk_of_isNonResonantModZ`,
  `PaperLib.UnitAddTorus.hasGlobalRepetition_add_torusMk_of_linearIndependent`,
  `PaperLib.UnitAddTorus.hasTopologicalRepetition_add_torusMk_of_linearIndependent`,
  `PaperLib.UnitAddTorus.hasMetricRepetition_add_torusMk_of_linearIndependent`.
- `PaperLib.Dynamics.markovConstant_eq_liminf_norm_unitAddCircle`,
  `PaperLib.Dynamics.badlyApproximable_iff_liminf_norm_unitAddCircle_pos`,
  `PaperLib.Dynamics.badlyApproximable_iff_forall_norm_unitAddCircle`,
  `PaperLib.Dynamics.badlyApproximable_iff_eventually_norm_unitAddCircle`,
  `PaperLib.Dynamics.badlyApproximable_norm_unitAddCircle_tfae`,
  `PaperLib.Dynamics.not_badlyApproximable_iff_exists_seq`,
  `PaperLib.Dynamics.ae_not_badlyApproximable`,
  `PaperLib.Dynamics.volume_badlyApproximable_eq_zero`,
  `PaperLib.Dynamics.haarAddCircle_badlyApproximable_eq_zero`,
  `PaperLib.Dynamics.ae_not_badlyApproximable_unitAddCircle`.
- `PaperLib.Dynamics.torusTwoSkewShift_iterate_apply`,
  `PaperLib.Dynamics.torusTwoSkewShift_zpow_apply`,
  `PaperLib.Dynamics.semiconj_finTwoArrow_skewShift_torusTwoSkewShift`,
  `PaperLib.Dynamics.finTwoArrow_skewShiftZPow_eq_torusTwoSkewShift_zpow`,
  `PaperLib.Dynamics.measurePreserving_torusTwoSkewShift`,
  `PaperLib.Dynamics.ergodic_torusTwoSkewShift`,
  `PaperLib.Dynamics.hasGlobalRepetition_torusTwoSkewShift_of_not_badlyApproximable`,
  `PaperLib.Dynamics.pointwiseRepetitionSet_torusTwoSkewShift_eq_empty_of_badlyApproximable`,
  `PaperLib.Dynamics.torusTwoSkewShift_repetition_tfae`,
  `PaperLib.Dynamics.skewShift_two_repetition_tfae`.
- `PaperLib.Dynamics.hasGlobalRepetition_add_sqrt_two_fin_one`,
  `PaperLib.Dynamics.hasTopologicalRepetition_add_sqrt_two_fin_one`,
  `PaperLib.Dynamics.pointwiseRepetitionSet_torusTwoSkewShift_sqrt_two`,
  `PaperLib.Dynamics.not_hasTopologicalRepetition_torusTwoSkewShift_sqrt_two`,
  `PaperLib.Dynamics.not_hasMetricRepetition_torusTwoSkewShift_sqrt_two`,
  `PaperLib.Dynamics.not_hasGlobalRepetition_torusTwoSkewShift_sqrt_two`,
  `PaperLib.Dynamics.ergodic_torusTwoSkewShift_liouvilleNumber_two`,
  `PaperLib.Dynamics.hasGlobalRepetition_torusTwoSkewShift_liouvilleNumber_two`,
  `PaperLib.Dynamics.hasMetricRepetition_torusTwoSkewShift_liouvilleNumber_two`,
  `PaperLib.Dynamics.hasTopologicalRepetition_torusTwoSkewShift_liouvilleNumber_two`.

## References

- Michael D. Boshernitzan and David Damanik, *Generic Continuous Spectrum for Ergodic Schrödinger
  Operators*, Comm. Math. Phys. (2008), DOI `10.1007/s00220-008-0537-y`.
- Harry Furstenberg, *Strict Ergodicity and Transformation of the Torus*, Amer. J. Math. (1961),
  DOI `10.2307/2372899`.
- David Damanik and Jake Fillman, *One-Dimensional Ergodic Schrödinger Operators*, Graduate Studies
  in Mathematics **221**, Amer. Math. Soc., Providence, RI (2022), ISBN `978-1-4704-6540-7`,
  DOI `10.1090/gsm/221`.
- Peter Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics **79**,
  Springer-Verlag, New York (1982), ISBN `978-0-387-95152-2`,
  DOI `10.1007/978-1-4612-5775-2`.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### 1. Ergodic Torus Translations on `UnitAddTorus` -/

namespace PaperLib.UnitAddTorus

private lemma iterate_addRight {G : Type*} [AddCommGroup G] (α : G) (n : ℕ) (ω : G) :
    (fun x : G ↦ x + α)^[n] ω = ω + n • α := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, succ_nsmul]
    abel

/-- Right translation `ω ↦ ω + α` on `UnitAddTorus ι` over a finite index type `ι` is an
isometry. -/
theorem isometry_addRight {ι : Type*} [Fintype ι] (α : _root_.UnitAddTorus ι) :
    Isometry (fun ω : _root_.UnitAddTorus ι ↦ ω + α) :=
  Isometry.of_dist_eq fun ω₁ ω₂ ↦ dist_add_right ω₁ ω₂ α

/-- If `θ : ι → ℝ` over a finite index type `ι` is non-resonant modulo `ℤ^ι`, then the torus
translation `ω ↦ ω + torusMk θ` satisfies `PaperLib.Dynamics.HasGlobalRepetition`. -/
theorem hasGlobalRepetition_add_torusMk_of_isNonResonantModZ {ι : Type*} [Fintype ι] {θ : ι → ℝ}
    (hθ : _root_.UnitAddTorus.IsNonResonantModZ θ) :
    PaperLib.Dynamics.HasGlobalRepetition
      (fun ω : _root_.UnitAddTorus ι ↦ ω + _root_.UnitAddTorus.torusMk θ) := by
  refine PaperLib.Dynamics.hasGlobalRepetition_of_isMinimal_of_isometry
    (isometry_addRight (_root_.UnitAddTorus.torusMk θ)) fun ω ↦ ?_
  simpa only [iterate_addRight] using
    _root_.UnitAddTorus.denseRange_add_nsmul_torusMk_of_isNonResonantModZ hθ ω

/-- If `θ : ι → ℝ` over a finite index type `ι` is non-resonant modulo `ℤ^ι`, then the torus
translation `ω ↦ ω + torusMk θ` satisfies `PaperLib.Dynamics.HasTopologicalRepetition`. -/
theorem hasTopologicalRepetition_add_torusMk_of_isNonResonantModZ {ι : Type*} [Fintype ι]
    {θ : ι → ℝ} (hθ : _root_.UnitAddTorus.IsNonResonantModZ θ) :
    PaperLib.Dynamics.HasTopologicalRepetition
      (fun ω : _root_.UnitAddTorus ι ↦ ω + _root_.UnitAddTorus.torusMk θ) :=
  (hasGlobalRepetition_add_torusMk_of_isNonResonantModZ hθ).hasTopologicalRepetition

/-- If `θ : Fin d → ℝ` has `Fin.cons (1 : ℝ) θ` linearly independent over `ℚ`, then the torus
translation `ω ↦ ω + torusMk θ` on `UnitAddTorus (Fin d)` satisfies
`PaperLib.Dynamics.HasGlobalRepetition`. -/
theorem hasGlobalRepetition_add_torusMk_of_linearIndependent {d : ℕ} {θ : Fin d → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) :
    PaperLib.Dynamics.HasGlobalRepetition
      (fun ω : _root_.UnitAddTorus (Fin d) ↦ ω + _root_.UnitAddTorus.torusMk θ) :=
  hasGlobalRepetition_add_torusMk_of_isNonResonantModZ
    (_root_.UnitAddTorus.isNonResonantModZ_of_linearIndependent_cons_one hθ)

/-- If `θ : Fin d → ℝ` has `Fin.cons (1 : ℝ) θ` linearly independent over `ℚ`, then the torus
translation `ω ↦ ω + torusMk θ` on `UnitAddTorus (Fin d)` satisfies
`PaperLib.Dynamics.HasTopologicalRepetition`. -/
theorem hasTopologicalRepetition_add_torusMk_of_linearIndependent {d : ℕ} {θ : Fin d → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) :
    PaperLib.Dynamics.HasTopologicalRepetition
      (fun ω : _root_.UnitAddTorus (Fin d) ↦ ω + _root_.UnitAddTorus.torusMk θ) :=
  (hasGlobalRepetition_add_torusMk_of_linearIndependent hθ).hasTopologicalRepetition

/-- If `θ : Fin d → ℝ` has `Fin.cons (1 : ℝ) θ` linearly independent over `ℚ`, then the torus
translation `ω ↦ ω + torusMk θ` on `UnitAddTorus (Fin d)` satisfies
`PaperLib.Dynamics.HasMetricRepetition` with respect to Haar probability measure `volume`. -/
theorem hasMetricRepetition_add_torusMk_of_linearIndependent {d : ℕ} {θ : Fin d → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) :
    PaperLib.Dynamics.HasMetricRepetition
      (fun ω : _root_.UnitAddTorus (Fin d) ↦ ω + _root_.UnitAddTorus.torusMk θ)
      (volume : Measure (_root_.UnitAddTorus (Fin d))) :=
  (hasGlobalRepetition_add_torusMk_of_linearIndependent hθ).hasMetricRepetition

end PaperLib.UnitAddTorus

/-! ### 2. Badly Approximable Numbers via `UnitAddCircle` Norm and Measure Zero -/

namespace PaperLib.Dynamics

open TauCeti

private lemma distInt_eq_norm_coe_unitAddCircle (t : ℝ) :
    Real.distInt t = ‖(t : UnitAddCircle)‖ := by
  rw [Real.distInt_def, UnitAddCircle.norm_eq]

/-- Explicit lower-boundedness guard for `q ↦ (q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖` along
`Filter.atTop`. -/
theorem isBoundedUnder_ge_mul_norm_unitAddCircle (α : ℝ) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun q : ℕ ↦ (q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖) :=
  isBoundedUnder_of ⟨0, fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)⟩

/-- Explicit coboundedness guard for `q ↦ (q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖` along
`Filter.atTop`. -/
theorem isCoboundedUnder_ge_mul_norm_unitAddCircle (α : ℝ) :
    IsCoboundedUnder (· ≥ ·) atTop
      (fun q : ℕ ↦ (q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖) := by
  have hfreq : ∃ᶠ q : ℕ in atTop, (q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖ ≤ 1 := by
    rw [frequently_atTop]
    intro N
    obtain ⟨m, hmN, hm_le⟩ := frequently_atTop.mp (frequently_markovSeq_le_one α) N
    refine ⟨m + 1, by omega, ?_⟩
    rwa [← distInt_eq_norm_coe_unitAddCircle]
  exact IsCoboundedUnder.of_frequently_le hfreq

/-- The Markov--Lagrange constant `TauCeti.markovConstant α` equals
`liminf (fun q : ℕ ↦ (q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖) atTop`. -/
theorem markovConstant_eq_liminf_norm_unitAddCircle (α : ℝ) :
    markovConstant α =
      liminf (fun q : ℕ ↦ (q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖) atTop := by
  rw [markovConstant_def]
  have hfun :
      (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * Real.distInt ((m + 1 : ℕ) * α)) =
        fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ‖(((m + 1 : ℕ) : ℝ) * α : UnitAddCircle)‖ := by
    ext m
    rw [distInt_eq_norm_coe_unitAddCircle]
  rw [hfun]
  exact Filter.liminf_nat_add (fun q : ℕ ↦ (q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖) 1

/-- Characterization of `TauCeti.BadlyApproximable α` by positivity of
`liminf (fun q : ℕ ↦ (q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖) atTop`. -/
theorem badlyApproximable_iff_liminf_norm_unitAddCircle_pos {α : ℝ} :
    BadlyApproximable α ↔
      0 < liminf (fun q : ℕ ↦ (q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖) atTop := by
  rw [badlyApproximable_iff_markovConstant_pos, markovConstant_eq_liminf_norm_unitAddCircle]

/-- Characterization of `TauCeti.BadlyApproximable α` by a uniform positive lower bound on
`(q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖` for all `q > 0`. -/
theorem badlyApproximable_iff_forall_norm_unitAddCircle {α : ℝ} :
    BadlyApproximable α ↔
      ∃ c > (0 : ℝ), ∀ q : ℕ, 0 < q → c ≤ (q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖ := by
  simp_rw [badlyApproximable_iff, UnitAddCircle.norm_eq]

/-- Characterization of `TauCeti.BadlyApproximable α` by an eventual positive lower bound on
`(q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖` along `Filter.atTop`. -/
theorem badlyApproximable_iff_eventually_norm_unitAddCircle {α : ℝ} :
    BadlyApproximable α ↔
      ∃ c > (0 : ℝ), ∀ᶠ q : ℕ in atTop, c ≤ (q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖ := by
  constructor
  · intro h
    obtain ⟨c, hc, hq⟩ := badlyApproximable_iff_forall_norm_unitAddCircle.mp h
    exact ⟨c, hc, eventually_atTop.mpr ⟨1, fun q hq1 ↦ hq q hq1⟩⟩
  · rintro ⟨c, hc, hev⟩
    rw [badlyApproximable_iff_liminf_norm_unitAddCircle_pos]
    exact hc.trans_le (le_liminf_of_le (isCoboundedUnder_ge_mul_norm_unitAddCircle α) hev)

/-- Five-way equivalence (`List.TFAE`) characterizing `TauCeti.BadlyApproximable α` via
`TauCeti.markovConstant α` and `UnitAddCircle` norms. -/
theorem badlyApproximable_norm_unitAddCircle_tfae (α : ℝ) :
    List.TFAE
      [BadlyApproximable α,
       0 < markovConstant α,
       0 < liminf (fun q : ℕ ↦ (q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖) atTop,
       ∃ c > (0 : ℝ), ∀ q : ℕ, 0 < q → c ≤ (q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖,
       ∃ c > (0 : ℝ), ∀ᶠ q : ℕ in atTop, c ≤ (q : ℝ) * ‖((q : ℝ) * α : UnitAddCircle)‖] := by
  tfae_have 1 ↔ 2 := badlyApproximable_iff_markovConstant_pos
  tfae_have 1 ↔ 3 := badlyApproximable_iff_liminf_norm_unitAddCircle_pos
  tfae_have 1 ↔ 4 := badlyApproximable_iff_forall_norm_unitAddCircle
  tfae_have 1 ↔ 5 := badlyApproximable_iff_eventually_norm_unitAddCircle
  tfae_finish

/-- Sequential characterization of `¬ TauCeti.BadlyApproximable α`: `α` is not badly approximable
if and only if there exists a diverging positive integer sequence `q : ℕ → ℕ` along which
`(q k : ℝ) * ‖((q k : ℝ) * α : UnitAddCircle)‖ → 0`. -/
theorem not_badlyApproximable_iff_exists_seq {α : ℝ} :
    ¬ BadlyApproximable α ↔
      ∃ q : ℕ → ℕ, (∀ k, 0 < q k) ∧ Tendsto q atTop atTop ∧
        Tendsto (fun k ↦ (q k : ℝ) * ‖((q k : ℝ) * α : UnitAddCircle)‖) atTop (nhds 0) := by
  constructor
  · intro hnot
    have hmc : markovConstant α = 0 :=
      le_antisymm (not_lt.mp (mt badlyApproximable_iff_markovConstant_pos.mpr hnot))
        (markovConstant_nonneg α)
    have hex : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧
        ((m + 1 : ℕ) : ℝ) * Real.distInt ((m + 1 : ℕ) * α) < 1 / ((k : ℝ) + 1) := by
      intro k
      have hlt : markovConstant α < 1 / ((k : ℝ) + 1) := by
        rw [hmc]
        positivity
      rw [markovConstant_def] at hlt
      exact frequently_atTop.mp
        (frequently_lt_of_liminf_lt (isCoboundedUnder_ge_markovSeq α) hlt) k
    choose m hm_ge hm_lt using hex
    refine ⟨fun k ↦ m k + 1, fun k ↦ Nat.succ_pos (m k), ?_, ?_⟩
    · refine tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ ?_⟩
      exact le_trans hk (le_trans (hm_ge k) (Nat.le_succ (m k)))
    · refine squeeze_zero (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
        (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [← distInt_eq_norm_coe_unitAddCircle]
      exact (hm_lt k).le
  · rintro ⟨q, hq_pos, _, hq_lim⟩ hbad
    obtain ⟨c, hc, hqc⟩ := badlyApproximable_iff_forall_norm_unitAddCircle.mp hbad
    obtain ⟨k, hk⟩ := (hq_lim.eventually (gt_mem_nhds hc)).exists
    exact (hqc (q k) (hq_pos k)).not_gt hk

/-- Lebesgue almost every real number is not badly approximable. -/
theorem ae_not_badlyApproximable : ∀ᵐ α : ℝ ∂volume, ¬ BadlyApproximable α := by
  have hae : ∀ᵐ α : ℝ ∂volume, ∀ k : ℕ, α ∈ primeMulApproxSet 1 (1 / ((k : ℝ) + 1)) 2 :=
    ae_all_iff.mpr fun k ↦ ae_mem_primeMulApproxSet_two le_rfl (by positivity)
  filter_upwards [hae] with α hα hbad
  obtain ⟨c, hc, hqc⟩ := badlyApproximable_iff.mp hbad
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
  obtain ⟨p, _, hp_gt, a, _, ha⟩ := (mem_primeMulApproxSet.mp (hα k)).exists
  have hp_pos : 0 < p := lt_trans (by decide : 0 < max 1 2) hp_gt
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  have ha' : |α - (a : ℝ) / (p : ℝ)| < (1 / ((k : ℝ) + 1)) / (p : ℝ) ^ 2 := by
    simpa only [one_mul, Real.rpow_two] using ha
  have hprod_lt : (p : ℝ) * |(p : ℝ) * α - (a : ℝ)| < 1 / ((k : ℝ) + 1) := by
    have heq : (p : ℝ) * |(p : ℝ) * α - (a : ℝ)| = (p : ℝ) ^ 2 * |α - (a : ℝ) / (p : ℝ)| := by
      rw [show (p : ℝ) * α - (a : ℝ) = (p : ℝ) * (α - (a : ℝ) / (p : ℝ)) by
        field_simp [hpR.ne'], abs_mul, abs_of_pos hpR]
      ring
    calc (p : ℝ) * |(p : ℝ) * α - (a : ℝ)|
        = (p : ℝ) ^ 2 * |α - (a : ℝ) / (p : ℝ)| := heq
      _ < (p : ℝ) ^ 2 * ((1 / ((k : ℝ) + 1)) / (p : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_left ha' (sq_pos_of_pos hpR)
      _ = 1 / ((k : ℝ) + 1) := mul_div_cancel₀ _ (pow_ne_zero 2 hpR.ne')
  have hprod_ge : c ≤ (p : ℝ) * |(p : ℝ) * α - (a : ℝ)| :=
    (hqc p hp_pos).trans (mul_le_mul_of_nonneg_left (round_le _ a) hpR.le)
  linarith

/-- The set of badly approximable real numbers has Lebesgue measure zero. -/
theorem volume_badlyApproximable_eq_zero :
    (volume : Measure ℝ) {α : ℝ | BadlyApproximable α} = 0 := by
  simpa only [ae_iff, Classical.not_not] using ae_not_badlyApproximable

private lemma norm_nsmul_coe_unitAddCircle (q : ℕ) (α : ℝ) :
    ‖q • (α : UnitAddCircle)‖ = ‖((q : ℝ) * α : UnitAddCircle)‖ := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

/-- The image of the set of badly approximable real numbers in `UnitAddCircle` has Haar measure
zero. -/
theorem haarAddCircle_badlyApproximable_eq_zero :
    AddCircle.haarAddCircle
      {x : UnitAddCircle | ∃ α : ℝ, (α : UnitAddCircle) = x ∧ BadlyApproximable α} = 0 := by
  let S : Set UnitAddCircle :=
    {x : UnitAddCircle | ∃ α : ℝ, (α : UnitAddCircle) = x ∧ BadlyApproximable α}
  have hS_eq : S = ⋃ m : ℕ, ⋂ q : {q : ℕ // 0 < q},
      {x : UnitAddCircle | 1 / ((m : ℝ) + 1) ≤ (q.1 : ℝ) * ‖q.1 • x‖} := by
    ext x
    simp only [S, mem_iUnion, mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
    constructor
    · rintro ⟨α, rfl, hα⟩
      obtain ⟨c, hc, hqc⟩ := badlyApproximable_iff_forall_norm_unitAddCircle.mp hα
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
      refine ⟨m, fun q hq ↦ ?_⟩
      rw [norm_nsmul_coe_unitAddCircle]
      exact hm.le.trans (hqc q hq)
    · rintro ⟨m, hm⟩
      obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective x
      refine ⟨α, rfl, badlyApproximable_iff_forall_norm_unitAddCircle.mpr
        ⟨1 / ((m : ℝ) + 1), by positivity, fun q hq ↦ ?_⟩⟩
      simpa only [← AddCircle.coe_nsmul, nsmul_eq_mul] using hm q hq
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun q ↦
      (isClosed_le continuous_const
        (continuous_const.mul (continuous_nsmul q.1).norm)).measurableSet
  have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' S = {β : ℝ | BadlyApproximable β} := by
    ext β
    simp only [S, mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨α, hαβ, hα⟩
      obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp
        (QuotientAddGroup.eq_iff_sub_mem.mp hαβ.symm)
      have hβ : β = α + ((z : ℚ) : ℝ) := by
        simp only [zsmul_one, Rat.cast_intCast] at hz ⊢
        linarith
      rw [hβ]
      exact hα.add_ratCast (z : ℚ)
    · exact fun hβ ↦ ⟨β, rfl, hβ⟩
  have hvol_eq : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [← hvol_eq]
  change volume S = 0
  rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 hS_meas, zero_add, hpre]
  exact measure_mono_null inter_subset_left volume_badlyApproximable_eq_zero

/-- Almost every point of `UnitAddCircle` with respect to `AddCircle.haarAddCircle` has no badly
approximable real lift. -/
theorem ae_not_badlyApproximable_unitAddCircle :
    ∀ᵐ x : UnitAddCircle ∂AddCircle.haarAddCircle,
      ¬ ∃ α : ℝ, (α : UnitAddCircle) = x ∧ BadlyApproximable α := by
  simpa only [ae_iff, Classical.not_not] using haarAddCircle_badlyApproximable_eq_zero

end PaperLib.Dynamics

/-! ### 3. Two-Torus Skew Shift and Repetition Characterization -/

namespace PaperLib.Dynamics

/-- The two-torus skew-shift homeomorphism
`T_α : UnitAddCircle × UnitAddCircle ≃ₜ UnitAddCircle × UnitAddCircle` defined by
`T_α(ω₁, ω₂) = (ω₁ + [2α], ω₂ + ω₁) = (ω₁ + [2α], ω₁ + ω₂)`. -/
@[expose]
def torusTwoSkewShift (α : ℝ) : UnitAddCircle × UnitAddCircle ≃ₜ UnitAddCircle × UnitAddCircle :=
  AddCircle.heisenbergSkew ((2 * α : ℝ) : UnitAddCircle)

/-- Definitional unfolding of `PaperLib.Dynamics.torusTwoSkewShift`. -/
theorem torusTwoSkewShift_def (α : ℝ) :
    torusTwoSkewShift α = AddCircle.heisenbergSkew ((2 * α : ℝ) : UnitAddCircle) :=
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.torusTwoSkewShift`. -/
@[simp, grind =]
theorem torusTwoSkewShift_apply (α : ℝ) (ω : UnitAddCircle × UnitAddCircle) :
    torusTwoSkewShift α ω = (ω.1 + ((2 * α : ℝ) : UnitAddCircle), ω.2 + ω.1) :=
  AddCircle.heisenbergSkew_apply ((2 * α : ℝ) : UnitAddCircle) ω

/-- Pointwise evaluation of `(PaperLib.Dynamics.torusTwoSkewShift α).symm`. -/
@[simp, grind =]
theorem torusTwoSkewShift_symm_apply (α : ℝ) (ω : UnitAddCircle × UnitAddCircle) :
    (torusTwoSkewShift α).symm ω =
      (ω.1 - ((2 * α : ℝ) : UnitAddCircle), ω.2 - ω.1 + ((2 * α : ℝ) : UnitAddCircle)) :=
  AddCircle.heisenbergSkew_symm_apply ((2 * α : ℝ) : UnitAddCircle) ω

/-- Explicit integer-power orbit formula for `PaperLib.Dynamics.torusTwoSkewShift`: for every
`n : ℤ`, `((torusTwoSkewShift α).toEquiv ^ n) (ω₁, ω₂) =
(ω₁ + [2nα], ω₂ + n • ω₁ + [n(n - 1)α])`. -/
theorem torusTwoSkewShift_zpow_apply (α : ℝ) (n : ℤ) (ω₁ ω₂ : UnitAddCircle) :
    ((torusTwoSkewShift α).toEquiv ^ n) (ω₁, ω₂) =
      (ω₁ + ((2 * (n : ℝ) * α : ℝ) : UnitAddCircle),
        ω₂ + n • ω₁ + ((((n * (n - 1) : ℤ) : ℝ) * α : ℝ) : UnitAddCircle)) := by
  induction n using Int.induction_on with
  | zero =>
    simp
  | succ k ih =>
    have hstep :
        ((torusTwoSkewShift α).toEquiv ^ ((k : ℤ) + 1)) (ω₁, ω₂) =
          torusTwoSkewShift α (((torusTwoSkewShift α).toEquiv ^ (k : ℤ)) (ω₁, ω₂)) := by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rfl
    rw [hstep, ih, torusTwoSkewShift_apply]
    ext
    · dsimp only
      rw [add_assoc, ← AddCircle.coe_add]
      congr 2
      push_cast
      ring
    · dsimp only
      have hsmul : ((k : ℤ) + 1) • ω₁ = (k : ℤ) • ω₁ + ω₁ := by
        rw [add_zsmul, one_zsmul]
      have hquad :
          ((((k : ℤ) * ((k : ℤ) - 1) : ℤ) : ℝ) * α : UnitAddCircle) +
              ((2 * ((k : ℤ) : ℝ) * α : ℝ) : UnitAddCircle) =
            (((((k : ℤ) + 1) * (((k : ℤ) + 1) - 1) : ℤ) : ℝ) * α : UnitAddCircle) := by
        rw [← AddCircle.coe_add]
        congr 1
        push_cast
        ring
      rw [hsmul, ← hquad]
      abel
  | pred k ih =>
    have hstep :
        ((torusTwoSkewShift α).toEquiv ^ (-(k : ℤ) - 1)) (ω₁, ω₂) =
          (torusTwoSkewShift α).symm
            (((torusTwoSkewShift α).toEquiv ^ (-(k : ℤ))) (ω₁, ω₂)) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      rfl
    rw [hstep, ih, torusTwoSkewShift_symm_apply]
    ext
    · dsimp only
      rw [add_sub_assoc, ← AddCircle.coe_sub]
      congr 2
      push_cast
      ring
    · dsimp only
      have hsmul : (-(k : ℤ) - 1) • ω₁ = (-(k : ℤ)) • ω₁ + (-ω₁) := by
        rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul]
      have hquad :
          (((-(k : ℤ) * (-(k : ℤ) - 1) : ℤ) : ℝ) * α : UnitAddCircle) -
              ((2 * ((-(k : ℤ) : ℤ) : ℝ) * α : ℝ) : UnitAddCircle) +
              ((2 * α : ℝ) : UnitAddCircle) =
            ((((-(k : ℤ) - 1) * (-(k : ℤ) - 1 - 1) : ℤ) : ℝ) * α : UnitAddCircle) := by
        rw [← AddCircle.coe_sub, ← AddCircle.coe_add]
        congr 1
        push_cast
        ring
      rw [hsmul, ← hquad]
      abel_nf

/-- Explicit natural-number iterate formula for `PaperLib.Dynamics.torusTwoSkewShift`. -/
@[simp, grind =]
theorem torusTwoSkewShift_iterate_apply (α : ℝ) (n : ℕ) (ω₁ ω₂ : UnitAddCircle) :
    (torusTwoSkewShift α)^[n] (ω₁, ω₂) =
      (ω₁ + ((2 * (n : ℝ) * α : ℝ) : UnitAddCircle),
        ω₂ + n • ω₁ + ((((n : ℝ) * ((n : ℝ) - 1)) * α : ℝ) : UnitAddCircle)) := by
  have hz := torusTwoSkewShift_zpow_apply α (n : ℤ) ω₁ ω₂
  rwa [zpow_natCast, Equiv.Perm.coe_pow, natCast_zsmul, Int.cast_mul, Int.cast_sub, Int.cast_one,
    Int.cast_natCast] at hz

/-- Topological conjugacy from `UnitAddTorus.skewShift 2 ((2 * α : ℝ) : UnitAddCircle)` on
`UnitAddTorus (Fin 2)` to `PaperLib.Dynamics.torusTwoSkewShift α` via `Homeomorph.finTwoArrow`. -/
theorem semiconj_finTwoArrow_skewShift_torusTwoSkewShift (α : ℝ) :
    Semiconj (Homeomorph.finTwoArrow (X := UnitAddCircle))
      (_root_.UnitAddTorus.skewShift 2 ((2 * α : ℝ) : UnitAddCircle))
      (torusTwoSkewShift α) := by
  intro x
  ext
  · simp
  · rw [Homeomorph.finTwoArrow_apply, torusTwoSkewShift_apply]
    dsimp only
    rw [← Fin.succ_zero_eq_one, _root_.UnitAddTorus.skewShift_apply_succ, Fin.castSucc_zero]

/-- Equivariance of `UnitAddTorus.skewShiftZPow 2 ((2 * α : ℝ) : UnitAddCircle) n` and
`(PaperLib.Dynamics.torusTwoSkewShift α).toEquiv ^ n` under `Homeomorph.finTwoArrow`. -/
theorem finTwoArrow_skewShiftZPow_eq_torusTwoSkewShift_zpow (α : ℝ) (n : ℤ)
    (x : _root_.UnitAddTorus (Fin 2)) :
    Homeomorph.finTwoArrow
        (_root_.UnitAddTorus.skewShiftZPow 2 ((2 * α : ℝ) : UnitAddCircle) n x) =
      ((torusTwoSkewShift α).toEquiv ^ n) (Homeomorph.finTwoArrow x) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, _root_.UnitAddTorus.skewShiftZPow_add, _root_.UnitAddTorus.skewShiftZPow_one,
      semiconj_finTwoArrow_skewShift_torusTwoSkewShift α _, ih, zpow_add, zpow_one,
      Equiv.Perm.mul_apply]
    rfl
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, _root_.UnitAddTorus.skewShiftZPow_add,
      _root_.UnitAddTorus.skewShiftZPow_neg_one, _root_.UnitAddTorus.skewShiftHomeomorph_symm_apply]
    apply (torusTwoSkewShift α).injective
    have h1 := semiconj_finTwoArrow_skewShift_torusTwoSkewShift α
      (_root_.UnitAddTorus.skewShiftInv 2 ((2 * α : ℝ) : UnitAddCircle)
        (_root_.UnitAddTorus.skewShiftZPow 2 ((2 * α : ℝ) : UnitAddCircle) (-k) x))
    rw [_root_.UnitAddTorus.skewShift_skewShiftInv] at h1
    rw [← h1, ih, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    exact ((torusTwoSkewShift α).apply_symm_apply _).symm

/-- `PaperLib.Dynamics.torusTwoSkewShift α` preserves Haar product probability measure
`AddCircle.haarAddCircle.prod AddCircle.haarAddCircle`. -/
theorem measurePreserving_torusTwoSkewShift (α : ℝ) :
    MeasurePreserving (torusTwoSkewShift α)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
  AddCircle.measurePreserving_heisenbergSkew ((2 * α : ℝ) : UnitAddCircle)

/-- When `α : ℝ` is irrational, `PaperLib.Dynamics.torusTwoSkewShift α` is ergodic with respect to
`AddCircle.haarAddCircle.prod AddCircle.haarAddCircle`. -/
theorem ergodic_torusTwoSkewShift {α : ℝ} (hα : Irrational α) :
    Ergodic (torusTwoSkewShift α) (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  refine AddCircle.ergodic_heisenbergSkew ?_
  rw [addOrderOf_eq_zero_iff, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
  intro q hq
  rw [div_one] at hq
  exact hα ⟨q / 2, by push_cast; linarith⟩

private lemma exists_nsmul_norm_le_unitAddCircle (x : UnitAddCircle) {M : ℕ} (hM : 0 < M) :
    ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ ‖m • x‖ ≤ 1 / ((M : ℝ) + 1) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨m, hm_pos, hm_le, hm_bound⟩ := Real.exists_nat_abs_mul_sub_round_le t hM
  refine ⟨m, hm_pos, hm_le, ?_⟩
  simpa only [← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq] using hm_bound

private lemma torusTwoSkewShift_iterate_diff (α : ℝ) (ω₁ ω₂ : UnitAddCircle) (n Q : ℕ) :
    (torusTwoSkewShift α)^[n + Q] (ω₁, ω₂) - (torusTwoSkewShift α)^[n] (ω₁, ω₂) =
      (2 • (((Q : ℝ) * α : ℝ) : UnitAddCircle),
        Q • ω₁ + (2 * n + Q) • (((Q : ℝ) * α : ℝ) : UnitAddCircle) -
          (((Q : ℝ) * α : ℝ) : UnitAddCircle)) := by
  rw [torusTwoSkewShift_iterate_apply, torusTwoSkewShift_iterate_apply]
  ext
  · rw [Prod.fst_sub]
    dsimp only
    have h1 :
        ((2 * ((n + Q : ℕ) : ℝ) * α : ℝ) : UnitAddCircle) -
            ((2 * (n : ℝ) * α : ℝ) : UnitAddCircle) =
          2 • (((Q : ℝ) * α : ℝ) : UnitAddCircle) := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_sub]
      congr 1
      push_cast
      ring
    rw [← h1]
    abel
  · rw [Prod.snd_sub]
    dsimp only
    have hsmul : (n + Q) • ω₁ = n • ω₁ + Q • ω₁ := add_nsmul ω₁ n Q
    have h2 :
        ((((((n + Q : ℕ) : ℝ) * (((n + Q : ℕ) : ℝ) - 1)) * α : ℝ) : UnitAddCircle) -
            ((((n : ℝ) * ((n : ℝ) - 1)) * α : ℝ) : UnitAddCircle)) =
          (2 * n + Q) • (((Q : ℝ) * α : ℝ) : UnitAddCircle) -
            (((Q : ℝ) * α : ℝ) : UnitAddCircle) := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_sub, ← AddCircle.coe_sub]
      congr 1
      push_cast
      ring
    have hswap :
        ω₂ + (n • ω₁ + Q • ω₁) +
              ((((((n + Q : ℕ) : ℝ) * (((n + Q : ℕ) : ℝ) - 1)) * α : ℝ) : UnitAddCircle)) -
            (ω₂ + n • ω₁ + ((((n : ℝ) * ((n : ℝ) - 1)) * α : ℝ) : UnitAddCircle)) =
          Q • ω₁ +
            (((((((n + Q : ℕ) : ℝ) * (((n + Q : ℕ) : ℝ) - 1)) * α : ℝ) : UnitAddCircle)) -
              ((((n : ℝ) * ((n : ℝ) - 1)) * α : ℝ) : UnitAddCircle)) := by
      abel
    rw [hsmul, hswap, h2, ← add_sub_assoc]

/-- If `α : ℝ` is not badly approximable, then `PaperLib.Dynamics.torusTwoSkewShift α` satisfies
`PaperLib.Dynamics.HasGlobalRepetition`. -/
theorem hasGlobalRepetition_torusTwoSkewShift_of_not_badlyApproximable {α : ℝ}
    (hα : ¬ TauCeti.BadlyApproximable α) :
    HasGlobalRepetition (torusTwoSkewShift α) := by
  obtain ⟨q, hq_pos, _, hq_lim⟩ := not_badlyApproximable_iff_exists_seq.mp hα
  rw [hasGlobalRepetition_iff, Set.eq_univ_iff_forall]
  rintro ⟨ω₁, ω₂⟩ ε hε r _
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (half_pos hε)
  let M : ℕ := M₀ + 1
  have hM_pos : 0 < M := Nat.succ_pos M₀
  have hM_inv : 1 / ((M : ℝ) + 1) < ε / 2 := by
    have hle : 1 / ((M : ℝ) + 1) ≤ 1 / ((M₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by dsimp [M]; push_cast; linarith)
    exact hle.trans_lt hM₀
  let C : ℝ := max (2 * (M : ℝ)) ((2 * (r : ℝ) + 2) * (M : ℝ) ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2 * (M : ℝ)) (le_max_left _ _)
  obtain ⟨k, hk⟩ := (hq_lim.eventually (gt_mem_nhds (div_pos (half_pos hε) hC_pos))).exists
  obtain ⟨m, hm_pos, hm_le, hm_ω⟩ := exists_nsmul_norm_le_unitAddCircle (q k • ω₁) hM_pos
  let Q : ℕ := m * q k
  have hQ_pos : 0 < Q := Nat.mul_pos hm_pos (hq_pos k)
  refine ⟨Q, hQ_pos, fun n hn ↦ ?_⟩
  let zq : UnitAddCircle := (((q k : ℝ) * α : ℝ) : UnitAddCircle)
  let zQ : UnitAddCircle := (((Q : ℝ) * α : ℝ) : UnitAddCircle)
  have hzQ_eq : zQ = m • zq := by
    dsimp only [zQ, zq, Q]
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  have hzQ_norm : ‖zQ‖ ≤ (m : ℝ) * ‖zq‖ := by
    rw [hzQ_eq]
    exact norm_nsmul_le
  have hqk_ge1 : (1 : ℝ) ≤ q k := by exact_mod_cast hq_pos k
  have hzq_le_prod : ‖zq‖ ≤ (q k : ℝ) * ‖zq‖ :=
    le_mul_of_one_le_left (norm_nonneg zq) hqk_ge1
  have hmR_le : (m : ℝ) ≤ M := by exact_mod_cast hm_le
  have hQ_prod : (Q : ℝ) * ‖zQ‖ ≤ (M : ℝ) ^ 2 * ((q k : ℝ) * ‖zq‖) := by
    calc (Q : ℝ) * ‖zQ‖
        = (m : ℝ) * (q k : ℝ) * ‖zQ‖ := by dsimp [Q]; push_cast; ring
      _ ≤ (m : ℝ) * (q k : ℝ) * ((m : ℝ) * ‖zq‖) :=
          mul_le_mul_of_nonneg_left hzQ_norm (by positivity)
      _ = (m : ℝ) ^ 2 * ((q k : ℝ) * ‖zq‖) := by ring
      _ ≤ (M : ℝ) ^ 2 * ((q k : ℝ) * ‖zq‖) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg m) hmR_le 2)
            (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  have hdiff := torusTwoSkewShift_iterate_diff α ω₁ ω₂ n Q
  rw [dist_comm, dist_eq_norm, Prod.norm_def, show
    (torusTwoSkewShift α)^[n + Q] (ω₁, ω₂) - (torusTwoSkewShift α)^[n] (ω₁, ω₂) = _ from hdiff]
  refine max_lt ?_ ?_
  · calc ‖(2 : ℕ) • zQ‖
        ≤ (2 : ℝ) * ‖zQ‖ := by simpa only [Nat.cast_ofNat] using norm_nsmul_le (n := 2)
      _ ≤ 2 * ((m : ℝ) * ‖zq‖) := mul_le_mul_of_nonneg_left hzQ_norm zero_le_two
      _ ≤ 2 * (M : ℝ) * ‖zq‖ := by
          nlinarith [norm_nonneg zq]
      _ ≤ C * ((q k : ℝ) * ‖zq‖) := by
          calc 2 * (M : ℝ) * ‖zq‖
              ≤ 2 * (M : ℝ) * ((q k : ℝ) * ‖zq‖) :=
                mul_le_mul_of_nonneg_left hzq_le_prod (by positivity)
            _ ≤ C * ((q k : ℝ) * ‖zq‖) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _)
                  (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      _ < C * ((ε / 2) / C) := mul_lt_mul_of_pos_left hk hC_pos
      _ = ε / 2 := mul_div_cancel₀ _ hC_pos.ne'
      _ < ε := half_lt_self hε
  · have hQω : ‖Q • ω₁‖ < ε / 2 := by
      have hmul_smul : Q • ω₁ = m • (q k • ω₁) := mul_nsmul' ω₁ m (q k)
      rw [hmul_smul]
      exact hm_ω.trans_lt hM_inv
    have hn_coeff : ((2 * n + Q + 1 : ℕ) : ℝ) ≤ (2 * (r : ℝ) + 2) * Q := by
      have hnat : 2 * n + Q + 1 ≤ (2 * r + 2) * Q := by
        nlinarith [hn, hQ_pos]
      exact_mod_cast hnat
    have hrem : ‖(2 * n + Q) • zQ - zQ‖ < ε / 2 := by
      calc ‖(2 * n + Q) • zQ - zQ‖
          ≤ ‖(2 * n + Q) • zQ‖ + ‖zQ‖ := norm_sub_le _ _
        _ ≤ ((2 * n + Q : ℕ) : ℝ) * ‖zQ‖ + ‖zQ‖ :=
            add_le_add_left norm_nsmul_le ‖zQ‖
        _ = ((2 * n + Q + 1 : ℕ) : ℝ) * ‖zQ‖ := by push_cast; ring
        _ ≤ (2 * (r : ℝ) + 2) * ((Q : ℝ) * ‖zQ‖) := by
            have := mul_le_mul_of_nonneg_right hn_coeff (norm_nonneg zQ)
            linarith
        _ ≤ (2 * (r : ℝ) + 2) * ((M : ℝ) ^ 2 * ((q k : ℝ) * ‖zq‖)) :=
            mul_le_mul_of_nonneg_left hQ_prod (by positivity)
        _ ≤ C * ((q k : ℝ) * ‖zq‖) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _)
              (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
        _ < C * ((ε / 2) / C) := mul_lt_mul_of_pos_left hk hC_pos
        _ = ε / 2 := mul_div_cancel₀ _ hC_pos.ne'
    calc ‖Q • ω₁ + (2 * n + Q) • zQ - zQ‖
        = ‖Q • ω₁ + ((2 * n + Q) • zQ - zQ)‖ := by rw [add_sub_assoc]
      _ ≤ ‖Q • ω₁‖ + ‖(2 * n + Q) • zQ - zQ‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hQω hrem
      _ = ε := add_halves ε

private lemma norm_coe_unitAddCircle_eq_abs_of_abs_lt_half {u : ℝ} (hu : |u| < 1 / 2) :
    ‖(u : UnitAddCircle)‖ = |u| := by
  rw [UnitAddCircle.norm_eq]
  have hr0 : round u = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(round u : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2 : |u - (round u : ℝ)| ≤ |u| := by simpa using round_le u 0
    have h3 : |(round u : ℝ)| - |u| ≤ |(round u : ℝ) - u| := abs_sub_abs_le_abs_sub _ _
    rw [abs_sub_comm] at h3
    linarith
  rw [hr0, Int.cast_zero, sub_zero]

private lemma norm_nsmul_eq_of_forall_lt_quarter_unitAddCircle {γ : UnitAddCircle} {N : ℕ}
    (hγ : ∀ n ≤ N, ‖n • γ‖ < 1 / 4) :
    ∀ n ≤ N, ‖n • γ‖ = (n : ℝ) * ‖γ‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective γ
  let δ : ℝ := x - round x
  have hδ_coe : (δ : UnitAddCircle) = (x : UnitAddCircle) := by
    change (x : UnitAddCircle) - ((round x : ℝ) : UnitAddCircle) = (x : UnitAddCircle)
    rw [← zsmul_one (round x), AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
  have hδ_norm : ‖(x : UnitAddCircle)‖ = |δ| := by
    rw [UnitAddCircle.norm_eq]
  have hδ_abs : ∀ n ≤ N, |(n : ℝ) * δ| < 1 / 2 := by
    intro n hn
    induction n with
    | zero =>
      simp
    | succ k ih =>
      have hk : k ≤ N := Nat.le_of_succ_le hn
      have htri : |((k + 1 : ℕ) : ℝ) * δ| ≤ |(k : ℝ) * δ| + |δ| := by
        rw [Nat.cast_succ, add_mul, one_mul]
        exact abs_add_le _ _
      have hk_lt : |(k : ℝ) * δ| < 1 / 4 := by
        have hcoe : ((((k : ℝ) * δ : ℝ) : UnitAddCircle)) = k • (x : UnitAddCircle) := by
          rw [← hδ_coe, ← AddCircle.coe_nsmul, nsmul_eq_mul]
        have hnorm_k : ‖(((k : ℝ) * δ : ℝ) : UnitAddCircle)‖ < 1 / 4 := by
          rw [hcoe]
          exact hγ k hk
        rwa [norm_coe_unitAddCircle_eq_abs_of_abs_lt_half (ih hk)] at hnorm_k
      have h1_lt : |δ| < 1 / 4 := by
        by_cases hN1 : 1 ≤ N
        · have h1 := hγ 1 hN1
          rw [one_smul] at h1
          simpa only [hδ_norm] using h1
        · omega
      linarith
  intro n hn
  have hcoe : ((((n : ℝ) * δ : ℝ) : UnitAddCircle)) = n • (x : UnitAddCircle) := by
    rw [← hδ_coe, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  calc ‖n • (QuotientAddGroup.mk x : UnitAddCircle)‖
      = ‖(((n : ℝ) * δ : ℝ) : UnitAddCircle)‖ := by rw [← hcoe]
    _ = |(n : ℝ) * δ| := norm_coe_unitAddCircle_eq_abs_of_abs_lt_half (hδ_abs n hn)
    _ = (n : ℝ) * ‖(QuotientAddGroup.mk x : UnitAddCircle)‖ := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), ← hδ_norm]

/-- If `α : ℝ` is badly approximable, then
`PaperLib.Dynamics.pointwiseRepetitionSet (torusTwoSkewShift α)` is empty: no point on
`UnitAddCircle × UnitAddCircle` satisfies the repetition property. -/
theorem pointwiseRepetitionSet_torusTwoSkewShift_eq_empty_of_badlyApproximable {α : ℝ}
    (hα : TauCeti.BadlyApproximable α) :
    pointwiseRepetitionSet (torusTwoSkewShift α) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨ω₁, ω₂⟩ hmem
  obtain ⟨c, hc, hqc⟩ := badlyApproximable_iff_forall_norm_unitAddCircle.mp hα
  let ε : ℝ := min (1 / 16) (c / 4)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨q, hq_pos, hq⟩ := hmem ε hε 1 Nat.zero_lt_one
  have hqn : ∀ n ≤ q, dist ((torusTwoSkewShift α)^[n] (ω₁, ω₂))
      ((torusTwoSkewShift α)^[n + q] (ω₁, ω₂)) < ε := fun n hn ↦
    hq n (by simpa only [one_mul] using hn)
  let zq : UnitAddCircle := (((q : ℝ) * α : ℝ) : UnitAddCircle)
  let b : UnitAddCircle := q • ω₁ + q • zq - zq
  have hdist_snd : ∀ n ≤ q, ‖b + (2 * n) • zq‖ < ε := fun n hn ↦ by
    have hdiff := torusTwoSkewShift_iterate_diff α ω₁ ω₂ n q
    have hn_dist := hqn n hn
    rw [dist_comm, dist_eq_norm, Prod.norm_def, hdiff] at hn_dist
    have hsnd : ‖q • ω₁ + (2 * n + q) • zq - zq‖ < ε := (le_max_right _ _).trans_lt hn_dist
    have heq : q • ω₁ + (2 * n + q) • zq - zq = b + (2 * n) • zq := by
      dsimp only [b]
      rw [add_nsmul]
      abel
    rwa [← heq]
  have h2q_norm : ∀ n ≤ q, ‖n • (2 • zq)‖ < 2 * ε := fun n hn ↦ by
    have hb0 : ‖b‖ < ε := by
      simpa only [mul_zero, zero_smul, add_zero] using hdist_snd 0 (Nat.zero_le q)
    have hbn : ‖b + (2 * n) • zq‖ < ε := hdist_snd n hn
    have heq : n • (2 • zq) = (b + (2 * n) • zq) - b := by
      rw [← mul_nsmul', mul_comm n 2]
      abel
    rw [heq]
    calc ‖(b + (2 * n) • zq) - b‖
        ≤ ‖b + (2 * n) • zq‖ + ‖b‖ := norm_sub_le _ _
      _ < ε + ε := add_lt_add hbn hb0
      _ = 2 * ε := by ring
  have hquarter : ∀ n ≤ q, ‖n • (2 • zq)‖ < 1 / 4 := fun n hn ↦
    (h2q_norm n hn).trans_le (by dsimp [ε]; linarith [min_le_left (1 / 16 : ℝ) (c / 4)])
  have hmul_eq := norm_nsmul_eq_of_forall_lt_quarter_unitAddCircle hquarter q le_rfl
  have hq2q_lt : (q : ℝ) * ‖2 • zq‖ < c / 2 := by
    rw [← hmul_eq]
    exact (h2q_norm q le_rfl).trans_le
      (by dsimp [ε]; linarith [min_le_right (1 / 16 : ℝ) (c / 4)])
  have h2q_eq : (2 : ℕ) • zq = (((2 * q : ℕ) : ℝ) * α : UnitAddCircle) := by
    dsimp only [zq]
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  have h2q_pos : 0 < 2 * q := by omega
  have hbad_2q := hqc (2 * q) h2q_pos
  rw [← h2q_eq, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at hbad_2q
  linarith

/-- If `α : ℝ` is badly approximable, then `PaperLib.Dynamics.torusTwoSkewShift α` fails
`PaperLib.Dynamics.HasTopologicalRepetition`. -/
theorem not_hasTopologicalRepetition_torusTwoSkewShift_of_badlyApproximable {α : ℝ}
    (hα : TauCeti.BadlyApproximable α) :
    ¬ HasTopologicalRepetition (torusTwoSkewShift α) := by
  rw [hasTopologicalRepetition_iff,
    pointwiseRepetitionSet_torusTwoSkewShift_eq_empty_of_badlyApproximable hα]
  intro hdense
  have hcl : closure (∅ : Set (UnitAddCircle × UnitAddCircle)) = Set.univ := hdense.closure_eq
  rw [closure_empty] at hcl
  exact Set.empty_ne_univ hcl

/-- **Four-way characterization (`List.TFAE`) for repetition of the two-torus skew shift**
`T_α(ω₁, ω₂) = (ω₁ + [2α], ω₂ + ω₁)` when `α : ℝ` is irrational:
`¬ TauCeti.BadlyApproximable α`, `HasGlobalRepetition`, `HasMetricRepetition`, and
`HasTopologicalRepetition` are all equivalent. -/
theorem torusTwoSkewShift_repetition_tfae {α : ℝ} (hα : Irrational α) :
    List.TFAE
      [¬ TauCeti.BadlyApproximable α,
       HasGlobalRepetition (torusTwoSkewShift α),
       HasMetricRepetition (torusTwoSkewShift α)
         (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle),
       HasTopologicalRepetition (torusTwoSkewShift α)] := by
  tfae_have 1 → 2 := hasGlobalRepetition_torusTwoSkewShift_of_not_badlyApproximable
  tfae_have 2 → 3 := fun h ↦ h.hasMetricRepetition
  tfae_have 3 → 4 := fun hmrp ↦ by
    have hfull := measure_pointwiseRepetitionSet_eq_univ_of_hasMetricRepetition
      (torusTwoSkewShift α).continuous (ergodic_torusTwoSkewShift hα) hmrp
    rw [hasTopologicalRepetition_iff, dense_iff_closure_eq]
    exact isClosed_closure.measure_eq_univ_iff_eq.mp <|
      le_antisymm (measure_mono (Set.subset_univ _)) <|
        hfull.symm.trans_le (measure_mono subset_closure)
  tfae_have 4 → 1 := fun htrp hbad ↦
    not_hasTopologicalRepetition_torusTwoSkewShift_of_badlyApproximable hbad htrp
  tfae_finish

/-- **Four-way characterization (`List.TFAE`) for repetition of `UnitAddTorus.skewShift 2`**,
obtained by topological conjugacy via `Homeomorph.finTwoArrow`. -/
theorem skewShift_two_repetition_tfae {α : ℝ} (hα : Irrational α) :
    List.TFAE
      [¬ TauCeti.BadlyApproximable α,
       HasGlobalRepetition (_root_.UnitAddTorus.skewShift 2 ((2 * α : ℝ) : UnitAddCircle)),
       HasMetricRepetition (_root_.UnitAddTorus.skewShift 2 ((2 * α : ℝ) : UnitAddCircle))
         (volume : Measure (_root_.UnitAddTorus (Fin 2))),
       HasTopologicalRepetition
         (_root_.UnitAddTorus.skewShift 2 ((2 * α : ℝ) : UnitAddCircle))] := by
  let he := Homeomorph.finTwoArrow (X := UnitAddCircle)
  have hsem := semiconj_finTwoArrow_skewShift_torusTwoSkewShift α
  have himg :
      he '' pointwiseRepetitionSet
          (_root_.UnitAddTorus.skewShift 2 ((2 * α : ℝ) : UnitAddCircle)) =
        pointwiseRepetitionSet (torusTwoSkewShift α) :=
    image_pointwiseRepetitionSet_of_homeomorph he hsem
  have hgrp_iff :
      HasGlobalRepetition (_root_.UnitAddTorus.skewShift 2 ((2 * α : ℝ) : UnitAddCircle)) ↔
        HasGlobalRepetition (torusTwoSkewShift α) := by
    simp only [hasGlobalRepetition_iff]
    rw [← himg]
    constructor
    · intro h
      rw [h, Set.image_univ, he.surjective.range_eq]
    · intro h
      have hinj := he.injective
      ext x
      constructor
      · intro _
        exact Set.mem_univ x
      · intro _
        have hx : he x ∈ he '' pointwiseRepetitionSet
            (_root_.UnitAddTorus.skewShift 2 ((2 * α : ℝ) : UnitAddCircle)) := by
          rw [h]
          exact Set.mem_univ _
        rcases hx with ⟨y, hy, hyx⟩
        rwa [← hinj hyx]
  have htrp_iff :
      HasTopologicalRepetition (_root_.UnitAddTorus.skewShift 2 ((2 * α : ℝ) : UnitAddCircle)) ↔
        HasTopologicalRepetition (torusTwoSkewShift α) := by
    simp only [hasTopologicalRepetition_iff]
    rw [← himg]
    refine ⟨fun hs ↦ he.surjective.denseRange.dense_image he.continuous hs, fun him ↦ ?_⟩
    simpa only [← Set.image_comp, Homeomorph.symm_comp_self, Set.image_id] using
      he.symm.surjective.denseRange.dense_image he.symm.continuous him
  have hcoe_eq :
      (he : _root_.UnitAddTorus (Fin 2) → UnitAddCircle × UnitAddCircle) =
        MeasurableEquiv.finTwoArrow := by
    ext1 x
    simp [he]
  have hmp_prod :
      MeasurePreserving he (volume : Measure (_root_.UnitAddTorus (Fin 2)))
        (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, hcoe_eq]
    exact MeasureTheory.measurePreserving_finTwoArrow AddCircle.haarAddCircle
  have hmrp_iff :
      HasMetricRepetition (_root_.UnitAddTorus.skewShift 2 ((2 * α : ℝ) : UnitAddCircle))
          (volume : Measure (_root_.UnitAddTorus (Fin 2))) ↔
        HasMetricRepetition (torusTwoSkewShift α)
          (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    simp only [hasMetricRepetition_iff]
    have hmeas : MeasurableSet (pointwiseRepetitionSet (torusTwoSkewShift α)) :=
      measurableSet_pointwiseRepetitionSet (torusTwoSkewShift α).continuous
    have hpre_eq :
        he ⁻¹' pointwiseRepetitionSet (torusTwoSkewShift α) =
          pointwiseRepetitionSet
            (_root_.UnitAddTorus.skewShift 2 ((2 * α : ℝ) : UnitAddCircle)) := by
      rw [← himg, he.injective.preimage_image]
    rw [← hpre_eq, hmp_prod.measure_preimage hmeas.nullMeasurableSet]
  have htfae := torusTwoSkewShift_repetition_tfae hα
  tfae_have 1 ↔ 2 := (htfae.out 1 2).trans hgrp_iff.symm
  tfae_have 1 ↔ 3 := (htfae.out 1 3).trans hmrp_iff.symm
  tfae_have 1 ↔ 4 := (htfae.out 1 4).trans htrp_iff.symm
  tfae_finish

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- The irrational rotation by `√2` on `UnitAddTorus (Fin 1)` satisfies
`PaperLib.Dynamics.HasGlobalRepetition`. -/
theorem hasGlobalRepetition_add_sqrt_two_fin_one :
    HasGlobalRepetition
      (fun ω : _root_.UnitAddTorus (Fin 1) ↦ ω +
        _root_.UnitAddTorus.torusMk (fun _ : Fin 1 ↦ √2)) :=
  PaperLib.UnitAddTorus.hasGlobalRepetition_add_torusMk_of_linearIndependent
    _root_.UnitAddTorus.linearIndependent_cons_one_sqrt_two_fin_one

/-- The irrational rotation by `√2` on `UnitAddTorus (Fin 1)` satisfies
`PaperLib.Dynamics.HasTopologicalRepetition`. -/
theorem hasTopologicalRepetition_add_sqrt_two_fin_one :
    HasTopologicalRepetition
      (fun ω : _root_.UnitAddTorus (Fin 1) ↦ ω +
        _root_.UnitAddTorus.torusMk (fun _ : Fin 1 ↦ √2)) :=
  PaperLib.UnitAddTorus.hasTopologicalRepetition_add_torusMk_of_linearIndependent
    _root_.UnitAddTorus.linearIndependent_cons_one_sqrt_two_fin_one

/-- For the two-torus skew shift at the badly approximable quadratic irrational `α = √2`,
`PaperLib.Dynamics.pointwiseRepetitionSet (torusTwoSkewShift √2) = ∅`. -/
theorem pointwiseRepetitionSet_torusTwoSkewShift_sqrt_two :
    pointwiseRepetitionSet (torusTwoSkewShift √2) = ∅ :=
  pointwiseRepetitionSet_torusTwoSkewShift_eq_empty_of_badlyApproximable
    TauCeti.badlyApproximable_sqrt_two

/-- The two-torus skew shift at `α = √2` fails `PaperLib.Dynamics.HasTopologicalRepetition`. -/
theorem not_hasTopologicalRepetition_torusTwoSkewShift_sqrt_two :
    ¬ HasTopologicalRepetition (torusTwoSkewShift √2) :=
  not_hasTopologicalRepetition_torusTwoSkewShift_of_badlyApproximable
    TauCeti.badlyApproximable_sqrt_two

/-- The two-torus skew shift at `α = √2` fails `PaperLib.Dynamics.HasMetricRepetition` for
`AddCircle.haarAddCircle.prod AddCircle.haarAddCircle`. -/
theorem not_hasMetricRepetition_torusTwoSkewShift_sqrt_two :
    ¬ HasMetricRepetition (torusTwoSkewShift √2)
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  rw [hasMetricRepetition_iff, pointwiseRepetitionSet_torusTwoSkewShift_sqrt_two, measure_empty]
  exact lt_irrefl 0

/-- The two-torus skew shift at `α = √2` fails `PaperLib.Dynamics.HasGlobalRepetition`. -/
theorem not_hasGlobalRepetition_torusTwoSkewShift_sqrt_two :
    ¬ HasGlobalRepetition (torusTwoSkewShift √2) := fun h ↦
  not_hasTopologicalRepetition_torusTwoSkewShift_sqrt_two h.hasTopologicalRepetition

/-- The two-torus skew shift at Liouville's constant `α = liouvilleNumber 2` is ergodic with
respect to `AddCircle.haarAddCircle.prod AddCircle.haarAddCircle`. -/
theorem ergodic_torusTwoSkewShift_liouvilleNumber_two :
    Ergodic (torusTwoSkewShift (liouvilleNumber 2))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
  ergodic_torusTwoSkewShift (liouville_liouvilleNumber (m := 2) le_rfl).irrational

/-- The two-torus skew shift at Liouville's constant `α = liouvilleNumber 2` satisfies
`PaperLib.Dynamics.HasGlobalRepetition`. -/
theorem hasGlobalRepetition_torusTwoSkewShift_liouvilleNumber_two :
    HasGlobalRepetition (torusTwoSkewShift (liouvilleNumber 2)) :=
  hasGlobalRepetition_torusTwoSkewShift_of_not_badlyApproximable fun hbad ↦
    hbad.not_liouville (liouville_liouvilleNumber (m := 2) le_rfl)

/-- The two-torus skew shift at Liouville's constant `α = liouvilleNumber 2` satisfies
`PaperLib.Dynamics.HasMetricRepetition` for
`AddCircle.haarAddCircle.prod AddCircle.haarAddCircle`. -/
theorem hasMetricRepetition_torusTwoSkewShift_liouvilleNumber_two :
    HasMetricRepetition (torusTwoSkewShift (liouvilleNumber 2))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
  hasGlobalRepetition_torusTwoSkewShift_liouvilleNumber_two.hasMetricRepetition

/-- The two-torus skew shift at Liouville's constant `α = liouvilleNumber 2` satisfies
`PaperLib.Dynamics.HasTopologicalRepetition`. -/
theorem hasTopologicalRepetition_torusTwoSkewShift_liouvilleNumber_two :
    HasTopologicalRepetition (torusTwoSkewShift (liouvilleNumber 2)) :=
  hasGlobalRepetition_torusTwoSkewShift_liouvilleNumber_two.hasTopologicalRepetition

end Witnesses

end PaperLib.Dynamics
