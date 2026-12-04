/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.RingTheory.Huber.Padic.Field
public import TauCeti.RingTheory.Huber.TateGauge.Normed
public import TauCeti.RingTheory.Huber.TateGauge.Spectral.Uniformization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Analysis.Normed.Unbundled.SmoothingSeminorm
import TauCeti.RingTheory.Huber.Basic
import TauCeti.RingTheory.Huber.Bounded
import TauCeti.RingTheory.Huber.Completion.Basic
import TauCeti.RingTheory.Huber.Completion.Uniform
import TauCeti.RingTheory.Huber.Normed
import TauCeti.RingTheory.Huber.Pair
import TauCeti.RingTheory.Huber.PowerBounded
import TauCeti.RingTheory.Huber.TateGauge.Basic
import TauCeti.RingTheory.Huber.TateGauge.NormDatum
import TauCeti.RingTheory.Huber.TateGauge.Spectral.Seminorm
import TauCeti.RingTheory.Huber.TateGauge.Spectral.Topology
import TauCeti.RingTheory.Huber.Uniform
import TauCeti.Topology.UniformSpace.Completion

/-!
# Tate-Huber Ring Spectral Gauges, Uniformization Functors, and Pseudo-Uniformizer Norms

This module bridges the normed Tate gauge API (`TauCeti.RingTheory.Huber.TateGauge.Normed`), the
spectral topology and spectral seminorm (`TauCeti.RingTheory.Huber.TateGauge.Spectral.Topology`,
`TauCeti.RingTheory.Huber.TateGauge.Spectral.Seminorm`), and the uniformization functor on Tate
rings and Tate Huber pairs (`TauCeti.RingTheory.Huber.TateGauge.Spectral.Uniformization`).

## Main definitions

* `RingTheory.TateGaugeNormInterop.uniformizationMap`: functoriality of the uniformization
  `Uniformization A →+* Uniformization B` for continuous homomorphisms of Tate rings.
* `RingTheory.TateGaugeNormInterop.pairUniformizationMap`: functoriality of Huber-pair
  uniformization `S.uniformization → T.uniformization`.
* `RingTheory.TateGaugeNormInterop.spectralTopRingEquiv`: continuous ring equivalence induced on
  spectral topologies by a topological ring isomorphism of Tate rings.
* `RingTheory.TateGaugeNormInterop.uniformizationRingEquiv`: topological ring isomorphism
  `A ≃+* Uniformization A` for a complete Hausdorff uniform Tate ring `A`.
* `RingTheory.TateGaugeNormInterop.padicTateNormDatum`: canonical Tate norm datum on `ℚ_[p]` with
  ring of definition `ℤ_[p]`, pseudo-uniformizer `p`, and radius `p⁻¹`.

## Main results

* `RingTheory.TateGaugeNormInterop.pseudoUniformizer_norm_lt_one_pos`: strict `0 < ‖ϖ‖ < 1` norm
  bounds and exact radius identification for `TauCeti.Huber.tateNormedPseudoUniformizer` and
  `TauCeti.Huber.tateRingNorm`.
* `RingTheory.TateGaugeNormInterop.tateRingNorm_powerBounded_iff_bounded`: an element of a
  Hausdorff Tate ring is power-bounded if and only if the `tateRingNorm` values of its powers are
  uniformly bounded.
* `RingTheory.TateGaugeNormInterop.isUniform_iff_exists_tateRingNorm_le_mul_spectralSeminorm`:
  a Hausdorff Tate ring is uniform if and only if its Tate gauge norm is bounded by a constant
  multiple of its spectral seminorm.
* `RingTheory.TateGaugeNormInterop.spectralTop_map_continuous_contractive`: any continuous ring
  homomorphism of Tate rings carrying the pseudo-uniformizer of one norm datum to that of another
  of equal radius induces a continuous spectral-topology map that is contractive for the spectral
  seminorms (without requiring compatibility of the chosen rings of definition).
* `RingTheory.TateGaugeNormInterop.uniformization_universal_powerBounded`: left-adjoint universal
  factorization of continuous homomorphisms out of a Tate ring into a complete Hausdorff uniform
  Huber ring, together with preservation of power-boundedness and spectral unit-ball capture.
* `RingTheory.TateGaugeNormInterop.uniformization_idempotent_on_uniform`: homeomorphism and
  Huber-pair isomorphism idempotence of uniformization on complete Hausdorff uniform Tate rings
  and pairs, plus general iterated idempotence `uniformization_uniformization_idempotent`.
* `RingTheory.TateGaugeNormInterop.padicTwo_tateGauge_witness`: concrete non-vacuity witness on
  `ℚ_[2]`.
-/

public section

open Filter Topology UniformSpace
open scoped Pointwise

namespace RingTheory.TateGaugeNormInterop

open TauCeti.Huber

/-! ### Section 1: Tate gauge ring norms and pseudo-uniformizer norm bounds -/

section TateGaugeNorms

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T1Space A]
  (d : TateNormDatum A)

/-- Multiplication by an integer power `ϖ ^ k` scales `tateRingNorm d` by `d.radius ^ k`. -/
theorem tateRingNorm_zpow_mul (k : ℤ) (x : A) :
    tateRingNorm d (((d.pseudoUniformizer ^ k : Aˣ) : A) * x) =
      d.radius ^ k * tateRingNorm d x := by
  simpa only [tateRingNorm_apply] using tateNorm_zpow_mul d k x

/-- Multiplication by a natural power `ϖ ^ n` scales `tateRingNorm d` by `d.radius ^ n`. -/
theorem tateRingNorm_pow_mul (n : ℕ) (x : A) :
    tateRingNorm d ((d.pseudoUniformizer : A) ^ n * x) = d.radius ^ n * tateRingNorm d x := by
  simpa using tateRingNorm_zpow_mul d (n : ℤ) x

/-- Multiplication by the pseudo-uniformizer scales `tateRingNorm d` by `d.radius`. -/
theorem tateRingNorm_pseudoUniformizer_mul (x : A) :
    tateRingNorm d ((d.pseudoUniformizer : A) * x) = d.radius * tateRingNorm d x := by
  simpa only [tateRingNorm_apply] using tateNorm_pseudoUniformizer_mul d x

/-- The Tate gauge ring norm is nonarchimedean (ultrametric). -/
theorem isNonarchimedean_tateRingNorm : IsNonarchimedean (tateRingNorm d) := by
  intro x y
  simpa only [tateRingNorm_apply] using isNonarchimedean_tateNorm d x y

/-- Closed ball characterization for `tateRingNorm d` at integer powers of the radius. -/
theorem tateRingNorm_le_zpow_iff {x : A} {n : ℤ} :
    tateRingNorm d x ≤ d.radius ^ n ↔
      ((d.pseudoUniformizer ^ (-n) : Aˣ) : A) * x ∈ d.ringOfDefinition := by
  simpa only [tateRingNorm_apply] using tateNorm_le_zpow_iff d (x := x) (n := n)

/-- Elements of the ring of definition have `tateRingNorm d` at most one. -/
theorem tateRingNorm_le_one_of_mem {x : A} (hx : x ∈ d.ringOfDefinition) :
    tateRingNorm d x ≤ 1 := by
  simpa only [tateRingNorm_apply] using tateNorm_le_one_of_mem d hx

/-- On a nonzero Hausdorff Tate ring, `tateRingNorm d 1 = 1`. -/
theorem tateRingNorm_one [Nontrivial A] : tateRingNorm d 1 = 1 := by
  simpa only [tateRingNorm_apply] using tateNorm_one d

/-- On a nonzero Hausdorff Tate ring, the pseudo-uniformizer has `tateRingNorm d` equal to
`d.radius`. -/
theorem tateRingNorm_pseudoUniformizer_eq_radius [Nontrivial A] :
    tateRingNorm d (d.pseudoUniformizer : A) = d.radius := by
  simpa using tateRingNorm_pseudoUniformizer_mul d 1

/-- On a nonzero Hausdorff Tate ring, `tateRingNorm d (ϖ ^ n) = d.radius ^ n`. -/
theorem tateRingNorm_pseudoUniformizer_pow [Nontrivial A] (n : ℕ) :
    tateRingNorm d ((d.pseudoUniformizer : A) ^ n) = d.radius ^ n := by
  simpa using tateRingNorm_pow_mul d n 1

/-- On a nonzero Hausdorff Tate ring, `tateRingNorm d (ϖ ^ k) = d.radius ^ k` for `k : ℤ`. -/
theorem tateRingNorm_pseudoUniformizer_zpow [Nontrivial A] (k : ℤ) :
    tateRingNorm d ((d.pseudoUniformizer ^ k : Aˣ) : A) = d.radius ^ k := by
  simpa using tateRingNorm_zpow_mul d k 1

/-- On a nonzero Hausdorff Tate ring, the norms `tateRingNorm d (ϖ ^ n)` are strictly
antitone in `n : ℕ`. -/
theorem strictAnti_tateRingNorm_pseudoUniformizer_pow [Nontrivial A] :
    StrictAnti fun n : ℕ ↦ tateRingNorm d ((d.pseudoUniformizer : A) ^ n) := by
  intro m n hmn
  simp only [tateRingNorm_pseudoUniformizer_pow]
  exact pow_lt_pow_right_of_lt_one₀ d.radius_pos d.radius_lt_one hmn

/-- On a nonzero Hausdorff Tate ring, `tateRingNorm d (ϖ ^ n) → 0` as `n → ∞`. -/
theorem tendsto_tateRingNorm_pseudoUniformizer_pow [Nontrivial A] :
    Tendsto (fun n : ℕ ↦ tateRingNorm d ((d.pseudoUniformizer : A) ^ n)) atTop (𝓝 0) := by
  simpa only [tateRingNorm_pseudoUniformizer_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one d.radius_pos.le d.radius_lt_one

/-- Spectral seminorm values are bounded above by `tateRingNorm d`. -/
theorem spectralSeminorm_le_tateRingNorm (x : A) :
    spectralSeminorm d x ≤ tateRingNorm d x := by
  simpa only [tateRingNorm_apply] using spectralSeminorm_le_tateNorm d x

end TateGaugeNorms

section NormedPseudoUniformizer

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [T2Space A] [Nontrivial A] (d : TateNormDatum A)

/-- **Strict pseudo-uniformizer norm bounds.** For a norm datum `d` on a nonzero Hausdorff Tate
ring with its additive uniformity, the multiplicative pseudo-uniformizer
`ϖ = tateNormedPseudoUniformizer d` for `tateNormedCommRing d` satisfies `0 < ‖ϖ‖ < 1`,
`‖ϖ‖ = d.radius`, and `0 < tateRingNorm d ϖ < 1`. -/
theorem pseudoUniformizer_norm_lt_one_pos :
    let _ := tateNormedCommRing d
    0 < ‖((tateNormedPseudoUniformizer d).unit : A)‖ ∧
      ‖((tateNormedPseudoUniformizer d).unit : A)‖ < 1 ∧
      ‖((tateNormedPseudoUniformizer d).unit : A)‖ = d.radius ∧
      0 < tateRingNorm d (d.pseudoUniformizer : A) ∧
      tateRingNorm d (d.pseudoUniformizer : A) < 1 := by
  let _ := tateNormedCommRing d
  have hnorm : ‖((tateNormedPseudoUniformizer d).unit : A)‖ = d.radius := by
    rw [tateNormedPseudoUniformizer_unit, norm_tateNormedCommRing, ← tateRingNorm_apply,
      tateRingNorm_pseudoUniformizer_eq_radius]
  refine ⟨hnorm.symm ▸ d.radius_pos, hnorm.symm ▸ d.radius_lt_one, hnorm, ?_, ?_⟩
  · rw [tateRingNorm_pseudoUniformizer_eq_radius]; exact d.radius_pos
  · rw [tateRingNorm_pseudoUniformizer_eq_radius]; exact d.radius_lt_one

/-- Exact integer-power scaling law for `tateNormedPseudoUniformizer d` inside
`tateNormedCommRing d`. -/
theorem tateNormedPseudoUniformizer_norm_zpow_mul (k : ℤ) (x : A) :
    let _ := tateNormedCommRing d
    ‖(((tateNormedPseudoUniformizer d).unit ^ k : Aˣ) : A) * x‖ = d.radius ^ k * ‖x‖ := by
  let _ := tateNormedCommRing d
  simpa only [tateNormedPseudoUniformizer_unit, norm_tateNormedCommRing] using
    tateNorm_zpow_mul d k x

/-- **Shell localization for `tateRingNorm d`**: every nonzero element `x` of a nonzero Hausdorff
Tate ring has a unique integer rescaling `ϖ ^ n * x` landing in the shell
`d.radius < tateRingNorm d (ϖ ^ n * x) ≤ 1`. -/
theorem existsUnique_tateRingNorm_zpow_mul_mem_Ioc {x : A} (hx : x ≠ 0) :
    ∃! n : ℤ,
      tateRingNorm d (((d.pseudoUniformizer ^ n : Aˣ) : A) * x) ∈ Set.Ioc d.radius 1 := by
  let _ := tateNormedCommRing d
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hshell := (tateNormedPseudoUniformizer d).existsUnique_norm_zpow_smul_mem_Ioc hnx
  have hrad : ‖((tateNormedPseudoUniformizer d).unit : A)‖ = d.radius :=
    (pseudoUniformizer_norm_lt_one_pos d).2.2.1
  simpa only [smul_eq_mul, tateNormedPseudoUniformizer_unit, norm_tateNormedCommRing,
    ← tateRingNorm_apply, tateRingNorm_pseudoUniformizer_eq_radius, hrad] using hshell

end NormedPseudoUniformizer

/-! ### Section 2: Boundedness, power-boundedness, and uniformity via `tateRingNorm` -/

section PowerBoundedCriteria

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T1Space A]
  (d : TateNormDatum A)

/-- **Gauge-norm characterization of bounded subsets.** A subset `S ⊆ A` of a Hausdorff Tate ring
with norm datum `d` is topologically bounded if and only if `tateRingNorm d` is uniformly bounded
on `S`. -/
theorem isBounded_iff_exists_tateRingNorm_le {S : Set A} :
    IsBounded S ↔ ∃ C : ℝ, ∀ x ∈ S, tateRingNorm d x ≤ C := by
  constructor
  · intro hS
    obtain ⟨k, hk⟩ := hS.exists_pow_mul_subset d.isTopologicallyNilpotent_pseudoUniformizer
      (d.isOpen_ringOfDefinition.mem_nhds d.ringOfDefinition.zero_mem)
    refine ⟨d.radius ^ (-(k : ℤ)), fun x hx ↦ ?_⟩
    rw [tateRingNorm_le_zpow_iff, neg_neg, zpow_natCast, Units.val_pow_eq_pow_val]
    exact hk (Set.mul_mem_mul rfl hx)
  · rintro ⟨C, hC⟩
    refine isBounded_iff.mpr fun U hU ↦ ?_
    obtain ⟨ε, hε, hεU⟩ := (tateNorm_hasBasis_nhds_zero d).mem_iff.mp hU
    let M : ℝ := max C 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hδ : 0 < ε / M := div_pos hε hM
    refine ⟨{v | tateNorm d v < ε / M}, (tateNorm_hasBasis_nhds_zero d).mem_of_mem hδ, ?_⟩
    rintro _ ⟨v, hv, x, hx, rfl⟩
    refine hεU ?_
    change tateNorm d (v * x) < ε
    have hv' : tateNorm d v < ε / M := hv
    have hx' : tateNorm d x ≤ M := by
      simpa only [tateRingNorm_apply] using (hC x hx).trans (le_max_left C 1)
    calc
      tateNorm d (v * x) ≤ tateNorm d v * tateNorm d x := map_mul_le_mul _ v x
      _ ≤ tateNorm d v * M := mul_le_mul_of_nonneg_left hx' (apply_nonneg _ v)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hv' hM
      _ = ε := div_mul_cancel₀ ε hM.ne'

/-- **Power-boundedness criterion under `tateRingNorm`.** An element `x` of a Hausdorff Tate ring
with norm datum `d` is power-bounded if and only if the gauge norms `tateRingNorm d (x ^ n)` stay
uniformly bounded across all `n : ℕ`. -/
theorem tateRingNorm_powerBounded_iff_bounded {x : A} :
    IsPowerBounded x ↔ ∃ C : ℝ, ∀ n : ℕ, tateRingNorm d (x ^ n) ≤ C := by
  rw [isPowerBounded_iff, isBounded_iff_exists_tateRingNorm_le d]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- Every element of `tateRingNorm d` at most one is power-bounded. -/
theorem isPowerBounded_of_tateRingNorm_le_one {x : A} (hx : tateRingNorm d x ≤ 1) :
    IsPowerBounded x := by
  refine (tateRingNorm_powerBounded_iff_bounded d).mpr ⟨1, fun n ↦ ?_⟩
  induction n with
  | zero =>
    simpa only [pow_zero, tateRingNorm_apply] using tateNorm_one_le d
  | succ n ih =>
    rw [pow_succ]
    calc
      tateRingNorm d (x ^ n * x) ≤ tateRingNorm d (x ^ n) * tateRingNorm d x :=
        map_mul_le_mul _ _ _
      _ ≤ 1 * 1 := mul_le_mul ih hx (apply_nonneg _ x) zero_le_one
      _ = 1 := one_mul 1

omit [T1Space A] in
/-- In a uniform Tate ring, an element is power-bounded if and only if its spectral seminorm is at
most one. -/
theorem isPowerBounded_iff_spectralSeminorm_le_one_of_isUniform [IsUniform A] {x : A} :
    IsPowerBounded x ↔ spectralSeminorm d x ≤ 1 := by
  have : IsTateRing A := d.isTateRing
  have hhom : IsHomeomorph (toSpectralTop A) :=
    SpectralTop.isHomeomorph_toSpectralTop_iff.mpr inferInstance
  have hinv : Continuous (toSpectralTop A).symm :=
    (hhom.homeomorph _).symm.continuous.congr fun y ↦
      (hhom.homeomorph _).symm_apply_eq.mpr (by simp)
  rw [← isPowerBounded_ringEquiv_iff (toSpectralTop A) SpectralTop.continuous_toSpectralTop hinv,
    SpectralTop.isPowerBounded_toSpectralTop_iff d]

/-- **Uniformity criterion via Tate gauge and spectral seminorms.** A Hausdorff Tate ring with
norm datum `d` is uniform if and only if `tateRingNorm d` is bounded by a constant multiple of
`spectralSeminorm d`. -/
theorem isUniform_iff_exists_tateRingNorm_le_mul_spectralSeminorm :
    IsUniform A ↔ ∃ C : ℝ, 0 < C ∧ ∀ x : A, tateRingNorm d x ≤ C * spectralSeminorm d x := by
  have : IsTateRing A := d.isTateRing
  constructor
  · intro hU
    obtain ⟨B, hB⟩ := (isBounded_iff_exists_tateRingNorm_le d).mp (isUniform_iff.mp hU)
    let M : ℝ := max B 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    refine ⟨M / d.radius, div_pos hM d.radius_pos, fun x ↦ ?_⟩
    rcases (apply_nonneg (spectralSeminorm d) x).eq_or_lt with hzero | hpos
    · have hsp0 : spectralSeminorm d x = 0 := hzero.symm
      have hhom : IsHomeomorph (toSpectralTop A) :=
        SpectralTop.isHomeomorph_toSpectralTop_iff.mpr hU
      have hinsep : Inseparable (toSpectralTop A x) (toSpectralTop A 0) := by
        rw [map_zero, ← specializes_iff_inseparable,
          (SpectralTop.hasBasis_nhds_zero_spectralSeminorm d).specializes_iff]
        intro ε hε
        exact ⟨x, by simp [hsp0, hε], rfl⟩
      have hmem : x ∈ closure ({0} : Set A) := by
        have hspec : Specializes (0 : A) x :=
          (hhom.isInducing.inseparable_iff.mp hinsep).symm.specializes
        exact specializes_iff_mem_closure.mp hspec
      have hx0 : tateRingNorm d x = 0 := by
        simpa only [tateRingNorm_apply] using (tateNorm_eq_zero_iff d).mpr hmem
      simp [hx0, hsp0]
    · obtain ⟨n, hn, -⟩ :=
        TauCeti.existsUnique_zpow_mul_mem_Ioc d.radius_pos d.radius_lt_one hpos
      have hpb : IsPowerBounded (((d.pseudoUniformizer ^ n : Aˣ) : A) * x) := by
        rw [isPowerBounded_iff_spectralSeminorm_le_one_of_isUniform d, spectralSeminorm_zpow_mul]
        exact hn.2
      have hle : tateRingNorm d (((d.pseudoUniformizer ^ n : Aˣ) : A) * x) ≤ M :=
        (hB _ hpb).trans (le_max_left B 1)
      rw [tateRingNorm_zpow_mul] at hle
      have hrn : 0 < d.radius ^ n := zpow_pos d.radius_pos n
      have hstep : tateRingNorm d x ≤ M / d.radius ^ n := (le_div_iff₀' hrn).mpr hle
      have hrlt : d.radius / d.radius ^ n < spectralSeminorm d x := by
        rw [div_lt_iff₀ hrn, mul_comm]
        exact hn.1
      have hdiv_le : M / d.radius ^ n ≤ (M / d.radius) * spectralSeminorm d x := by
        have h1 : M / d.radius ^ n = (M / d.radius) * (d.radius / d.radius ^ n) := by
          field_simp [d.radius_pos.ne', hrn.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left hrlt.le (div_pos hM d.radius_pos).le
      exact hstep.trans hdiv_le
  · rintro ⟨C, -, hC⟩
    rw [isUniform_iff, isBounded_iff_exists_tateRingNorm_le d]
    refine ⟨max C 0, fun x hx ↦ ?_⟩
    have hsp : spectralSeminorm d x ≤ 1 := spectralSeminorm_le_one_of_isPowerBounded d hx
    calc
      tateRingNorm d x ≤ C * spectralSeminorm d x := hC x
      _ ≤ max C 0 * spectralSeminorm d x :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (apply_nonneg _ x)
      _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left hsp (le_max_right C 0)
      _ = max C 0 := mul_one _

end PowerBoundedCriteria

/-! ### Section 3: Spectral seminorm power-multiplicativity and contractive spectral maps -/

section SpectralContraction

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

/-- Power-multiplicativity of `spectralSeminorm d` in explicit equation form. -/
theorem spectralSeminorm_pow_eq (d : TateNormDatum A) (x : A) {n : ℕ} (hn : 0 < n) :
    spectralSeminorm d (x ^ n) = spectralSeminorm d x ^ n :=
  isPowMul_spectralSeminorm d x hn

/-- If `tateRingNorm d` is already power-multiplicative, then it coincides pointwise with
`spectralSeminorm d`. -/
theorem spectralSeminorm_eq_tateRingNorm_of_isPowMul [T1Space A] (d : TateNormDatum A)
    (hpm : IsPowMul (tateRingNorm d)) (x : A) :
    spectralSeminorm d x = tateRingNorm d x := by
  rw [spectralSeminorm_apply, tateRingNorm_apply]
  exact smoothingFun_of_powMul (tateNorm d) (tateNorm_one_le d)
    (fun n hn ↦ by simpa only [← tateRingNorm_apply] using hpm x hn)

/-- A Hausdorff Tate ring whose gauge norm `tateRingNorm d` is power-multiplicative is uniform. -/
theorem isUniform_of_isPowMul_tateRingNorm [T1Space A] (d : TateNormDatum A)
    (hpm : IsPowMul (tateRingNorm d)) : IsUniform A := by
  refine (isUniform_iff_exists_tateRingNorm_le_mul_spectralSeminorm d).mpr ⟨1, one_pos, fun x ↦ ?_⟩
  rw [one_mul, spectralSeminorm_eq_tateRingNorm_of_isPowMul d hpm x]

/-- Every continuous ring homomorphism between Tate rings carrying `dA.pseudoUniformizer` to
`dB.pseudoUniformizer` with equal radii satisfies a bounded-multiplier inequality on `tateNorm`. -/
private theorem exists_tateNorm_map_le_mul (dA : TateNormDatum A) (dB : TateNormDatum B)
    {φ : A →+* B} (hφ : Continuous φ)
    (hϖ : φ dA.pseudoUniformizer = dB.pseudoUniformizer) (hr : dB.radius = dA.radius) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : A, tateNorm dB (φ x) ≤ C * tateNorm dA x := by
  have hu : Units.map (φ : A →* B) dA.pseudoUniformizer = dB.pseudoUniformizer := Units.ext hϖ
  have hmap (m : ℤ) :
      φ ((dA.pseudoUniformizer ^ m : Aˣ) : A) = ((dB.pseudoUniformizer ^ m : Bˣ) : B) := by
    rw [← hu, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]
  have hpre : φ ⁻¹' (dB.ringOfDefinition : Set B) ∈ 𝓝 (0 : A) := by
    have h0 : φ 0 ∈ (dB.ringOfDefinition : Set B) := by
      simp
    exact (dB.isOpen_ringOfDefinition.preimage hφ).mem_nhds h0
  obtain ⟨k, -, hk⟩ := dA.hasBasis_nhds_zero.mem_iff.mp hpre
  refine ⟨dA.radius ^ (-(k : ℤ)), zpow_pos dA.radius_pos _, fun x ↦ ?_⟩
  have ha : 0 ≤ dA.radius⁻¹ := (inv_pos.mpr dA.radius_pos).le
  rw [tateNorm_apply, tateNorm_apply, hr]
  refine le_of_forall_gt fun t ht ↦ ?_
  have hpos : 0 < dA.radius ^ (-(k : ℤ)) := zpow_pos dA.radius_pos _
  have ht' : tateGauge dA.ringOfDefinition dA.pseudoUniformizer dA.radius⁻¹ x <
      t / dA.radius ^ (-(k : ℤ)) := (lt_div_iff₀' hpos).mpr ht
  obtain ⟨n, hn, hnt⟩ := (tateGauge_lt_iff ha (dA.exists_zpow_mul_mem x)).mp ht'
  have hmemA :
      ((dA.pseudoUniformizer ^ (-(k : ℤ)) : Aˣ) : A) *
        (((dA.pseudoUniformizer ^ (k - n) : Aˣ) : A) * x) ∈ dA.ringOfDefinition := by
    have hpow : (dA.pseudoUniformizer ^ (-(k : ℤ)) : Aˣ) * (dA.pseudoUniformizer ^ (k - n) : Aˣ) =
        dA.pseudoUniformizer ^ (-n) := by
      rw [← zpow_add]
      congr 1
      ring
    rw [← mul_assoc, ← Units.val_mul, hpow]
    exact hn
  have hmemB : φ (((dA.pseudoUniformizer ^ (k - n) : Aˣ) : A) * x) ∈ dB.ringOfDefinition :=
    hk hmemA
  rw [map_mul, hmap] at hmemB
  have hmemB' : ((dB.pseudoUniformizer ^ (-(n - k) : ℤ) : Bˣ) : B) * φ x ∈ dB.ringOfDefinition := by
    simpa [neg_sub] using hmemB
  have hleB : tateGauge dB.ringOfDefinition dB.pseudoUniformizer dA.radius⁻¹ (φ x) ≤
      (dA.radius⁻¹) ^ (-(n - k) : ℤ) := tateGauge_le_zpow ha hmemB'
  have hrad_eq : (dA.radius⁻¹) ^ (-(n - k) : ℤ) =
      dA.radius ^ (-(k : ℤ)) * (dA.radius⁻¹) ^ (-n) := by
    rw [inv_zpow', inv_zpow', neg_neg, neg_neg, zpow_sub₀ dA.radius_pos.ne',
      zpow_neg, div_eq_inv_mul, mul_comm]
  rw [hrad_eq] at hleB
  have hlt : dA.radius ^ (-(k : ℤ)) * (dA.radius⁻¹) ^ (-n) < t := (lt_div_iff₀' hpos).mp hnt
  exact hleB.trans_lt hlt

/-- **Ring-level spectral contraction from continuity alone.** Any continuous ring homomorphism
`φ : A →+* B` matching pseudo-uniformizers and radii of norm data `dA` and `dB` is contractive
for the spectral seminorms, with no assumption that `φ(dA.ringOfDefinition) ⊆ dB.ringOfDefinition`.
-/
theorem spectralSeminorm_map_le_of_continuous (dA : TateNormDatum A) (dB : TateNormDatum B)
    {φ : A →+* B} (hφ : Continuous φ)
    (hϖ : φ dA.pseudoUniformizer = dB.pseudoUniformizer) (hr : dB.radius = dA.radius) (x : A) :
    spectralSeminorm dB (φ x) ≤ spectralSeminorm dA x := by
  obtain ⟨C, -, hC⟩ := exists_tateNorm_map_le_mul dA dB hφ hϖ hr
  rw [spectralSeminorm_apply, spectralSeminorm_apply]
  exact φ.smoothingFun_map_le_of_le_mul (tateNorm_one_le dA) hC x

/-- **Continuity and spectral contractivity of `SpectralTop.map`.** A continuous homomorphism
`φ : A →+* B` between Tate rings matching the pseudo-uniformizers and radii of norm data `dA, dB`
induces a continuous map `SpectralTop.map φ : SpectralTop A →+* SpectralTop B` that is contractive
with respect to `spectralSeminorm dA` and `spectralSeminorm dB`. -/
theorem spectralTop_map_continuous_contractive
    [IsTateRing A] [IsTateRing B]
    (dA : TateNormDatum A) (dB : TateNormDatum B)
    {φ : A →+* B} (hφ : Continuous φ)
    (hϖ : φ dA.pseudoUniformizer = dB.pseudoUniformizer) (hr : dB.radius = dA.radius) :
    Continuous (SpectralTop.map φ) ∧
      ∀ x : SpectralTop A,
        spectralSeminorm dB ((toSpectralTop B).symm (SpectralTop.map φ x)) ≤
          spectralSeminorm dA ((toSpectralTop A).symm x) := by
  refine ⟨SpectralTop.continuous_map hφ, fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (toSpectralTop A).surjective x
  simp only [SpectralTop.map_apply, RingEquiv.symm_apply_apply]
  exact spectralSeminorm_map_le_of_continuous dA dB hφ hϖ hr a

/-- A continuous homomorphism of Tate rings preserves bounded subsets when the target is Huber. -/
theorem isBounded_image_of_continuous_tate [IsTateRing A] [IsHuberRing B]
    {φ : A →+* B} (hφ : Continuous φ) {S : Set A} (hS : IsBounded S) :
    IsBounded (φ '' S) := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := B)
  have hpre : φ ⁻¹' (P.ringOfDefinition : Set B) ∈ 𝓝 (0 : A) := by
    have h0 : φ 0 ∈ (P.ringOfDefinition : Set B) := by
      simp
    exact (P.isOpen_ringOfDefinition.preimage hφ).mem_nhds h0
  obtain ⟨k, hk⟩ := hS.exists_pow_mul_subset hϖ.isTopologicallyNilpotent hpre
  obtain ⟨u, hu⟩ := hϖ.isUnit.map φ
  let c : B := ((u⁻¹ : Bˣ) : B) ^ k
  have hcB : IsBounded (c • (P.ringOfDefinition : Set B)) := by
    refine isBounded_iff.mpr fun U hU ↦ ?_
    have hcU : (c * ·) ⁻¹' U ∈ 𝓝 (0 : B) :=
      (continuous_const_mul c).tendsto' 0 0 (mul_zero c) hU
    obtain ⟨V, hV, hVB⟩ := isBounded_iff.mp P.isBounded_ringOfDefinition _ hcU
    refine ⟨V, hV, ?_⟩
    rintro _ ⟨v, hv, _, ⟨b, hb, rfl⟩, rfl⟩
    have hvb : c * (v * b) ∈ U := hVB (Set.mul_mem_mul hv hb)
    simpa [smul_eq_mul, mul_left_comm] using hvb
  refine hcB.subset ?_
  rintro _ ⟨s, hs, rfl⟩
  have hmem : (φ ϖ) ^ k * φ s ∈ P.ringOfDefinition := by
    have h := hk (Set.mul_mem_mul rfl hs)
    simpa [Set.mem_preimage, map_mul, map_pow] using h
  refine ⟨(φ ϖ) ^ k * φ s, hmem, ?_⟩
  simp only [c, smul_eq_mul, ← hu, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]

/-- A continuous ring homomorphism from a Tate ring to a Huber ring preserves power-bounded
elements. -/
theorem isPowerBounded_map_of_continuous_tate [IsTateRing A] [IsHuberRing B]
    {φ : A →+* B} (hφ : Continuous φ) {x : A} (hx : IsPowerBounded x) :
    IsPowerBounded (φ x) := by
  rw [isPowerBounded_iff] at hx ⊢
  have hrange : Set.range ((φ x) ^ · : ℕ → B) = φ '' Set.range (x ^ · : ℕ → A) := by
    ext b
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨x ^ n, ⟨n, rfl⟩, map_pow φ x n⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (map_pow φ x n).symm⟩
  rw [hrange]
  exact isBounded_image_of_continuous_tate hφ hx

/-- `SpectralTop.map φ` preserves power-bounded elements for any continuous homomorphism `φ` of
Tate rings. -/
theorem isPowerBounded_spectralTop_map [IsTateRing A] [IsTateRing B]
    {φ : A →+* B} (hφ : Continuous φ) {x : SpectralTop A} (hx : IsPowerBounded x) :
    IsPowerBounded (SpectralTop.map φ x) :=
  isPowerBounded_map_of_continuous_tate (SpectralTop.continuous_map hφ) hx

/-- A ring isomorphism induces a ring equivalence of spectral-topology type synonyms. -/
def spectralTopRingEquiv (e : A ≃+* B) : SpectralTop A ≃+* SpectralTop B :=
  (toSpectralTop A).symm.trans (e.trans (toSpectralTop B))

omit [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace B] [IsTopologicalRing B] in
/-- Evaluation of `spectralTopRingEquiv e` on `toSpectralTop A a`. -/
@[simp]
theorem spectralTopRingEquiv_apply (e : A ≃+* B) (a : A) :
    spectralTopRingEquiv e (toSpectralTop A a) = toSpectralTop B (e a) := by
  simp [spectralTopRingEquiv]

omit [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace B] [IsTopologicalRing B] in
/-- Evaluation of `(spectralTopRingEquiv e).symm` on `toSpectralTop B b`. -/
@[simp]
theorem spectralTopRingEquiv_symm_apply (e : A ≃+* B) (b : B) :
    (spectralTopRingEquiv e).symm (toSpectralTop B b) = toSpectralTop A (e.symm b) := by
  simp [spectralTopRingEquiv]

/-- A topological ring isomorphism of Tate rings induces a homeomorphism on spectral topologies. -/
theorem isHomeomorph_spectralTopRingEquiv [IsTateRing A] [IsTateRing B]
    (e : A ≃+* B) (he : Continuous e) (he' : Continuous e.symm) :
    IsHomeomorph (spectralTopRingEquiv e) := by
  have h1 : Continuous (spectralTopRingEquiv e) := by
    have : (spectralTopRingEquiv e : SpectralTop A → SpectralTop B) =
        SpectralTop.map (e : A →+* B) := by
      funext x
      obtain ⟨a, rfl⟩ := (toSpectralTop A).surjective x
      simp
    rw [this]
    exact SpectralTop.continuous_map he
  have h2 : Continuous (spectralTopRingEquiv e).symm := by
    have : ((spectralTopRingEquiv e).symm : SpectralTop B → SpectralTop A) =
        SpectralTop.map (e.symm : B →+* A) := by
      funext y
      obtain ⟨b, rfl⟩ := (toSpectralTop B).surjective y
      simp
    rw [this]
    exact SpectralTop.continuous_map he'
  exact (Homeomorph.mk (spectralTopRingEquiv e).toEquiv h1 h2).isHomeomorph

end SpectralContraction

/-! ### Section 4: Uniformization functoriality, universal property, and idempotence -/

section UniformizationUniversal

variable {A B C : Type*}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]

/-- An element of a Tate ring has power-bounded image in `Uniformization A` if and only if its
spectral seminorm is at most one. -/
theorem isPowerBounded_toUniformization_iff (d : TateNormDatum A) {x : A} :
    IsPowerBounded (toUniformization A x) ↔ spectralSeminorm d x ≤ 1 := by
  rw [toUniformization_apply, isPowerBounded_completion_coe_iff,
    SpectralTop.isPowerBounded_toSpectralTop_iff d]

/-- **Universal factorization and power-boundedness under uniformization.** For any continuous
ring homomorphism `φ : A →+* B` from a Tate ring `A` into a complete Hausdorff uniform Huber ring
`B`:
1. `φ` factors uniquely through `toUniformization A` via a continuous ring homomorphism
   `Uniformization A →+* B` (namely `Uniformization.lift φ hφ`);
2. `Uniformization.lift φ hφ` preserves power-bounded elements; and
3. every element `a : A` with `spectralSeminorm d a ≤ 1` for any norm datum `d` maps to a
   power-bounded element `φ a` in `B`. -/
theorem uniformization_universal_powerBounded
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [CompleteSpace B] [T0Space B] [IsHuberRing B] [IsUniform B]
    {φ : A →+* B} (hφ : Continuous φ) :
    (∃! ψ : Uniformization A →+* B,
        Continuous ψ ∧ ψ.comp (toUniformization A) = φ) ∧
      (∀ x : Uniformization A,
        IsPowerBounded x → IsPowerBounded (Uniformization.lift φ hφ x)) ∧
      (∀ (d : TateNormDatum A) (a : A),
        spectralSeminorm d a ≤ 1 → IsPowerBounded (φ a)) := by
  refine ⟨⟨Uniformization.lift φ hφ,
      ⟨Uniformization.continuous_lift φ hφ, Uniformization.lift_comp_toUniformization φ hφ⟩,
      fun ψ ⟨hψc, hψeq⟩ ↦ Uniformization.ringHom_ext hψc (Uniformization.continuous_lift φ hφ)
        (hψeq.trans (Uniformization.lift_comp_toUniformization φ hφ).symm)⟩,
    fun x hx ↦ isPowerBounded_map_of_continuous_tate (Uniformization.continuous_lift φ hφ) hx,
    fun d a ha ↦ ?_⟩
  have hpb : IsPowerBounded (toUniformization A a) :=
    (isPowerBounded_toUniformization_iff d).mpr ha
  simpa only [Uniformization.lift_toUniformization] using
    isPowerBounded_map_of_continuous_tate (Uniformization.continuous_lift φ hφ) hpb

/-- Functoriality of uniformization at the ring level: a continuous homomorphism `φ : A →+* B`
between Tate rings induces `uniformizationMap φ hφ : Uniformization A →+* Uniformization B`. -/
noncomputable def uniformizationMap
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    (φ : A →+* B) (hφ : Continuous φ) : Uniformization A →+* Uniformization B :=
  Uniformization.lift ((toUniformization B).comp φ) (continuous_toUniformization.comp hφ)

/-- Unfolding definition of `uniformizationMap`. -/
theorem uniformizationMap_def
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    (φ : A →+* B) (hφ : Continuous φ) :
    uniformizationMap φ hφ =
      Uniformization.lift ((toUniformization B).comp φ) (continuous_toUniformization.comp hφ) := by
  rfl

/-- `uniformizationMap φ hφ` is continuous. -/
@[fun_prop]
theorem continuous_uniformizationMap
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    (φ : A →+* B) (hφ : Continuous φ) : Continuous (uniformizationMap φ hφ) :=
  Uniformization.continuous_lift _ _

/-- Naturality of `toUniformization` with respect to `uniformizationMap` (pointwise). -/
@[simp]
theorem uniformizationMap_toUniformization
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    (φ : A →+* B) (hφ : Continuous φ) (a : A) :
    uniformizationMap φ hφ (toUniformization A a) = toUniformization B (φ a) :=
  Uniformization.lift_toUniformization _ _ a

/-- Naturality of `toUniformization` with respect to `uniformizationMap` (as ring homs). -/
@[simp]
theorem uniformizationMap_comp_toUniformization
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    (φ : A →+* B) (hφ : Continuous φ) :
    (uniformizationMap φ hφ).comp (toUniformization A) = (toUniformization B).comp φ :=
  Uniformization.lift_comp_toUniformization _ _

/-- `uniformizationMap` preserves identities. -/
@[simp]
theorem uniformizationMap_id :
    uniformizationMap (RingHom.id A) continuous_id = RingHom.id (Uniformization A) :=
  Uniformization.ringHom_ext (continuous_uniformizationMap _ _) continuous_id (by simp)

/-- `uniformizationMap` preserves composition. -/
theorem uniformizationMap_comp
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsTateRing C]
    {ψ : B →+* C} (hψ : Continuous ψ) {φ : A →+* B} (hφ : Continuous φ) :
    uniformizationMap (ψ.comp φ) (hψ.comp hφ) =
      (uniformizationMap ψ hψ).comp (uniformizationMap φ hφ) := by
  refine Uniformization.ringHom_ext (continuous_uniformizationMap _ _)
    ((continuous_uniformizationMap _ _).comp (continuous_uniformizationMap _ _)) ?_
  ext a
  simp

/-- Functoriality of uniformization at the Huber-pair level. -/
noncomputable def pairUniformizationMap
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    {S : Pair A} {T : Pair B} (f : Pair.Hom S T) :
    Pair.Hom S.uniformization T.uniformization :=
  (T.uniformizationHom.comp f).uniformizationLift

/-- The underlying ring homomorphism of `pairUniformizationMap f` is `uniformizationMap`. -/
@[simp]
theorem toRingHom_pairUniformizationMap
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    {S : Pair A} {T : Pair B} (f : Pair.Hom S T) :
    (pairUniformizationMap f).toRingHom =
      uniformizationMap f.toRingHom f.continuous_toRingHom := by
  rw [pairUniformizationMap, Pair.Hom.toRingHom_uniformizationLift, uniformizationMap_def]
  simp [Pair.Hom.toRingHom_comp]

/-- Naturality of `Pair.uniformizationHom` with respect to `pairUniformizationMap`. -/
@[simp]
theorem pairUniformizationMap_comp_uniformizationHom
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    {S : Pair A} {T : Pair B} (f : Pair.Hom S T) :
    (pairUniformizationMap f).comp S.uniformizationHom = T.uniformizationHom.comp f :=
  Pair.Hom.uniformizationLift_comp_uniformizationHom _

/-- `pairUniformizationMap` preserves identities. -/
@[simp]
theorem pairUniformizationMap_id (S : Pair A) :
    pairUniformizationMap (Pair.Hom.id S) = Pair.Hom.id S.uniformization :=
  Pair.Hom.ext_uniformization (by simp [Pair.Hom.comp_id, Pair.Hom.id_comp])

/-- `pairUniformizationMap` preserves composition. -/
theorem pairUniformizationMap_comp
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsTateRing C]
    {S : Pair A} {T : Pair B} {U : Pair C} (g : Pair.Hom T U) (f : Pair.Hom S T) :
    pairUniformizationMap (g.comp f) =
      (pairUniformizationMap g).comp (pairUniformizationMap f) := by
  refine Pair.Hom.ext_uniformization ?_
  calc
    (pairUniformizationMap (g.comp f)).comp S.uniformizationHom =
        U.uniformizationHom.comp (g.comp f) :=
      pairUniformizationMap_comp_uniformizationHom (g.comp f)
    _ = (U.uniformizationHom.comp g).comp f := (Pair.Hom.comp_assoc _ _ _).symm
    _ = ((pairUniformizationMap g).comp T.uniformizationHom).comp f := by
      rw [pairUniformizationMap_comp_uniformizationHom]
    _ = (pairUniformizationMap g).comp (T.uniformizationHom.comp f) := Pair.Hom.comp_assoc _ _ _
    _ = (pairUniformizationMap g).comp ((pairUniformizationMap f).comp S.uniformizationHom) := by
      rw [pairUniformizationMap_comp_uniformizationHom]
    _ = ((pairUniformizationMap g).comp (pairUniformizationMap f)).comp S.uniformizationHom :=
      (Pair.Hom.comp_assoc _ _ _).symm

end UniformizationUniversal

section UniformizationIdempotence

variable (A : Type*) [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T0Space A] [IsUniform A]

/-- The canonical topological ring equivalence `A ≃+* Uniformization A` for a complete Hausdorff
uniform Tate ring `A`. -/
noncomputable def uniformizationRingEquiv : A ≃+* Uniformization A where
  toFun := toUniformization A
  invFun := Uniformization.lift (RingHom.id A) continuous_id
  left_inv x := by simp
  right_inv y := by
    have hcomp :
        (toUniformization A).comp (Uniformization.lift (RingHom.id A) continuous_id) =
          RingHom.id (Uniformization A) :=
      Uniformization.ringHom_ext
        (continuous_toUniformization.comp (Uniformization.continuous_lift _ _)) continuous_id
        (RingHom.ext fun x ↦ by simp)
    exact RingHom.congr_fun hcomp y
  map_mul' := map_mul (toUniformization A)
  map_add' := map_add (toUniformization A)

/-- Forward evaluation of `uniformizationRingEquiv A`. -/
@[simp]
theorem uniformizationRingEquiv_apply (x : A) :
    uniformizationRingEquiv A x = toUniformization A x := by
  rfl

/-- Inverse evaluation of `uniformizationRingEquiv A`. -/
@[simp]
theorem uniformizationRingEquiv_symm_apply (y : Uniformization A) :
    (uniformizationRingEquiv A).symm y = Uniformization.lift (RingHom.id A) continuous_id y := by
  rfl

/-- `uniformizationRingEquiv A` is continuous. -/
@[fun_prop]
theorem continuous_uniformizationRingEquiv : Continuous (uniformizationRingEquiv A) := by
  exact continuous_toUniformization

/-- `(uniformizationRingEquiv A).symm` is continuous. -/
@[fun_prop]
theorem continuous_uniformizationRingEquiv_symm : Continuous (uniformizationRingEquiv A).symm := by
  exact Uniformization.continuous_lift _ _

variable {A}

/-- **Idempotence of uniformization on complete Hausdorff uniform Tate rings and pairs.**
When `A` is complete, Hausdorff, and uniform, `toUniformization A` is a homeomorphism and
`S.uniformizationHom` is an isomorphism of Huber pairs with inverse
`(Pair.Hom.id S).uniformizationLift`. -/
theorem uniformization_idempotent_on_uniform (S : Pair A) :
    IsHomeomorph (toUniformization A) ∧
      (Pair.Hom.id S).uniformizationLift.comp S.uniformizationHom = Pair.Hom.id S ∧
      S.uniformizationHom.comp (Pair.Hom.id S).uniformizationLift =
        Pair.Hom.id S.uniformization :=
  ⟨isHomeomorph_toUniformization,
    Pair.Hom.uniformizationLift_comp_uniformizationHom (Pair.Hom.id S),
    Pair.uniformizationHom_comp_uniformizationLift_id S⟩

end UniformizationIdempotence

section IteratedIdempotence

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]

/-- **General iterated idempotence of uniformization.** For every Tate Huber pair `S` (without
assuming completeness, separation, or uniformity on `A`), applying uniformization a second time
yields an isomorphism of Huber pairs and a homeomorphism on underlying rings. -/
theorem uniformization_uniformization_idempotent (S : Pair A) :
    IsHomeomorph (toUniformization (Uniformization A)) ∧
      (Pair.Hom.id S.uniformization).uniformizationLift.comp S.uniformization.uniformizationHom =
        Pair.Hom.id S.uniformization ∧
      S.uniformization.uniformizationHom.comp (Pair.Hom.id S.uniformization).uniformizationLift =
        Pair.Hom.id S.uniformization.uniformization :=
  uniformization_idempotent_on_uniform S.uniformization

end IteratedIdempotence

/-! ### Section 5: Concrete `p`-adic non-vacuity witnesses -/

section PadicWitness

/-- The canonical Tate norm datum on `ℚ_[p]` with ring of definition `ℤ_[p]`, pseudo-uniformizer
`p`, and radius `(p : ℝ)⁻¹`. -/
noncomputable def padicTateNormDatum (p : ℕ) [Fact p.Prime] : TateNormDatum ℚ_[p] where
  ringOfDefinition := _root_.PadicInt.subring p
  isOpen_ringOfDefinition := by
    rw [← Padic.pairOfDefinition_ringOfDefinition (p := p)]
    exact (Padic.pairOfDefinition (p := p)).isOpen_ringOfDefinition
  isBounded_ringOfDefinition := by
    rw [← Padic.pairOfDefinition_ringOfDefinition (p := p)]
    exact (Padic.pairOfDefinition (p := p)).isBounded_ringOfDefinition
  pseudoUniformizer := (Padic.isPseudoUniformizer_p (p := p)).isUnit.unit
  isTopologicallyNilpotent_pseudoUniformizer :=
    (Padic.isPseudoUniformizer_p (p := p)).isTopologicallyNilpotent
  pseudoUniformizer_mem := by
    change ‖(p : ℚ_[p])‖ ≤ 1
    exact _root_.Padic.norm_p_lt_one.le
  radius := (p : ℝ)⁻¹
  radius_pos := inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  radius_lt_one := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)

/-- The ring of definition of `padicTateNormDatum p` is `ℤ_[p]`. -/
@[simp]
theorem padicTateNormDatum_ringOfDefinition (p : ℕ) [Fact p.Prime] :
    (padicTateNormDatum p).ringOfDefinition = _root_.PadicInt.subring p := by
  rfl

/-- The pseudo-uniformizer of `padicTateNormDatum p` is `p : ℚ_[p]`. -/
@[simp]
theorem padicTateNormDatum_pseudoUniformizer (p : ℕ) [Fact p.Prime] :
    ((padicTateNormDatum p).pseudoUniformizer : ℚ_[p]) = (p : ℚ_[p]) := by
  rfl

/-- The radius of `padicTateNormDatum p` is `(p : ℝ)⁻¹`. -/
@[simp]
theorem padicTateNormDatum_radius (p : ℕ) [Fact p.Prime] :
    (padicTateNormDatum p).radius = (p : ℝ)⁻¹ := by
  rfl

/-- The Tate gauge ring norm of `padicTateNormDatum p` coincides pointwise with the `p`-adic norm
on `ℚ_[p]`. -/
theorem tateRingNorm_padicTateNormDatum_eq_norm (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    tateRingNorm (padicTateNormDatum p) x = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnorm : ‖x‖ = (p : ℝ) ^ (-x.valuation) := _root_.Padic.norm_eq_zpow_neg_valuation hx
    have hval_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hrad : ((padicTateNormDatum p).radius) ^ x.valuation = ‖x‖ := by
      rw [padicTateNormDatum_radius, inv_zpow', hnorm]
    have hle : tateRingNorm (padicTateNormDatum p) x ≤ ‖x‖ := by
      rw [← hrad, tateRingNorm_le_zpow_iff]
      change ‖(((padicTateNormDatum p).pseudoUniformizer ^ (-x.valuation) : ℚ_[p]ˣ) : ℚ_[p]) *
        x‖ ≤ 1
      rw [norm_mul, Units.val_zpow_eq_zpow_val, padicTateNormDatum_pseudoUniformizer, norm_zpow,
        _root_.Padic.norm_p, inv_zpow', neg_neg, hnorm, ← zpow_add₀ hval_pos.ne',
        add_neg_cancel, zpow_zero]
    have hge : ‖x‖ ≤ tateRingNorm (padicTateNormDatum p) x := by
      refine le_of_forall_gt fun t ht ↦ ?_
      rw [tateRingNorm_apply, tateNorm_apply] at ht
      have ha : 0 ≤ (padicTateNormDatum p).radius⁻¹ :=
        (inv_pos.mpr (padicTateNormDatum p).radius_pos).le
      obtain ⟨n, hn, hnt⟩ :=
        (tateGauge_lt_iff ha ((padicTateNormDatum p).exists_zpow_mul_mem x)).mp ht
      have hn' : ‖(((padicTateNormDatum p).pseudoUniformizer ^ (-n) : ℚ_[p]ˣ) : ℚ_[p]) * x‖ ≤ 1 :=
        hn
      rw [norm_mul, Units.val_zpow_eq_zpow_val, padicTateNormDatum_pseudoUniformizer, norm_zpow,
        _root_.Padic.norm_p, inv_zpow', neg_neg] at hn'
      have hxle : ‖x‖ ≤ (p : ℝ) ^ (-n) := by
        rw [zpow_neg, inv_eq_one_div]
        exact (le_div_iff₀' (zpow_pos hval_pos n)).mpr hn'
      have hrn : ((padicTateNormDatum p).radius⁻¹) ^ (-n) = (p : ℝ) ^ (-n) := by
        rw [padicTateNormDatum_radius, inv_inv]
      exact hxle.trans_lt (hrn ▸ hnt)
    exact le_antisymm hle hge

/-- The spectral seminorm of `padicTateNormDatum p` coincides pointwise with the `p`-adic norm. -/
theorem spectralSeminorm_padicTateNormDatum_eq_norm (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    spectralSeminorm (padicTateNormDatum p) x = ‖x‖ := by
  have hpm : IsPowMul (tateRingNorm (padicTateNormDatum p)) := fun y n _ ↦ by
    simp only [tateRingNorm_padicTateNormDatum_eq_norm, norm_pow]
  rw [spectralSeminorm_eq_tateRingNorm_of_isPowMul (padicTateNormDatum p) hpm x,
    tateRingNorm_padicTateNormDatum_eq_norm]

/-- Concrete non-vacuity witness on `ℚ_[2]` simultaneously realizing the pseudo-uniformizer norm
bounds, the power-boundedness criterion for `1`, and uniformization idempotence for the
power-bounded Huber pair `(ℚ_[2], ℚ_[2]°)`. -/
theorem padicTwo_tateGauge_witness :
    let d := padicTateNormDatum 2
    0 < tateRingNorm d (d.pseudoUniformizer : ℚ_[2]) ∧
      tateRingNorm d (d.pseudoUniformizer : ℚ_[2]) = (2 : ℝ)⁻¹ ∧
      tateRingNorm d (d.pseudoUniformizer : ℚ_[2]) < 1 ∧
      IsPowerBounded (1 : ℚ_[2]) ∧
      IsHomeomorph (toUniformization ℚ_[2]) := by
  have h1 := pseudoUniformizer_norm_lt_one_pos (padicTateNormDatum 2)
  have h2 := uniformization_idempotent_on_uniform (Pair.powerBounded (A := ℚ_[2]))
  refine ⟨h1.2.2.2.1, ?_, h1.2.2.2.2, ?_, h2.1⟩
  · simpa using tateRingNorm_pseudoUniformizer_eq_radius (padicTateNormDatum 2)
  · exact isPowerBounded_of_tateRingNorm_le_one (padicTateNormDatum 2) (by simp)

end PadicWitness

end RingTheory.TateGaugeNormInterop
