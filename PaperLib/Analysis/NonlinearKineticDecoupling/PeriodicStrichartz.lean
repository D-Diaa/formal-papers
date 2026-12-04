module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidDecoupling
public import PaperLib.Analysis.NonlinearKineticDecoupling.WavePacket

import PaperLib.Analysis.NonlinearKineticDecoupling.PeriodicProof
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Bourgain–Demeter Paraboloid Decoupling on Schwartz Space and Periodic Torus Strichartz Bounds

This module formalizes the full-range ($2 \le p < \infty$, including the sharp supercritical regime)
Bourgain–Demeter $\ell^2$ paraboloid decoupling theorem on Schwartz space over the canonical
frequency-cap partition `paraboloidCapPartition`, together with its (under standard Lean axioms)
geometric foundations,
base cases under standard Lean axioms and sharpness witnesses, and complete deductions of the
subcritical, critical,
and supercritical discrete periodic Schrödinger Strichartz inequalities on
$\mathbb{T}^{d-1} \times [0, 1]$.

## Main declarations

- Paraboloid scales, decompositions, and exponents:
  `MeasureTheory.ParaboloidDecouplingScale`, `MeasureTheory.ParaboloidDecouplingDecomposition`,
  `MeasureTheory.paraboloidDecouplingExponent`,
  `MeasureTheory.paraboloidCriticalExponent_sub_one_toReal`,
  `MeasureTheory.paraboloidDecouplingExponent_eq_zero_of_le_critical`,
  `MeasureTheory.biUnion_paraboloidCapPartition_eq_unitFreqCube`,
  `MeasureTheory.paraboloidNbhd_eq_of_paraboloidDecouplingScale`,
  `MeasureTheory.truncatedParaboloid_subset_paraboloidNbhd`,
  `MeasureTheory.ParaboloidDecouplingDecomposition.tsupport_fourier_piece_subset_paraboloidNbhd`,
  `MeasureTheory.ParaboloidDecouplingDecomposition.tsupport_fourier_subset_paraboloidNbhd`.
- Periodic Strichartz infrastructure: `MeasureTheory.strichartzFreqCube`,
  `MeasureTheory.periodicTorusStrichartzMeasure`, `MeasureTheory.periodicTorusStrichartzSol`,
  `MeasureTheory.memLp_periodicTorusStrichartzSol`, `MeasureTheory.strichartzCapCenter`,
  `MeasureTheory.strichartzScale`, `MeasureTheory.strichartzCapOfMode`,
  `MeasureTheory.strichartzWavePacketSum`.
- Base cases and sharpness witnesses (under standard Lean axioms):
  `MeasureTheory.paraboloidDecoupling_zero_bound`,
  `MeasureTheory.paraboloidDecoupling_scale_one_bound`,
  `MeasureTheory.paraboloidDecoupling_single_cap_bound`, `MeasureTheory.periodicTorusStrichartz_l2`,
  `MeasureTheory.not_paraboloidDecoupling_sub_unit`,
  `MeasureTheory.paraboloidDecouplingExponent_pos_of_gt_critical`,
  `MeasureTheory.not_periodicTorusStrichartz_sub_unit`.
- Bourgain–Demeter $\ell^2$ paraboloid decoupling theorem (Bourgain–Demeter 2015,
  *Ann. of Math.* 182(1), 351–389, Theorem 1.1):
  `MeasureTheory.bourgainDemeter_paraboloid_decoupling_schwartz`.
- Corollaries (subcritical, supercritical, critical decoupling and periodic torus Strichartz):
  `MeasureTheory.bourgainDemeter_paraboloid_schwartz_subcritical`,
  `MeasureTheory.bourgainDemeter_paraboloid_schwartz_supercritical`,
  `MeasureTheory.bourgainDemeter_paraboloid_schwartz_critical`,
  `MeasureTheory.strichartzWavePacketSum_norm_le`,
  `MeasureTheory.periodicTorusStrichartz_bound_general`,
  `MeasureTheory.periodicTorusStrichartz_bound`,
  `MeasureTheory.periodicTorusStrichartz_supercritical_bound`.
-/

@[expose] public section

namespace MeasureTheory

/-! ### Section 1: standard Lean axioms Paraboloid Decoupling Scales, Decompositions, and
Exponents -/

section ParaboloidScalesAndGeometry

open Complex Real FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

/-- Admissible paraboloid decoupling scale $\delta \in (0, 1]$ with
$\delta^{-1/2} \in \mathbb{N}$. -/
def ParaboloidDecouplingScale (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ ∃ M : ℕ, δ ^ (-(1 / 2 : ℝ)) = (M : ℝ)

/-- Characterization of an admissible paraboloid decoupling scale $\delta$. -/
@[grind =] lemma paraboloidDecouplingScale_iff {δ : ℝ} :
    ParaboloidDecouplingScale δ ↔
      0 < δ ∧ δ ≤ 1 ∧ ∃ M : ℕ, δ ^ (-(1 / 2 : ℝ)) = (M : ℝ) := Iff.rfl

/-- An admissible paraboloid decoupling scale is strictly positive. -/
lemma ParaboloidDecouplingScale.pos {δ : ℝ} : ParaboloidDecouplingScale δ → 0 < δ | ⟨h, _⟩ => h

/-- An admissible paraboloid decoupling scale is at most $1$. -/
lemma ParaboloidDecouplingScale.le_one {δ : ℝ} : ParaboloidDecouplingScale δ → δ ≤ 1
  | ⟨_, h, _⟩ => h

/-- For an admissible paraboloid decoupling scale $\delta$, $\delta^{-1/2}$ is a natural number. -/
lemma ParaboloidDecouplingScale.exists_nat_rpow {δ : ℝ} :
    ParaboloidDecouplingScale δ → ∃ M : ℕ, δ ^ (-(1 / 2 : ℝ)) = (M : ℝ) | ⟨_, _, h⟩ => h

/-- Reciprocal squares $M^{-2}$ for $M \ge 1$ are admissible paraboloid decoupling scales. -/
lemma paraboloidDecouplingScale_inv_sq {M : ℕ} (hM : 1 ≤ M) :
    ParaboloidDecouplingScale (((M : ℝ) ^ 2)⁻¹) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_ge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  refine ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith), M, ?_⟩
  rw [Real.inv_rpow (sq_nonneg _), Real.rpow_neg (by positivity), inv_inv,
    ← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_mul hM_pos.le]; norm_num

/-- Unit scale $\delta = 1$ is an admissible paraboloid decoupling scale. -/
lemma paraboloidDecouplingScale_one : ParaboloidDecouplingScale 1 := by
  simpa using paraboloidDecouplingScale_inv_sq (M := 1) le_rfl

/-- Floor identity $\lfloor (M^{-2})^{-1/2} \rfloor = M$ for integers $M \ge 1$. -/
lemma paraboloidDecouplingScale_floor_inv_sq {M : ℕ} (hM : 1 ≤ M) :
    Nat.floor ((((M : ℝ) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ))) = M := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  rw [(show (((M : ℝ) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) = (M : ℝ) by
    rw [Real.inv_rpow (sq_nonneg _), Real.rpow_neg (by positivity), inv_inv,
      ← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_mul hM_pos.le]; norm_num), Nat.floor_natCast]

/-- Non-vacuity witness: existence of an admissible paraboloid decoupling scale in $(0, 1]$. -/
lemma exists_paraboloidDecouplingScale :
    ∃ δ : Set.Ioc (0 : ℝ) 1, ParaboloidDecouplingScale δ.1 :=
  ⟨⟨(((2 : ℕ) : ℝ) ^ 2)⁻¹, by norm_num, by norm_num⟩, paraboloidDecouplingScale_inv_sq (by omega)⟩

/-- Non-tautology witness: $0$ is not an admissible paraboloid decoupling scale. -/
lemma exists_not_paraboloidDecouplingScale : ∃ δ : ℝ, ¬ ParaboloidDecouplingScale δ :=
  ⟨0, fun h ↦ lt_irrefl 0 h.pos⟩

/-- Decomposition $f = \sum_{\theta \in \Theta_\delta} f_\theta$ of
$f \in \mathcal{S}(\mathbb{R}^d; \mathbb{C})$ into Schwartz pieces with
$\mathrm{supp}\,\widehat{f_\theta} \subseteq \mathcal{N}_\delta(\mathbb{P}^{d-1}_\theta)$. -/
def ParaboloidDecouplingDecomposition (d : ℕ) (δ : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (fCap : Set (EuclideanSpace ℝ (Fin (d - 1))) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : Prop :=
  f = ∑ θ ∈ paraboloidCapPartition d δ, fCap θ ∧ ∀ θ ∈ paraboloidCapPartition d δ,
    tsupport ((𝓕 (fCap θ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
      paraboloidCapNbhd d δ θ

/-- Characterization of a Schwartz paraboloid cap decomposition. -/
@[grind =] lemma paraboloidDecouplingDecomposition_iff {d : ℕ} {δ : ℝ}
    {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    {fCap : Set (EuclideanSpace ℝ (Fin (d - 1))) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)} :
    ParaboloidDecouplingDecomposition d δ f fCap ↔
      f = ∑ θ ∈ paraboloidCapPartition d δ, fCap θ ∧ ∀ θ ∈ paraboloidCapPartition d δ,
        tsupport ((𝓕 (fCap θ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidCapNbhd d δ θ := Iff.rfl

/-- Sum reconstruction identity $f = \sum_{\theta \in \Theta_\delta} f_\theta$ of a paraboloid
cap decomposition. -/
lemma ParaboloidDecouplingDecomposition.eq_sum {d : ℕ} {δ : ℝ}
    {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    {fCap : Set (EuclideanSpace ℝ (Fin (d - 1))) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)} :
    ParaboloidDecouplingDecomposition d δ f fCap →
      f = ∑ θ ∈ paraboloidCapPartition d δ, fCap θ | ⟨h, _⟩ => h

/-- Fourier support inclusion $\mathrm{supp}\,\widehat{f_\theta} \subseteq
\mathcal{N}_\delta(\mathbb{P}^{d-1}_\theta)$ for each cap piece in a decomposition. -/
lemma ParaboloidDecouplingDecomposition.tsupport_fourier_piece_subset {d : ℕ} {δ : ℝ}
    {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    {fCap : Set (EuclideanSpace ℝ (Fin (d - 1))) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)} :
    ParaboloidDecouplingDecomposition d δ f fCap →
      ∀ {θ : Set (EuclideanSpace ℝ (Fin (d - 1)))}, θ ∈ paraboloidCapPartition d δ →
        tsupport ((𝓕 (fCap θ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidCapNbhd d δ θ | ⟨_, h⟩, θ, hθ => h θ hθ

/-- For every admissible paraboloid decoupling scale $\delta \in (0, 1]$ with
$\delta^{-1/2} \in \mathbb{N}$, the canonical frequency-cap family $\Theta_\delta$ covers the full
unit frequency cube $[-1, 1]^{d-1}$. -/
theorem biUnion_paraboloidCapPartition_eq_unitFreqCube (d : ℕ) {δ : ℝ}
    (hδ : ParaboloidDecouplingScale δ) :
    ⋃ θ ∈ paraboloidCapPartition d δ, θ = unitFreqCube (d - 1) := by
  obtain ⟨M, hM⟩ := hδ.exists_nat_rpow
  have hsqrt_pos : 0 < δ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hδ.pos _
  have hM_mul : (M : ℝ) * δ ^ (1 / 2 : ℝ) = 1 := by
    rw [← hM, ← Real.rpow_add hδ.pos]; norm_num
  have hM_pos : 0 < M := by by_contra h0; simp [show M = 0 by omega] at hM_mul
  have hfloor : Nat.floor (δ ^ (-(1 / 2 : ℝ))) = M := by rw [hM, Nat.floor_natCast]
  have hfloorR : (Nat.floor (δ ^ (-(1 / 2 : ℝ))) : ℝ) = (M : ℝ) := by exact_mod_cast hfloor
  ext ξ
  simp only [Set.mem_iUnion, exists_prop, mem_paraboloidCapPartition_iff, exists_exists_eq_and,
    mem_paraboloidFreqCube_iff, mem_unitFreqCube_iff, Set.mem_Icc]
  constructor
  · rintro ⟨m, hm⟩ i
    have hi := hm i
    have hm_le : ((m i : ℕ) : ℝ) + 1 ≤ 2 * (M : ℝ) := by
      exact_mod_cast (show (m i : ℕ) + 1 ≤ 2 * M by have := (m i).isLt; omega)
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (m i : ℕ), hsqrt_pos.le, hM_mul, hfloorR, hi.1],
      by nlinarith [hsqrt_pos.le, hM_mul, hfloorR, hi.2, hm_le]⟩
  · intro hξ
    refine ⟨fun i ↦ ⟨min (2 * M - 1) ⌊(ξ i + 1) / δ ^ (1 / 2 : ℝ)⌋₊, by omega⟩, fun i ↦ ?_⟩
    rw [hfloorR]
    have hnn : 0 ≤ (ξ i + 1) / δ ^ (1 / 2 : ℝ) :=
      div_nonneg (by linarith [(hξ i).1]) hsqrt_pos.le
    have hup : (ξ i + 1) / δ ^ (1 / 2 : ℝ) ≤ (2 * M : ℕ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ hsqrt_pos]; nlinarith [(hξ i).2, hM_mul]
    rcases lt_or_ge ⌊(ξ i + 1) / δ ^ (1 / 2 : ℝ)⌋₊ (2 * M) with hk | hk
    · dsimp only
      rw [min_eq_right (by omega)]
      have hk_le := (le_div_iff₀ hsqrt_pos).mp (Nat.floor_le hnn)
      have hk_lt :=
        (div_lt_iff₀ hsqrt_pos).mp (Nat.lt_floor_add_one ((ξ i + 1) / δ ^ (1 / 2 : ℝ)))
      exact ⟨by nlinarith [hM_mul], by nlinarith [hM_mul]⟩
    · have hk_eq : ⌊(ξ i + 1) / δ ^ (1 / 2 : ℝ)⌋₊ = 2 * M :=
        le_antisymm (Nat.floor_le_of_le hup) hk
      have hval : (ξ i + 1) / δ ^ (1 / 2 : ℝ) = (2 * M : ℕ) :=
        le_antisymm hup (hk_eq ▸ Nat.floor_le hnn)
      rw [Nat.cast_mul, Nat.cast_ofNat, div_eq_iff hsqrt_pos.ne'] at hval
      dsimp only
      rw [min_eq_left (by omega), Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
      exact ⟨by nlinarith [hM_mul, hsqrt_pos.le], by nlinarith [hM_mul]⟩

/-- For every admissible paraboloid decoupling scale $\delta \in (0, 1]$ with
$\delta^{-1/2} \in \mathbb{N}$, the full paraboloid neighborhood
$\mathcal{N}_\delta(\mathbb{P}^{d-1})$ equals the vertical $\delta$-slab around the truncated
paraboloid over $[-1, 1]^{d-1}$. -/
theorem paraboloidNbhd_eq_of_paraboloidDecouplingScale (d : ℕ) {δ : ℝ}
    (hδ : ParaboloidDecouplingScale δ) :
    paraboloidNbhd d δ =
      {ζ : EuclideanSpace ℝ (Fin d) |
        euclidInit ζ ∈ unitFreqCube (d - 1) ∧ |euclidLast ζ - ‖euclidInit ζ‖ ^ 2| ≤ δ} := by
  ext ζ
  rw [mem_paraboloidNbhd_iff, ← biUnion_paraboloidCapPartition_eq_unitFreqCube d hδ]
  simp

/-- For every admissible paraboloid decoupling scale $\delta$, the truncated elliptic paraboloid
$\mathbb{P}^{d-1}$ is contained in its $\delta$-vertical neighborhood
$\mathcal{N}_\delta(\mathbb{P}^{d-1})$. -/
theorem truncatedParaboloid_subset_paraboloidNbhd (d : ℕ) {δ : ℝ}
    (hδ : ParaboloidDecouplingScale δ) :
    truncatedParaboloid d ⊆ paraboloidNbhd d δ := by
  rw [paraboloidNbhd_eq_of_paraboloidDecouplingScale d hδ]
  intro ζ hζ
  rw [mem_truncatedParaboloid_iff] at hζ
  exact ⟨hζ.1, by simp [hζ.2, hδ.pos.le]⟩

/-- For every $d \in \mathbb{N}$ and $\delta \in \mathbb{R}$, the union
$\mathcal{N}_\delta(\mathbb{P}^{d-1})$ of canonical cap neighborhoods is closed in
$\mathbb{R}^d$. -/
lemma isClosed_paraboloidNbhd (d : ℕ) (δ : ℝ) : IsClosed (paraboloidNbhd d δ) := by
  have hinit :
      Continuous (euclidInit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1))) := by
    rw [show (euclidInit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1))) =
      fun x ↦ WithLp.toLp 2 fun i : Fin (d - 1) ↦ x ⟨i.1, by omega⟩ from
        funext fun x ↦ euclidInit_def x]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ _)
  have hlast : Continuous (euclidLast : EuclideanSpace ℝ (Fin d) → ℝ) := by
    by_cases hd : 0 < d
    · rw [show (euclidLast : EuclideanSpace ℝ (Fin d) → ℝ) =
        fun x ↦ x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ from
          funext fun x ↦ euclidLast_of_pos hd x]
      exact PiLp.continuous_apply 2 _ _
    · have hd0 : d = 0 := by omega
      subst hd0
      rw [show (euclidLast : EuclideanSpace ℝ (Fin 0) → ℝ) = fun _ ↦ 0 from
        funext fun x ↦ euclidLast_zero x]
      exact continuous_const
  rw [paraboloidNbhd_def]
  refine isClosed_biUnion_finset fun θ hθ ↦ ?_
  obtain ⟨m, rfl⟩ := mem_paraboloidCapPartition_iff.mp hθ
  have hθ_closed : IsClosed (paraboloidFreqCube d δ m) := by
    rw [show paraboloidFreqCube d δ m =
        ⋂ i : Fin (d - 1), (fun ξ : EuclideanSpace ℝ (Fin (d - 1)) ↦ ξ i) ⁻¹'
          Set.Icc (((m i : ℝ) - (Nat.floor (δ ^ (-(1 / 2 : ℝ))) : ℝ)) * δ ^ (1 / 2 : ℝ))
            (((m i : ℝ) + 1 - (Nat.floor (δ ^ (-(1 / 2 : ℝ))) : ℝ)) * δ ^ (1 / 2 : ℝ)) by
      ext ξ; simp [mem_paraboloidFreqCube_iff]]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  rw [show paraboloidCapNbhd d δ (paraboloidFreqCube d δ m) =
      (euclidInit ⁻¹' paraboloidFreqCube d δ m) ∩
        {ζ : EuclideanSpace ℝ (Fin d) | |euclidLast ζ - ‖euclidInit ζ‖ ^ 2| ≤ δ} by
    ext ζ; simp [mem_paraboloidCapNbhd_iff]]
  exact (hθ_closed.preimage hinit).inter
    (isClosed_le (continuous_abs.comp (hlast.sub ((continuous_norm.comp hinit).pow 2)))
      continuous_const)

/-- For every cap $\theta \in \Theta_\delta$ in a `ParaboloidDecouplingDecomposition`, the Fourier
support of the piece $f_\theta$ lies inside the full paraboloid neighborhood
$\mathcal{N}_\delta(\mathbb{P}^{d-1})$. -/
theorem ParaboloidDecouplingDecomposition.tsupport_fourier_piece_subset_paraboloidNbhd {d : ℕ}
    {δ : ℝ} {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    {fCap : Set (EuclideanSpace ℝ (Fin (d - 1))) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hdec : ParaboloidDecouplingDecomposition d δ f fCap)
    {θ : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hθ : θ ∈ paraboloidCapPartition d δ) :
    tsupport ((𝓕 (fCap θ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
      paraboloidNbhd d δ :=
  (hdec.tsupport_fourier_piece_subset hθ).trans (paraboloidCapNbhd_subset_paraboloidNbhd hθ)

/-- Every Schwartz function $f = \sum_{\theta \in \Theta_\delta} f_\theta$ admitting a
`ParaboloidDecouplingDecomposition` has its Fourier support contained in the full
$\delta$-vertical paraboloid neighborhood $\mathcal{N}_\delta(\mathbb{P}^{d-1})$. -/
theorem ParaboloidDecouplingDecomposition.tsupport_fourier_subset_paraboloidNbhd {d : ℕ} {δ : ℝ}
    {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    {fCap : Set (EuclideanSpace ℝ (Fin (d - 1))) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hdec : ParaboloidDecouplingDecomposition d δ f fCap) :
    tsupport ((𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
      paraboloidNbhd d δ := by
  refine closure_minimal (fun ζ hζ ↦ ?_) (isClosed_paraboloidNbhd d δ)
  have hsum : ((𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ζ =
      ∑ θ ∈ paraboloidCapPartition d δ,
        ((𝓕 (fCap θ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ζ := by
    rw [hdec.eq_sum, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_sum]; simp
  rw [Function.mem_support, hsum] at hζ
  obtain ⟨θ, hθ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hζ
  exact hdec.tsupport_fourier_piece_subset_paraboloidNbhd hθ (subset_tsupport _ hne)

/-- Critical and supercritical scale-loss exponent in Bourgain–Demeter paraboloid decoupling: $0$
for $p \le \frac{2(d+1)}{d-1}$ and $\frac{d-1}{4} - \frac{d+1}{2p}$ for
$p > \frac{2(d+1)}{d-1}$. -/
noncomputable def paraboloidDecouplingExponent (d : ℕ) (p : ℝ) : ℝ :=
  if p ≤ 2 * ((d : ℝ) + 1) / ((d : ℝ) - 1) then 0
  else ((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p)

/-- Definitional unfolding of `paraboloidDecouplingExponent d p`. -/
lemma paraboloidDecouplingExponent_def (d : ℕ) (p : ℝ) :
    paraboloidDecouplingExponent d p =
      if p ≤ 2 * ((d : ℝ) + 1) / ((d : ℝ) - 1) then 0
      else ((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p) := rfl

/-- At or below the critical Stein–Tomas exponent $p \le \frac{2(d+1)}{d-1}$, the paraboloid
decoupling scale-loss exponent vanishes. -/
@[simp]
lemma paraboloidDecouplingExponent_of_le {d : ℕ} {p : ℝ}
    (hp : p ≤ 2 * ((d : ℝ) + 1) / ((d : ℝ) - 1)) :
    paraboloidDecouplingExponent d p = 0 := by
  simp [paraboloidDecouplingExponent, hp]

/-- Above the critical Stein–Tomas exponent $p > \frac{2(d+1)}{d-1}$, the paraboloid decoupling
scale-loss exponent equals $\frac{d-1}{4} - \frac{d+1}{2p}$. -/
lemma paraboloidDecouplingExponent_of_gt {d : ℕ} {p : ℝ}
    (hp : 2 * ((d : ℝ) + 1) / ((d : ℝ) - 1) < p) :
    paraboloidDecouplingExponent d p = ((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p) := by
  rw [paraboloidDecouplingExponent, ite_eq_right_iff]
  exact fun hle ↦ absurd hp (not_lt.mpr hle)

/-- Bridge to `paraboloidCriticalExponent`: for $d \ge 2$, the real value of
`paraboloidCriticalExponent (d - 1)` equals $\frac{2(d+1)}{d-1}$. -/
lemma paraboloidCriticalExponent_sub_one_toReal {d : ℕ} (hd : 2 ≤ d) :
    (paraboloidCriticalExponent (d - 1)).toReal = 2 * ((d : ℝ) + 1) / ((d : ℝ) - 1) := by
  rw [paraboloidCriticalExponent_toReal, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  ring

/-- For $d \ge 2$ and $\mathrm{ofReal}\,p \le \text{paraboloidCriticalExponent}(d - 1)$, the
paraboloid decoupling scale-loss exponent vanishes. -/
lemma paraboloidDecouplingExponent_eq_zero_of_le_critical {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp : ENNReal.ofReal p ≤ paraboloidCriticalExponent (d - 1)) :
    paraboloidDecouplingExponent d p = 0 := by
  refine paraboloidDecouplingExponent_of_le ?_
  rw [← paraboloidCriticalExponent_sub_one_toReal hd]
  exact (ENNReal.ofReal_le_iff_le_toReal
    (paraboloidCriticalExponent_ne_top (by omega))).mp hp

/-- **Supercritical exponent positivity**: for every $d \ge 2$ and supercritical exponent
$p > \frac{2(d+1)}{d-1}$, the decoupling scale-loss exponent
$\kappa(d, p) = \frac{d-1}{4} - \frac{d+1}{2p}$ is strictly positive. -/
theorem paraboloidDecouplingExponent_pos_of_gt_critical {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp : 2 * ((d : ℝ) + 1) / ((d : ℝ) - 1) < p) :
    0 < paraboloidDecouplingExponent d p := by
  rw [paraboloidDecouplingExponent_of_gt hp, sub_pos]
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hp_pos : 0 < p := lt_trans (by positivity) hp
  rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * p) (by norm_num : (0 : ℝ) < 4)]
  have hmul : 2 * ((d : ℝ) + 1) < p * ((d : ℝ) - 1) := (div_lt_iff₀ hd1).mp hp
  linarith

/-- For every $d \ge 2$ and $p \in \mathbb{R}$, the paraboloid decoupling exponent
$\kappa(d, p)$ is nonnegative. -/
lemma paraboloidDecouplingExponent_nonneg {d : ℕ} (hd : 2 ≤ d) (p : ℝ) :
    0 ≤ paraboloidDecouplingExponent d p := by
  by_cases hp : p ≤ 2 * ((d : ℝ) + 1) / ((d : ℝ) - 1)
  · rw [paraboloidDecouplingExponent_of_le hp]
  · exact (paraboloidDecouplingExponent_pos_of_gt_critical hd (lt_of_not_ge hp)).le

end ParaboloidScalesAndGeometry

/-! ### Section 2: standard Lean axioms Periodic Torus Strichartz Infrastructure -/

section PeriodicStrichartzDefs

open Complex Real FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

/-- Finite integer spatial-frequency hypercube $\{n \in \mathbb{Z}^{d-1} : \lvert n \rvert_\infty
\le N\}$. -/
def strichartzFreqCube (d N : ℕ) : Finset (Fin (d - 1) → ℤ) :=
  Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Definitional unfolding of `strichartzFreqCube d N`. -/
lemma strichartzFreqCube_def (d N : ℕ) :
    strichartzFreqCube d N =
      Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc (-(N : ℤ)) (N : ℤ) := rfl

/-- Membership characterization for the integer frequency hypercube `strichartzFreqCube d N`. -/
@[simp, grind =]
lemma mem_strichartzFreqCube_iff {d N : ℕ} {n : Fin (d - 1) → ℤ} :
    n ∈ strichartzFreqCube d N ↔ ∀ i : Fin (d - 1), -(N : ℤ) ≤ n i ∧ n i ≤ (N : ℤ) := by
  simp [strichartzFreqCube, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma isProbabilityMeasure_volume_unitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simpa using (inferInstance : IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Product measure on the periodic space-time slab $\mathbb{T}^{d-1} \times [0, 1]$. -/
noncomputable def periodicTorusStrichartzMeasure (d : ℕ) :
    Measure (UnitAddTorus (Fin (d - 1)) × ℝ) :=
  volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Definitional unfolding of `periodicTorusStrichartzMeasure d`. -/
lemma periodicTorusStrichartzMeasure_def (d : ℕ) :
    periodicTorusStrichartzMeasure d = volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1)) := rfl

/-- The space-time slab measure `periodicTorusStrichartzMeasure d` has total mass $1$. -/
@[simp]
lemma periodicTorusStrichartzMeasure_univ (d : ℕ) :
    periodicTorusStrichartzMeasure d Set.univ = 1 := by
  have := isProbabilityMeasure_volume_unitAddCircle
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  rw [periodicTorusStrichartzMeasure, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ,
    one_mul, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Discrete periodic linear Schrödinger wave
$u(x', t) = \sum_{\lvert n \rvert_\infty \le N} a_n e^{2\pi i (\langle n, x' \rangle +
t \lVert n \rVert^2)}$ on $\mathbb{T}^{d-1} \times \mathbb{R}$. -/
noncomputable def periodicTorusStrichartzSol {d : ℕ} (N : ℕ) (a : (Fin (d - 1) → ℤ) → ℂ)
    (z : UnitAddTorus (Fin (d - 1)) × ℝ) : ℂ :=
  ∑ n ∈ strichartzFreqCube d N, a n * UnitAddTorus.mFourier n z.1 *
    Complex.exp (2 * Real.pi * Complex.I * ((z.2 * ‖intModeToEuclid n‖ ^ 2 : ℝ) : ℂ))

/-- Definitional unfolding of `periodicTorusStrichartzSol N a z`. -/
lemma periodicTorusStrichartzSol_def {d : ℕ} (N : ℕ) (a : (Fin (d - 1) → ℤ) → ℂ)
    (z : UnitAddTorus (Fin (d - 1)) × ℝ) :
    periodicTorusStrichartzSol N a z =
      ∑ n ∈ strichartzFreqCube d N, a n * UnitAddTorus.mFourier n z.1 *
        Complex.exp (2 * Real.pi * Complex.I * ((z.2 * ‖intModeToEuclid n‖ ^ 2 : ℝ) : ℂ)) := rfl

/-- Zero Fourier coefficients produce the identically zero periodic linear Schrödinger wave. -/
@[simp]
lemma periodicTorusStrichartzSol_zero {d : ℕ} (N : ℕ) :
    periodicTorusStrichartzSol (d := d) N 0 = 0 := by
  ext z; simp [periodicTorusStrichartzSol]

/-- Continuity of the finite-mode periodic linear Schrödinger wave on
$\mathbb{T}^{d-1} \times \mathbb{R}$. -/
lemma continuous_periodicTorusStrichartzSol {d : ℕ} (N : ℕ) (a : (Fin (d - 1) → ℤ) → ℂ) :
    Continuous (periodicTorusStrichartzSol N a) := by
  change Continuous fun z ↦ periodicTorusStrichartzSol N a z
  simp only [periodicTorusStrichartzSol_def]; fun_prop

/-- Every finite-mode periodic linear Schrödinger wave belongs to
$L^p(\mathbb{T}^{d-1} \times [0, 1])$ for all $p \in [0, \infty]$. -/
theorem memLp_periodicTorusStrichartzSol {d : ℕ} (N : ℕ) (a : (Fin (d - 1) → ℤ) → ℂ)
    (p : ℝ≥0∞) :
    MemLp (periodicTorusStrichartzSol N a) p (periodicTorusStrichartzMeasure d) := by
  have := isProbabilityMeasure_volume_unitAddCircle
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨B, hB⟩ := (isCompact_univ.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (continuous_periodicTorusStrichartzSol N a).continuousOn
  rw [periodicTorusStrichartzMeasure]
  refine MemLp.of_bound (continuous_periodicTorusStrichartzSol N a).aestronglyMeasurable B ?_
  rw [show (volume : Measure (UnitAddTorus (Fin (d - 1)))).prod
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) =
      ((volume : Measure (UnitAddTorus (Fin (d - 1)))).prod volume).restrict
        ((Set.univ : Set (UnitAddTorus (Fin (d - 1)))) ×ˢ Set.Icc (0 : ℝ) 1) by
    rw [← Measure.prod_restrict, Measure.restrict_univ]]
  exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)).mono fun z hz ↦ hB z hz

/-- Rescaled spatial-frequency center
$\tilde{\xi}_n = \frac{n}{2N} + (\frac{1}{8N}, \dots, \frac{1}{8N}) \in \mathbb{R}^{d-1}$
associated with $n \in \mathbb{Z}^{d-1}$. -/
noncomputable def strichartzCapCenter {d : ℕ} (N : ℕ) (n : Fin (d - 1) → ℤ) :
    EuclideanSpace ℝ (Fin (d - 1)) :=
  WithLp.toLp 2 fun i ↦ (n i : ℝ) / (2 * (N : ℝ)) + 1 / (8 * (N : ℝ))

/-- Definitional unfolding of `strichartzCapCenter N n`. -/
lemma strichartzCapCenter_def {d : ℕ} (N : ℕ) (n : Fin (d - 1) → ℤ) :
    strichartzCapCenter N n =
      WithLp.toLp 2 fun i ↦ (n i : ℝ) / (2 * (N : ℝ)) + 1 / (8 * (N : ℝ)) := rfl

/-- Coordinate evaluation of the rescaled spatial-frequency center `strichartzCapCenter N n`. -/
lemma strichartzCapCenter_apply {d : ℕ} (N : ℕ) (n : Fin (d - 1) → ℤ) (i : Fin (d - 1)) :
    strichartzCapCenter N n i = (n i : ℝ) / (2 * (N : ℝ)) + 1 / (8 * (N : ℝ)) := rfl

/-- At degenerate cutoff $N = 0$, `strichartzCapCenter 0 n` vanishes. -/
@[simp]
lemma strichartzCapCenter_zero {d : ℕ} (n : Fin (d - 1) → ℤ) :
    strichartzCapCenter 0 n = 0 := by
  ext i; simp [strichartzCapCenter]

/-- Canonical scale $\delta_N = (16 N^2)^{-1}$ in the decoupling proof of periodic Strichartz. -/
noncomputable def strichartzScale (N : ℕ) : ℝ := (((4 * N : ℕ) : ℝ) ^ 2)⁻¹

/-- Definitional unfolding of `strichartzScale N`. -/
lemma strichartzScale_def (N : ℕ) :
    strichartzScale N = (((4 * N : ℕ) : ℝ) ^ 2)⁻¹ := rfl

/-- At degenerate cutoff $N = 0$, `strichartzScale 0` equals $0$. -/
@[simp]
lemma strichartzScale_zero : strichartzScale 0 = 0 := by
  norm_num [strichartzScale]

/-- For $N \ge 1$, $\delta_N = (16 N^2)^{-1}$ is an admissible paraboloid decoupling scale. -/
lemma paraboloidDecouplingScale_strichartzScale {N : ℕ} (hN : 1 ≤ N) :
    ParaboloidDecouplingScale (strichartzScale N) :=
  paraboloidDecouplingScale_inv_sq (M := 4 * N) (by omega)

/-- Canonical cap $\theta(n) \in \Theta_{\delta_N}$ containing $\tilde{\xi}_n$ at its midpoint. -/
noncomputable def strichartzCapOfMode (d N : ℕ) (n : Fin (d - 1) → ℤ) :
    Set (EuclideanSpace ℝ (Fin (d - 1))) :=
  if hN : 1 ≤ N ∧ n ∈ strichartzFreqCube d N then
    paraboloidFreqCube d (strichartzScale N) fun i ↦ ⟨Int.toNat (2 * n i + 4 * (N : ℤ)), by
      rw [strichartzScale_def, paraboloidDecouplingScale_floor_inv_sq (M := 4 * N) (by omega)]
      have := (mem_strichartzFreqCube_iff.mp hN.2) i; omega⟩
  else ∅

/-- Definitional unfolding of `strichartzCapOfMode d N n`. -/
lemma strichartzCapOfMode_def (d N : ℕ) (n : Fin (d - 1) → ℤ) :
    strichartzCapOfMode d N n =
      if hN : 1 ≤ N ∧ n ∈ strichartzFreqCube d N then
        paraboloidFreqCube d (strichartzScale N) fun i ↦ ⟨Int.toNat (2 * n i + 4 * (N : ℤ)), by
          rw [strichartzScale_def, paraboloidDecouplingScale_floor_inv_sq (M := 4 * N) (by omega)]
          have := (mem_strichartzFreqCube_iff.mp hN.2) i; omega⟩
      else ∅ := rfl

/-- At degenerate cutoff $N = 0$, `strichartzCapOfMode d 0 n` is empty. -/
@[simp]
lemma strichartzCapOfMode_zero (d : ℕ) (n : Fin (d - 1) → ℤ) :
    strichartzCapOfMode d 0 n = ∅ := by
  simp [strichartzCapOfMode]

/-- Every rescaled spatial-frequency center $\tilde{\xi}_n$ with $\lvert n \rvert_\infty \le N$
and $N \ge 1$ lies in the unit cube $[-1, 1]^{d-1}$. -/
lemma strichartzCapCenter_mem_unitFreqCube {d N : ℕ} (hN : 1 ≤ N) {n : Fin (d - 1) → ℤ}
    (hn : n ∈ strichartzFreqCube d N) :
    strichartzCapCenter N n ∈ unitFreqCube (d - 1) := by
  rw [mem_unitFreqCube_iff]
  intro i
  have hni := (mem_strichartzFreqCube_iff.mp hn) i
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1 : -(N : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hni.1
  have h2 : (n i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hni.2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [strichartzCapCenter_apply,
    show (n i : ℝ) / (2 * (N : ℝ)) + 1 / (8 * (N : ℝ)) = (4 * (n i : ℝ) + 1) / (8 * (N : ℝ)) by
      field_simp [hN0.ne']; ring]
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
    (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

/-- For $N \ge 1$ and $\lvert n \rvert_\infty \le N$, the assigned cap $\theta(n)$ belongs to the
canonical partition $\Theta_{\delta_N}$. -/
lemma strichartzCapOfMode_mem {d N : ℕ} (hN : 1 ≤ N) {n : Fin (d - 1) → ℤ}
    (hn : n ∈ strichartzFreqCube d N) :
    strichartzCapOfMode d N n ∈ paraboloidCapPartition d (strichartzScale N) := by
  simp only [strichartzCapOfMode_def, hN, hn, and_self, ↓reduceDIte]
  exact mem_paraboloidCapPartition_iff.mpr ⟨_, rfl⟩

private lemma strichartzScale_rpow_half {N : ℕ} (hN : 1 ≤ N) :
    (strichartzScale N) ^ (1 / 2 : ℝ) = (4 * (N : ℝ))⁻¹ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [strichartzScale_def, Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (by positivity)]
  norm_num

private lemma strichartzScale_floor {N : ℕ} (hN : 1 ≤ N) :
    (Nat.floor ((strichartzScale N) ^ (-(1 / 2 : ℝ))) : ℝ) = 4 * (N : ℝ) := by
  rw [strichartzScale_def, paraboloidDecouplingScale_floor_inv_sq (M := 4 * N) (by omega)]
  push_cast; ring

/-- Any point $\xi' \in \mathbb{R}^{d-1}$ within $\ell^\infty$-distance $\frac{1}{2}\delta_N^{1/2}$
of $\tilde{\xi}_n$ lies in $\theta(n)$. -/
lemma strichartzCapOfMode_margin {d N : ℕ} (hN : 1 ≤ N) {n : Fin (d - 1) → ℤ}
    (hn : n ∈ strichartzFreqCube d N) (ξ' : EuclideanSpace ℝ (Fin (d - 1)))
    (hξ' : ∀ i, |ξ' i - strichartzCapCenter N n i| ≤ (strichartzScale N) ^ (1 / 2 : ℝ) / 2) :
    ξ' ∈ strichartzCapOfMode d N n := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsqrt := strichartzScale_rpow_half hN
  have hfl' := strichartzScale_floor hN
  simp only [strichartzCapOfMode_def, hN, hn, and_self, ↓reduceDIte, mem_paraboloidFreqCube_iff]
  intro i
  have hi := hξ' i
  have hni := (mem_strichartzFreqCube_iff.mp hn) i
  have htoNat : ((Int.toNat (2 * n i + 4 * (N : ℤ)) : ℕ) : ℝ) =
      2 * (n i : ℝ) + 4 * (N : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
  rw [strichartzCapCenter_apply, hsqrt, abs_le] at hi
  change ξ' i ∈ Set.Icc _ _
  rw [Set.mem_Icc, htoNat, hfl', hsqrt]
  exact ⟨by linarith [hi.1,
      (show (2 * (n i : ℝ) + 4 * (N : ℝ) - 4 * (N : ℝ)) * (4 * (N : ℝ))⁻¹ =
        ((n i : ℝ) / (2 * (N : ℝ)) + 1 / (8 * (N : ℝ))) - (4 * (N : ℝ))⁻¹ / 2 by
        field_simp [hN_pos.ne']; ring)],
    by linarith [hi.2,
      (show (2 * (n i : ℝ) + 4 * (N : ℝ) + 1 - 4 * (N : ℝ)) * (4 * (N : ℝ))⁻¹ =
        ((n i : ℝ) / (2 * (N : ℝ)) + 1 / (8 * (N : ℝ))) + (4 * (N : ℝ))⁻¹ / 2 by
        field_simp [hN_pos.ne']; ring)]⟩

/-- Distinct integer modes in `strichartzFreqCube d N` map to distinct caps in
$\Theta_{\delta_N}$. -/
lemma strichartzCapOfMode_injOn {d N : ℕ} (hN : 1 ≤ N) :
    Set.InjOn (strichartzCapOfMode d N) (strichartzFreqCube d N) := fun n₁ hn₁ n₂ hn₂ heq ↦ by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm1 := strichartzCapOfMode_margin hN hn₁ (strichartzCapCenter N n₁) fun _ ↦ by
    rw [sub_self, abs_zero]
    exact div_nonneg (Real.rpow_nonneg (paraboloidDecouplingScale_strichartzScale hN).pos.le _)
      two_pos.le
  rw [heq] at hm1
  have hn₂' : n₂ ∈ strichartzFreqCube d N := Finset.mem_coe.mp hn₂
  simp only [strichartzCapOfMode_def, hN, hn₂', and_self, ↓reduceDIte,
    mem_paraboloidFreqCube_iff] at hm1
  have hsqrt := strichartzScale_rpow_half hN
  have hfl' := strichartzScale_floor hN
  ext i
  have hi := hm1 i
  have hn2i := (mem_strichartzFreqCube_iff.mp hn₂) i
  have htoNat : ((Int.toNat (2 * n₂ i + 4 * (N : ℤ)) : ℕ) : ℝ) =
      2 * (n₂ i : ℝ) + 4 * (N : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
  change strichartzCapCenter N n₁ i ∈ Set.Icc _ _ at hi
  rw [Set.mem_Icc, strichartzCapCenter_apply, htoNat, hfl', hsqrt] at hi
  have hl := mul_le_mul_of_nonneg_right hi.1 (by positivity : (0 : ℝ) ≤ 8 * (N : ℝ))
  have hr := mul_le_mul_of_nonneg_right hi.2 (by positivity : (0 : ℝ) ≤ 8 * (N : ℝ))
  rw [show (2 * (n₂ i : ℝ) + 4 * (N : ℝ) - 4 * (N : ℝ)) * (4 * (N : ℝ))⁻¹ * (8 * (N : ℝ)) =
      4 * (n₂ i : ℝ) by field_simp [hN_pos.ne']; ring,
    show ((n₁ i : ℝ) / (2 * (N : ℝ)) + 1 / (8 * (N : ℝ))) * (8 * (N : ℝ)) =
      4 * (n₁ i : ℝ) + 1 by field_simp [hN_pos.ne']; ring] at hl
  rw [show ((n₁ i : ℝ) / (2 * (N : ℝ)) + 1 / (8 * (N : ℝ))) * (8 * (N : ℝ)) =
      4 * (n₁ i : ℝ) + 1 by field_simp [hN_pos.ne']; ring,
    show (2 * (n₂ i : ℝ) + 4 * (N : ℝ) + 1 - 4 * (N : ℝ)) * (4 * (N : ℝ))⁻¹ * (8 * (N : ℝ)) =
      4 * (n₂ i : ℝ) + 2 by field_simp [hN_pos.ne']; ring] at hr
  have : 4 * n₂ i ≤ 4 * n₁ i + 1 := by exact_mod_cast hl
  have : 4 * n₁ i + 1 ≤ 4 * n₂ i + 2 := by exact_mod_cast hr
  omega

/-- Modulated-dilated Schwartz wave-packet sum $g = \sum_{\lvert n \rvert_\infty \le N} a_n g_n$
lifting the discrete Schrödinger modes to $\mathbb{R}^d$ at scale $\delta_N = (16 N^2)^{-1}$. -/
noncomputable def strichartzWavePacketSum {d : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hΦ : BourgainDemeterIsFreqEnvelope d (1 / (16 * (d : ℝ))) Φ) {N : ℕ} (hN : 1 ≤ N)
    (a : (Fin (d - 1) → ℤ) → ℂ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ∑ n ∈ strichartzFreqCube d N, a n • bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff
    (paraboloidDecouplingScale_strichartzScale hN).pos
    (euclidSnoc (strichartzCapCenter N n) (‖strichartzCapCenter N n‖ ^ 2))

/-- Definitional unfolding of `strichartzWavePacketSum hΦ hN a`. -/
lemma strichartzWavePacketSum_def {d : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hΦ : BourgainDemeterIsFreqEnvelope d (1 / (16 * (d : ℝ))) Φ) {N : ℕ} (hN : 1 ≤ N)
    (a : (Fin (d - 1) → ℤ) → ℂ) :
    strichartzWavePacketSum hΦ hN a =
      ∑ n ∈ strichartzFreqCube d N, a n • bourgainDemeterWavePacket hΦ.hasCompactSupport
        hΦ.contDiff (paraboloidDecouplingScale_strichartzScale hN).pos
        (euclidSnoc (strichartzCapCenter N n) (‖strichartzCapCenter N n‖ ^ 2)) := rfl

/-- Zero Fourier coefficients yield the zero Schwartz wave-packet sum. -/
@[simp]
lemma strichartzWavePacketSum_zero {d : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hΦ : BourgainDemeterIsFreqEnvelope d (1 / (16 * (d : ℝ))) Φ) {N : ℕ} (hN : 1 ≤ N) :
    strichartzWavePacketSum hΦ hN 0 = 0 := by
  simp [strichartzWavePacketSum]

end PeriodicStrichartzDefs

/-! ### Section 3: Base Cases (under standard Lean axioms), Witnesses, and Sharpness Counterexamples
-/

section StandardAxiomsBaseCasesAndSharpness

open Complex Real FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

private lemma schwartz_l2_sum_eq_ofReal {m : ℕ} {p : ℝ} {ι : Type*} (S : Finset ι)
    (g : ι → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    (∑ i ∈ S, eLpNorm (g i : EuclideanSpace ℝ (Fin m) → ℂ) (ENNReal.ofReal p) volume ^ 2) ^
        (1 / 2 : ℝ) =
      ENNReal.ofReal ((∑ i ∈ S,
        (eLpNorm (g i : EuclideanSpace ℝ (Fin m) → ℂ) (ENNReal.ofReal p) volume).toReal ^ 2) ^
          (1 / 2 : ℝ)) := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)]
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ((g i).memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top.ne]

private lemma schwartz_eLpNorm_sum_le_sqrt_card {m : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {ι : Type*} (S : Finset ι) (g : ι → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    (eLpNorm ((∑ i ∈ S, g i : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) : EuclideanSpace ℝ (Fin m) → ℂ)
      (ENNReal.ofReal p) volume).toReal ≤ ((S.card : ℝ) ^ (1 / 2 : ℝ)) *
        (∑ i ∈ S, (eLpNorm (g i : EuclideanSpace ℝ (Fin m) → ℂ)
          (ENNReal.ofReal p) volume).toReal ^ 2) ^ (1 / 2 : ℝ) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hfin : ∀ i ∈ S, eLpNorm (g i : EuclideanSpace ℝ (Fin m) → ℂ)
      (ENNReal.ofReal p) volume ≠ ⊤ :=
    fun i _ ↦ ((g i).memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top.ne
  have htri : (eLpNorm ((∑ i ∈ S, g i : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
      EuclideanSpace ℝ (Fin m) → ℂ) (ENNReal.ofReal p) volume).toReal ≤
      ∑ i ∈ S, (eLpNorm (g i : EuclideanSpace ℝ (Fin m) → ℂ)
        (ENNReal.ofReal p) volume).toReal := by
    rw [(show ((∑ i ∈ S, g i : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) : EuclideanSpace ℝ (Fin m) → ℂ) =
      ∑ i ∈ S, (g i : EuclideanSpace ℝ (Fin m) → ℂ) by ext x; simp), ← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) (eLpNorm_sum_le hp1)
  have hcs : (∑ i ∈ S, (eLpNorm (g i : EuclideanSpace ℝ (Fin m) → ℂ)
      (ENNReal.ofReal p) volume).toReal) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S,
        (eLpNorm (g i : EuclideanSpace ℝ (Fin m) → ℂ) (ENNReal.ofReal p) volume).toReal ^ 2 := by
    simpa [mul_comm (S.card : ℝ)] using Finset.sum_mul_sq_le_sq_mul_sq S
      (fun i ↦ (eLpNorm (g i : EuclideanSpace ℝ (Fin m) → ℂ) (ENNReal.ofReal p) volume).toReal)
      (fun _ ↦ (1 : ℝ))
  refine htri.trans ?_
  rw [← Real.mul_rpow (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    show ∑ i ∈ S, (eLpNorm (g i : EuclideanSpace ℝ (Fin m) → ℂ)
      (ENNReal.ofReal p) volume).toReal =
      ((∑ i ∈ S, (eLpNorm (g i : EuclideanSpace ℝ (Fin m) → ℂ)
        (ENNReal.ofReal p) volume).toReal) ^ 2) ^ (1 / 2 : ℝ) by
      rw [← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
      norm_num]
  exact Real.rpow_le_rpow (sq_nonneg _) hcs (by positivity)

private lemma bourgainDemeterWavePacket_ne_zero {m : ℕ} {r δ : ℝ}
    {Φ : EuclideanSpace ℝ (Fin m) → ℂ} (hΦ : BourgainDemeterIsFreqEnvelope m r Φ)
    (hδ : 0 < δ) (ζ₀ : EuclideanSpace ℝ (Fin m)) :
    bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff hδ ζ₀ ≠ 0 := fun h0 ↦ by
  have h1 := hΦ.one_le_norm_fourierInv 0 (fun _ ↦ ⟨by norm_num, by norm_num⟩)
  have hW0 : bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff hδ ζ₀ 0 = 0 := by
    rw [h0]; rfl
  rw [bourgainDemeterWavePacket_apply hΦ.hasCompactSupport hΦ.contDiff hδ ζ₀ 0,
    inner_zero_right, ofReal_zero, mul_zero, Complex.exp_zero, one_mul, smul_zero] at hW0
  rw [hW0, norm_zero] at h1; linarith

private lemma tsupport_fourier_zero (m : ℕ) :
    tsupport ((𝓕 (0 : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
      EuclideanSpace ℝ (Fin m) → ℂ) = ∅ := by
  rw [(show ((𝓕 (0 : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    EuclideanSpace ℝ (Fin m) → ℂ) = 0 by ext x; simp), tsupport_zero]

/-- Base case (under standard Lean axioms): zero-profile paraboloid decoupling bound. -/
theorem paraboloidDecoupling_zero_bound (d : ℕ) (δ p ε C : ℝ) :
    eLpNorm ((0 : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ)
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C * δ ^ (-(paraboloidDecouplingExponent d p + ε))) *
        (∑ _θ ∈ paraboloidCapPartition d δ,
          eLpNorm ((0 : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ)
            (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  simp

/-- Base case (under standard Lean axioms): coarse-scale ($\delta = 1$) paraboloid $\ell^2$
decoupling bound with
explicit constant $2^{(d-1)/2}$ for every $p \ge 1$. -/
theorem paraboloidDecoupling_scale_one_bound {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (fCap : Set (EuclideanSpace ℝ (Fin (d - 1))) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hdec : ParaboloidDecouplingDecomposition d 1 f fCap) :
    eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (((d - 1 : ℕ) : ℝ) / 2)) *
        (∑ θ ∈ paraboloidCapPartition d 1,
          eLpNorm (fCap θ : EuclideanSpace ℝ (Fin d) → ℂ)
            (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  classical
  have hsub : paraboloidCapPartition d 1 ⊆ Finset.univ.image (paraboloidFreqCube d 1) := by
    intro θ hθ
    obtain ⟨m, rfl⟩ := mem_paraboloidCapPartition_iff.mp hθ
    exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
  have hcard : ((paraboloidCapPartition d 1).card : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
    have hle : (paraboloidCapPartition d 1).card ≤
        Fintype.card (Fin (d - 1) → Fin (2 * Nat.floor ((1 : ℝ) ^ (-(1 / 2 : ℝ))))) :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    simp only [(by norm_num : Nat.floor ((1 : ℝ) ^ (-(1 / 2 : ℝ))) = 1), mul_one,
      Fintype.card_fun, Fintype.card_fin] at hle
    exact_mod_cast hle
  rw [schwartz_l2_sum_eq_ofReal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_toReal (f.memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top.ne]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hdec.eq_sum]
  refine (schwartz_eLpNorm_sum_le_sqrt_card hp (paraboloidCapPartition d 1) fCap).trans
    (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _))
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by positivity)).trans_eq
    (by rw [← Real.rpow_natCast (2 : ℝ) (d - 1), ← Real.rpow_mul two_pos.le, mul_one_div])

/-- Base case (under standard Lean axioms): exact single-cap paraboloid decoupling equality with
constant $1$ when
only one cap $\theta_0 \in \Theta_\delta$ carries a nonzero Schwartz piece. -/
theorem paraboloidDecoupling_single_cap_bound {d : ℕ} {δ : ℝ} {p : ℝ}
    {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    {fCap : Set (EuclideanSpace ℝ (Fin (d - 1))) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hdec : ParaboloidDecouplingDecomposition d δ f fCap)
    {θ₀ : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hθ₀ : θ₀ ∈ paraboloidCapPartition d δ)
    (hsingle : ∀ θ ∈ paraboloidCapPartition d δ, θ ≠ θ₀ → fCap θ = 0) :
    eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume =
      (∑ θ ∈ paraboloidCapPartition d δ,
        eLpNorm (fCap θ : EuclideanSpace ℝ (Fin d) → ℂ)
          (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  have hf : f = fCap θ₀ := by
    rw [hdec.eq_sum]
    exact Finset.sum_eq_single θ₀ (fun θ hθ hne ↦ hsingle θ hθ hne) (fun h ↦ absurd hθ₀ h)
  have hsum : ∑ θ ∈ paraboloidCapPartition d δ,
      eLpNorm (fCap θ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ 2 =
      eLpNorm (fCap θ₀ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ 2 := by
    refine Finset.sum_eq_single θ₀ (fun θ hθ hne ↦ ?_) (fun h ↦ absurd hθ₀ h)
    rw [hsingle θ hθ hne]; simp
  rw [hf, hsum, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

/-- Non-vacuity witness: for every $d \ge 2$, there exists a nonzero Schwartz wave packet admitting
a single-cap `ParaboloidDecouplingDecomposition` at scale $\delta = 1$. -/
lemma exists_paraboloidDecouplingDecomposition_single_cap {d : ℕ} (hd : 2 ≤ d) :
    ∃ (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
      (fCap : Set (EuclideanSpace ℝ (Fin (d - 1))) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
      (θ₀ : Set (EuclideanSpace ℝ (Fin (d - 1)))),
      f ≠ 0 ∧ θ₀ ∈ paraboloidCapPartition d 1 ∧
        (∀ θ ∈ paraboloidCapPartition d 1, θ ≠ θ₀ → fCap θ = 0) ∧
        ParaboloidDecouplingDecomposition d 1 f fCap := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨Φ, hΦ⟩ := bourgainDemeterExistsFreqEnvelope d (r := 1 / (16 * (d : ℝ))) (by positivity)
  let ξ₀ : EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 fun _ ↦ (-1 / 2 : ℝ)
  let ζ₀ : EuclideanSpace ℝ (Fin d) := euclidSnoc ξ₀ (‖ξ₀‖ ^ 2)
  let W := bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff zero_lt_one ζ₀
  have hW_ne : W ≠ 0 := bourgainDemeterWavePacket_ne_zero hΦ zero_lt_one ζ₀
  let m₀ : Fin (d - 1) → Fin (2 * Nat.floor ((1 : ℝ) ^ (-(1 / 2 : ℝ)))) := fun _ ↦ ⟨0, by norm_num⟩
  let θ₀ : Set (EuclideanSpace ℝ (Fin (d - 1))) := paraboloidFreqCube d 1 m₀
  have hθ₀ : θ₀ ∈ paraboloidCapPartition d 1 := mem_paraboloidCapPartition_iff.mpr ⟨m₀, rfl⟩
  let fCap : Set (EuclideanSpace ℝ (Fin (d - 1))) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    fun θ ↦ if θ = θ₀ then W else 0
  have hsingle : ∀ θ ∈ paraboloidCapPartition d 1, θ ≠ θ₀ → fCap θ = 0 :=
    fun θ _ hne ↦ by simp [fCap, hne]
  have hsum : ∑ θ ∈ paraboloidCapPartition d 1, fCap θ = W := by
    rw [Finset.sum_eq_single θ₀ (fun θ _ hne ↦ by simp [fCap, hne]) (fun h ↦ absurd hθ₀ h)]
    simp [fCap]
  refine ⟨W, fCap, θ₀, hW_ne, hθ₀, hsingle, hsum.symm, fun θ _ ↦ ?_⟩
  by_cases h : θ = θ₀
  · simp only [fCap, h, ↓reduceIte]
    refine (bourgainDemeterWavePacket_tsupport_fourier_subset hΦ.hasCompactSupport hΦ.contDiff
      hΦ.tsupport_subset_ball zero_lt_one ζ₀).trans ?_
    rw [one_mul, one_div]
    have hrad : (16 * (d : ℝ))⁻¹ = 1 / (16 * (d : ℝ)) := (one_div _).symm
    rw [hrad]
    refine bourgainDemeterBall_subset_paraboloidCapNbhd (d := d) (ξ₀ := ξ₀) (by omega)
      zero_lt_one le_rfl (by rw [mem_unitFreqCube_iff]; intro _; dsimp [ξ₀]; norm_num)
      fun ξ' hξ' ↦ ?_
    rw [show θ₀ = paraboloidFreqCube d 1 m₀ from rfl, mem_paraboloidFreqCube_iff]
    intro i
    have hi := hξ' i
    dsimp [m₀, ξ₀] at hi ⊢
    rw [show (1 : ℝ) ^ (1 / 2 : ℝ) = 1 by norm_num] at hi ⊢
    rw [abs_le] at hi
    rw [show (Nat.floor ((1 : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) = 1 by norm_num, Nat.cast_zero]
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · simp only [fCap, h, ↓reduceIte]
    rw [tsupport_fourier_zero]; exact Set.empty_subset _

/-- Non-tautology witness: `ParaboloidDecouplingDecomposition` fails for mismatched cap pieces. -/
lemma exists_not_paraboloidDecouplingDecomposition_fin2 :
    ∃ (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
      (fCap : Set (EuclideanSpace ℝ (Fin 1)) → 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)),
      ¬ ParaboloidDecouplingDecomposition 2 1 f fCap := by
  obtain ⟨W, _, _, hW_ne, _, _, _⟩ := exists_paraboloidDecouplingDecomposition_single_cap (d := 2)
    le_rfl
  exact ⟨W, fun _ ↦ 0, fun h ↦ hW_ne (by simpa using h.eq_sum)⟩

/-- **Sharpness counterexample**: no sub-unit constant $C < 1$ can satisfy the Schwartz paraboloid
$\ell^2$ decoupling inequality for any dimension $d \ge 2$, exponent $p > 0$, and $\varepsilon$. -/
theorem not_paraboloidDecoupling_sub_unit {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p)
    (ε : ℝ) {C : ℝ} (hC : C < 1) :
    ¬ ∀ (δ : ℝ), ParaboloidDecouplingScale δ →
      ∀ (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
        (fCap : Set (EuclideanSpace ℝ (Fin (d - 1))) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        ParaboloidDecouplingDecomposition d δ f fCap →
        eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * δ ^ (-(paraboloidDecouplingExponent d p + ε))) *
            (∑ θ ∈ paraboloidCapPartition d δ,
              eLpNorm (fCap θ : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  intro hdec
  obtain ⟨W, fCap, θ₀, hW_ne, hθ₀, hsingle, hW_dec⟩ :=
    exists_paraboloidDecouplingDecomposition_single_cap hd
  have hb := hdec 1 paraboloidDecouplingScale_one W fCap hW_dec
  rw [← paraboloidDecoupling_single_cap_bound hW_dec hθ₀ hsingle, Real.one_rpow, mul_one] at hb
  have hW_ne0 : eLpNorm (W : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ≠ 0 := by
    intro h0
    have hae := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp).ne').mp h0
    have heq : (W : EuclideanSpace ℝ (Fin d) → ℂ) = 0 :=
      (W.continuous.ae_eq_iff_eq volume continuous_const).mp hae
    exact hW_ne (DFunLike.ext' heq)
  have hW_top : eLpNorm (W : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ≠ ⊤ :=
    (W.memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top.ne
  have hR_pos : 0 < (eLpNorm (W : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume).toReal :=
    ENNReal.toReal_pos hW_ne0 hW_top
  have htoR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW_top) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal'] at htoR
  have hmax : max C 0 < 1 := max_lt hC zero_lt_one
  nlinarith

/-- **standard Lean axioms $L^2$ Parseval identity**: for every dimension $d$, frequency cutoff
$N$, and
Fourier coefficient array $a$, the periodic linear Schrödinger wave satisfies exact $L^2$
conservation $\|u\|_{L^2(\mathbb{T}^{d-1} \times [0, 1])} = (\sum_{|n|_\infty \le N}
|a_n|^2)^{1/2}$ with constant $1$ and zero $N^\varepsilon$ loss. -/
theorem periodicTorusStrichartz_l2 {d : ℕ} (N : ℕ) (a : (Fin (d - 1) → ℤ) → ℂ) :
    eLpNorm (periodicTorusStrichartzSol N a) 2 (periodicTorusStrichartzMeasure d) =
      ENNReal.ofReal ((∑ n ∈ strichartzFreqCube d N, ‖a n‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  classical
  have := isProbabilityMeasure_volume_unitAddCircle
  have hfinI : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hmem := memLp_periodicTorusStrichartzSol N a 2
  have hint_sq : Integrable (fun z ↦ ‖periodicTorusStrichartzSol N a z‖ ^ 2)
      (periodicTorusStrichartzMeasure d) := by
    simpa [Real.rpow_two] using hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hslice : ∀ t : ℝ,
      ∫ x' : UnitAddTorus (Fin (d - 1)), ‖periodicTorusStrichartzSol N a (x', t)‖ ^ 2 =
        ∑ n ∈ strichartzFreqCube d N, ‖a n‖ ^ 2 := fun t ↦ by
    let c : (Fin (d - 1) → ℤ) → ℂ := fun n ↦
      a n * Complex.exp (2 * Real.pi * Complex.I * ((t * ‖intModeToEuclid n‖ ^ 2 : ℝ) : ℂ))
    have hc_norm : ∀ n, ‖c n‖ = ‖a n‖ := fun n ↦ by
      dsimp only [c]
      rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * ((t * ‖intModeToEuclid n‖ ^ 2 : ℝ) : ℂ) =
          ((2 * Real.pi * (t * ‖intModeToEuclid n‖ ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hexpand : ∀ x' : UnitAddTorus (Fin (d - 1)),
        ((‖periodicTorusStrichartzSol N a (x', t)‖ ^ 2 : ℝ) : ℂ) =
          ∑ n ∈ strichartzFreqCube d N, ∑ m ∈ strichartzFreqCube d N,
            (c n * starRingEnd ℂ (c m)) * UnitAddTorus.mFourier (n - m) x' := fun x' ↦ by
      rw [show periodicTorusStrichartzSol N a (x', t) =
          ∑ n ∈ strichartzFreqCube d N, c n * UnitAddTorus.mFourier n x' by
        rw [periodicTorusStrichartzSol_def]
        exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [c]; ring]
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, ← UnitAddTorus.mFourier_neg, sub_eq_add_neg, UnitAddTorus.mFourier_add]; ring
    have hint_t : Integrable (fun x' : UnitAddTorus (Fin (d - 1)) ↦
        ‖periodicTorusStrichartzSol N a (x', t)‖ ^ 2) volume :=
      Continuous.integrable_of_hasCompactSupport
        (((continuous_periodicTorusStrichartzSol N a).comp
          (continuous_id.prodMk continuous_const)).norm.pow 2)
        (HasCompactSupport.of_compactSpace _)
    refine Complex.ofReal_inj.mp ?_
    calc ((∫ x' : UnitAddTorus (Fin (d - 1)),
            ‖periodicTorusStrichartzSol N a (x', t)‖ ^ 2 : ℝ) : ℂ)
        = ∫ x' : UnitAddTorus (Fin (d - 1)),
            ((‖periodicTorusStrichartzSol N a (x', t)‖ ^ 2 : ℝ) : ℂ) := by
          simpa using (Complex.ofRealCLM.integral_comp_comm hint_t).symm
      _ = ∑ n ∈ strichartzFreqCube d N, ∑ m ∈ strichartzFreqCube d N,
            (c n * starRingEnd ℂ (c m)) *
              ∫ x' : UnitAddTorus (Fin (d - 1)), UnitAddTorus.mFourier (n - m) x' := by
          rw [integral_congr_ae (Filter.Eventually.of_forall hexpand),
            integral_finsetSum _ fun n _ ↦ Continuous.integrable_of_hasCompactSupport
              (by fun_prop) (HasCompactSupport.of_compactSpace _)]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [integral_finsetSum _ fun m _ ↦ Continuous.integrable_of_hasCompactSupport
            (by fun_prop) (HasCompactSupport.of_compactSpace _)]
          exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
      _ = ∑ n ∈ strichartzFreqCube d N, ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [Finset.sum_eq_single n (fun m _ hmn ↦ ?_) (fun h ↦ absurd hn h),
            sub_self, UnitAddTorus.mFourier_zero]
          · simp only [ContinuousMap.one_apply, integral_const, probReal_univ, one_smul, mul_one,
              Complex.mul_conj', ← Complex.ofReal_pow, hc_norm n]
          · have hzero : ∫ x' : UnitAddTorus (Fin (d - 1)),
                UnitAddTorus.mFourier (n - m) x' = 0 := by
              rw [show n - m = -(m - n) by abel]
              exact integral_mFourier_neg_eq_zero (sub_ne_zero.mpr hmn)
            rw [hzero, mul_zero]
      _ = ((∑ n ∈ strichartzFreqCube d N, ‖a n‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hint_eq : ∫ z, ‖periodicTorusStrichartzSol N a z‖ ^ 2 ∂periodicTorusStrichartzMeasure d =
      ∑ n ∈ strichartzFreqCube d N, ‖a n‖ ^ 2 := by
    rw [periodicTorusStrichartzMeasure_def, MeasureTheory.integral_prod_symm _ hint_sq]
    simp_rw [hslice]
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, one_smul]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (continuous_periodicTorusStrichartzSol N a).aestronglyMeasurable,
    show (2 : ℝ≥0∞).toReal = 2 by simp,
    ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)]
  congr 1
  rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal hint_sq
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun z ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]

/-- **Sharpness counterexample**: no sub-unit constant $A < 1$ can satisfy the periodic torus
Schrödinger Strichartz inequality at $N = 1$ for any exponent $p > 0$ and $\varepsilon \in
\mathbb{R}$. -/
theorem not_periodicTorusStrichartz_sub_unit (d : ℕ) {p : ℝ} (hp : 0 < p) (ε : ℝ) {A : ℝ}
    (hA : A < 1) :
    ¬ ∀ (N : ℕ), 1 ≤ N → ∀ (a : (Fin (d - 1) → ℤ) → ℂ),
      eLpNorm (periodicTorusStrichartzSol N a) (ENNReal.ofReal p)
          (periodicTorusStrichartzMeasure d) ≤
        ENNReal.ofReal (A * (N : ℝ) ^ ε *
          (∑ n ∈ strichartzFreqCube d N, ‖a n‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  classical
  intro hstr
  let a : (Fin (d - 1) → ℤ) → ℂ := fun n ↦ if n = 0 then 1 else 0
  have h0_mem : (0 : Fin (d - 1) → ℤ) ∈ strichartzFreqCube d 1 := by
    rw [mem_strichartzFreqCube_iff]; intro _; norm_num
  have hsol : periodicTorusStrichartzSol 1 a = fun _ ↦ (1 : ℂ) := by
    ext z
    rw [periodicTorusStrichartzSol_def,
      Finset.sum_eq_single (0 : Fin (d - 1) → ℤ) (fun n _ hn ↦ by simp [a, hn])
        (fun h ↦ absurd h0_mem h)]
    simp [a, UnitAddTorus.mFourier_zero]
  have hsum : ∑ n ∈ strichartzFreqCube d 1, ‖a n‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (0 : Fin (d - 1) → ℤ) (fun n _ hn ↦ by simp [a, hn])
      (fun h ↦ absurd h0_mem h)]
    simp [a]
  have hμ_ne : periodicTorusStrichartzMeasure d ≠ 0 := by
    intro h0; have := congrArg (· Set.univ) h0; simp at this
  have hb := hstr 1 le_rfl a
  rw [hsol, hsum, Nat.cast_one, Real.one_rpow, Real.one_rpow, mul_one, mul_one,
    eLpNorm_const (1 : ℂ) (ENNReal.ofReal_pos.mpr hp).ne' hμ_ne,
    periodicTorusStrichartzMeasure_univ, ENNReal.one_rpow, mul_one, eNorm_one] at hb
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  rw [h1] at hb
  have hle : (1 : ℝ) ≤ max A 0 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rwa [ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal'] at this
  exact (max_lt hA zero_lt_one).not_ge hle

end StandardAxiomsBaseCasesAndSharpness

/-! ### Section 4: Bourgain–Demeter Paraboloid Decoupling Theorem & Corollaries -/

section BourgainDemeterSchwartz

open Complex Real FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

/-- **Bourgain–Demeter $\ell^2$ paraboloid decoupling theorem on Schwartz space**
(Bourgain–Demeter, *Ann. of Math.* 182(1), 2015, pp. 351–389, Theorem 1.1): for every dimension
$d \ge 2$, every finite exponent $p \ge 2$ (covering both the subcritical/critical range
$2 \le p \le \frac{2(d+1)}{d-1}$ and the sharp supercritical range
$\frac{2(d+1)}{d-1} < p < \infty$), and every $\varepsilon > 0$, there exists $C > 0$ such that
every admissible scale $\delta \in (0, 1]$ with $\delta^{-1/2} \in \mathbb{N}$ and every Schwartz
paraboloid cap decomposition $f = \sum_{\theta \in \Theta_\delta} f_\theta$ with
$\mathrm{supp}\,\widehat{f_\theta} \subseteq \mathcal{N}_\delta(\mathbb{P}^{d-1}_\theta)$ satisfies
$\|f\|_{L^p(\mathbb{R}^d)} \le C \delta^{-(\kappa(d, p) + \varepsilon)}
(\sum_{\theta \in \Theta_\delta} \|f_\theta\|_{L^p(\mathbb{R}^d)}^2)^{1/2}$. -/
theorem bourgainDemeter_paraboloid_decoupling_schwartz {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (δ : ℝ), ParaboloidDecouplingScale δ →
      ∀ (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
        (fCap : Set (EuclideanSpace ℝ (Fin (d - 1))) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        ParaboloidDecouplingDecomposition d δ f fCap →
        eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * δ ^ (-(paraboloidDecouplingExponent d p + ε))) *
            (∑ θ ∈ paraboloidCapPartition d δ,
              eLpNorm (fCap θ : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  have hexp : max 0 (((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p)) =
      paraboloidDecouplingExponent d p := by
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
    have hp0 : 0 < p := by linarith
    by_cases hle : p ≤ 2 * ((d : ℝ) + 1) / ((d : ℝ) - 1)
    · rw [paraboloidDecouplingExponent_of_le hle, max_eq_left]
      have hmul : p * ((d : ℝ) - 1) ≤ 2 * ((d : ℝ) + 1) := (le_div_iff₀ hd1).mp hle
      rw [sub_nonpos,
        div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity : (0 : ℝ) < 2 * p)]
      linarith
    · push Not at hle
      rw [paraboloidDecouplingExponent_of_gt hle, max_eq_right]
      have hmul : 2 * ((d : ℝ) + 1) < p * ((d : ℝ) - 1) := (div_lt_iff₀ hd1).mp hle
      rw [sub_nonneg,
        div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * p) (by norm_num : (0 : ℝ) < 4)]
      linarith
  obtain ⟨C, hC_pos, hC⟩ := bourgainDemeter_paraboloid_decoupling_schwartz_aux hd hp hε
  refine ⟨C, hC_pos, fun δ hδ f fCap hdec ↦ ?_⟩
  rw [← hexp]
  exact hC δ hδ.pos hδ.le_one hδ.exists_nat_rpow f fCap hdec.eq_sum
    (fun θ hθ ↦ hdec.tsupport_fourier_piece_subset hθ)

/-- Subcritical and critical Stein–Tomas paraboloid $\ell^2$ decoupling on Schwartz space for
$2 \le p \le \frac{2(d+1)}{d-1}$ with factor $C \delta^{-\varepsilon}$. -/
theorem bourgainDemeter_paraboloid_schwartz_subcritical {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp2 : 2 ≤ p) (hp_crit : p ≤ 2 * ((d : ℝ) + 1) / ((d : ℝ) - 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (δ : ℝ), ParaboloidDecouplingScale δ →
      ∀ (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
        (fCap : Set (EuclideanSpace ℝ (Fin (d - 1))) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        ParaboloidDecouplingDecomposition d δ f fCap →
        eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * δ ^ (-ε)) *
            (∑ θ ∈ paraboloidCapPartition d δ,
              eLpNorm (fCap θ : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := bourgainDemeter_paraboloid_decoupling_schwartz hd hp2 hε
  refine ⟨C, hC_pos, fun δ hδ f fCap hdec ↦ ?_⟩
  have hb := hC δ hδ f fCap hdec
  rwa [paraboloidDecouplingExponent_of_le hp_crit, zero_add] at hb

/-- Supercritical paraboloid $\ell^2$ decoupling on Schwartz space for $p > \frac{2(d+1)}{d-1}$
with sharp factor $C \delta^{-(\frac{d-1}{4} - \frac{d+1}{2p}) - \varepsilon}$. -/
theorem bourgainDemeter_paraboloid_schwartz_supercritical {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp_sup : 2 * ((d : ℝ) + 1) / ((d : ℝ) - 1) < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (δ : ℝ), ParaboloidDecouplingScale δ →
      ∀ (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
        (fCap : Set (EuclideanSpace ℝ (Fin (d - 1))) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        ParaboloidDecouplingDecomposition d δ f fCap →
        eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * δ ^ (-(((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p)) - ε)) *
            (∑ θ ∈ paraboloidCapPartition d δ,
              eLpNorm (fCap θ : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hp2 : 2 ≤ p := by
    linarith [(lt_div_iff₀ hd1).mpr (by linarith : 2 * ((d : ℝ) - 1) < 2 * ((d : ℝ) + 1))]
  obtain ⟨C, hC_pos, hC⟩ := bourgainDemeter_paraboloid_decoupling_schwartz hd hp2 hε
  refine ⟨C, hC_pos, fun δ hδ f fCap hdec ↦ ?_⟩
  have hb := hC δ hδ f fCap hdec
  rwa [paraboloidDecouplingExponent_of_gt hp_sup,
    show -(((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p) + ε) =
      -(((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p)) - ε by ring] at hb

/-- Critical-exponent Stein–Tomas paraboloid $\ell^2$ decoupling on Schwartz space at
$p = \frac{2(d+1)}{d-1}$. -/
theorem bourgainDemeter_paraboloid_schwartz_critical {d : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (δ : ℝ), ParaboloidDecouplingScale δ →
      ∀ (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
        (fCap : Set (EuclideanSpace ℝ (Fin (d - 1))) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        ParaboloidDecouplingDecomposition d δ f fCap →
        eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ)
            (ENNReal.ofReal (2 * ((d : ℝ) + 1) / ((d : ℝ) - 1))) volume ≤
          ENNReal.ofReal (C * δ ^ (-ε)) *
            (∑ θ ∈ paraboloidCapPartition d δ,
              eLpNorm (fCap θ : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal (2 * ((d : ℝ) + 1) / ((d : ℝ) - 1))) volume ^ 2) ^ (1 / 2 : ℝ) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hp2 : 2 ≤ 2 * ((d : ℝ) + 1) / ((d : ℝ) - 1) :=
    (le_div_iff₀ hd1).mpr (by linarith)
  exact bourgainDemeter_paraboloid_schwartz_subcritical hd hp2 le_rfl hε

/-- Full-range ($p \ge 2$) decoupling upper bound for the lifted Schrödinger wave-packet sum $g$
at scale $\delta_N = (16 N^2)^{-1}$. -/
theorem strichartzWavePacketSum_norm_le {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp2 : 2 ≤ p)
    {ε : ℝ} (hε : 0 < ε) {Φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hΦ : BourgainDemeterIsFreqEnvelope d (1 / (16 * (d : ℝ))) Φ) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (hN : 1 ≤ N) (a : (Fin (d - 1) → ℤ) → ℂ),
      eLpNorm (strichartzWavePacketSum hΦ hN a : EuclideanSpace ℝ (Fin d) → ℂ)
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C *
          (strichartzScale N) ^ (-(paraboloidDecouplingExponent d p + ε / 2)) *
          (strichartzScale N) ^ (-(d : ℝ) / p) *
          ‖(bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff zero_lt_one 0).toLp
            (ENNReal.ofReal p) volume‖ *
          (∑ n ∈ strichartzFreqCube d N, ‖a n‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := bourgainDemeter_paraboloid_decoupling_schwartz hd hp2 (half_pos hε)
  refine ⟨C, hC_pos, fun N hN a ↦ ?_⟩
  have hsc : ParaboloidDecouplingScale (strichartzScale N) :=
    paraboloidDecouplingScale_strichartzScale hN
  have hp0 : 0 < p := by linarith
  let gMode : (Fin (d - 1) → ℤ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun n ↦ a n •
    bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff hsc.pos
      (euclidSnoc (strichartzCapCenter N n) (‖strichartzCapCenter N n‖ ^ 2))
  let fCap :=
    bourgainDemeterPartitionExtend (strichartzFreqCube d N) (strichartzCapOfMode d N) gMode
  have hinj := strichartzCapOfMode_injOn (d := d) hN
  have hmem : ∀ n ∈ strichartzFreqCube d N,
      strichartzCapOfMode d N n ∈ paraboloidCapPartition d (strichartzScale N) :=
    fun _ hn ↦ strichartzCapOfMode_mem hN hn
  have hdec : ParaboloidDecouplingDecomposition d (strichartzScale N)
      (strichartzWavePacketSum hΦ hN a) fCap := by
    refine ⟨(bourgainDemeterPartitionExtend_sum_eq hinj hmem gMode).symm, fun θ _ ↦ ?_⟩
    rcases bourgainDemeterPartitionExtend_eq_or_zero (strichartzFreqCube d N)
      (strichartzCapOfMode d N) gMode θ with ⟨⟨⟨n, hn⟩, rfl⟩, heq⟩ | h0
    · dsimp only [fCap]; rw [heq]
      let W := bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff hsc.pos
        (euclidSnoc (strichartzCapCenter N n) (‖strichartzCapCenter N n‖ ^ 2))
      have hsub1 : tsupport ((𝓕 (a n • W) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) ⊆
          tsupport ((𝓕 W : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) := by
        rw [(show ((𝓕 (a n • W) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) =
            fun ξ ↦ a n * (𝓕 W : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ by
          ext ξ
          rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq',
            Real.fourier_eq', ← integral_const_mul]
          exact integral_congr_ae (.of_forall fun y ↦ by simp [smul_eq_mul]; ring))]
        exact closure_minimal (fun w hw ↦ subset_tsupport _ (right_ne_zero_of_mul hw))
          (isClosed_tsupport _)
      refine hsub1.trans ((bourgainDemeterWavePacket_tsupport_fourier_subset hΦ.hasCompactSupport
        hΦ.contDiff hΦ.tsupport_subset_ball hsc.pos _).trans ?_)
      rw [mul_one_div]
      exact bourgainDemeterBall_subset_paraboloidCapNbhd (by omega) hsc.pos hsc.le_one
        (strichartzCapCenter_mem_unitFreqCube hN hn) (strichartzCapOfMode_margin hN hn)
    · dsimp only [fCap]; rw [h0, tsupport_fourier_zero]; exact Set.empty_subset _
  have hb := hC (strichartzScale N) hsc (strichartzWavePacketSum hΦ hN a) fCap hdec
  let B : ℝ := (strichartzScale N) ^ (-(d : ℝ) / p) * ‖(bourgainDemeterWavePacket
    hΦ.hasCompactSupport hΦ.contDiff zero_lt_one 0).toLp (ENNReal.ofReal p) volume‖
  have hconv : ∀ h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      (eLpNorm (h : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume).toReal =
        ‖h.toLp (ENNReal.ofReal p) volume‖ :=
    fun h ↦ (Lp.norm_toLp h (h.memLp (ENNReal.ofReal p) volume)).symm
  have hl2 : ∑ θ ∈ paraboloidCapPartition d (strichartzScale N),
      (eLpNorm (fCap θ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume).toReal ^ 2 =
      B ^ 2 * ∑ n ∈ strichartzFreqCube d N, ‖a n‖ ^ 2 := by
    dsimp only [B]; simp_rw [hconv]
    rw [bourgainDemeterPartitionExtend_sum_norm_sq volume (ENNReal.ofReal p) hinj hmem gMode,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← hconv (gMode n)]
    change (eLpNorm (a n • ((bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff hsc.pos _ :
      𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ))
      (ENNReal.ofReal p) volume).toReal ^ 2 = _
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, hconv,
      bourgainDemeterWavePacket_norm_toLp hΦ.hasCompactSupport hΦ.contDiff hsc.pos _ hp0]
    ring
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hB_nn : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hsc.pos.le _) (norm_nonneg _)
  have hsqrt_l2 : (∑ θ ∈ paraboloidCapPartition d (strichartzScale N),
      (eLpNorm (fCap θ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume).toReal ^ 2) ^
        (1 / 2 : ℝ) = B * (∑ n ∈ strichartzFreqCube d N, ‖a n‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [hl2, Real.mul_rpow (sq_nonneg B) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      show (B ^ 2) ^ (1 / 2 : ℝ) = B by
        rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB_nn]; norm_num]
  rw [schwartz_l2_sum_eq_ofReal, hsqrt_l2,
    ← ENNReal.ofReal_mul (mul_nonneg hC_pos.le (Real.rpow_nonneg hsc.pos.le _))] at hb
  refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
  dsimp only [B]; ring

/-- Unified full-range ($p \ge 2$) discrete periodic linear Schrödinger Strichartz inequality on
$\mathbb{T}^{d-1} \times [0, 1]$ with exponent $2 \kappa(d, p) + \varepsilon$. -/
theorem periodicTorusStrichartz_bound_general {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp2 : 2 ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A > (0 : ℝ), ∀ (N : ℕ), 1 ≤ N → ∀ (a : (Fin (d - 1) → ℤ) → ℂ),
      eLpNorm (periodicTorusStrichartzSol N a) (ENNReal.ofReal p)
          (periodicTorusStrichartzMeasure d) ≤
        ENNReal.ofReal (A * (N : ℝ) ^ (2 * paraboloidDecouplingExponent d p + ε) *
          (∑ n ∈ strichartzFreqCube d N, ‖a n‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  obtain ⟨Φ, hΦ⟩ := bourgainDemeterExistsFreqEnvelope d (by positivity : (0 : ℝ) < 1 / (16 * d))
  obtain ⟨C, hC_pos, hC⟩ := strichartzWavePacketSum_norm_le hd hp2 hε hΦ
  let P_norm := ‖(bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff zero_lt_one 0).toLp
    (ENNReal.ofReal p) volume‖
  let α : ℝ := 2 * paraboloidDecouplingExponent d p + ε
  let A_val : ℝ := C * (4 : ℝ) ^ α * (P_norm + 1)
  refine ⟨A_val, by have : 0 ≤ P_norm := norm_nonneg _; positivity, fun N hN a ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hδ : 0 < strichartzScale N := (paraboloidDecouplingScale_strichartzScale hN).pos
  let G := strichartzWavePacketSum hΦ hN a
  let U : UnitAddTorus (Fin (d - 1)) → UnitAddCircle → ℝ≥0∞ := fun x' s ↦ ENNReal.ofReal
    (‖∑ n ∈ strichartzFreqCube d N, a n * UnitAddTorus.mFourier n x' *
      (fourier (Int.floor (‖intModeToEuclid n‖ ^ 2)) s : ℂ)‖ ^ p)
  have hU_meas : Measurable (Function.uncurry U) := by
    change Measurable fun q : UnitAddTorus (Fin (d - 1)) × UnitAddCircle ↦ ENNReal.ofReal
      (‖∑ n ∈ strichartzFreqCube d N, a n * UnitAddTorus.mFourier n q.1 *
        (fourier (Int.floor (‖intModeToEuclid n‖ ^ 2)) q.2 : ℂ)‖ ^ p)
    fun_prop
  have hnorm_sq_int : ∀ n : Fin (d - 1) → ℤ,
      ((Int.floor (‖intModeToEuclid n‖ ^ 2) : ℤ) : ℝ) = ‖intModeToEuclid n‖ ^ 2 := fun n ↦ by
    rw [show ‖intModeToEuclid n‖ ^ 2 = ((∑ i : Fin (d - 1), (n i) ^ 2 : ℤ) : ℝ) by
        rw [EuclideanSpace.norm_sq_eq]; push_cast
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs],
      Int.floor_intCast]
  have hU_sol : ∀ z : UnitAddTorus (Fin (d - 1)) × ℝ,
      U z.1 (z.2 : UnitAddCircle) = ENNReal.ofReal (‖periodicTorusStrichartzSol N a z‖ ^ p) :=
    fun z ↦ by
      dsimp only [U]
      rw [periodicTorusStrichartzSol_def]; congr 3
      refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 1
      rw [fourier_coe_apply, ← Complex.ofReal_intCast, hnorm_sq_int n]; congr 1; push_cast; ring
  have htile := bourgainDemeterLintegral_box_prod_Icc_unitAddCircle (m := d - 1)
    (by positivity : 0 < 2 * (N : ℝ)) (by positivity : 0 < 4 * (N : ℝ) ^ 2)
    (by rw [strichartzScale_def, inv_inv]; push_cast; ring :
      ((8 * N : ℕ) : ℝ) * (2 * (N : ℝ)) = (strichartzScale N)⁻¹)
    (by rw [strichartzScale_def, inv_inv]; push_cast; ring :
      ((4 : ℕ) : ℝ) * (4 * (N : ℝ) ^ 2) = (strichartzScale N)⁻¹) hU_meas
  let ξ₀ : EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 fun _ ↦ 1 / (8 * (N : ℝ))
  have hdom : (∫⁻ vd in Set.Icc (0 : ℝ) (strichartzScale N)⁻¹,
      ∫⁻ v' in {v' : EuclideanSpace ℝ (Fin (d - 1)) |
        ∀ i, v' i ∈ Set.Icc (0 : ℝ) (strichartzScale N)⁻¹},
        U (toUnitAddTorus (WithLp.toLp 2 fun i ↦ v' i / (2 * (N : ℝ))))
          ((vd / (4 * (N : ℝ) ^ 2) : ℝ) : UnitAddCircle)) ≤
      ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖G y‖ ^ p) := by
    refine le_trans ?_ (bourgainDemeterLintegral_shear_box_le (by omega) G G.continuous ξ₀
      (strichartzScale N)⁻¹)
    refine setLIntegral_mono' measurableSet_Icc fun vd hvd ↦ ?_
    have hmB : MeasurableSet {v' : EuclideanSpace ℝ (Fin (d - 1)) |
        ∀ i, v' i ∈ Set.Icc (0 : ℝ) (strichartzScale N)⁻¹} := by
      rw [show {v' : EuclideanSpace ℝ (Fin (d - 1)) |
          ∀ i, v' i ∈ Set.Icc (0 : ℝ) (strichartzScale N)⁻¹} =
          ⋂ i : Fin (d - 1), (EuclideanSpace.proj i) ⁻¹' Set.Icc 0 (strichartzScale N)⁻¹ by
        ext v'; simp]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable
    refine setLIntegral_mono' hmB fun v' hv' ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le)
    have hpt := bourgainDemeterShearWavePacket_norm_ge (by omega) hN hΦ hδ
      (strichartzFreqCube d N) a hvd hv'
    rwa [show ‖∑ n ∈ strichartzFreqCube d N, a n * UnitAddTorus.mFourier n
        (toUnitAddTorus (WithLp.toLp 2 fun i ↦ v' i / (2 * (N : ℝ)))) *
        (fourier (Int.floor (‖intModeToEuclid n‖ ^ 2))
          ((vd / (4 * (N : ℝ) ^ 2) : ℝ) : UnitAddCircle) : ℂ)‖ =
      ‖∑ n ∈ strichartzFreqCube d N, a n * UnitAddTorus.mFourier n
        (toUnitAddTorus (WithLp.toLp 2 fun i ↦ v' i / (2 * (N : ℝ)))) * Complex.exp
          (2 * Real.pi * Complex.I * (((vd / (4 * (N : ℝ) ^ 2)) * ‖intModeToEuclid n‖ ^ 2 : ℝ) :
            ℂ))‖ by
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 1
      rw [fourier_coe_apply, ← Complex.ofReal_intCast, hnorm_sq_int n]; congr 1; push_cast; ring]
  rw [show d - 1 + 1 = d by omega, lintegral_congr hU_sol] at htile
  have heLp_eq : ∀ {α' : Type} [MeasurableSpace α'] (μ : Measure α') (f : α' → ℂ),
      AEStronglyMeasurable f μ →
      eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p) ∂μ) ^ (1 / p) :=
    fun μ f hf ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp0.le]
      congr 1; exact lintegral_congr fun _ ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  have hrpow_le := ENNReal.rpow_le_rpow (htile.symm.trans_le hdom)
    (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← periodicTorusStrichartzMeasure_def,
    ← heLp_eq _ _ (continuous_periodicTorusStrichartzSol N a).aestronglyMeasurable,
    ← heLp_eq _ _ G.continuous.aestronglyMeasurable] at hrpow_le
  rw [← (show ENNReal.ofReal (((strichartzScale N)⁻¹) ^ ((d : ℝ) / p)) =
      (ENNReal.ofReal (((strichartzScale N)⁻¹) ^ d)) ^ (1 / p) by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]; congr 1
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity), mul_one_div])] at hrpow_le
  have hpos : 0 < ((strichartzScale N)⁻¹) ^ ((d : ℝ) / p) := by positivity
  have hu_le : eLpNorm (periodicTorusStrichartzSol N a) (ENNReal.ofReal p)
      (periodicTorusStrichartzMeasure d) ≤
      ENNReal.ofReal ((strichartzScale N) ^ ((d : ℝ) / p)) *
        eLpNorm (G : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume := by
    have hmul := mul_le_mul_right hrpow_le (ENNReal.ofReal ((strichartzScale N) ^ ((d : ℝ) / p)))
    have hcancel : ENNReal.ofReal ((strichartzScale N) ^ ((d : ℝ) / p)) *
        ENNReal.ofReal (((strichartzScale N)⁻¹) ^ ((d : ℝ) / p)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.inv_rpow hδ.le,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hδ _).ne', ENNReal.ofReal_one]
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  have hstep := hu_le.trans (mul_le_mul_right (hC N hN a) _)
  rw [← ENNReal.ofReal_mul (by positivity)] at hstep
  refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : (strichartzScale N) ^ ((d : ℝ) / p) * (strichartzScale N) ^ (-(d : ℝ) / p) = 1 := by
    rw [neg_div, Real.rpow_neg hδ.le, mul_inv_cancel₀ (by positivity)]
  have hscale_exp : (strichartzScale N) ^ (-(paraboloidDecouplingExponent d p + ε / 2)) =
      (4 : ℝ) ^ α * (N : ℝ) ^ α := by
    rw [strichartzScale_def, Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * -(paraboloidDecouplingExponent d p + ε / 2) = -α by
        dsimp only [α]; push_cast; ring,
      Real.rpow_neg (by positivity), inv_inv]
    push_cast; exact Real.mul_rpow (by positivity) (by positivity)
  have halg : (strichartzScale N) ^ ((d : ℝ) / p) *
      (C * (strichartzScale N) ^ (-(paraboloidDecouplingExponent d p + ε / 2)) *
        (strichartzScale N) ^ (-(d : ℝ) / p) * P_norm *
        (∑ n ∈ strichartzFreqCube d N, ‖a n‖ ^ 2) ^ (1 / 2 : ℝ)) =
      C * (4 : ℝ) ^ α * P_norm * (N : ℝ) ^ α *
        (∑ n ∈ strichartzFreqCube d N, ‖a n‖ ^ 2) ^ (1 / 2 : ℝ) := by
    calc _ = ((strichartzScale N) ^ ((d : ℝ) / p) * (strichartzScale N) ^ (-(d : ℝ) / p)) *
            (C * (strichartzScale N) ^ (-(paraboloidDecouplingExponent d p + ε / 2)) * P_norm *
              (∑ n ∈ strichartzFreqCube d N, ‖a n‖ ^ 2) ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [h1, one_mul, hscale_exp]; ring
  rw [halg]
  have hle : C * (4 : ℝ) ^ α * P_norm ≤ A_val := by
    dsimp only [A_val]
    nlinarith [show (0 : ℝ) < C * (4 : ℝ) ^ α by positivity]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)

/-- **Scale-free discrete periodic Schrödinger Strichartz inequality on
$\mathbb{T}^{d-1} \times [0, 1]$**: for $d \ge 2$, $2 \le p \le \frac{2(d+1)}{d-1}$, and
$\varepsilon > 0$, there exists $A > 0$ such that
$\|u\|_{L^p(\mathbb{T}^{d-1} \times [0, 1])} \le A N^\varepsilon
(\sum_{\lvert n \rvert_\infty \le N} |a_n|^2)^{1/2}$ for all $N \ge 1$. -/
theorem periodicTorusStrichartz_bound {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp2 : 2 ≤ p) (hp_crit : p ≤ 2 * ((d : ℝ) + 1) / ((d : ℝ) - 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A > (0 : ℝ), ∀ (N : ℕ), 1 ≤ N → ∀ (a : (Fin (d - 1) → ℤ) → ℂ),
      eLpNorm (periodicTorusStrichartzSol N a) (ENNReal.ofReal p)
          (periodicTorusStrichartzMeasure d) ≤
        ENNReal.ofReal (A * (N : ℝ) ^ ε *
          (∑ n ∈ strichartzFreqCube d N, ‖a n‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  obtain ⟨A, hA_pos, hA⟩ := periodicTorusStrichartz_bound_general hd hp2 hε
  refine ⟨A, hA_pos, fun N hN a ↦ ?_⟩
  have hb := hA N hN a
  rwa [paraboloidDecouplingExponent_of_le hp_crit, mul_zero, zero_add] at hb

/-- **Supercritical discrete periodic Schrödinger Strichartz inequality on
$\mathbb{T}^{d-1} \times [0, 1]$**: for $d \ge 2$, $p > \frac{2(d+1)}{d-1}$, and
$\varepsilon > 0$, there exists $A > 0$ such that
$\|u\|_{L^p(\mathbb{T}^{d-1} \times [0, 1])} \le A N^{\frac{d-1}{2} - \frac{d+1}{p} + \varepsilon}
(\sum_{\lvert n \rvert_\infty \le N} |a_n|^2)^{1/2}$ for all $N \ge 1$. -/
theorem periodicTorusStrichartz_supercritical_bound {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp_sup : 2 * ((d : ℝ) + 1) / ((d : ℝ) - 1) < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ A > (0 : ℝ), ∀ (N : ℕ), 1 ≤ N → ∀ (a : (Fin (d - 1) → ℤ) → ℂ),
      eLpNorm (periodicTorusStrichartzSol N a) (ENNReal.ofReal p)
          (periodicTorusStrichartzMeasure d) ≤
        ENNReal.ofReal (A * (N : ℝ) ^ (((d : ℝ) - 1) / 2 - ((d : ℝ) + 1) / p + ε) *
          (∑ n ∈ strichartzFreqCube d N, ‖a n‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hp2 : 2 ≤ p := by
    linarith [(lt_div_iff₀ hd1).mpr (by linarith : 2 * ((d : ℝ) - 1) < 2 * ((d : ℝ) + 1))]
  obtain ⟨A, hA_pos, hA⟩ := periodicTorusStrichartz_bound_general hd hp2 hε
  refine ⟨A, hA_pos, fun N hN a ↦ ?_⟩
  have hb := hA N hN a
  rwa [paraboloidDecouplingExponent_of_gt hp_sup,
    show 2 * (((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p)) + ε =
      ((d : ℝ) - 1) / 2 - ((d : ℝ) + 1) / p + ε by ring] at hb

end BourgainDemeterSchwartz

end MeasureTheory
