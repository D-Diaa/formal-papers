module

public import PaperLib.Analysis.NonlinearKineticDecoupling.VinogradovMeanValue
public import PaperLib.Analysis.NonlinearKineticDecoupling.WavePacket

import PaperLib.Analysis.NonlinearKineticDecoupling.MomentProof

/-!
# Bourgain–Demeter–Guth `ℓ^2` Decoupling for the Moment Curve

Admissible Frenet-tube decoupling scales and Fourier-support predicates for the compact moment
curve `EuclideanSpace.momentCurve k` in `ℝ^k`, Weyl polynomial exponential sums on the unit torus
`UnitAddTorus (Fin k)` with exact Parseval identity matching `MeasureTheory.vinogradovCount`,
base cases and sharpness obstructions (sub-unit constant, negative `ε`, and supercritical
even-exponent failure), the Bourgain–Demeter–Guth `ℓ^2` moment-curve decoupling theorem, and its
consequences including the full deduction of Vinogradov's Mean Value Theorem
(`MeasureTheory.vinogradovMeanValue_of_momentCurve_decoupling`).

## Main declarations

- Definitions and API: `MeasureTheory.MomentCurveDecouplingScale`,
  `MeasureTheory.momentCurveDecouplingScale_inv_pow`,
  `MeasureTheory.momentCurveDecouplingScale_floor_inv_pow`,
  `MeasureTheory.MomentCurveDecouplingSupported`, `MeasureTheory.vinogradovExpSum`,
  `MeasureTheory.vinogradovCount_eq_integral_vinogradovExpSum`,
  `MeasureTheory.vinogradovIntervalOfMode`.
- Base cases and sharpness counterexamples:
  `MeasureTheory.momentCurveDecoupling_zero_bound`,
  `MeasureTheory.momentCurveDecoupling_scale_one_bound`,
  `MeasureTheory.momentCurveDecoupling_single_tube_bound`,
  `MeasureTheory.not_momentCurveDecoupling_sub_unit`,
  `MeasureTheory.not_momentCurveDecoupling_neg_eps`,
  `MeasureTheory.not_momentCurveDecoupling_supercritical_even`.
- Main theorem:
  `MeasureTheory.bourgainDemeterGuth_momentCurve_decoupling`.
- Standard consequences:
  `MeasureTheory.bourgainDemeterGuth_momentCurve_critical`,
  `MeasureTheory.bourgainDemeterGuth_momentCurve_parabola_six`,
  `MeasureTheory.bourgainDemeterGuth_momentCurve_cubic_twelve`,
  `MeasureTheory.bourgainDemeterGuth_momentCurve_lp`,
  `MeasureTheory.vinogradovParityBoxIntegral_le_of_momentCurve_decoupling`,
  `MeasureTheory.vinogradovMeanValue_of_momentCurve_decoupling`.

Formalizes Bourgain–Demeter–Guth `ℓ^2` decoupling for the moment curve (Bourgain–Demeter–Guth,
Ann. of Math. 184 (2016), no. 2, 633–682, Theorem 1.1) and the deduction of Vinogradov's mean
value bound for `MeasureTheory.vinogradovCount`.
-/

@[expose] public section

namespace MeasureTheory

open Complex Real FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

/-! ### Section 1: Scales, Frenet-Tube Support, and Torus Exponential Sums -/

section ScaleAndSupport

/-- Admissible moment-curve decoupling scale `δ ∈ (0, 1]` with `δ ^ (-1 / k) ∈ ℕ`. -/
def MomentCurveDecouplingScale (k : ℕ) (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ ∃ K : ℕ, δ ^ (-(1 / (k : ℝ))) = (K : ℝ)

/-- Definitional unfolding of `MomentCurveDecouplingScale`. -/
lemma momentCurveDecouplingScale_def (k : ℕ) (δ : ℝ) :
    MomentCurveDecouplingScale k δ =
      (0 < δ ∧ δ ≤ 1 ∧ ∃ K : ℕ, δ ^ (-(1 / (k : ℝ))) = (K : ℝ)) := rfl

/-- Characterization of `MomentCurveDecouplingScale k δ` as `δ ∈ (0, 1]` with
`δ ^ (-1 / k) ∈ ℕ`. -/
lemma momentCurveDecouplingScale_iff {k : ℕ} {δ : ℝ} :
    MomentCurveDecouplingScale k δ ↔
      0 < δ ∧ δ ≤ 1 ∧ ∃ K : ℕ, δ ^ (-(1 / (k : ℝ))) = (K : ℝ) := Iff.rfl

/-- Every admissible moment-curve decoupling scale is strictly positive. -/
lemma MomentCurveDecouplingScale.pos {k : ℕ} {δ : ℝ} :
    MomentCurveDecouplingScale k δ → 0 < δ
  | ⟨h, _⟩ => h

/-- Every admissible moment-curve decoupling scale is at most `1`. -/
lemma MomentCurveDecouplingScale.le_one {k : ℕ} {δ : ℝ} :
    MomentCurveDecouplingScale k δ → δ ≤ 1
  | ⟨_, h, _⟩ => h

/-- For an admissible moment-curve decoupling scale, `δ ^ (-1 / k)` is a natural number. -/
lemma MomentCurveDecouplingScale.exists_nat_rpow {k : ℕ} {δ : ℝ} :
    MomentCurveDecouplingScale k δ → ∃ K : ℕ, δ ^ (-(1 / (k : ℝ))) = (K : ℝ)
  | ⟨_, _, h⟩ => h

/-- The coarse scale `δ = 1` is admissible for every degree `k`. -/
lemma momentCurveDecouplingScale_one (k : ℕ) : MomentCurveDecouplingScale k 1 :=
  ⟨zero_lt_one, le_rfl, 1, by simp⟩

/-- Reciprocal `k`-th powers `K⁻ᵏ` for `k, K ≥ 1` are admissible moment-curve decoupling scales. -/
lemma momentCurveDecouplingScale_inv_pow {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K) :
    MomentCurveDecouplingScale k (((K : ℝ) ^ k)⁻¹) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hK)), K, ?_⟩
  rw [Real.inv_rpow (pow_nonneg hK_pos.le k), Real.rpow_neg (by positivity), inv_inv,
    ← Real.rpow_natCast (K : ℝ) k, ← Real.rpow_mul hK_pos.le, mul_one_div_cancel hk0, Real.rpow_one]

/-- Exact floor identity `⌊(K⁻ᵏ) ^ (-1 / k)⌋ = K` for integers `k, K ≥ 1`. -/
lemma momentCurveDecouplingScale_floor_inv_pow {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K) :
    Nat.floor ((((K : ℝ) ^ k)⁻¹) ^ (-(1 / (k : ℝ)))) = K := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.inv_rpow (pow_nonneg hK_pos.le k), Real.rpow_neg (by positivity), inv_inv,
    ← Real.rpow_natCast (K : ℝ) k, ← Real.rpow_mul hK_pos.le, mul_one_div_cancel hk0, Real.rpow_one,
    Nat.floor_natCast]

/-- At coarse scale `δ = 1`, the canonical interval partition consists solely of `[0, 1]`. -/
lemma momentIntervalPartition_one (k : ℕ) :
    momentIntervalPartition k 1 = {Set.Icc (0 : ℝ) 1} := by
  ext I
  rw [mem_momentIntervalPartition_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨m, rfl⟩
    have hm : m.1 = 0 := by
      have hlt : (m : ℕ) < 1 := m.2.trans_eq (by simp)
      omega
    rw [momentInterval_def, hm]
    simp
  · rintro rfl
    refine ⟨⟨0, by rw [Real.one_rpow, Nat.floor_one]; exact zero_lt_one⟩, ?_⟩
    rw [momentInterval_def]
    simp

/-- Cardinality bound `#(momentIntervalPartition k δ) ≤ δ ^ (-1 / k)` for admissible scales. -/
lemma card_momentIntervalPartition_le {k : ℕ} {δ : ℝ} (hδ : MomentCurveDecouplingScale k δ) :
    ((momentIntervalPartition k δ).card : ℝ) ≤ δ ^ (-(1 / (k : ℝ))) := by
  classical
  have hsub : momentIntervalPartition k δ ⊆
      Finset.univ.image (momentInterval k δ) := fun I hI ↦ by
    obtain ⟨m, rfl⟩ := mem_momentIntervalPartition_iff.mp hI
    exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
  have hcard : (momentIntervalPartition k δ).card ≤ Nat.floor (δ ^ (-(1 / (k : ℝ)))) :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (Real.rpow_nonneg hδ.pos.le _))

/-- Frenet-tube Fourier support condition `tsupport (𝓕 (fTube I)) ⊆ momentCurveFrenetTube k δ I`
for every interval `I ∈ momentIntervalPartition k δ`. -/
def MomentCurveDecouplingSupported (k : ℕ) (δ : ℝ)
    (fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) : Prop :=
  ∀ I ∈ momentIntervalPartition k δ,
    tsupport ((𝓕 (fTube I) : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
      EuclideanSpace ℝ (Fin k) → ℂ) ⊆ momentCurveFrenetTube k δ I

/-- Definitional unfolding of `MomentCurveDecouplingSupported`. -/
lemma momentCurveDecouplingSupported_def (k : ℕ) (δ : ℝ)
    (fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
    MomentCurveDecouplingSupported k δ fTube =
      (∀ I ∈ momentIntervalPartition k δ,
        tsupport ((𝓕 (fTube I) : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
          EuclideanSpace ℝ (Fin k) → ℂ) ⊆ momentCurveFrenetTube k δ I) := rfl

/-- Characterization of `MomentCurveDecouplingSupported k δ fTube` via Frenet-tube Fourier
support inclusions over `momentIntervalPartition k δ`. -/
lemma momentCurveDecouplingSupported_iff {k : ℕ} {δ : ℝ}
    {fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)} :
    MomentCurveDecouplingSupported k δ fTube ↔
      ∀ I ∈ momentIntervalPartition k δ,
        tsupport ((𝓕 (fTube I) : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
          EuclideanSpace ℝ (Fin k) → ℂ) ⊆ momentCurveFrenetTube k δ I := Iff.rfl

private lemma tsupport_fourier_zero (m : ℕ) :
    tsupport ((𝓕 (0 : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
      EuclideanSpace ℝ (Fin m) → ℂ) = ∅ := by
  rw [(show ((𝓕 (0 : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    EuclideanSpace ℝ (Fin m) → ℂ) = 0 by ext x; simp), tsupport_zero]

private lemma wavePacket_ne_zero {m : ℕ} {r δ : ℝ} {Φ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hΦ : BourgainDemeterIsFreqEnvelope m r Φ) (hδ : 0 < δ) (ζ₀ : EuclideanSpace ℝ (Fin m)) :
    bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff hδ ζ₀ ≠ 0 := fun h0 ↦ by
  have h1 := hΦ.one_le_norm_fourierInv 0 (fun _ ↦ ⟨by norm_num, by norm_num⟩)
  have hW0 : bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff hδ ζ₀ 0 = 0 := by
    rw [h0]; rfl
  rw [bourgainDemeterWavePacket_apply hΦ.hasCompactSupport hΦ.contDiff hδ ζ₀ 0,
    inner_zero_right, ofReal_zero, mul_zero, Complex.exp_zero, one_mul, smul_zero] at hW0
  rw [hW0, norm_zero] at h1
  linarith

private lemma eLpNorm_wavePacket_ne_zero {m : ℕ} {r δ p : ℝ} (hp : 0 < p)
    {Φ : EuclideanSpace ℝ (Fin m) → ℂ} (hΦ : BourgainDemeterIsFreqEnvelope m r Φ)
    (hδ : 0 < δ) (ζ₀ : EuclideanSpace ℝ (Fin m)) :
    eLpNorm (bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff hδ ζ₀)
      (ENNReal.ofReal p) volume ≠ 0 := by
  intro h0
  have hzero :
      (bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff hδ ζ₀ :
        EuclideanSpace ℝ (Fin m) → ℂ) = 0 :=
    ((bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff hδ ζ₀).continuous.ae_eq_iff_eq
      volume continuous_const).mp ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp).ne').mp h0)
  exact wavePacket_ne_zero hΦ hδ ζ₀ (DFunLike.ext' hzero)

/-- The identically zero Schwartz family satisfies `MomentCurveDecouplingSupported`. -/
lemma momentCurveDecouplingSupported_zero (k : ℕ) (δ : ℝ) :
    MomentCurveDecouplingSupported k δ 0 := fun _ _ ↦ by
  simp

/-- Weyl polynomial exponential sum `∑ m ∈ S, e(∑ j, z_j m^{j+1})` on `UnitAddTorus (Fin k)`. -/
noncomputable def vinogradovExpSum (k : ℕ) (S : Finset ℕ) (z : UnitAddTorus (Fin k)) : ℂ :=
  ∑ m ∈ S, UnitAddTorus.mFourier (fun j : Fin k ↦ ((m ^ (j.1 + 1) : ℕ) : ℤ)) z

/-- Definitional unfolding of `vinogradovExpSum`. -/
lemma vinogradovExpSum_def (k : ℕ) (S : Finset ℕ) (z : UnitAddTorus (Fin k)) :
    vinogradovExpSum k S z =
      ∑ m ∈ S, UnitAddTorus.mFourier (fun j : Fin k ↦ ((m ^ (j.1 + 1) : ℕ) : ℤ)) z := rfl

/-- The Weyl exponential sum `vinogradovExpSum` over the empty index set vanishes identically. -/
@[simp, grind =]
lemma vinogradovExpSum_empty (k : ℕ) (z : UnitAddTorus (Fin k)) :
    vinogradovExpSum k ∅ z = 0 := by
  simp [vinogradovExpSum_def]

/-- Continuity of the torus Weyl exponential sum `vinogradovExpSum k S`. -/
lemma continuous_vinogradovExpSum (k : ℕ) (S : Finset ℕ) :
    Continuous (vinogradovExpSum k S) := by
  change Continuous fun z ↦
    ∑ m ∈ S, UnitAddTorus.mFourier (fun j : Fin k ↦ ((m ^ (j.1 + 1) : ℕ) : ℤ)) z
  fun_prop

/-- Triangle-inequality bound `‖vinogradovExpSum k S z‖ ≤ S.card`. -/
lemma norm_vinogradovExpSum_le_card (k : ℕ) (S : Finset ℕ) (z : UnitAddTorus (Fin k)) :
    ‖vinogradovExpSum k S z‖ ≤ (S.card : ℝ) := by
  rw [vinogradovExpSum_def]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ S, ‖UnitAddTorus.mFourier (fun j : Fin k ↦ ((m ^ (j.1 + 1) : ℕ) : ℤ)) z‖
      ≤ ∑ _m ∈ S, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦
          (ContinuousMap.norm_coe_le_norm _ z).trans_eq UnitAddTorus.mFourier_norm
    _ = (S.card : ℝ) := by simp

/-- **Exact Parseval identity on `UnitAddTorus (Fin k)`**: the `2s`-th moment of
`vinogradovExpSum k (Finset.Icc 1 N)` over the unit torus equals `MeasureTheory.vinogradovCount`. -/
theorem vinogradovCount_eq_integral_vinogradovExpSum (s k N : ℕ) :
    (vinogradovCount s k N : ℝ) =
      ∫ z : UnitAddTorus (Fin k), ‖vinogradovExpSum k (Finset.Icc 1 N) z‖ ^ (2 * s) := by
  classical
  simp_rw [vinogradovExpSum_def]
  rw [bourgainDemeterIntegral_norm_pow_two_mul_mFourier_sum, vinogradovCount_def]
  congr 1
  refine Finset.card_bij
    (fun (p : (Fin s → Fin N) × (Fin s → Fin N)) _ ↦
      (fun i ↦ (p.1 i : ℕ) + 1, fun i ↦ (p.2 i : ℕ) + 1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Fintype.mem_piFinset, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨fun i ↦ ⟨Nat.succ_pos _, (p.1 i).2⟩, fun i ↦ ⟨Nat.succ_pos _, (p.2 i).2⟩⟩, ?_⟩
    funext j
    simp only [Finset.sum_apply]
    exact_mod_cast hp j
  · intro p _ q _ hpq
    ext i
    · have hi := congr_fun (congr_arg Prod.fst hpq) i
      exact Nat.succ.inj hi
    · have hi := congr_fun (congr_arg Prod.snd hpq) i
      exact Nat.succ.inj hi
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_Icc] at hq
    refine ⟨(fun i ↦ ⟨q.1 i - 1, by have := hq.1.1 i; omega⟩,
      fun i ↦ ⟨q.2 i - 1, by have := hq.1.2 i; omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      have hj := congr_fun hq.2 j
      simp only [Finset.sum_apply] at hj
      have hjN : ∑ i : Fin s, q.1 i ^ (j.1 + 1) = ∑ i : Fin s, q.2 i ^ (j.1 + 1) := by
        exact_mod_cast hj
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
        (hjN.trans (Finset.sum_congr rfl fun i _ ↦ ?_))
      · have := hq.1.1 i; simp only [Nat.sub_add_cancel this.1]
      · have := hq.1.2 i; simp only [Nat.sub_add_cancel this.1]
    · ext i
      · have := hq.1.1 i; dsimp; omega
      · have := hq.1.2 i; dsimp; omega

/-- Canonical moment-curve partition interval `[m / (4N), (m + 1) / (4N)]` at scale `(4N)⁻ᵏ`
assigned to an integer mode `m ≤ N`. -/
noncomputable def vinogradovIntervalOfMode (k N m : ℕ) : Set ℝ :=
  if h : 1 ≤ k ∧ 1 ≤ N ∧ m ≤ N then
    momentInterval k (((4 * N : ℕ) : ℝ) ^ k)⁻¹ ⟨m, by
      rw [momentCurveDecouplingScale_floor_inv_pow h.1 (by omega)]; omega⟩
  else ∅

/-- Definitional unfolding of `vinogradovIntervalOfMode`. -/
lemma vinogradovIntervalOfMode_def (k N m : ℕ) :
    vinogradovIntervalOfMode k N m =
      if h : 1 ≤ k ∧ 1 ≤ N ∧ m ≤ N then
        momentInterval k (((4 * N : ℕ) : ℝ) ^ k)⁻¹ ⟨m, by
          rw [momentCurveDecouplingScale_floor_inv_pow h.1 (by omega)]; omega⟩
      else ∅ := rfl

/-- For `N = 0`, `vinogradovIntervalOfMode k 0 m` evaluates to the empty set. -/
@[simp, grind =]
lemma vinogradovIntervalOfMode_zero_mid (k m : ℕ) :
    vinogradovIntervalOfMode k 0 m = ∅ := by
  simp [vinogradovIntervalOfMode_def]

/-- For `1 ≤ k`, `1 ≤ N`, and `m ≤ N`, `vinogradovIntervalOfMode k N m` belongs to the
canonical partition at scale `(4N)⁻ᵏ`. -/
lemma vinogradovIntervalOfMode_mem_partition {k N m : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) (hm : m ≤ N) :
    vinogradovIntervalOfMode k N m ∈ momentIntervalPartition k (((4 * N : ℕ) : ℝ) ^ k)⁻¹ := by
  rw [vinogradovIntervalOfMode_def,
    dite_eq_left_of_eq_true (eq_true (⟨hk, hN, hm⟩ : 1 ≤ k ∧ 1 ≤ N ∧ m ≤ N))]
  exact mem_momentIntervalPartition_iff.mpr ⟨_, rfl⟩

/-- On each parity class `{m ∈ [1, N] | m % 2 = ι}`, the map `m ↦ vinogradovIntervalOfMode k N m`
is injective because distinct modes have distance at least `2 / (4N)`. -/
lemma injOn_vinogradovIntervalOfMode_parity {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) (ι : Fin 2) :
    Set.InjOn (vinogradovIntervalOfMode k N)
      (((Finset.Icc 1 N).filter fun m ↦ m % 2 = ι.1 : Finset ℕ) : Set ℕ) := by
  intro m₁ hm₁ m₂ hm₂ heq
  have hm₁N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).2
  have hm₂N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let δ : ℝ := (((4 * N : ℕ) : ℝ) ^ k)⁻¹
  have hfl := momentCurveDecouplingScale_floor_inv_pow (k := k) (K := 4 * N) hk (by omega)
  have hδ1k : δ ^ (1 / (k : ℝ)) = (4 * (N : ℝ))⁻¹ := by
    dsimp [δ]
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast _ k,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    push_cast
    rfl
  rw [vinogradovIntervalOfMode_def, vinogradovIntervalOfMode_def,
    dite_eq_left_of_eq_true (eq_true (⟨hk, hN, hm₁N⟩ : 1 ≤ k ∧ 1 ≤ N ∧ m₁ ≤ N)),
    dite_eq_left_of_eq_true (eq_true (⟨hk, hN, hm₂N⟩ : 1 ≤ k ∧ 1 ≤ N ∧ m₂ ≤ N))] at heq
  have hmid1 : (m₁ : ℝ) * (4 * (N : ℝ))⁻¹ ∈
      Set.Icc ((m₂ : ℝ) * (4 * (N : ℝ))⁻¹) (((m₂ : ℝ) + 1) * (4 * (N : ℝ))⁻¹) := by
    have hm1_eq : momentInterval k δ ⟨m₁, by dsimp [δ]; rw [hfl]; omega⟩ =
        Set.Icc ((m₁ : ℝ) * (4 * (N : ℝ))⁻¹) (((m₁ : ℝ) + 1) * (4 * (N : ℝ))⁻¹) := by
      rw [momentInterval_def, hδ1k]
    have hm2_eq : momentInterval k δ ⟨m₂, by dsimp [δ]; rw [hfl]; omega⟩ =
        Set.Icc ((m₂ : ℝ) * (4 * (N : ℝ))⁻¹) (((m₂ : ℝ) + 1) * (4 * (N : ℝ))⁻¹) := by
      rw [momentInterval_def, hδ1k]
    rw [← hm2_eq, ← heq, hm1_eq]
    exact ⟨le_rfl, mul_le_mul_of_nonneg_right (by linarith) (by positivity)⟩
  have hl := mul_le_mul_of_nonneg_right hmid1.1 (by positivity : (0 : ℝ) ≤ 4 * (N : ℝ))
  have hr := mul_le_mul_of_nonneg_right hmid1.2 (by positivity : (0 : ℝ) ≤ 4 * (N : ℝ))
  rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one] at hl hr
  have hmod := (Finset.mem_filter.mp hm₁).2.trans (Finset.mem_filter.mp hm₂).2.symm
  have hle1 : m₂ ≤ m₁ := by exact_mod_cast hl
  have hle2 : m₁ ≤ m₂ + 1 := by exact_mod_cast hr
  omega

end ScaleAndSupport

/-! ### Section 2: Base Cases, Vinogradov Transfer, and Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- Unconditional zero-family moment-curve decoupling sanity bound. -/
theorem momentCurveDecoupling_zero_bound (k : ℕ) (δ p ε C : ℝ) :
    eLpNorm (∑ _I ∈ momentIntervalPartition k δ, (0 : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)))
      (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C * δ ^ (-ε)) *
        (∑ _I ∈ momentIntervalPartition k δ,
          eLpNorm (0 : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) (ENNReal.ofReal p) volume ^ 2) ^
            (1 / 2 : ℝ) := by
  simp

/-- Exact single-tube identity: when `fTube` vanishes outside a single interval
`I₀ ∈ momentIntervalPartition k δ`, the global `L^p` norm equals the `ℓ^2(L^p)` norm. -/
theorem momentCurveDecoupling_single_tube_eq {k : ℕ} {δ p : ℝ}
    {fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)} {I₀ : Set ℝ}
    (hI₀ : I₀ ∈ momentIntervalPartition k δ)
    (hsupp : ∀ I ∈ momentIntervalPartition k δ, I ≠ I₀ → fTube I = 0) :
    eLpNorm (∑ I ∈ momentIntervalPartition k δ, fTube I) (ENNReal.ofReal p) volume =
      (∑ I ∈ momentIntervalPartition k δ,
        eLpNorm (fTube I) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  rw [Finset.sum_eq_single I₀
      (fun I hI hne ↦ by rw [hsupp I hI hne]; rfl) (fun h ↦ absurd hI₀ h),
    Finset.sum_eq_single I₀
      (fun I hI hne ↦ by rw [hsupp I hI hne]; simp) (fun h ↦ absurd hI₀ h),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Unconditional single-tube moment-curve decoupling bound with constant `1`. -/
theorem momentCurveDecoupling_single_tube_bound {k : ℕ} {δ p : ℝ}
    {fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)} {I₀ : Set ℝ}
    (hI₀ : I₀ ∈ momentIntervalPartition k δ)
    (hsupp : ∀ I ∈ momentIntervalPartition k δ, I ≠ I₀ → fTube I = 0) :
    eLpNorm (∑ I ∈ momentIntervalPartition k δ, fTube I) (ENNReal.ofReal p) volume ≤
      (∑ I ∈ momentIntervalPartition k δ,
        eLpNorm (fTube I) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) :=
  (momentCurveDecoupling_single_tube_eq hI₀ hsupp).le

/-- Unconditional coarse-scale (`δ = 1`) moment-curve `ℓ^2` decoupling bound with constant `1`. -/
theorem momentCurveDecoupling_scale_one_bound {k : ℕ} {p : ℝ}
    (fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
    eLpNorm (∑ I ∈ momentIntervalPartition k 1, fTube I) (ENNReal.ofReal p) volume ≤
      (∑ I ∈ momentIntervalPartition k 1,
        eLpNorm (fTube I) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  rw [momentIntervalPartition_one, Finset.sum_singleton, Finset.sum_singleton,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma one_le_const_mul_rpow_of_momentCurve_bound {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    {p ε C : ℝ} (hp : 0 < p)
    (hbound : ∀ fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
      MomentCurveDecouplingSupported k (((K : ℝ) ^ k)⁻¹) fTube →
      eLpNorm (∑ I ∈ momentIntervalPartition k (((K : ℝ) ^ k)⁻¹), fTube I)
        (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * ((((K : ℝ) ^ k)⁻¹)) ^ (-ε)) *
          (∑ I ∈ momentIntervalPartition k (((K : ℝ) ^ k)⁻¹),
            eLpNorm (fTube I) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)) :
    1 ≤ C * ((((K : ℝ) ^ k)⁻¹)) ^ (-ε) := by
  classical
  let δ : ℝ := (((K : ℝ) ^ k)⁻¹)
  have hsc : MomentCurveDecouplingScale k δ := momentCurveDecouplingScale_inv_pow hk hK
  have hfl : Nat.floor (δ ^ (-(1 / (k : ℝ)))) = K :=
    momentCurveDecouplingScale_floor_inv_pow hk hK
  let m₀ : Fin (Nat.floor (δ ^ (-(1 / (k : ℝ))))) := ⟨0, by rw [hfl]; omega⟩
  let I₀ : Set ℝ := momentInterval k δ m₀
  have hI₀_mem : I₀ ∈ momentIntervalPartition k δ :=
    mem_momentIntervalPartition_iff.mpr ⟨m₀, rfl⟩
  have hI₀_eq : I₀ = Set.Icc (0 : ℝ) (δ ^ (1 / (k : ℝ))) := by
    rw [show I₀ = momentInterval k δ m₀ from rfl, momentInterval_def]
    simp [m₀]
  have hδ1k_le : δ ^ (1 / (k : ℝ)) ≤ 1 := Real.rpow_le_one hsc.pos.le hsc.le_one (by positivity)
  let tMid : ℝ := (0 + δ ^ (1 / (k : ℝ))) / 2
  obtain ⟨Φ, hΦ⟩ := bourgainDemeterExistsFreqEnvelope k (by positivity : (0 : ℝ) < 1 / 2 ^ (k + 1))
  let W := bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff hsc.pos
    (EuclideanSpace.momentCurve k tMid)
  let fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := fun I ↦ if I = I₀ then W else 0
  have hsupp : MomentCurveDecouplingSupported k δ fTube := fun I _ ↦ by
    dsimp only [fTube]
    split_ifs with hI
    · subst hI
      rw [hI₀_eq]
      refine (bourgainDemeterWavePacket_tsupport_fourier_subset hΦ.hasCompactSupport hΦ.contDiff
        hΦ.tsupport_subset_ball hsc.pos _).trans ?_
      rw [mul_one_div]
      exact bourgainDemeterBall_subset_momentCurveFrenetTube hsc.pos hsc.le_one
        (a := 0) (b := δ ^ (1 / (k : ℝ))) (s := tMid) (by positivity)
        ⟨by positivity, by linarith⟩
        (by rw [sub_self, abs_zero]; positivity)
    · rw [tsupport_fourier_zero]
      exact Set.empty_subset _
  have hdec := hbound fTube hsupp
  rw [momentCurveDecoupling_single_tube_eq hI₀_mem (fun I _ hne ↦ by simp [fTube, hne]),
    Finset.sum_eq_single I₀ (fun I _ hne ↦ by simp [fTube, hne]) (fun h ↦ absurd hI₀_mem h),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hdec
  simp only [fTube, ↓reduceIte] at hdec
  have hW_ne0 : eLpNorm (W : EuclideanSpace ℝ (Fin k) → ℂ) (ENNReal.ofReal p) volume ≠ 0 :=
    eLpNorm_wavePacket_ne_zero hp hΦ hsc.pos _
  have hW_top : eLpNorm (W : EuclideanSpace ℝ (Fin k) → ℂ) (ENNReal.ofReal p) volume ≠ ⊤ :=
    (W.memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top.ne
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C * δ ^ (-ε)) := by
    have hmul := mul_le_mul_right hdec (eLpNorm (W : EuclideanSpace ℝ (Fin k) → ℂ)
      (ENNReal.ofReal p) volume)⁻¹
    rwa [ENNReal.inv_mul_cancel hW_ne0 hW_top, mul_left_comm,
      ENNReal.inv_mul_cancel hW_ne0 hW_top, mul_one] at hmul
  by_contra! hlt
  have hlt' : ENNReal.ofReal (C * δ ^ (-ε)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt
  exact hlt'.not_ge h1

/-- **Constant sharpness**: no sub-unit constant `C < 1` can satisfy the moment-curve `ℓ^2 L^p`
decoupling inequality uniformly at coarse scale `δ = 1` for any `k ≥ 1`, `p > 0`. -/
theorem not_momentCurveDecoupling_sub_unit {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    {ε C : ℝ} (hC : C < 1) :
    ¬ ∀ δ : ℝ, MomentCurveDecouplingScale k δ →
      ∀ fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
        MomentCurveDecouplingSupported k δ fTube →
        eLpNorm (∑ I ∈ momentIntervalPartition k δ, fTube I) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * δ ^ (-ε)) *
            (∑ I ∈ momentIntervalPartition k δ,
              eLpNorm (fTube I) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  intro hall
  have h1 := one_le_const_mul_rpow_of_momentCurve_bound hk le_rfl hp
    (hall (((1 : ℕ) : ℝ) ^ k)⁻¹ (momentCurveDecouplingScale_inv_pow hk le_rfl))
  simp only [Nat.cast_one, one_pow, inv_one, Real.one_rpow, mul_one] at h1
  linarith

/-- **`δ^{-ε}` loss sharpness**: for every `k ≥ 1`, `p > 0`, and `ε < 0`, no constant `C`
satisfies the uniform moment-curve decoupling bound with factor `C * δ ^ (-ε)` across all
admissible scales `δ`. -/
theorem not_momentCurveDecoupling_neg_eps {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    {ε : ℝ} (hε : ε < 0) :
    ¬ ∃ C : ℝ, ∀ δ : ℝ, MomentCurveDecouplingScale k δ →
      ∀ fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
        MomentCurveDecouplingSupported k δ fTube →
        eLpNorm (∑ I ∈ momentIntervalPartition k δ, fTube I) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * δ ^ (-ε)) *
            (∑ I ∈ momentIntervalPartition k δ,
              eLpNorm (fTube I) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  rintro ⟨C, hC⟩
  have hη : 0 < -(k : ℝ) * ε := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    nlinarith
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (max C 1 ^ ((-(k : ℝ) * ε)⁻¹)))
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
    exact_mod_cast h1.le
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have h1 := one_le_const_mul_rpow_of_momentCurve_bound hk hK1 hp
    (hC (((K : ℝ) ^ k)⁻¹) (momentCurveDecouplingScale_inv_pow hk hK1))
  have hrpow : ((((K : ℝ) ^ k)⁻¹)) ^ (-ε) = (K : ℝ) ^ ((k : ℝ) * ε) := by
    rw [Real.inv_rpow (pow_nonneg hK_pos.le k), Real.rpow_neg (pow_nonneg hK_pos.le k), inv_inv,
      ← Real.rpow_natCast (K : ℝ) k, ← Real.rpow_mul hK_pos.le]
  rw [hrpow] at h1
  have hC_ge : (K : ℝ) ^ (-(k : ℝ) * ε) ≤ C := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hK_pos.le (-(k : ℝ) * ε))
    rw [one_mul, mul_assoc, ← Real.rpow_add hK_pos,
      show (k : ℝ) * ε + -(k : ℝ) * ε = 0 by ring, Real.rpow_zero, mul_one] at hmul
    exact hmul
  have hC1 : (0 : ℝ) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlt : max C 1 ^ ((-(k : ℝ) * ε)⁻¹) < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hC1.le _) hlt hη
  rw [← Real.rpow_mul hC1.le, inv_mul_cancel₀ hη.ne', Real.rpow_one] at hpow
  linarith [le_max_left C 1]

private lemma eLpNorm_toReal_le_of_momentCurve_bound {k : ℕ} {δ p ε C : ℝ} (hC : 0 ≤ C)
    (hδ : 0 < δ) {fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)}
    (hbound : eLpNorm (∑ I ∈ momentIntervalPartition k δ, fTube I) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C * δ ^ (-ε)) *
        (∑ I ∈ momentIntervalPartition k δ,
          eLpNorm (fTube I) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)) :
    (eLpNorm ((∑ I ∈ momentIntervalPartition k δ, fTube I : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
        EuclideanSpace ℝ (Fin k) → ℂ) (ENNReal.ofReal p) volume).toReal ≤
      C * δ ^ (-ε) *
        (∑ I ∈ momentIntervalPartition k δ,
          (eLpNorm (fTube I : EuclideanSpace ℝ (Fin k) → ℂ) (ENNReal.ofReal p) volume).toReal ^ 2) ^
          (1 / 2 : ℝ) := by
  have hfin : ∀ I ∈ momentIntervalPartition k δ,
      eLpNorm (fTube I : EuclideanSpace ℝ (Fin k) → ℂ) (ENNReal.ofReal p) volume ^ 2 ≠ ⊤ :=
    fun I _ ↦ ENNReal.pow_ne_top ((fTube I).memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top.ne
  have hsum_top : (∑ I ∈ momentIntervalPartition k δ,
      eLpNorm (fTube I : EuclideanSpace ℝ (Fin k) → ℂ) (ENNReal.ofReal p) volume ^ 2) ^
        (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.sum_ne_top.mpr hfin)
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_top) hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC (Real.rpow_nonneg hδ.le _)),
    ← ENNReal.toReal_rpow, ENNReal.toReal_sum hfin] at htoReal
  have hsum_fn : ((∑ I ∈ momentIntervalPartition k δ, fTube I :
        𝓢(EuclideanSpace ℝ (Fin k), ℂ)) : EuclideanSpace ℝ (Fin k) → ℂ) =
      ∑ I ∈ momentIntervalPartition k δ, (fTube I : EuclideanSpace ℝ (Fin k) → ℂ) := by
    ext x; simp
  rw [hsum_fn]
  simpa only [ENNReal.toReal_pow] using htoReal

private lemma vinogradovParity_supported {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) (ι : Fin 2)
    {Ψ : EuclideanSpace ℝ (Fin k) → ℂ} (hΨ : BourgainDemeterIsFreqEnvelope k (1 / 2 ^ (k + 1)) Ψ) :
    let δ : ℝ := (((4 * N : ℕ) : ℝ) ^ k)⁻¹
    let hsc : MomentCurveDecouplingScale k δ := momentCurveDecouplingScale_inv_pow hk (by omega)
    let S := (Finset.Icc 1 N).filter fun m ↦ m % 2 = ι.1
    let hMode : ℕ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := fun m ↦ bourgainDemeterWavePacket
      hΨ.hasCompactSupport hΨ.contDiff hsc.pos
      (EuclideanSpace.momentCurve k ((m : ℝ) / (4 * (N : ℝ))))
    MomentCurveDecouplingSupported k δ
      (bourgainDemeterPartitionExtend S (vinogradovIntervalOfMode k N) hMode) := by
  intro δ hsc S hMode I _
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ1k : δ ^ (1 / (k : ℝ)) = (4 * (N : ℝ))⁻¹ := by
    dsimp [δ]
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast _ k,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    push_cast
    rfl
  rcases bourgainDemeterPartitionExtend_eq_or_zero S (vinogradovIntervalOfMode k N) hMode I with
    ⟨⟨⟨m, hm⟩, rfl⟩, heq⟩ | h0
  · rw [heq]
    refine (bourgainDemeterWavePacket_tsupport_fourier_subset hΨ.hasCompactSupport hΨ.contDiff
      hΨ.tsupport_subset_ball hsc.pos _).trans ?_
    dsimp only
    rw [vinogradovIntervalOfMode_def,
      dite_eq_left_of_eq_true (eq_true (⟨hk, hN,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2⟩ : 1 ≤ k ∧ 1 ≤ N ∧ m ≤ N)),
      mul_one_div, momentInterval_def]
    refine bourgainDemeterBall_subset_momentCurveFrenetTube hsc.pos hsc.le_one
      (a := (m : ℝ) * δ ^ (1 / (k : ℝ))) (b := ((m : ℝ) + 1) * δ ^ (1 / (k : ℝ)))
      (s := (m : ℝ) / (4 * (N : ℝ)))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) ?_ ?_
    · rw [hδ1k]
      have hmN : (m : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity), ← add_mul, ← div_eq_mul_inv,
        div_le_iff₀ (by positivity)]
      linarith
    · rw [hδ1k, div_eq_mul_inv,
        (by ring : (m : ℝ) * (4 * (N : ℝ))⁻¹ -
          ((m : ℝ) * (4 * (N : ℝ))⁻¹ + ((m : ℝ) + 1) * (4 * (N : ℝ))⁻¹) / 2 =
            -((4 * (N : ℝ))⁻¹ / 2)),
        abs_neg, abs_of_nonneg (by positivity)]
  · rw [h0, tsupport_fourier_zero]
    exact Set.empty_subset _

private lemma vinogradovParity_box_le {k s N : ℕ} (hk : 1 ≤ k) (hs₁ : 1 ≤ s) (hN : 1 ≤ N)
    (S : Finset ℕ) {Ψ : EuclideanSpace ℝ (Fin k) → ℂ}
    (hΨ : BourgainDemeterIsFreqEnvelope k (1 / 2 ^ (k + 1)) Ψ) :
    let δ : ℝ := (((4 * N : ℕ) : ℝ) ^ k)⁻¹
    let hsc : MomentCurveDecouplingScale k δ := momentCurveDecouplingScale_inv_pow hk (by omega)
    let H : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := ∑ m ∈ S, bourgainDemeterWavePacket
      hΨ.hasCompactSupport hΨ.contDiff hsc.pos
      (EuclideanSpace.momentCurve k ((m : ℝ) / (4 * (N : ℝ))))
    (∫ x in {x : EuclideanSpace ℝ (Fin k) |
          ∀ j, x j ∈ Set.Icc (0 : ℝ) (((4 * N : ℕ) : ℝ) ^ k)},
        ‖vinogradovExpSum k S (toUnitAddTorus (WithLp.toLp 2 fun j : Fin k ↦
          x j / (((4 * N : ℕ) : ℝ) ^ (j.1 + 1))))‖ ^ (2 * s)) ≤
      (eLpNorm (H : EuclideanSpace ℝ (Fin k) → ℂ) (ENNReal.ofReal ((2 * s : ℕ) : ℝ))
        volume).toReal ^ (2 * s) := by
  intro δ hsc H
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine bourgainDemeterBoxIntegral_le_eLpNorm_pow (by omega) (fun _ ↦ by positivity) H
    fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ (2 * s)
  have hδx : δ • x ∈ unitFreqCube k := fun j ↦ by
    have hxj := hx j
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have hpos : (0 : ℝ) < (((4 * N : ℕ) : ℝ) ^ k) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hxj.2 hsc.pos.le
    dsimp only [δ] at hmul
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    exact ⟨by linarith [mul_nonneg hsc.pos.le hxj.1], hmul⟩
  have hHx : H x = vinogradovExpSum k S (toUnitAddTorus (WithLp.toLp 2 fun j : Fin k ↦
      x j / (((4 * N : ℕ) : ℝ) ^ (j.1 + 1)))) * 𝓕⁻ Ψ (δ • x) := by
    dsimp only [H]
    rw [vinogradovExpSum_def, sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [bourgainDemeterWavePacket_apply]
    congr 1
    have hneg := mFourier_neg_toUnitAddTorus (-(fun j : Fin k ↦ ((m ^ (j.1 + 1) : ℕ) : ℤ)))
      (WithLp.toLp 2 fun j : Fin k ↦ x j / (((4 * N : ℕ) : ℝ) ^ (j.1 + 1)))
    rw [neg_neg, intModeToEuclid_neg, inner_neg_left, Complex.ofReal_neg] at hneg
    rw [hneg]
    congr 1
    have hinner : inner ℝ (EuclideanSpace.momentCurve k ((m : ℝ) / (4 * (N : ℝ)))) x =
        inner ℝ (intModeToEuclid (fun j : Fin k ↦ ((m ^ (j.1 + 1) : ℕ) : ℤ)))
          (WithLp.toLp 2 fun j : Fin k ↦ x j / (((4 * N : ℕ) : ℝ) ^ (j.1 + 1))) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [EuclideanSpace.momentCurve_apply, intModeToEuclid_apply, div_pow,
        Int.cast_natCast]
      push_cast
      ring
    rw [hinner]
    push_cast
    ring
  rw [hHx, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (hΨ.one_le_norm_fourierInv _ hδx)

private lemma vinogradovParityBoxIntegral_le_of_decoupling_bound {k s : ℕ} (hk : 1 ≤ k)
    (hs₁ : 1 ≤ s) {ε C : ℝ} (hε : 0 < ε) (hC_pos : 0 < C)
    (hC : ∀ δ : ℝ, MomentCurveDecouplingScale k δ →
      ∀ fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
        MomentCurveDecouplingSupported k δ fTube →
        eLpNorm (∑ I ∈ momentIntervalPartition k δ, fTube I)
          (ENNReal.ofReal ((2 * s : ℕ) : ℝ)) volume ≤
          ENNReal.ofReal (C * δ ^ (-(ε / (((2 * s : ℕ) : ℝ) * k)))) *
            (∑ I ∈ momentIntervalPartition k δ,
              eLpNorm (fTube I) (ENNReal.ofReal ((2 * s : ℕ) : ℝ)) volume ^ 2) ^ (1 / 2 : ℝ))
    (ι : Fin 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 1 ≤ N →
      (∫ x in {x : EuclideanSpace ℝ (Fin k) |
          ∀ j, x j ∈ Set.Icc (0 : ℝ) (((4 * N : ℕ) : ℝ) ^ k)},
        ‖vinogradovExpSum k ((Finset.Icc 1 N).filter fun m ↦ m % 2 = ι.1)
          (toUnitAddTorus (WithLp.toLp 2 fun j : Fin k ↦
            x j / (((4 * N : ℕ) : ℝ) ^ (j.1 + 1))))‖ ^ (2 * s)) ≤
        B * ((((4 * N : ℕ) : ℝ) ^ k)⁻¹) ^ (-ε / (k : ℝ)) *
          (((4 * N : ℕ) : ℝ) ^ k) ^ k * (N : ℝ) ^ s := by
  have hs_pos : (0 : ℝ) < ((2 * s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact : Fact (1 ≤ ENNReal.ofReal ((2 * s : ℕ) : ℝ)) :=
    ⟨ENNReal.one_le_ofReal.mpr (by exact_mod_cast (show 1 ≤ 2 * s by omega))⟩
  obtain ⟨Ψ, hΨ⟩ := bourgainDemeterExistsFreqEnvelope k (by positivity : (0 : ℝ) < 1 / 2 ^ (k + 1))
  let P_norm := ‖(bourgainDemeterWavePacket hΨ.hasCompactSupport hΨ.contDiff zero_lt_one 0).toLp
    (ENNReal.ofReal ((2 * s : ℕ) : ℝ)) volume‖
  refine ⟨(C * (P_norm + 1)) ^ (2 * s),
    by have : 0 ≤ P_norm := norm_nonneg _; positivity, fun N hN ↦ ?_⟩
  let δ : ℝ := (((4 * N : ℕ) : ℝ) ^ k)⁻¹
  have hsc : MomentCurveDecouplingScale k δ :=
    momentCurveDecouplingScale_inv_pow hk (by omega)
  let S := (Finset.Icc 1 N).filter fun m ↦ m % 2 = ι.1
  let hMode : ℕ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := fun m ↦ bourgainDemeterWavePacket
    hΨ.hasCompactSupport hΨ.contDiff hsc.pos
    (EuclideanSpace.momentCurve k ((m : ℝ) / (4 * (N : ℝ))))
  let fTube := bourgainDemeterPartitionExtend S (vinogradovIntervalOfMode k N) hMode
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmem : ∀ m ∈ S, vinogradovIntervalOfMode k N m ∈ momentIntervalPartition k δ := fun m hm ↦
    vinogradovIntervalOfMode_mem_partition hk hN (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  have hinj : Set.InjOn (vinogradovIntervalOfMode k N) S :=
    injOn_vinogradovIntervalOfMode_parity hk hN ι
  have hsupp : MomentCurveDecouplingSupported k δ fTube :=
    vinogradovParity_supported hk hN ι hΨ
  let H : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := ∑ m ∈ S, hMode m
  have hbox_le := vinogradovParity_box_le hk hs₁ hN S hΨ
  have hdec_bd := eLpNorm_toReal_le_of_momentCurve_bound hC_pos.le hsc.pos (hC δ hsc fTube hsupp)
  rw [bourgainDemeterPartitionExtend_sum_eq hinj hmem hMode] at hdec_bd
  have hconv : ∀ g : 𝓢(EuclideanSpace ℝ (Fin k), ℂ), (eLpNorm (g : EuclideanSpace ℝ (Fin k) → ℂ)
      (ENNReal.ofReal ((2 * s : ℕ) : ℝ)) volume).toReal =
        ‖g.toLp (ENNReal.ofReal ((2 * s : ℕ) : ℝ)) volume‖ :=
    fun g ↦ (Lp.norm_toLp g (g.memLp (ENNReal.ofReal ((2 * s : ℕ) : ℝ)) volume)).symm
  have hl2 : ∑ I ∈ momentIntervalPartition k δ, (eLpNorm (fTube I : EuclideanSpace ℝ (Fin k) → ℂ)
      (ENNReal.ofReal ((2 * s : ℕ) : ℝ)) volume).toReal ^ 2 =
        (δ ^ (-(k : ℝ) / ((2 * s : ℕ) : ℝ)) * P_norm) ^ 2 * (S.card : ℝ) := by
    simp_rw [hconv]
    rw [bourgainDemeterPartitionExtend_sum_norm_sq volume
      (ENNReal.ofReal ((2 * s : ℕ) : ℝ)) hinj hmem hMode]
    dsimp only [hMode]
    simp_rw [fun m ↦ bourgainDemeterWavePacket_norm_toLp hΨ.hasCompactSupport
      hΨ.contDiff hsc.pos (EuclideanSpace.momentCurve k ((m : ℝ) / (4 * (N : ℝ)))) hs_pos]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard_le : (S.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  have hsqrt_le : (∑ I ∈ momentIntervalPartition k δ, (eLpNorm
      (fTube I : EuclideanSpace ℝ (Fin k) → ℂ) (ENNReal.ofReal ((2 * s : ℕ) : ℝ))
      volume).toReal ^ 2) ^ (1 / 2 : ℝ) ≤
        δ ^ (-(k : ℝ) / ((2 * s : ℕ) : ℝ)) * (P_norm + 1) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hl2, Real.mul_rpow (sq_nonneg _) (Nat.cast_nonneg _), ← Real.rpow_natCast (_ * P_norm) 2,
      ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hsc.pos.le _) (norm_nonneg _)),
      (by norm_num : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1), Real.rpow_one]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (by positivity))
      (by positivity) (by have : 0 ≤ P_norm := norm_nonneg _; positivity)
  have hH_le : (eLpNorm (H : EuclideanSpace ℝ (Fin k) → ℂ) (ENNReal.ofReal ((2 * s : ℕ) : ℝ))
      volume).toReal ≤ C * (P_norm + 1) * δ ^ (-ε / (((2 * s : ℕ) : ℝ) * (k : ℝ))) *
        δ ^ (-(k : ℝ) / ((2 * s : ℕ) : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    refine hdec_bd.trans ?_
    rw [neg_div]
    exact (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans_eq (by ring)
  refine hbox_le.trans ((pow_le_pow_left₀ ENNReal.toReal_nonneg hH_le (2 * s)).trans_eq ?_)
  rw [mul_pow, mul_pow, mul_pow]
  have hp1 : (δ ^ (-ε / (((2 * s : ℕ) : ℝ) * (k : ℝ)))) ^ (2 * s) = δ ^ (-ε / (k : ℝ)) := by
    rw [← Real.rpow_natCast _ (2 * s), ← Real.rpow_mul hsc.pos.le]
    congr 1
    field_simp [hs_pos.ne']
  have hp2' : (δ ^ (-(k : ℝ) / ((2 * s : ℕ) : ℝ))) ^ (2 * s) = (((4 * N : ℕ) : ℝ) ^ k) ^ k := by
    rw [← Real.rpow_natCast _ (2 * s), ← Real.rpow_mul hsc.pos.le,
      show -(k : ℝ) / ((2 * s : ℕ) : ℝ) * ((2 * s : ℕ) : ℝ) = -(k : ℝ) by
        field_simp [hs_pos.ne'],
      Real.rpow_neg hsc.pos.le, Real.rpow_natCast]
    dsimp [δ]
    rw [inv_pow, inv_inv]
  have hp3 : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * s) = (N : ℝ) ^ s := by
    rw [← Real.rpow_natCast _ (2 * s), ← Real.rpow_mul hN0.le,
      (show (1 / 2 : ℝ) * ((2 * s : ℕ) : ℝ) = (s : ℝ) by push_cast; ring), Real.rpow_natCast]
  rw [hp1, hp2', hp3]

private lemma vinogradovCount_subcritical_of_parity_boxes {k s : ℕ} (hk : 1 ≤ k) {ε B₀ B₁ : ℝ}
    (hB₀_pos : 0 < B₀) (hB₁_pos : 0 < B₁)
    (hB₀ : ∀ N : ℕ, 1 ≤ N → (∫ x in {x : EuclideanSpace ℝ (Fin k) |
          ∀ j, x j ∈ Set.Icc (0 : ℝ) (((4 * N : ℕ) : ℝ) ^ k)},
        ‖vinogradovExpSum k ((Finset.Icc 1 N).filter fun m ↦ m % 2 = 0)
          (toUnitAddTorus (WithLp.toLp 2 fun j : Fin k ↦
            x j / (((4 * N : ℕ) : ℝ) ^ (j.1 + 1))))‖ ^ (2 * s)) ≤
      B₀ * ((((4 * N : ℕ) : ℝ) ^ k)⁻¹) ^ (-ε / (k : ℝ)) *
        (((4 * N : ℕ) : ℝ) ^ k) ^ k * (N : ℝ) ^ s)
    (hB₁ : ∀ N : ℕ, 1 ≤ N → (∫ x in {x : EuclideanSpace ℝ (Fin k) |
          ∀ j, x j ∈ Set.Icc (0 : ℝ) (((4 * N : ℕ) : ℝ) ^ k)},
        ‖vinogradovExpSum k ((Finset.Icc 1 N).filter fun m ↦ m % 2 = 1)
          (toUnitAddTorus (WithLp.toLp 2 fun j : Fin k ↦
            x j / (((4 * N : ℕ) : ℝ) ^ (j.1 + 1))))‖ ^ (2 * s)) ≤
      B₁ * ((((4 * N : ℕ) : ℝ) ^ k)⁻¹) ^ (-ε / (k : ℝ)) *
        (((4 * N : ℕ) : ℝ) ^ k) ^ k * (N : ℝ) ^ s) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 1 ≤ N →
      (vinogradovCount s k N : ℝ) ≤ B * (N : ℝ) ^ ε * (N : ℝ) ^ s := by
  let C₀ : ℝ := (2 : ℝ) ^ (2 * s) * (4 : ℝ) ^ ε * (B₀ + B₁)
  refine ⟨C₀, by positivity, fun N hN ↦ ?_⟩
  let S0 := (Finset.Icc 1 N).filter fun m ↦ m % 2 = 0
  let S1 := (Finset.Icc 1 N).filter fun m ↦ m % 2 = 1
  have hsplit : ∀ z : UnitAddTorus (Fin k), vinogradovExpSum k (Finset.Icc 1 N) z =
      vinogradovExpSum k S0 z + vinogradovExpSum k S1 z := fun z ↦ by
    simp only [vinogradovExpSum_def, S0, S1]
    have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun m _ h0 h1 ↦ by omega
    have hunion : S0 ∪ S1 = Finset.Icc 1 N := by
      ext m
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]
    rw [← Finset.sum_union hdisj, hunion]
  have hpt_le : ∀ z : UnitAddTorus (Fin k), ‖vinogradovExpSum k (Finset.Icc 1 N) z‖ ^ (2 * s) ≤
      (2 : ℝ) ^ (2 * s) * (‖vinogradovExpSum k S0 z‖ ^ (2 * s) +
        ‖vinogradovExpSum k S1 z‖ ^ (2 * s)) := fun z ↦ by
    rw [hsplit z]
    have hmax : ‖vinogradovExpSum k S0 z + vinogradovExpSum k S1 z‖ ≤
        2 * max ‖vinogradovExpSum k S0 z‖ ‖vinogradovExpSum k S1 z‖ := by
      linarith [norm_add_le (vinogradovExpSum k S0 z) (vinogradovExpSum k S1 z),
        le_max_left ‖vinogradovExpSum k S0 z‖ ‖vinogradovExpSum k S1 z‖,
        le_max_right ‖vinogradovExpSum k S0 z‖ ‖vinogradovExpSum k S1 z‖]
    refine (pow_le_pow_left₀ (norm_nonneg _) hmax (2 * s)).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases max_choice ‖vinogradovExpSum k S0 z‖ ‖vinogradovExpSum k S1 z‖ with hm | hm <;> rw [hm]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  have hint_par : ∀ ι : Fin 2, ∫ z : UnitAddTorus (Fin k),
      ‖vinogradovExpSum k ((Finset.Icc 1 N).filter fun m ↦ m % 2 = ι.1) z‖ ^ (2 * s) ≤
        (if ι = 0 then B₀ else B₁) * (4 : ℝ) ^ ε * (N : ℝ) ^ ε * (N : ℝ) ^ s := fun ι ↦ by
    let Sι := (Finset.Icc 1 N).filter fun m ↦ m % 2 = ι.1
    let L : Fin k → ℝ := fun j ↦ (((4 * N : ℕ) : ℝ) ^ (j.1 + 1))
    let M : Fin k → ℕ := fun j ↦ (4 * N) ^ (k - (j.1 + 1))
    have hL : ∀ j, 0 < L j := fun _ ↦ by dsimp [L]; positivity
    have hML : ∀ j : Fin k, (M j : ℝ) * L j = (((4 * N : ℕ) : ℝ) ^ k) := fun j ↦ by
      dsimp [M, L]
      push_cast
      rw [← pow_add]
      congr 1
      have := j.2
      omega
    have htile := bourgainDemeterIntegral_euclidBox_toUnitAddTorus hL M
      (G := fun z ↦ ‖vinogradovExpSum k Sι z‖ ^ (2 * s))
      ((continuous_vinogradovExpSum k Sι).norm.pow (2 * s)).aestronglyMeasurable
    simp_rw [hML] at htile
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at htile
    have hpar_bd : (∫ x in {x : EuclideanSpace ℝ (Fin k) |
          ∀ j, x j ∈ Set.Icc (0 : ℝ) (((4 * N : ℕ) : ℝ) ^ k)},
        ‖vinogradovExpSum k Sι (toUnitAddTorus (WithLp.toLp 2 fun j : Fin k ↦ x j / L j))‖ ^
          (2 * s)) ≤ (if ι = 0 then B₀ else B₁) *
          ((((4 * N : ℕ) : ℝ) ^ k)⁻¹) ^ (-ε / (k : ℝ)) * (((4 * N : ℕ) : ℝ) ^ k) ^ k *
            (N : ℝ) ^ s := by
      fin_cases ι
      · simpa only [Fin.zero_eta, Fin.val_zero, ↓reduceIte] using hB₀ N hN
      · simpa only [Fin.mk_one, Fin.val_one, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte] using
          hB₁ N hN
    rw [htile] at hpar_bd
    have hpos_jac : (0 : ℝ) < (((4 * N : ℕ) : ℝ) ^ k) ^ k := by positivity
    have hdiv := mul_le_mul_of_nonneg_left hpar_bd (le_of_lt (inv_pos.mpr hpos_jac))
    rw [← mul_assoc, inv_mul_cancel₀ hpos_jac.ne', one_mul] at hdiv
    refine hdiv.trans_eq ?_
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hscale : ((((4 * N : ℕ) : ℝ) ^ k)⁻¹) ^ (-ε / (k : ℝ)) = (4 : ℝ) ^ ε * (N : ℝ) ^ ε := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity),
        show (k : ℝ) * (-ε / (k : ℝ)) = -ε by field_simp [hk0], Real.rpow_neg (by positivity),
        inv_inv]
      push_cast
      exact Real.mul_rpow (by positivity) (by positivity)
    rw [hscale]
    field_simp [hpos_jac.ne']
  have hint_S : ∀ S : Finset ℕ,
      Integrable (fun z : UnitAddTorus (Fin k) ↦ ‖vinogradovExpSum k S z‖ ^ (2 * s)) volume :=
    fun S ↦ ((continuous_vinogradovExpSum k S).norm.pow (2 * s)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [vinogradovCount_eq_integral_vinogradovExpSum]
  refine (integral_mono (hint_S _) (((hint_S S0).add (hint_S S1)).const_mul _) hpt_le).trans ?_
  rw [integral_const_mul]
  dsimp only [Pi.add_apply]
  rw [integral_add (hint_S S0) (hint_S S1)]
  have hb0 := hint_par 0
  have hb1 := hint_par 1
  simp only [Fin.val_zero, ↓reduceIte] at hb0
  simp only [Fin.val_one, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte] at hb1
  exact (mul_le_mul_of_nonneg_left (add_le_add hb0 hb1)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * s))).trans_eq (by dsimp [C₀]; ring)

/-- **Critical exponent sharpness**: for every `k ≥ 1` and every supercritical even exponent
`p = 2 * s > k * (k + 1)` (i.e., `vinogradovCritical k < s`), subpolynomial `δ ^ (-ε)`
moment-curve `ℓ^2 L^{2s}` decoupling fails. -/
theorem not_momentCurveDecoupling_supercritical_even {k s : ℕ} (hk : 1 ≤ k)
    (hs : vinogradovCritical k < s) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, MomentCurveDecouplingScale k δ →
      ∀ fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
        MomentCurveDecouplingSupported k δ fTube →
        eLpNorm (∑ I ∈ momentIntervalPartition k δ, fTube I)
          (ENNReal.ofReal ((2 * s : ℕ) : ℝ)) volume ≤
          ENNReal.ofReal (C * δ ^ (-ε)) *
            (∑ I ∈ momentIntervalPartition k δ,
              eLpNorm (fTube I) (ENNReal.ofReal ((2 * s : ℕ) : ℝ)) volume ^ 2) ^ (1 / 2 : ℝ) := by
  intro hall
  refine not_vinogradovCount_le_subcritical_only hs fun ε hε ↦ ?_
  have hs₁ : 1 ≤ s := by omega
  have hε' : 0 < ε / (((2 * s : ℕ) : ℝ) * k) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hs_pos : (0 : ℝ) < ((2 * s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  obtain ⟨C, hC_pos, hC⟩ := hall (ε / (((2 * s : ℕ) : ℝ) * k)) hε'
  obtain ⟨B₀, hB₀_pos, hB₀⟩ :=
    vinogradovParityBoxIntegral_le_of_decoupling_bound hk hs₁ hε hC_pos hC 0
  obtain ⟨B₁, hB₁_pos, hB₁⟩ :=
    vinogradovParityBoxIntegral_le_of_decoupling_bound hk hs₁ hε hC_pos hC 1
  obtain ⟨B, _, hB⟩ :=
    vinogradovCount_subcritical_of_parity_boxes hk hB₀_pos hB₁_pos hB₀ hB₁
  refine ⟨B, fun N hN ↦ ?_⟩
  rw [Real.rpow_natCast]
  exact hB N hN

end BaseCasesAndSharpness

/-! ### Section 3: Bourgain–Demeter–Guth Theorem and Standard Corollaries -/

section BourgainDemeterGuthMomentCurve

/-- **Bourgain–Demeter–Guth `ℓ^2` Moment-Curve Decoupling Theorem (2016).** For every integer
`k ≥ 2`, every exponent `2 ≤ p ≤ k(k + 1)`, and every `ε > 0`, there exists a constant `C > 0`
such that for every admissible scale `δ ∈ (0, 1]` with `δ ^ (-1 / k) ∈ ℕ` and every Schwartz
family `{f_I}_{I ∈ I_δ}` with `tsupport (𝓕 (f_I)) ⊆ momentCurveFrenetTube k δ I`,
`‖∑_I f_I‖_{L^p(ℝ^k)} ≤ C δ^{-ε} (∑_I ‖f_I‖_{L^p(ℝ^k)}^2)^{1/2}`.

Reference: J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's
mean value theorem for degrees higher than three*, Ann. of Math. 184 (2016), no. 2, 633–682,
Theorem 1.1. -/
theorem bourgainDemeterGuth_momentCurve_decoupling {k : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hp₂ : 2 ≤ p) (hpk : p ≤ (k * (k + 1) : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, MomentCurveDecouplingScale k δ →
      ∀ fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
        MomentCurveDecouplingSupported k δ fTube →
        eLpNorm (∑ I ∈ momentIntervalPartition k δ, fTube I) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * δ ^ (-ε)) *
            (∑ I ∈ momentIntervalPartition k δ,
              eLpNorm (fTube I) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := momentCurve_decoupling_core hk hp₂ hpk hε
  refine ⟨C, hC_pos, fun δ hδ fTube hsupp ↦ hC δ hδ.pos hδ.le_one fTube fun I hI ↦ ?_⟩
  simpa only [← SchwartzMap.fourier_coe] using hsupp I hI

/-- **Critical-exponent moment-curve decoupling (`p = k(k + 1)`)**: specialization of
`bourgainDemeterGuth_momentCurve_decoupling` to the sharp critical exponent `p = k(k + 1)`. -/
theorem bourgainDemeterGuth_momentCurve_critical {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, MomentCurveDecouplingScale k δ →
      ∀ fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
        MomentCurveDecouplingSupported k δ fTube →
        eLpNorm (∑ I ∈ momentIntervalPartition k δ, fTube I)
          (ENNReal.ofReal (k * (k + 1) : ℝ)) volume ≤
          ENNReal.ofReal (C * δ ^ (-ε)) *
            (∑ I ∈ momentIntervalPartition k δ,
              eLpNorm (fTube I) (ENNReal.ofReal (k * (k + 1) : ℝ)) volume ^ 2) ^ (1 / 2 : ℝ) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact bourgainDemeterGuth_momentCurve_decoupling hk (by nlinarith) le_rfl hε

/-- **Planar parabola (`k = 2, p = 6`) moment-curve decoupling**. -/
theorem bourgainDemeterGuth_momentCurve_parabola_six {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, MomentCurveDecouplingScale 2 δ →
      ∀ fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
        MomentCurveDecouplingSupported 2 δ fTube →
        eLpNorm (∑ I ∈ momentIntervalPartition 2 δ, fTube I) 6 volume ≤
          ENNReal.ofReal (C * δ ^ (-ε)) *
            (∑ I ∈ momentIntervalPartition 2 δ,
              eLpNorm (fTube I) 6 volume ^ 2) ^ (1 / 2 : ℝ) := by
  rw [show (6 : ℝ≥0∞) = ENNReal.ofReal ((2 : ℕ) * ((2 : ℕ) + 1) : ℝ) by norm_num]
  exact bourgainDemeterGuth_momentCurve_critical (k := 2) le_rfl hε

/-- **Twisted cubic (`k = 3, p = 12`) moment-curve decoupling**. -/
theorem bourgainDemeterGuth_momentCurve_cubic_twelve {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, MomentCurveDecouplingScale 3 δ →
      ∀ fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
        MomentCurveDecouplingSupported 3 δ fTube →
        eLpNorm (∑ I ∈ momentIntervalPartition 3 δ, fTube I) 12 volume ≤
          ENNReal.ofReal (C * δ ^ (-ε)) *
            (∑ I ∈ momentIntervalPartition 3 δ,
              eLpNorm (fTube I) 12 volume ^ 2) ^ (1 / 2 : ℝ) := by
  rw [show (12 : ℝ≥0∞) = ENNReal.ofReal ((3 : ℕ) * ((3 : ℕ) + 1) : ℝ) by norm_num]
  exact bourgainDemeterGuth_momentCurve_critical (k := 3) (by decide) hε

private lemma finset_l2_le_card_rpow_mul_lp {α : Type*} (S : Finset α) (f : α → ℝ≥0∞)
    {p : ℝ} (hp₂ : 2 ≤ p) :
    (∑ i ∈ S, f i ^ 2) ^ (1 / 2 : ℝ) ≤
      (S.card : ℝ≥0∞) ^ (1 / 2 - 1 / p) * (∑ i ∈ S, f i ^ p) ^ (1 / p) := by
  rcases eq_or_lt_of_le hp₂ with rfl | hp_gt
  · simp
  · have hp_pos : 0 < p := by linarith
    have hp2_pos : 0 < p - 2 := by linarith
    have hconj : Real.HolderConjugate (p / 2) (p / (p - 2)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨by linarith, ?_⟩
      field_simp [hp_pos.ne', hp2_pos.ne']
      ring
    have hholder := ENNReal.inner_le_Lp_mul_Lq S (fun i ↦ f i ^ 2) (fun _ ↦ (1 : ℝ≥0∞)) hconj
    simp only [mul_one, ENNReal.one_rpow, Finset.sum_const, nsmul_eq_mul] at hholder
    have hpow_eq : ∀ i ∈ S, (f i ^ 2) ^ (p / 2) = f i ^ p := fun i _ ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl hpow_eq] at hholder
    have hhalf := ENNReal.rpow_le_rpow hholder (by positivity : (0 : ℝ) ≤ 1 / 2)
    have he1 : 1 / (p / 2) * (1 / 2 : ℝ) = 1 / p := by field_simp [hp_pos.ne']
    have he2 : 1 / (p / (p - 2)) * (1 / 2 : ℝ) = 1 / 2 - 1 / p := by
      field_simp [hp_pos.ne', hp2_pos.ne']
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      he1, he2, mul_comm] at hhalf
    exact hhalf

/-- **Reverse-Hölder `(ℓ^p, L^p)` moment-curve decoupling**: transfers `ℓ^2 L^p` decoupling to
`ℓ^p L^p` with the sharp cardinality factor `δ ^ (-(1/2 - 1/p) / k - ε)` for `2 ≤ p ≤ k(k + 1)`. -/
theorem bourgainDemeterGuth_momentCurve_lp {k : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hp₂ : 2 ≤ p) (hpk : p ≤ (k * (k + 1) : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, MomentCurveDecouplingScale k δ →
      ∀ fTube : Set ℝ → 𝓢(EuclideanSpace ℝ (Fin k), ℂ),
        MomentCurveDecouplingSupported k δ fTube →
        eLpNorm (∑ I ∈ momentIntervalPartition k δ, fTube I) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * δ ^ (-((1 / 2 - 1 / p) / (k : ℝ)) - ε)) *
            (∑ I ∈ momentIntervalPartition k δ,
              eLpNorm (fTube I) (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  obtain ⟨C, hC_pos, hC⟩ := bourgainDemeterGuth_momentCurve_decoupling hk hp₂ hpk hε
  refine ⟨C, hC_pos, fun δ hδ fTube hsupp ↦ ?_⟩
  have hexp_nn : 0 ≤ 1 / 2 - 1 / p := by
    have hp_pos : 0 < p := by linarith
    rw [sub_nonneg, one_div_le_one_div hp_pos two_pos]
    exact hp₂
  have hdec := hC δ hδ fTube hsupp
  have hrev := finset_l2_le_card_rpow_mul_lp (momentIntervalPartition k δ)
    (fun I ↦ eLpNorm (fTube I) (ENNReal.ofReal p) volume) hp₂
  have hcard : ((momentIntervalPartition k δ).card : ℝ≥0∞) ^ (1 / 2 - 1 / p) ≤
      ENNReal.ofReal (δ ^ (-((1 / 2 - 1 / p) / (k : ℝ)))) := by
    have hle : ((momentIntervalPartition k δ).card : ℝ≥0∞) ≤
        ENNReal.ofReal (δ ^ (-(1 / (k : ℝ)))) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (card_momentIntervalPartition_le hδ)
    refine (ENNReal.rpow_le_rpow hle hexp_nn).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hδ.pos.le _) hexp_nn,
      ← Real.rpow_mul hδ.pos.le]
    congr 2
    ring
  calc eLpNorm (∑ I ∈ momentIntervalPartition k δ, fTube I) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (C * δ ^ (-ε)) *
          ((momentIntervalPartition k δ).card ^ (1 / 2 - 1 / p) *
            (∑ I ∈ momentIntervalPartition k δ,
              eLpNorm (fTube I) (ENNReal.ofReal p) volume ^ p) ^ (1 / p)) :=
        hdec.trans (mul_le_mul_right hrev _)
    _ ≤ ENNReal.ofReal (C * δ ^ (-ε)) *
          (ENNReal.ofReal (δ ^ (-((1 / 2 - 1 / p) / (k : ℝ)))) *
            (∑ I ∈ momentIntervalPartition k δ,
              eLpNorm (fTube I) (ENNReal.ofReal p) volume ^ p) ^ (1 / p)) :=
        mul_le_mul_right (mul_le_mul_left hcard _) _
    _ = ENNReal.ofReal (C * δ ^ (-((1 / 2 - 1 / p) / (k : ℝ)) - ε)) *
          (∑ I ∈ momentIntervalPartition k δ,
            eLpNorm (fTube I) (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hC_pos.le (Real.rpow_nonneg hδ.pos.le _)),
          mul_assoc, ← Real.rpow_add hδ.pos]
        congr 1
        refine congrArg ENNReal.ofReal (congrArg (C * ·) (congrArg (δ ^ ·) (by ring)))

/-- **Rescaled parity-box integral bound**: for `k ≥ 2`, `1 ≤ s`, `2s ≤ k(k + 1)`, and `ε > 0`,
moment-curve decoupling at scale `(4N)⁻ᵏ` controls the `L^{2s}` integral of each parity component
of `vinogradovExpSum` over `[0, (4N)^k]^k`. -/
theorem vinogradovParityBoxIntegral_le_of_momentCurve_decoupling {k s : ℕ} (hk : 2 ≤ k)
    (hs₁ : 1 ≤ s) (hsk : 2 * s ≤ k * (k + 1)) {ε : ℝ} (hε : 0 < ε) (ι : Fin 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 1 ≤ N →
      (∫ x in {x : EuclideanSpace ℝ (Fin k) |
          ∀ j, x j ∈ Set.Icc (0 : ℝ) (((4 * N : ℕ) : ℝ) ^ k)},
        ‖vinogradovExpSum k ((Finset.Icc 1 N).filter fun m ↦ m % 2 = ι.1)
          (toUnitAddTorus (WithLp.toLp 2 fun j : Fin k ↦
            x j / (((4 * N : ℕ) : ℝ) ^ (j.1 + 1))))‖ ^ (2 * s)) ≤
        B * ((((4 * N : ℕ) : ℝ) ^ k)⁻¹) ^ (-ε / (k : ℝ)) *
          (((4 * N : ℕ) : ℝ) ^ k) ^ k * (N : ℝ) ^ s := by
  have hp₂ : (2 : ℝ) ≤ ((2 * s : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * s by omega)
  have hpk : ((2 * s : ℕ) : ℝ) ≤ (k * (k + 1) : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_add] using (Nat.cast_le.mpr hsk : ((2 * s : ℕ) : ℝ) ≤ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < ((2 * s : ℕ) : ℝ) := by linarith
  obtain ⟨C, hC_pos, hC⟩ := bourgainDemeterGuth_momentCurve_decoupling hk hp₂ hpk
    (by positivity : 0 < ε / (((2 * s : ℕ) : ℝ) * k))
  exact vinogradovParityBoxIntegral_le_of_decoupling_bound (by omega) hs₁ hε hC_pos hC ι

/-- **Vinogradov Mean Value Theorem deduced from moment-curve decoupling**: for every integer
`k ≥ 2`, `s ≥ 1`, and `ε > 0`, there exists `B > 0` such that
`vinogradovCount s k N ≤ B * N ^ ε * (N ^ s + N ^ (2s - vinogradovCritical k))` for all `N ≥ 1`,
proved directly from `bourgainDemeterGuth_momentCurve_decoupling`. -/
theorem vinogradovMeanValue_of_momentCurve_decoupling {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 1 ≤ N →
      (vinogradovCount s k N : ℝ) ≤
        B * (N : ℝ) ^ ε *
          ((N : ℝ) ^ (s : ℝ) + (N : ℝ) ^ ((2 * s : ℝ) - (vinogradovCritical k : ℝ))) := by
  have hsub_case : ∀ {s₀ : ℕ}, 1 ≤ s₀ → 2 * s₀ ≤ k * (k + 1) →
      ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ N : ℕ, 1 ≤ N →
        (vinogradovCount s₀ k N : ℝ) ≤ B₀ * (N : ℝ) ^ ε * (N : ℝ) ^ s₀ := fun hs₀ hsk₀ ↦ by
    obtain ⟨B0, hB0_pos, hB0⟩ :=
      vinogradovParityBoxIntegral_le_of_momentCurve_decoupling hk hs₀ hsk₀ hε 0
    obtain ⟨B1, hB1_pos, hB1⟩ :=
      vinogradovParityBoxIntegral_le_of_momentCurve_decoupling hk hs₀ hsk₀ hε 1
    exact vinogradovCount_subcritical_of_parity_boxes (by omega) hB0_pos hB1_pos hB0 hB1
  rcases le_or_gt (2 * s) (k * (k + 1)) with hle | hgt
  · obtain ⟨B₀, hB₀_pos, hB₀⟩ := hsub_case hs hle
    refine ⟨B₀, hB₀_pos, fun N hN ↦ (hB₀ N hN).trans ?_⟩
    rw [Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)) (by positivity)
  · let sc : ℕ := vinogradovCritical k
    have h2sc : 2 * sc = k * (k + 1) := two_mul_vinogradovCritical k
    have hsc_pos : 1 ≤ sc := vinogradovCritical_pos (by omega)
    obtain ⟨B₀, hB₀_pos, hB₀⟩ := hsub_case hsc_pos h2sc.le
    refine ⟨B₀, hB₀_pos, fun N hN ↦ ?_⟩
    have htriv : ∀ z : UnitAddTorus (Fin k),
        ‖vinogradovExpSum k (Finset.Icc 1 N) z‖ ≤ (N : ℝ) := fun z ↦
      (norm_vinogradovExpSum_le_card k (Finset.Icc 1 N) z).trans
        (by rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - 1 ≤ N))
    have hpt : ∀ z : UnitAddTorus (Fin k), ‖vinogradovExpSum k (Finset.Icc 1 N) z‖ ^ (2 * s) ≤
        (N : ℝ) ^ (2 * (s - sc)) * ‖vinogradovExpSum k (Finset.Icc 1 N) z‖ ^ (2 * sc) := fun z ↦ by
      rw [show 2 * s = 2 * (s - sc) + 2 * sc by omega, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (htriv z) _)
        (by positivity)
    have hint_r : ∀ r : ℕ, Integrable
        (fun z : UnitAddTorus (Fin k) ↦ ‖vinogradovExpSum k (Finset.Icc 1 N) z‖ ^ r) volume :=
      fun r ↦ ((continuous_vinogradovExpSum k (Finset.Icc 1 N)).norm.pow
        r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [vinogradovCount_eq_integral_vinogradovExpSum]
    refine (integral_mono (hint_r _) ((hint_r _).const_mul _) hpt).trans ?_
    rw [integral_const_mul, ← vinogradovCount_eq_integral_vinogradovExpSum]
    have hstep := mul_le_mul_of_nonneg_left (hB₀ N hN)
      (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (2 * (s - sc)))
    have hexp_eq : ((2 * (s - sc) + sc : ℕ) : ℝ) = (2 * s : ℝ) - (sc : ℝ) := by
      have hsub : sc ≤ s := by omega
      have hcast : ((2 * (s - sc) + sc : ℕ) : ℝ) = ((2 * s - sc : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * (s - sc) + sc = 2 * s - sc by omega)
      rw [hcast, Nat.cast_sub (by omega)]
      push_cast
      rfl
    have hrpow_eq : (N : ℝ) ^ (2 * (s - sc)) * (B₀ * (N : ℝ) ^ ε * (N : ℝ) ^ sc) =
        B₀ * (N : ℝ) ^ ε * (N : ℝ) ^ ((2 * s : ℝ) - (sc : ℝ)) := by
      rw [(by ring : (N : ℝ) ^ (2 * (s - sc)) * (B₀ * (N : ℝ) ^ ε * (N : ℝ) ^ sc) =
        B₀ * (N : ℝ) ^ ε * ((N : ℝ) ^ (2 * (s - sc)) * (N : ℝ) ^ sc)), ← pow_add,
        ← Real.rpow_natCast (N : ℝ) (2 * (s - sc) + sc), hexp_eq]
    rw [hrpow_eq] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)) (by positivity))

end BourgainDemeterGuthMomentCurve

end MeasureTheory
