module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Dyadic Tiles and Wave Packets for the Carleson–Hunt Proof

This module sets up the time-frequency building blocks for the Lacey–Thiele proof of the
Carleson–Hunt theorem on `ℝ`:

* Standard dyadic intervals `dyadicInt k n = [n 2^k, (n + 1) 2^k)` and their nesting, splitting,
  and parent properties.
* Phase-space tiles `Tile` indexed by `(k, n, m) : ℤ × ℤ × ℤ`, with spatial interval `I_P`,
  frequency interval `ω_P = ω_{P_1} ⊔ ω_{P_2}`, and the Fefferman partial order `P ≤ P'`.
* The smooth compactly supported frequency bump `phiHat : 𝓢(ℝ, ℂ)` supported inside `(-1/8, 1/8)`
  and equal to `1` on `[-1/16, 1/16]`, its inverse Fourier transform `phi : 𝓢(ℝ, ℂ)`, and the
  adapted $L^2$-normalized wave packets `wavePacket P`.
* Rapid spatial decay of `phi`, `deriv phi`, and `wavePacket P`, smoothness of modulated wave
  packets, exact Fourier formula and frequency support inside `P.freqLeft`, Parseval's identity for
  wave packets, frequency-disjoint orthogonality, and off-diagonal inner-product decay.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set
open scoped ContDiff ENNReal Finset FourierTransform NNReal SchwartzMap Topology

namespace CarlesonHunt

/-! ### 1. Standard Dyadic Intervals -/

/-- The standard dyadic interval `[n * 2^k, (n + 1) * 2^k)` at scale `k` and position `n`. -/
def dyadicInt (k n : ℤ) : Set ℝ :=
  Set.Ico ((n : ℝ) * (2 : ℝ) ^ k) (((n : ℝ) + 1) * (2 : ℝ) ^ k)

/-- The center `(n + 1/2) * 2^k` of the dyadic interval `dyadicInt k n`. -/
def dyadicCenter (k n : ℤ) : ℝ :=
  ((n : ℝ) + 1 / 2) * (2 : ℝ) ^ k

/-- The spatial decay weight `(1 + |x - c| / 2^k) ^ (-N)`. -/
def bumpWeight (N : ℕ) (k : ℤ) (c x : ℝ) : ℝ :=
  (1 + |x - c| / (2 : ℝ) ^ k) ^ (-(N : ℝ))

lemma dyadicInt_def (k n : ℤ) :
    dyadicInt k n = Set.Ico ((n : ℝ) * (2 : ℝ) ^ k) (((n : ℝ) + 1) * (2 : ℝ) ^ k) := by
  rfl

lemma dyadicCenter_def (k n : ℤ) :
    dyadicCenter k n = ((n : ℝ) + 1 / 2) * (2 : ℝ) ^ k := by
  rfl

lemma bumpWeight_def (N : ℕ) (k : ℤ) (c x : ℝ) :
    bumpWeight N k c x = (1 + |x - c| / (2 : ℝ) ^ k) ^ (-(N : ℝ)) := by
  rfl

@[simp] lemma measurableSet_dyadicInt (k n : ℤ) : MeasurableSet (dyadicInt k n) :=
  measurableSet_Ico

lemma two_zpow_pos (k : ℤ) : (0 : ℝ) < (2 : ℝ) ^ k :=
  zpow_pos two_pos k

lemma dyadicCenter_mem_dyadicInt (k n : ℤ) : dyadicCenter k n ∈ dyadicInt k n := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
  rw [dyadicInt_def, dyadicCenter_def, mem_Ico]
  constructor <;> nlinarith

lemma volume_dyadicInt (k n : ℤ) : volume (dyadicInt k n) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
  rw [dyadicInt_def, Real.volume_Ico]
  congr 1
  ring

lemma abs_sub_dyadicCenter_le {k n : ℤ} {x : ℝ} (hx : x ∈ dyadicInt k n) :
    |x - dyadicCenter k n| ≤ (2 : ℝ) ^ k / 2 := by
  rw [dyadicInt_def, mem_Ico] at hx
  rw [dyadicCenter_def, abs_le]
  constructor <;> linarith

lemma mem_dyadicInt_iff_floor (k n : ℤ) (x : ℝ) :
    x ∈ dyadicInt k n ↔ ⌊x / (2 : ℝ) ^ k⌋ = n := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
  rw [dyadicInt_def, mem_Ico, Int.floor_eq_iff, le_div_iff₀ h2, div_lt_iff₀ h2]

lemma existsUnique_mem_dyadicInt (k : ℤ) (x : ℝ) : ∃! n : ℤ, x ∈ dyadicInt k n := by
  refine ⟨⌊x / (2 : ℝ) ^ k⌋, (mem_dyadicInt_iff_floor k _ x).2 rfl, fun n hn ↦ ?_⟩
  exact ((mem_dyadicInt_iff_floor k n x).1 hn).symm

lemma dyadicInt_disjoint_of_ne {k n₁ n₂ : ℤ} (h : n₁ ≠ n₂) :
    Disjoint (dyadicInt k n₁) (dyadicInt k n₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 := (mem_dyadicInt_iff_floor k n₁ x).1 hx₁
  have h2 := (mem_dyadicInt_iff_floor k n₂ x).1 hx₂
  exact h (h1.symm.trans h2)

/-- The integer index of the unique ancestor dyadic interval at scale `k' ≥ k`. -/
def dyadicAncestorIdx (k k' n : ℤ) : ℤ :=
  n / (2 : ℤ) ^ (k' - k).toNat

lemma dyadicAncestorIdx_def (k k' n : ℤ) :
    dyadicAncestorIdx k k' n = n / (2 : ℤ) ^ (k' - k).toNat := by rfl

lemma dyadicAncestorIdx_self (k n : ℤ) : dyadicAncestorIdx k k n = n := by
  unfold dyadicAncestorIdx
  simp

lemma dyadicInt_subset_ancestor {k k' n : ℤ} (hk : k ≤ k') :
    dyadicInt k n ⊆ dyadicInt k' (dyadicAncestorIdx k k' n) := by
  set d : ℕ := (k' - k).toNat
  have hd : (d : ℤ) = k' - k := Int.toNat_of_nonneg (sub_nonneg.2 hk)
  have hpow : (2 : ℝ) ^ k' = ((2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ k := by
    have hk' : k' = (d : ℤ) + k := by omega
    rw [hk', zpow_add₀ (two_ne_zero), zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ d := pow_pos two_pos d
  have hq_le : dyadicAncestorIdx k k' n * (2 : ℤ) ^ d ≤ n := by
    rw [dyadicAncestorIdx, mul_comm]
    exact Int.mul_ediv_self_le hpow_pos.ne'
  have hq_lt : n + 1 ≤ (dyadicAncestorIdx k k' n + 1) * (2 : ℤ) ^ d := by
    have hmod := Int.emod_lt_of_pos n hpow_pos
    have hdiv := Int.mul_ediv_add_emod n ((2 : ℤ) ^ d)
    have hdef : dyadicAncestorIdx k k' n = n / (2 : ℤ) ^ d := rfl
    rw [hdef]
    nlinarith
  have hq_le' : (dyadicAncestorIdx k k' n : ℝ) * ((2 ^ d : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hq_le
  have hq_lt' : ((n : ℝ) + 1) ≤ ((dyadicAncestorIdx k k' n : ℝ) + 1) * ((2 ^ d : ℕ) : ℝ) := by
    exact_mod_cast hq_lt
  intro x hx
  rw [dyadicInt_def, mem_Ico] at hx ⊢
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
  rw [hpow]
  constructor
  · nlinarith
  · nlinarith

lemma dyadicInt_subset_or_disjoint {k₁ k₂ n₁ n₂ : ℤ} (hk : k₁ ≤ k₂) :
    dyadicInt k₁ n₁ ⊆ dyadicInt k₂ n₂ ∨ Disjoint (dyadicInt k₁ n₁) (dyadicInt k₂ n₂) := by
  by_cases h : dyadicAncestorIdx k₁ k₂ n₁ = n₂
  · left
    rw [← h]
    exact dyadicInt_subset_ancestor hk
  · right
    exact (dyadicInt_disjoint_of_ne h).mono_left (dyadicInt_subset_ancestor hk)

lemma dyadicInt_subset_of_not_disjoint {k₁ k₂ n₁ n₂ : ℤ} (hk : k₁ ≤ k₂)
    (h : ¬ Disjoint (dyadicInt k₁ n₁) (dyadicInt k₂ n₂)) :
    dyadicInt k₁ n₁ ⊆ dyadicInt k₂ n₂ :=
  (dyadicInt_subset_or_disjoint hk).resolve_right h

lemma dyadicInt_scale_le_of_subset {k₁ k₂ n₁ n₂ : ℤ}
    (h : dyadicInt k₁ n₁ ⊆ dyadicInt k₂ n₂) : k₁ ≤ k₂ := by
  have hvol := measure_mono (μ := volume) h
  rw [volume_dyadicInt, volume_dyadicInt,
    ENNReal.ofReal_le_ofReal_iff (two_zpow_pos k₂).le] at hvol
  exact (zpow_le_zpow_iff_right₀ one_lt_two).1 hvol

lemma dyadicInt_eq_iff {k₁ k₂ n₁ n₂ : ℤ} :
    dyadicInt k₁ n₁ = dyadicInt k₂ n₂ ↔ k₁ = k₂ ∧ n₁ = n₂ := by
  constructor
  · intro h
    have hk : k₁ = k₂ :=
      le_antisymm (dyadicInt_scale_le_of_subset h.subset)
        (dyadicInt_scale_le_of_subset h.superset)
    subst hk
    have hc : dyadicCenter k₁ n₁ ∈ dyadicInt k₁ n₂ := h ▸ dyadicCenter_mem_dyadicInt k₁ n₁
    have h1 := (mem_dyadicInt_iff_floor k₁ n₁ (dyadicCenter k₁ n₁)).1
      (dyadicCenter_mem_dyadicInt k₁ n₁)
    have h2 := (mem_dyadicInt_iff_floor k₁ n₂ (dyadicCenter k₁ n₁)).1 hc
    exact ⟨rfl, h1.symm.trans h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma dyadicInt_split (k n : ℤ) :
    dyadicInt k n = dyadicInt (k - 1) (2 * n) ∪ dyadicInt (k - 1) (2 * n + 1) := by
  have h2 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    rw [← zpow_one_add₀ two_ne_zero]; congr 1; omega
  ext x
  simp only [dyadicInt_def, mem_union, mem_Ico, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
    Int.cast_one, h2]
  constructor
  · rintro ⟨h1, h2'⟩
    by_cases hm : x < ((2 : ℝ) * (n : ℝ) + 1) * (2 : ℝ) ^ (k - 1)
    · left; exact ⟨by linarith, hm⟩
    · right; exact ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
    · have hpos := two_zpow_pos (k - 1)
      exact ⟨by linarith, by linarith⟩
    · have hpos := two_zpow_pos (k - 1)
      exact ⟨by linarith, by linarith⟩

lemma dyadicInt_left_disjoint_right (k n : ℤ) :
    Disjoint (dyadicInt (k - 1) (2 * n)) (dyadicInt (k - 1) (2 * n + 1)) :=
  dyadicInt_disjoint_of_ne (by omega)

/-! ### 2. Phase-Space Tiles and Partial Order -/

/-- A dyadic time-frequency tile `P = (k, n, m)` with spatial interval
`I_P = [n 2^k, (n + 1) 2^k)` and frequency interval `ω_P = [m 2^{-k}, (m + 1) 2^{-k})`. -/
@[ext]
structure Tile where
  /-- Dyadic spatial scale exponent `k`, giving spatial length `2^k`. -/
  k : ℤ
  /-- Spatial translation index `n`, giving `I_P = [n 2^k, (n + 1) 2^k)`. -/
  n : ℤ
  /-- Frequency translation index `m`, giving `ω_P = [m 2^{-k}, (m + 1) 2^{-k})`. -/
  m : ℤ
deriving DecidableEq

namespace Tile

/-- The spatial interval `I_P = [n 2^k, (n + 1) 2^k)`. -/
def spatialInt (P : Tile) : Set ℝ := dyadicInt P.k P.n

/-- The center `c(I_P) = (n + 1/2) 2^k` of the spatial interval. -/
def spatialCenter (P : Tile) : ℝ := dyadicCenter P.k P.n

/-- The length `|I_P| = 2^k` of the spatial interval. -/
def spatialLen (P : Tile) : ℝ := (2 : ℝ) ^ P.k

/-- The frequency interval `ω_P = [m 2^{-k}, (m + 1) 2^{-k})`. -/
def freqInt (P : Tile) : Set ℝ := dyadicInt (-P.k) P.m

/-- The lower (left) half `ω_{P_1} = [m 2^{-k}, (m + 1/2) 2^{-k})` of `ω_P`. -/
def freqLeft (P : Tile) : Set ℝ := dyadicInt (-P.k - 1) (2 * P.m)

/-- The upper (right) half `ω_{P_2} = [(m + 1/2) 2^{-k}, (m + 1) 2^{-k})` of `ω_P`. -/
def freqRight (P : Tile) : Set ℝ := dyadicInt (-P.k - 1) (2 * P.m + 1)

/-- The center `c(ω_{P_1}) = (m + 1/4) 2^{-k}` of the lower frequency half. -/
def freqLeftCenter (P : Tile) : ℝ := dyadicCenter (-P.k - 1) (2 * P.m)

/-- The decay weight `(1 + |x - c(I_P)| / |I_P|)^(-N)` adapted to `P`. -/
def weight (N : ℕ) (P : Tile) (x : ℝ) : ℝ := bumpWeight N P.k P.spatialCenter x

@[simp] lemma spatialInt_eq (P : Tile) : P.spatialInt = dyadicInt P.k P.n := by rfl

@[simp] lemma spatialCenter_eq (P : Tile) : P.spatialCenter = dyadicCenter P.k P.n := by rfl

@[simp] lemma spatialLen_eq (P : Tile) : P.spatialLen = (2 : ℝ) ^ P.k := by rfl

@[simp] lemma freqInt_eq (P : Tile) : P.freqInt = dyadicInt (-P.k) P.m := by rfl

@[simp] lemma freqLeft_eq (P : Tile) : P.freqLeft = dyadicInt (-P.k - 1) (2 * P.m) := by rfl

@[simp] lemma freqRight_eq (P : Tile) : P.freqRight = dyadicInt (-P.k - 1) (2 * P.m + 1) := by rfl

@[simp] lemma freqLeftCenter_eq (P : Tile) :
    P.freqLeftCenter = dyadicCenter (-P.k - 1) (2 * P.m) := by rfl

@[simp] lemma weight_eq (N : ℕ) (P : Tile) (x : ℝ) :
    P.weight N x = bumpWeight N P.k P.spatialCenter x := by rfl

lemma spatialLen_pos (P : Tile) : 0 < P.spatialLen := two_zpow_pos P.k

lemma volume_spatialInt (P : Tile) : volume P.spatialInt = ENNReal.ofReal P.spatialLen :=
  volume_dyadicInt P.k P.n

lemma freqInt_eq_union (P : Tile) : P.freqInt = P.freqLeft ∪ P.freqRight :=
  dyadicInt_split (-P.k) P.m

lemma freqLeft_subset_freqInt (P : Tile) : P.freqLeft ⊆ P.freqInt := by
  rw [freqInt_eq_union]; exact subset_union_left

lemma freqRight_subset_freqInt (P : Tile) : P.freqRight ⊆ P.freqInt := by
  rw [freqInt_eq_union]; exact subset_union_right

lemma freqLeft_disjoint_freqRight (P : Tile) : Disjoint P.freqLeft P.freqRight :=
  dyadicInt_left_disjoint_right (-P.k) P.m

lemma freqLeftCenter_eq_formula (P : Tile) :
    P.freqLeftCenter = ((P.m : ℝ) + 1 / 4) * (2 : ℝ) ^ (-P.k) := by
  rw [freqLeftCenter_eq, dyadicCenter_def]
  have h2 : (2 : ℝ) ^ (-P.k - 1) = (2 : ℝ) ^ (-P.k) / 2 := by
    rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_neg_one, div_eq_mul_inv]
  rw [h2, Int.cast_mul, Int.cast_ofNat]
  ring

lemma abs_freqLeftCenter_sub_le {P : Tile} {ξ : ℝ} (hξ : ξ ∈ P.freqInt) :
    |P.freqLeftCenter - ξ| ≤ (2 : ℝ) ^ (-P.k) := by
  rw [freqInt_eq, dyadicInt_def, mem_Ico] at hξ
  rw [freqLeftCenter_eq_formula, abs_le]
  have hpos := two_zpow_pos (-P.k)
  constructor <;> nlinarith

instance : PartialOrder Tile where
  le P P' := P.spatialInt ⊆ P'.spatialInt ∧ P'.freqInt ⊆ P.freqInt
  le_refl _ := ⟨Subset.rfl, Subset.rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩
  le_antisymm P P' h₁ h₂ := by
    have hsp := (dyadicInt_eq_iff.1 (Subset.antisymm h₁.1 h₂.1))
    have hfr := (dyadicInt_eq_iff.1 (Subset.antisymm h₂.2 h₁.2))
    exact Tile.ext hsp.1 hsp.2 hfr.2

lemma le_def (P P' : Tile) : P ≤ P' ↔ P.spatialInt ⊆ P'.spatialInt ∧ P'.freqInt ⊆ P.freqInt := by
  rfl

lemma scale_le_of_le {P P' : Tile} (h : P ≤ P') : P.k ≤ P'.k :=
  dyadicInt_scale_le_of_subset h.1

/-- For any tile `P`, scale `k' ≥ P.k`, and frequency `ξ ∈ P.freqInt`, there is a tile `P' ≥ P`
at scale `k'` with `ξ ∈ P'.freqInt`. -/
lemma exists_ge_of_scale_and_freq (P : Tile) {k' : ℤ} (hk : P.k ≤ k') {ξ : ℝ}
    (hξ : ξ ∈ P.freqInt) :
    ∃ P' : Tile, P ≤ P' ∧ P'.k = k' ∧ ξ ∈ P'.freqInt := by
  refine ⟨⟨k', dyadicAncestorIdx P.k k' P.n, ⌊ξ / (2 : ℝ) ^ (-k')⌋⟩, ?_, rfl, ?_⟩
  · constructor
    · exact dyadicInt_subset_ancestor hk
    · have hmem : ξ ∈ dyadicInt (-k') ⌊ξ / (2 : ℝ) ^ (-k')⌋ :=
        (mem_dyadicInt_iff_floor (-k') _ ξ).2 rfl
      have hnd : ¬ Disjoint (dyadicInt (-k') ⌊ξ / (2 : ℝ) ^ (-k')⌋) P.freqInt :=
        Set.not_disjoint_iff.2 ⟨ξ, hmem, hξ⟩
      exact dyadicInt_subset_of_not_disjoint (neg_le_neg hk) hnd
  · exact (mem_dyadicInt_iff_floor (-k') _ ξ).2 rfl

end Tile

/-! ### 3. Weight Integrals and Discrete Sums -/

lemma bumpWeight_pos (N : ℕ) (k : ℤ) (c x : ℝ) : 0 < bumpWeight N k c x := by
  rw [bumpWeight_def]
  have h1 : 0 < 1 + |x - c| / (2 : ℝ) ^ k := by
    have := div_nonneg (abs_nonneg (x - c)) (two_zpow_pos k).le
    linarith
  exact Real.rpow_pos_of_pos h1 _

lemma bumpWeight_le_one (N : ℕ) (k : ℤ) (c x : ℝ) : bumpWeight N k c x ≤ 1 := by
  rw [bumpWeight_def]
  have h1 : 1 ≤ 1 + |x - c| / (2 : ℝ) ^ k := by
    have := div_nonneg (abs_nonneg (x - c)) (two_zpow_pos k).le
    linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by simp)

lemma bumpWeight_anti_N {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (k : ℤ) (c x : ℝ) :
    bumpWeight N₂ k c x ≤ bumpWeight N₁ k c x := by
  rw [bumpWeight_def, bumpWeight_def]
  have h1 : 1 ≤ 1 + |x - c| / (2 : ℝ) ^ k := by
    have := div_nonneg (abs_nonneg (x - c)) (two_zpow_pos k).le
    linarith
  exact Real.rpow_le_rpow_of_exponent_le h1 (by simp [Nat.cast_le.2 hN])

lemma bumpWeight_mul_add (N₁ N₂ : ℕ) (k : ℤ) (c x : ℝ) :
    bumpWeight (N₁ + N₂) k c x = bumpWeight N₁ k c x * bumpWeight N₂ k c x := by
  rw [bumpWeight_def, bumpWeight_def, bumpWeight_def, ← Real.rpow_add]
  · congr 1; push_cast; ring
  · have := div_nonneg (abs_nonneg (x - c)) (two_zpow_pos k).le; linarith

lemma bumpWeight_triangle (N : ℕ) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) (c₁ c₂ x : ℝ) :
    bumpWeight N k₂ c₂ c₁ ≥
      bumpWeight N k₂ c₂ x * bumpWeight N k₁ c₁ x := by
  rw [bumpWeight_def, bumpWeight_def, bumpWeight_def, ← Real.mul_rpow]
  · refine Real.rpow_le_rpow_of_nonpos ?_ ?_ (by simp)
    · have := div_nonneg (abs_nonneg (c₁ - c₂)) (two_zpow_pos k₂).le; linarith
    · have h2pos : (0 : ℝ) < (2 : ℝ) ^ k₂ := two_zpow_pos k₂
      have h12 : (2 : ℝ) ^ k₁ ≤ (2 : ℝ) ^ k₂ :=
        (zpow_le_zpow_iff_right₀ one_lt_two).2 hk
      have hdiv : |x - c₁| / (2 : ℝ) ^ k₂ ≤ |x - c₁| / (2 : ℝ) ^ k₁ :=
        div_le_div_of_nonneg_left (abs_nonneg _) (two_zpow_pos k₁) h12
      have htri : |c₁ - c₂| ≤ |x - c₂| + |x - c₁| := by
        have : c₁ - c₂ = (x - c₂) - (x - c₁) := by ring
        rw [this]; exact abs_sub _ _
      have htri_div : |c₁ - c₂| / (2 : ℝ) ^ k₂ ≤
          |x - c₂| / (2 : ℝ) ^ k₂ + |x - c₁| / (2 : ℝ) ^ k₁ := by
        calc |c₁ - c₂| / (2 : ℝ) ^ k₂ ≤ (|x - c₂| + |x - c₁|) / (2 : ℝ) ^ k₂ :=
              div_le_div_of_nonneg_right htri h2pos.le
          _ = |x - c₂| / (2 : ℝ) ^ k₂ + |x - c₁| / (2 : ℝ) ^ k₂ := add_div _ _ _
          _ ≤ |x - c₂| / (2 : ℝ) ^ k₂ + |x - c₁| / (2 : ℝ) ^ k₁ := by gcongr
      have hprod : 0 ≤ (|x - c₂| / (2 : ℝ) ^ k₂) * (|x - c₁| / (2 : ℝ) ^ k₁) := by positivity
      nlinarith
  · have := div_nonneg (abs_nonneg (x - c₂)) (two_zpow_pos k₂).le; linarith
  · have := div_nonneg (abs_nonneg (x - c₁)) (two_zpow_pos k₁).le; linarith

lemma integrable_one_add_abs_rpow_neg_two :
    Integrable (fun u : ℝ ↦ (1 + |u|) ^ (-2 : ℝ)) volume := by
  have h1 : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) volume := by
    simpa [Real.rpow_neg_one] using integrable_inv_one_add_sq
  refine h1.const_mul 2 |>.mono' ?_ (Eventually.of_forall fun u ↦ ?_)
  · exact (continuous_const.add continuous_abs).rpow_const
      (fun u ↦ Or.inl (by change (1 : ℝ) + |u| ≠ 0; linarith [abs_nonneg u]))
      |>.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg u]) _)]
    have hpos : (0 : ℝ) < 1 + |u| := by linarith [abs_nonneg u]
    have hsq : (1 + |u|) ^ (-2 : ℝ) = ((1 + |u|) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]
    rw [hsq]
    have hle : 1 + u ^ 2 ≤ 2 * (1 + |u|) ^ 2 := by
      have : |u| ^ 2 = u ^ 2 := sq_abs u
      nlinarith [abs_nonneg u]
    have hpos1 : (0 : ℝ) < 1 + u ^ 2 := by positivity
    have hpos2 : (0 : ℝ) < (1 + |u|) ^ 2 := by positivity
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hpos2 hpos1]
    linarith

lemma integral_one_add_abs_rpow_neg_two :
    ∫ u : ℝ, (1 + |u|) ^ (-2 : ℝ) = 2 := by
  have hsplit : (∫ u : ℝ, (1 + |u|) ^ (-2 : ℝ)) =
      (∫ u in Ioi (0 : ℝ), (1 + |u|) ^ (-2 : ℝ)) +
      (∫ u in Iic (0 : ℝ), (1 + |u|) ^ (-2 : ℝ)) := by
    have hcompl : (Ioi (0 : ℝ))ᶜ = Iic (0 : ℝ) := compl_Ioi
    rw [← hcompl]
    exact (MeasureTheory.integral_add_compl measurableSet_Ioi
      integrable_one_add_abs_rpow_neg_two).symm
  have hIoi : ∫ u in Ioi (0 : ℝ), (1 + |u|) ^ (-2 : ℝ) = 1 := by
    have heq : Set.EqOn (fun u : ℝ ↦ (1 + |u|) ^ (-2 : ℝ)) (fun u : ℝ ↦ (1 + u) ^ (-2 : ℝ))
        (Ioi 0) := fun u hu ↦ by dsimp only; rw [abs_of_pos hu]
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    have hshift : ∫ u in Ioi (0 : ℝ), (1 + u) ^ (-2 : ℝ) = ∫ v in Ioi (1 : ℝ), v ^ (-2 : ℝ) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_sub_right_eq_self (μ := volume) _ (1 : ℝ)]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      by_cases hv : 1 < v
      · have hv0 : 0 < v - 1 := by linarith
        rw [Set.indicator_of_mem (mem_Ioi.2 hv0), Set.indicator_of_mem (mem_Ioi.2 hv)]
        ring_nf
      · have hv0 : ¬ 0 < v - 1 := by linarith
        rw [Set.indicator_of_notMem (by simpa [mem_Ioi] using hv0),
          Set.indicator_of_notMem (by simpa [mem_Ioi] using hv)]
    rw [hshift, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
    norm_num
  have hIic : ∫ u in Iic (0 : ℝ), (1 + |u|) ^ (-2 : ℝ) = 1 := by
    have hneg : ∫ u in Iic (0 : ℝ), (1 + |u|) ^ (-2 : ℝ) =
        ∫ u in Ici (0 : ℝ), (1 + |u|) ^ (-2 : ℝ) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Iic,
        ← MeasureTheory.integral_indicator measurableSet_Ici,
        ← MeasureTheory.integral_neg_eq_self]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      by_cases hu : 0 ≤ u
      · have hu' : -u ≤ 0 := by linarith
        rw [Set.indicator_of_mem (mem_Iic.2 hu'), Set.indicator_of_mem (mem_Ici.2 hu), abs_neg]
      · have hu' : ¬ -u ≤ 0 := by linarith
        rw [Set.indicator_of_notMem (by simpa [mem_Iic] using hu'),
          Set.indicator_of_notMem (by simpa [mem_Ici] using hu)]
    rw [hneg, integral_Ici_eq_integral_Ioi, hIoi]
  linarith

lemma integrable_bumpWeight {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (c : ℝ) :
    Integrable (bumpWeight N k c) volume := by
  have h2 : Integrable (bumpWeight 2 k c) volume := by
    have hcomp : bumpWeight 2 k c =
        fun x ↦ (1 + |((2 : ℝ) ^ k)⁻¹ * x + (-((2 : ℝ) ^ k)⁻¹ * c)|) ^ (-2 : ℝ) := by
      ext x
      rw [bumpWeight_def]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
      congr 2
      rw [div_eq_inv_mul, ← abs_of_pos (inv_pos.2 h2pos), ← abs_mul, abs_of_pos (inv_pos.2 h2pos)]
      congr 1; ring
    rw [hcomp]
    exact (integrable_one_add_abs_rpow_neg_two.comp_add_right _).comp_mul_left'
      (inv_ne_zero (two_zpow_pos k).ne')
  refine h2.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · have hcont : Continuous (bumpWeight N k c) := by
      have hfn : bumpWeight N k c = fun x ↦ (1 + |x - c| / (2 : ℝ) ^ k) ^ (-(N : ℝ)) :=
        funext (bumpWeight_def N k c)
      rw [hfn]
      exact (continuous_const.add
        ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const _)).rpow_const
        (fun x ↦ Or.inl (by
          have hnn := div_nonneg (abs_nonneg (x - c)) (two_zpow_pos k).le
          change (1 : ℝ) + |x - c| / (2 : ℝ) ^ k ≠ 0
          linarith))
    exact hcont.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (bumpWeight_pos N k c x).le]
    exact bumpWeight_anti_N hN k c x

lemma integral_bumpWeight_two (k : ℤ) (c : ℝ) :
    ∫ x : ℝ, bumpWeight 2 k c x = 2 * (2 : ℝ) ^ k := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
  have hsub : ∫ x : ℝ, bumpWeight 2 k c x =
      ∫ y : ℝ, (1 + |y| / (2 : ℝ) ^ k) ^ (-2 : ℝ) := by
    simpa [bumpWeight_def] using
      MeasureTheory.integral_sub_right_eq_self (fun y : ℝ ↦ (1 + |y| / (2 : ℝ) ^ k) ^ (-2 : ℝ)) c
  rw [hsub]
  have hmul := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ (1 + |u|) ^ (-2 : ℝ)) ((2 : ℝ) ^ k)⁻¹
  simp only [inv_inv, abs_of_pos h2pos, smul_eq_mul] at hmul
  have heq : (fun y : ℝ ↦ (1 + |y| / (2 : ℝ) ^ k) ^ (-2 : ℝ)) =
      fun y : ℝ ↦ (1 + |((2 : ℝ) ^ k)⁻¹ * y|) ^ (-2 : ℝ) := by
    ext y
    rw [abs_mul, abs_of_pos (inv_pos.2 h2pos), inv_mul_eq_div]
  rw [heq, hmul, integral_one_add_abs_rpow_neg_two, mul_comm]

lemma integral_bumpWeight_le {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (c : ℝ) :
    ∫ x : ℝ, bumpWeight N k c x ≤ 2 * (2 : ℝ) ^ k := by
  calc ∫ x : ℝ, bumpWeight N k c x
      ≤ ∫ x : ℝ, bumpWeight 2 k c x :=
        integral_mono (integrable_bumpWeight hN k c) (integrable_bumpWeight le_rfl k c)
          (fun x ↦ bumpWeight_anti_N hN k c x)
    _ = 2 * (2 : ℝ) ^ k := integral_bumpWeight_two k c

/-- Discrete sum of `bumpWeight N k (dyadicCenter k n) y` over any finite set of spatial
positions `n : ℤ` at fixed scale `k` is uniformly bounded by `8`. -/
lemma sum_bumpWeight_dyadicCenter_le {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (y : ℝ) (S : Finset ℤ) :
    ∑ n ∈ S, bumpWeight N k (dyadicCenter k n) y ≤ 8 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
  have hpt : ∀ n : ℤ, bumpWeight N k (dyadicCenter k n) y ≤
      (4 : ℝ) * (2 : ℝ) ^ (-k) * ∫ x in dyadicInt k n, bumpWeight 2 k y x := by
    intro n
    have hle : ∀ x ∈ dyadicInt k n,
        bumpWeight 2 k (dyadicCenter k n) y ≤ 4 * bumpWeight 2 k y x := by
      intro x hx
      have hx' := abs_sub_dyadicCenter_le hx
      have htri : |x - y| ≤ |y - dyadicCenter k n| + (2 : ℝ) ^ k / 2 := by
        have : x - y = (x - dyadicCenter k n) - (y - dyadicCenter k n) := by ring
        rw [this]
        calc |(x - dyadicCenter k n) - (y - dyadicCenter k n)|
            ≤ |x - dyadicCenter k n| + |y - dyadicCenter k n| := abs_sub _ _
          _ ≤ (2 : ℝ) ^ k / 2 + |y - dyadicCenter k n| := by linarith
          _ = |y - dyadicCenter k n| + (2 : ℝ) ^ k / 2 := by ring
      have hrat : 1 + |x - y| / (2 : ℝ) ^ k ≤
          2 * (1 + |y - dyadicCenter k n| / (2 : ℝ) ^ k) := by
        have hd : |x - y| / (2 : ℝ) ^ k ≤ |y - dyadicCenter k n| / (2 : ℝ) ^ k + 1 / 2 := by
          calc |x - y| / (2 : ℝ) ^ k
              ≤ (|y - dyadicCenter k n| + (2 : ℝ) ^ k / 2) / (2 : ℝ) ^ k :=
                div_le_div_of_nonneg_right htri h2pos.le
            _ = |y - dyadicCenter k n| / (2 : ℝ) ^ k + 1 / 2 := by
                have h2ne : (2 : ℝ) ^ k ≠ 0 := h2pos.ne'
                field_simp
        have hnn : 0 ≤ |y - dyadicCenter k n| / (2 : ℝ) ^ k :=
          div_nonneg (abs_nonneg _) h2pos.le
        linarith
      have ha : 0 < 1 + |y - dyadicCenter k n| / (2 : ℝ) ^ k := by
        have := div_nonneg (abs_nonneg (y - dyadicCenter k n)) h2pos.le; linarith
      have hb : 0 < 1 + |x - y| / (2 : ℝ) ^ k := by
        have := div_nonneg (abs_nonneg (x - y)) h2pos.le; linarith
      rw [bumpWeight_def, bumpWeight_def]
      have hpow := Real.rpow_le_rpow_of_nonpos hb hrat (by norm_num : (-2 : ℝ) ≤ 0)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha.le] at hpow
      have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = (4 : ℝ)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
          Real.rpow_natCast]; norm_num
      rw [h2m2] at hpow
      linarith
    have hint : IntegrableOn (bumpWeight 2 k y) (dyadicInt k n) volume :=
      (integrable_bumpWeight le_rfl k y).integrableOn
    have hconst : IntegrableOn (fun _ : ℝ ↦ bumpWeight 2 k (dyadicCenter k n) y)
        (dyadicInt k n) volume := by
      refine integrableOn_const ?_
      rw [volume_dyadicInt]
      exact ENNReal.ofReal_lt_top.ne
    have hmono : ∫ _x in dyadicInt k n, bumpWeight 2 k (dyadicCenter k n) y ≤
        ∫ x in dyadicInt k n, 4 * bumpWeight 2 k y x :=
      setIntegral_mono_on hconst (hint.const_mul 4) (measurableSet_dyadicInt k n) hle
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_dyadicInt,
      ENNReal.toReal_ofReal h2pos.le, MeasureTheory.integral_const_mul] at hmono
    have hinv : (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k = 1 := by
      rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
    calc bumpWeight N k (dyadicCenter k n) y
        ≤ bumpWeight 2 k (dyadicCenter k n) y := bumpWeight_anti_N hN k _ _
      _ = (2 : ℝ) ^ (-k) * ((2 : ℝ) ^ k * bumpWeight 2 k (dyadicCenter k n) y) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ (2 : ℝ) ^ (-k) * (4 * ∫ x in dyadicInt k n, bumpWeight 2 k y x) :=
          mul_le_mul_of_nonneg_left hmono (two_zpow_pos (-k)).le
      _ = 4 * (2 : ℝ) ^ (-k) * ∫ x in dyadicInt k n, bumpWeight 2 k y x := by ring
  calc ∑ n ∈ S, bumpWeight N k (dyadicCenter k n) y
      ≤ ∑ n ∈ S, 4 * (2 : ℝ) ^ (-k) * ∫ x in dyadicInt k n, bumpWeight 2 k y x :=
        Finset.sum_le_sum fun n _ ↦ hpt n
    _ = 4 * (2 : ℝ) ^ (-k) * ∑ n ∈ S, ∫ x in dyadicInt k n, bumpWeight 2 k y x := by
        rw [← Finset.mul_sum]
    _ = 4 * (2 : ℝ) ^ (-k) * ∫ x in ⋃ n ∈ S, dyadicInt k n, bumpWeight 2 k y x := by
        congr 1
        symm
        refine MeasureTheory.integral_biUnion_finset S (fun n _ ↦ measurableSet_dyadicInt k n)
          (fun n₁ _ n₂ _ hne ↦ dyadicInt_disjoint_of_ne hne)
          (fun n _ ↦ (integrable_bumpWeight le_rfl k y).integrableOn)
    _ ≤ 4 * (2 : ℝ) ^ (-k) * ∫ x : ℝ, bumpWeight 2 k y x := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact setIntegral_le_integral (integrable_bumpWeight le_rfl k y)
          (Eventually.of_forall fun x ↦ (bumpWeight_pos 2 k y x).le)
    _ = 4 * (2 : ℝ) ^ (-k) * (2 * (2 : ℝ) ^ k) := by rw [integral_bumpWeight_two]
    _ = 8 := by
        have hinv : (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k = 1 := by
          rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
        nlinarith

/-! ### 4. Mother Bump Function and Wave Packets -/

/-- Smooth real bump function equal to `1` on `[-1/16, 1/16]` and supported in `(-1/8, 1/8)`. -/
def carlesonBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 16
  rOut := 1 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The complex-valued Schwartz frequency bump `φ̂`. -/
def phiHat : 𝓢(ℝ, ℂ) :=
  (carlesonBump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp carlesonBump.contDiff)

/-- The mother wave packet `φ = 𝓕⁻ φ̂ : 𝓢(ℝ, ℂ)`. -/
def phi : 𝓢(ℝ, ℂ) := 𝓕⁻ phiHat

lemma phiHat_apply (ξ : ℝ) : phiHat ξ = (carlesonBump ξ : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

lemma phiHat_eq_zero_of_abs_ge {ξ : ℝ} (hξ : 1 / 8 ≤ |ξ|) : phiHat ξ = 0 := by
  rw [phiHat_apply, carlesonBump.zero_of_le_dist (by simpa [carlesonBump, Real.dist_eq] using hξ)]
  simp

lemma phiHat_eq_one_of_abs_le {ξ : ℝ} (hξ : |ξ| ≤ 1 / 16) : phiHat ξ = 1 := by
  rw [phiHat_apply, carlesonBump.one_of_mem_closedBall
    (by simpa [carlesonBump, Metric.mem_closedBall, Real.dist_eq] using hξ)]
  simp

lemma norm_phiHat_le_one (ξ : ℝ) : ‖phiHat ξ‖ ≤ 1 := by
  rw [phiHat_apply, Complex.norm_real, Real.norm_of_nonneg carlesonBump.nonneg]
  exact carlesonBump.le_one

lemma fourier_phi_apply (ξ : ℝ) : 𝓕 (phi : ℝ → ℂ) ξ = phiHat ξ := by
  rw [← SchwartzMap.fourier_coe]
  exact congr_arg (fun f : 𝓢(ℝ, ℂ) ↦ f ξ) (FourierTransform.fourier_fourierInv_eq phiHat)

lemma phi_apply_eq_fourierInv (x : ℝ) :
    phi x = ∫ ξ : ℝ, Complex.exp (↑(2 * π * (ξ * x)) * Complex.I) * phiHat ξ := by
  change (𝓕⁻ phiHat : 𝓢(ℝ, ℂ)) x = _
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm ξ x]

/-- Explicit rapid-decay constant for `phi` at order `N`. -/
def phiDecayConst (N : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * SchwartzMap.seminorm ℝ j 0 phi

lemma phiDecayConst_pos (N : ℕ) : 0 < phiDecayConst N := by
  rw [phiDecayConst]
  have hnn : 0 ≤ ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * SchwartzMap.seminorm ℝ j 0 phi :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
  linarith

lemma norm_phi_le (N : ℕ) (x : ℝ) :
    ‖phi x‖ ≤ phiDecayConst N * (1 + |x|) ^ (-(N : ℝ)) := by
  have hpos : (0 : ℝ) < 1 + |x| := by linarith [abs_nonneg x]
  have hpow : (1 + |x|) ^ (-(N : ℝ)) = ((1 + |x|) ^ N)⁻¹ := by
    rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
  rw [hpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos N)]
  have hbinom : (1 + |x|) ^ N = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * |x| ^ j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  calc ‖phi x‖ * (1 + |x|) ^ N
      = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (|x| ^ j * ‖phi x‖) := by
        rw [hbinom, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * SchwartzMap.seminorm ℝ j 0 phi := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        simpa [Real.norm_eq_abs, norm_iteratedFDeriv_zero] using
          SchwartzMap.le_seminorm ℝ j 0 phi x
    _ ≤ phiDecayConst N := by rw [phiDecayConst]; linarith

/-- Explicit rapid-decay constant for `deriv phi` at order `N`. -/
def phiDerivDecayConst (N : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * SchwartzMap.seminorm ℝ j 1 phi

lemma phiDerivDecayConst_pos (N : ℕ) : 0 < phiDerivDecayConst N := by
  rw [phiDerivDecayConst]
  have hnn : 0 ≤ ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * SchwartzMap.seminorm ℝ j 1 phi :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
  linarith

lemma norm_deriv_phi_le (N : ℕ) (x : ℝ) :
    ‖deriv (phi : ℝ → ℂ) x‖ ≤ phiDerivDecayConst N * (1 + |x|) ^ (-(N : ℝ)) := by
  have hpos : (0 : ℝ) < 1 + |x| := by linarith [abs_nonneg x]
  have hpow : (1 + |x|) ^ (-(N : ℝ)) = ((1 + |x|) ^ N)⁻¹ := by
    rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
  rw [hpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos N)]
  have hbinom : (1 + |x|) ^ N = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * |x| ^ j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  have hderiv : ‖deriv (phi : ℝ → ℂ) x‖ = ‖iteratedFDeriv ℝ 1 (phi : ℝ → ℂ) x‖ := by
    rw [norm_iteratedFDeriv_one, norm_deriv_eq_norm_fderiv]
  calc ‖deriv (phi : ℝ → ℂ) x‖ * (1 + |x|) ^ N
      = ∑ j ∈ Finset.range (N + 1),
          (N.choose j : ℝ) * (|x| ^ j * ‖iteratedFDeriv ℝ 1 (phi : ℝ → ℂ) x‖) := by
        rw [hderiv, hbinom, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * SchwartzMap.seminorm ℝ j 1 phi := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℝ j 1 phi x
    _ ≤ phiDerivDecayConst N := by rw [phiDerivDecayConst]; linarith

/-- The `L²`-normalized wave packet adapted to the tile `P`, with Fourier support in the middle
half of `P.freqLeft`. -/
def wavePacket (P : Tile) (x : ℝ) : ℂ :=
  (((2 : ℝ) ^ (-(P.k : ℝ) / 2) : ℝ) : ℂ) *
    Complex.exp (↑(2 * π * P.freqLeftCenter * x) * Complex.I) *
    phi ((x - P.spatialCenter) / P.spatialLen)

lemma wavePacket_def (P : Tile) (x : ℝ) :
    wavePacket P x =
      (((2 : ℝ) ^ (-(P.k : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (↑(2 * π * P.freqLeftCenter * x) * Complex.I) *
        phi ((x - P.spatialCenter) / P.spatialLen) := by
  rfl

lemma continuous_wavePacket (P : Tile) : Continuous (wavePacket P) := by
  unfold wavePacket
  have h1 : Continuous fun x : ℝ ↦
      Complex.exp (↑(2 * π * P.freqLeftCenter * x) * Complex.I) := by fun_prop
  have h2 : Continuous fun x : ℝ ↦ phi ((x - P.spatialCenter) / P.spatialLen) :=
    phi.continuous.comp ((continuous_id.sub continuous_const).div_const _)
  exact (continuous_const.mul h1).mul h2

lemma norm_wavePacket_le (N : ℕ) (P : Tile) (x : ℝ) :
    ‖wavePacket P x‖ ≤
      phiDecayConst N * (2 : ℝ) ^ (-(P.k : ℝ) / 2) * P.weight N x := by
  rw [wavePacket_def, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have hphi := norm_phi_le N ((x - P.spatialCenter) / P.spatialLen)
  rw [abs_div, abs_of_pos P.spatialLen_pos] at hphi
  calc (2 : ℝ) ^ (-(P.k : ℝ) / 2) * ‖phi ((x - P.spatialCenter) / P.spatialLen)‖
      ≤ (2 : ℝ) ^ (-(P.k : ℝ) / 2) *
          (phiDecayConst N * (1 + |x - P.spatialCenter| / P.spatialLen) ^ (-(N : ℝ))) :=
        mul_le_mul_of_nonneg_left hphi (Real.rpow_nonneg zero_le_two _)
    _ = phiDecayConst N * (2 : ℝ) ^ (-(P.k : ℝ) / 2) * P.weight N x := by
        rw [Tile.weight_eq, bumpWeight_def, Tile.spatialLen_eq]; ring

/-- Lipschitz smoothness of a modulated wave packet `x ↦ e^{-2π i ξ₀ x} wavePacket P x` for
`ξ₀ ∈ P.freqInt` and `|x - y| ≤ |I_P|`. -/
lemma norm_modulated_wavePacket_sub_le (N : ℕ) {P : Tile} {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ P.freqInt)
    {x y : ℝ} (hxy : |x - y| ≤ P.spatialLen) :
    ‖Complex.exp (↑(-2 * π * ξ₀ * x) * Complex.I) * wavePacket P x -
      Complex.exp (↑(-2 * π * ξ₀ * y) * Complex.I) * wavePacket P y‖ ≤
      (2 ^ N * (2 * π * phiDecayConst N + phiDerivDecayConst N)) *
        (|x - y| / P.spatialLen) * (2 : ℝ) ^ (-(P.k : ℝ) / 2) * P.weight N y := by
  set ψ : ℝ → ℂ := fun t ↦
    Complex.exp (↑(-2 * π * ξ₀ * t) * Complex.I) * wavePacket P t
  have hψ_eq : ∀ t : ℝ, ψ t =
      (((2 : ℝ) ^ (-(P.k : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.exp (↑(2 * π * (P.freqLeftCenter - ξ₀) * t) * Complex.I) *
          phi ((t - P.spatialCenter) / P.spatialLen)) := by
    intro t
    simp only [ψ, wavePacket_def]
    calc Complex.exp (↑(-2 * π * ξ₀ * t) * Complex.I) *
          ((((2 : ℝ) ^ (-(P.k : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (↑(2 * π * P.freqLeftCenter * t) * Complex.I) *
            phi ((t - P.spatialCenter) / P.spatialLen))
        = (((2 : ℝ) ^ (-(P.k : ℝ) / 2) : ℝ) : ℂ) *
            ((Complex.exp (↑(-2 * π * ξ₀ * t) * Complex.I) *
              Complex.exp (↑(2 * π * P.freqLeftCenter * t) * Complex.I)) *
              phi ((t - P.spatialCenter) / P.spatialLen)) := by ring
      _ = _ := by
          rw [← Complex.exp_add]
          congr 4; push_cast; ring
  have hderiv : ∀ t : ℝ, HasDerivAt ψ
      ((((2 : ℝ) ^ (-(P.k : ℝ) / 2) : ℝ) : ℂ) *
        ((↑(2 * π * (P.freqLeftCenter - ξ₀)) * Complex.I *
            Complex.exp (↑(2 * π * (P.freqLeftCenter - ξ₀) * t) * Complex.I)) *
          phi ((t - P.spatialCenter) / P.spatialLen) +
          Complex.exp (↑(2 * π * (P.freqLeftCenter - ξ₀) * t) * Complex.I) *
            (deriv (phi : ℝ → ℂ) ((t - P.spatialCenter) / P.spatialLen) *
              ((P.spatialLen⁻¹ : ℝ) : ℂ)))) t := by
    intro t
    have hfun : ψ = fun s ↦
        (((2 : ℝ) ^ (-(P.k : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (↑(2 * π * (P.freqLeftCenter - ξ₀) * s) * Complex.I) *
            phi ((s - P.spatialCenter) / P.spatialLen)) := funext hψ_eq
    rw [hfun]
    have hlin1 : HasDerivAt (fun s : ℝ ↦ (↑(2 * π * (P.freqLeftCenter - ξ₀) * s) : ℂ) * Complex.I)
        (↑(2 * π * (P.freqLeftCenter - ξ₀)) * Complex.I) t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ (2 * π * (P.freqLeftCenter - ξ₀)) * s)
          (2 * π * (P.freqLeftCenter - ξ₀)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * π * (P.freqLeftCenter - ξ₀))
      simpa [mul_assoc] using (h0.ofReal_comp).mul_const Complex.I
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (↑(2 * π * (P.freqLeftCenter - ξ₀) * s) *
        Complex.I))
        (Complex.exp (↑(2 * π * (P.freqLeftCenter - ξ₀) * t) * Complex.I) *
          (↑(2 * π * (P.freqLeftCenter - ξ₀)) * Complex.I)) t := hlin1.cexp
    have hlin2 : HasDerivAt (fun s : ℝ ↦ (s - P.spatialCenter) / P.spatialLen)
        P.spatialLen⁻¹ t := by
      simpa [div_eq_mul_inv] using
        ((hasDerivAt_id t).sub_const P.spatialCenter).div_const P.spatialLen
    have hphi_d : HasDerivAt (phi : ℝ → ℂ)
        (deriv (phi : ℝ → ℂ) ((t - P.spatialCenter) / P.spatialLen))
        ((t - P.spatialCenter) / P.spatialLen) :=
      (phi.differentiableAt).hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ phi ((s - P.spatialCenter) / P.spatialLen))
        (deriv (phi : ℝ → ℂ) ((t - P.spatialCenter) / P.spatialLen) *
          ((P.spatialLen⁻¹ : ℝ) : ℂ)) t := by
      simpa [Function.comp_def, Complex.real_smul, mul_comm] using hphi_d.scomp t hlin2
    have hmul := (hexp.mul hcomp).const_mul (((2 : ℝ) ^ (-(P.k : ℝ) / 2) : ℝ) : ℂ)
    convert hmul using 1
    ring
  have hbd : ∀ t ∈ Set.uIcc y x,
      ‖deriv ψ t‖ ≤
        (2 ^ N * (2 * π * phiDecayConst N + phiDerivDecayConst N)) *
          P.spatialLen⁻¹ * (2 : ℝ) ^ (-(P.k : ℝ) / 2) * P.weight N y := by
    intro t ht
    rw [(hderiv t).deriv]
    have hlen : (0 : ℝ) < P.spatialLen := P.spatialLen_pos
    have h2k : (0 : ℝ) < (2 : ℝ) ^ P.k := two_zpow_pos P.k
    have hfreq : |P.freqLeftCenter - ξ₀| ≤ P.spatialLen⁻¹ := by
      rw [Tile.spatialLen_eq, ← zpow_neg]
      exact Tile.abs_freqLeftCenter_sub_le hξ₀
    have hdist_ty : |t - y| ≤ P.spatialLen := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith)]
        have : x - y ≤ |x - y| := le_abs_self _
        linarith
      · rw [abs_of_nonpos (by linarith)]
        have : -(x - y) ≤ |x - y| := neg_le_abs _
        linarith
    have hwt : P.weight N t ≤ 2 ^ N * P.weight N y := by
      rw [Tile.weight_eq, Tile.weight_eq, bumpWeight_def, bumpWeight_def]
      have htri : |y - P.spatialCenter| ≤ |t - P.spatialCenter| + |t - y| := by
        have : y - P.spatialCenter = (t - P.spatialCenter) - (t - y) := by ring
        rw [this]; exact abs_sub _ _
      have hrat : 1 + |y - P.spatialCenter| / (2 : ℝ) ^ P.k ≤
          2 * (1 + |t - P.spatialCenter| / (2 : ℝ) ^ P.k) := by
        have hd1 : |y - P.spatialCenter| / (2 : ℝ) ^ P.k ≤
            |t - P.spatialCenter| / (2 : ℝ) ^ P.k + 1 := by
          calc |y - P.spatialCenter| / (2 : ℝ) ^ P.k
              ≤ (|t - P.spatialCenter| + |t - y|) / (2 : ℝ) ^ P.k :=
                div_le_div_of_nonneg_right htri h2k.le
            _ = |t - P.spatialCenter| / (2 : ℝ) ^ P.k + |t - y| / (2 : ℝ) ^ P.k := add_div _ _ _
            _ ≤ |t - P.spatialCenter| / (2 : ℝ) ^ P.k + 1 := by
                gcongr
                exact (div_le_one h2k).2 (by simpa [Tile.spatialLen_eq] using hdist_ty)
        have hnn := div_nonneg (abs_nonneg (t - P.spatialCenter)) h2k.le
        linarith
      have ha : 0 < 1 + |t - P.spatialCenter| / (2 : ℝ) ^ P.k := by
        have := div_nonneg (abs_nonneg (t - P.spatialCenter)) h2k.le; linarith
      have hb : 0 < 1 + |y - P.spatialCenter| / (2 : ℝ) ^ P.k := by
        have := div_nonneg (abs_nonneg (y - P.spatialCenter)) h2k.le; linarith
      have hpow := Real.rpow_le_rpow_of_nonpos hb hrat (by simp : (-(N : ℝ)) ≤ 0)
      rw [Real.mul_rpow zero_le_two ha.le, Real.rpow_neg zero_le_two, Real.rpow_natCast] at hpow
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      calc (1 + |t - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ (-(N : ℝ))
          = (2 : ℝ) ^ N * (((2 : ℝ) ^ N)⁻¹ *
              (1 + |t - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ (-(N : ℝ))) := by
            rw [← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul]
        _ ≤ (2 : ℝ) ^ N * (1 + |y - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ (-(N : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow h2pos.le
    have hphi1 := norm_phi_le N ((t - P.spatialCenter) / P.spatialLen)
    have hphi2 := norm_deriv_phi_le N ((t - P.spatialCenter) / P.spatialLen)
    rw [abs_div, abs_of_pos hlen] at hphi1 hphi2
    have hterm :
        ‖(↑(2 * π * (P.freqLeftCenter - ξ₀)) * Complex.I *
            Complex.exp (↑(2 * π * (P.freqLeftCenter - ξ₀) * t) * Complex.I)) *
          phi ((t - P.spatialCenter) / P.spatialLen) +
          Complex.exp (↑(2 * π * (P.freqLeftCenter - ξ₀) * t) * Complex.I) *
            (deriv (phi : ℝ → ℂ) ((t - P.spatialCenter) / P.spatialLen) *
              ((P.spatialLen⁻¹ : ℝ) : ℂ))‖ ≤
        (2 * π * phiDecayConst N + phiDerivDecayConst N) * P.spatialLen⁻¹ * P.weight N t := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs, abs_of_pos (two_pos : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos (inv_pos.2 hlen), one_mul]
      have h1 : 2 * π * |P.freqLeftCenter - ξ₀| *
            ‖phi ((t - P.spatialCenter) / P.spatialLen)‖ ≤
          2 * π * phiDecayConst N * P.spatialLen⁻¹ * P.weight N t := by
        rw [Tile.weight_eq, bumpWeight_def, Tile.spatialLen_eq]
        have hnn1 : 0 ≤ 2 * π * |P.freqLeftCenter - ξ₀| := by positivity
        calc 2 * π * |P.freqLeftCenter - ξ₀| *
              ‖phi ((t - P.spatialCenter) / P.spatialLen)‖
            ≤ 2 * π * |P.freqLeftCenter - ξ₀| *
              (phiDecayConst N * (1 + |t - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ (-(N : ℝ))) :=
              mul_le_mul_of_nonneg_left hphi1 hnn1
          _ ≤ 2 * π * ((2 : ℝ) ^ P.k)⁻¹ *
              (phiDecayConst N * (1 + |t - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ (-(N : ℝ))) := by
              have hnn2 : 0 ≤ phiDecayConst N *
                  (1 + |t - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ (-(N : ℝ)) := by
                have := phiDecayConst_pos N; positivity
              have hfreq' : |P.freqLeftCenter - ξ₀| ≤ ((2 : ℝ) ^ P.k)⁻¹ := by
                simpa [Tile.spatialLen_eq] using hfreq
              gcongr
          _ = 2 * π * phiDecayConst N * ((2 : ℝ) ^ P.k)⁻¹ *
              (1 + |t - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ (-(N : ℝ)) := by ring
      have h2 : ‖deriv (phi : ℝ → ℂ) ((t - P.spatialCenter) / P.spatialLen)‖ * P.spatialLen⁻¹ ≤
          phiDerivDecayConst N * P.spatialLen⁻¹ * P.weight N t := by
        rw [Tile.weight_eq, bumpWeight_def, Tile.spatialLen_eq]
        calc ‖deriv (phi : ℝ → ℂ) ((t - P.spatialCenter) / P.spatialLen)‖ * ((2 : ℝ) ^ P.k)⁻¹
            ≤ phiDerivDecayConst N *
                (1 + |t - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ (-(N : ℝ)) * ((2 : ℝ) ^ P.k)⁻¹ :=
              mul_le_mul_of_nonneg_right hphi2 (inv_pos.2 h2k).le
          _ = phiDerivDecayConst N * ((2 : ℝ) ^ P.k)⁻¹ *
                (1 + |t - P.spatialCenter| / (2 : ℝ) ^ P.k) ^ (-(N : ℝ)) := by ring
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
    have hc_nn : 0 ≤ (2 * π * phiDecayConst N + phiDerivDecayConst N) * P.spatialLen⁻¹ := by
      have := phiDecayConst_pos N
      have := phiDerivDecayConst_pos N
      positivity
    calc (2 : ℝ) ^ (-(P.k : ℝ) / 2) *
          ‖(↑(2 * π * (P.freqLeftCenter - ξ₀)) * Complex.I *
              Complex.exp (↑(2 * π * (P.freqLeftCenter - ξ₀) * t) * Complex.I)) *
            phi ((t - P.spatialCenter) / P.spatialLen) +
            Complex.exp (↑(2 * π * (P.freqLeftCenter - ξ₀) * t) * Complex.I) *
              (deriv (phi : ℝ → ℂ) ((t - P.spatialCenter) / P.spatialLen) *
                ((P.spatialLen⁻¹ : ℝ) : ℂ))‖
        ≤ (2 : ℝ) ^ (-(P.k : ℝ) / 2) *
            ((2 * π * phiDecayConst N + phiDerivDecayConst N) * P.spatialLen⁻¹ * P.weight N t) :=
          mul_le_mul_of_nonneg_left hterm (Real.rpow_nonneg zero_le_two _)
      _ ≤ (2 : ℝ) ^ (-(P.k : ℝ) / 2) *
            ((2 * π * phiDecayConst N + phiDerivDecayConst N) * P.spatialLen⁻¹ *
              (2 ^ N * P.weight N y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwt hc_nn)
            (Real.rpow_nonneg zero_le_two _)
      _ = (2 ^ N * (2 * π * phiDecayConst N + phiDerivDecayConst N)) *
            P.spatialLen⁻¹ * (2 : ℝ) ^ (-(P.k : ℝ) / 2) * P.weight N y := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hderiv t).differentiableAt) hbd (convex_uIcc y x)
    (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  rw [Real.norm_eq_abs] at hmvt
  calc ‖ψ x - ψ y‖
      ≤ (2 ^ N * (2 * π * phiDecayConst N + phiDerivDecayConst N)) *
          P.spatialLen⁻¹ * (2 : ℝ) ^ (-(P.k : ℝ) / 2) * P.weight N y * |x - y| := hmvt
    _ = (2 ^ N * (2 * π * phiDecayConst N + phiDerivDecayConst N)) *
          (|x - y| / P.spatialLen) * (2 : ℝ) ^ (-(P.k : ℝ) / 2) * P.weight N y := by
        rw [div_eq_mul_inv]; ring

lemma integrable_wavePacket (P : Tile) : Integrable (wavePacket P) volume := by
  refine ((integrable_bumpWeight (N := 2) le_rfl P.k P.spatialCenter).const_mul
    (phiDecayConst 2 * (2 : ℝ) ^ (-(P.k : ℝ) / 2))).mono'
    (continuous_wavePacket P).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  simpa [Tile.weight_eq] using norm_wavePacket_le 2 P x

lemma integrable_norm_sq_wavePacket (P : Tile) :
    Integrable (fun x : ℝ ↦ ‖wavePacket P x‖ ^ 2) volume := by
  refine ((integrable_bumpWeight (N := 2) le_rfl P.k P.spatialCenter).const_mul
    ((phiDecayConst 1 * (2 : ℝ) ^ (-(P.k : ℝ) / 2)) ^ 2)).mono'
    ((continuous_wavePacket P).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := norm_wavePacket_le 1 P x
  calc ‖wavePacket P x‖ ^ 2
      ≤ (phiDecayConst 1 * (2 : ℝ) ^ (-(P.k : ℝ) / 2) * P.weight 1 x) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (phiDecayConst 1 * (2 : ℝ) ^ (-(P.k : ℝ) / 2)) ^ 2 *
          (bumpWeight 1 P.k P.spatialCenter x * bumpWeight 1 P.k P.spatialCenter x) := by
        rw [Tile.weight_eq]; ring
    _ = (phiDecayConst 1 * (2 : ℝ) ^ (-(P.k : ℝ) / 2)) ^ 2 *
          bumpWeight 2 P.k P.spatialCenter x := by
        rw [← bumpWeight_mul_add 1 1]

lemma memLp_two_wavePacket (P : Tile) : MemLp (wavePacket P) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_wavePacket P).aestronglyMeasurable]
  exact integrable_norm_sq_wavePacket P

/-! ### 5. Fourier Transform, Parseval, and Orthogonality of Wave Packets -/

/-- Exact formula for the Fourier transform of `wavePacket P`. -/
lemma fourier_wavePacket (P : Tile) (ξ : ℝ) :
    𝓕 (wavePacket P) ξ =
      (((2 : ℝ) ^ ((P.k : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (↑(-2 * π * P.spatialCenter * (ξ - P.freqLeftCenter)) * Complex.I) *
        phiHat (P.spatialLen * (ξ - P.freqLeftCenter)) := by
  rw [Real.fourier_eq']
  have hlen : (0 : ℝ) < P.spatialLen := P.spatialLen_pos
  have hshift :
      ∫ x : ℝ, Complex.exp (↑(-2 * π * inner ℝ x ξ) * Complex.I) • wavePacket P x =
        ∫ y : ℝ, Complex.exp (↑(-2 * π * (y + P.spatialCenter) * ξ) * Complex.I) *
          wavePacket P (y + P.spatialCenter) := by
    have h1 := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun x : ℝ ↦ Complex.exp (↑(-2 * π * (x * ξ)) * Complex.I) * wavePacket P x)
      P.spatialCenter
    calc ∫ x : ℝ, Complex.exp (↑(-2 * π * inner ℝ x ξ) * Complex.I) • wavePacket P x
        = ∫ x : ℝ, Complex.exp (↑(-2 * π * (x * ξ)) * Complex.I) * wavePacket P x := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm x ξ]
      _ = ∫ y : ℝ, Complex.exp (↑(-2 * π * ((y + P.spatialCenter) * ξ)) * Complex.I) *
            wavePacket P (y + P.spatialCenter) := h1.symm
      _ = ∫ y : ℝ, Complex.exp (↑(-2 * π * (y + P.spatialCenter) * ξ) * Complex.I) *
            wavePacket P (y + P.spatialCenter) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [mul_assoc (-2 * π)]
  rw [hshift]
  have hscale := Measure.integral_comp_mul_left
    (fun u : ℝ ↦
      Complex.exp (↑(-2 * π * (P.spatialLen * u + P.spatialCenter) * ξ) * Complex.I) *
        wavePacket P (P.spatialLen * u + P.spatialCenter))
    P.spatialLen⁻¹
  have hscale' :
      ∫ y : ℝ, Complex.exp (↑(-2 * π * (y + P.spatialCenter) * ξ) * Complex.I) *
          wavePacket P (y + P.spatialCenter) =
        P.spatialLen •
          ∫ u : ℝ, Complex.exp (↑(-2 * π * (P.spatialLen * u + P.spatialCenter) * ξ) * Complex.I) *
            wavePacket P (P.spatialLen * u + P.spatialCenter) := by
    have hcomp :
        (fun y : ℝ ↦
          Complex.exp (↑(-2 * π * (P.spatialLen * (P.spatialLen⁻¹ * y) + P.spatialCenter) * ξ) *
            Complex.I) * wavePacket P (P.spatialLen * (P.spatialLen⁻¹ * y) + P.spatialCenter)) =
        fun y : ℝ ↦
          Complex.exp (↑(-2 * π * (y + P.spatialCenter) * ξ) * Complex.I) *
            wavePacket P (y + P.spatialCenter) := by
      ext y; rw [mul_inv_cancel_left₀ hlen.ne']
    rw [← hcomp, hscale, inv_inv, abs_of_pos hlen]
  rw [hscale']
  have hpow : (P.spatialLen : ℂ) * (((2 : ℝ) ^ (-(P.k : ℝ) / 2) : ℝ) : ℂ) =
      (((2 : ℝ) ^ ((P.k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Tile.spatialLen_eq, ← Real.rpow_intCast, ← Real.rpow_add two_pos]
    congr 2; ring
  have hphi :
      ∫ u : ℝ, Complex.exp (↑(-2 * π * (u * (P.spatialLen * (ξ - P.freqLeftCenter)))) * Complex.I) *
          phi u = phiHat (P.spatialLen * (ξ - P.freqLeftCenter)) := by
    rw [← fourier_phi_apply, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm u _]
  rw [← hphi, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [wavePacket_def, add_sub_cancel_right, mul_div_cancel_left₀ u hlen.ne']
  calc (P.spatialLen : ℂ) *
        (Complex.exp (↑(-2 * π * (P.spatialLen * u + P.spatialCenter) * ξ) * Complex.I) *
          ((((2 : ℝ) ^ (-(P.k : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (↑(2 * π * P.freqLeftCenter * (P.spatialLen * u + P.spatialCenter)) *
              Complex.I) * phi u))
      = ((P.spatialLen : ℂ) * (((2 : ℝ) ^ (-(P.k : ℝ) / 2) : ℝ) : ℂ)) *
          (Complex.exp (↑(-2 * π * (P.spatialLen * u + P.spatialCenter) * ξ) * Complex.I) *
            Complex.exp (↑(2 * π * P.freqLeftCenter * (P.spatialLen * u + P.spatialCenter)) *
              Complex.I)) * phi u := by ring
    _ = (((2 : ℝ) ^ ((P.k : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (↑(-2 * π * P.spatialCenter * (ξ - P.freqLeftCenter)) * Complex.I) *
            Complex.exp (↑(-2 * π * (u * (P.spatialLen * (ξ - P.freqLeftCenter)))) * Complex.I)) *
          phi u := by
        rw [hpow, ← Complex.exp_add, ← Complex.exp_add]
        congr 3; push_cast; ring
    _ = _ := by ring

lemma fourier_wavePacket_eq_zero_of_abs_ge {P : Tile} {ξ : ℝ}
    (hξ : (1 / 8 : ℝ) * (2 : ℝ) ^ (-P.k) ≤ |ξ - P.freqLeftCenter|) :
    𝓕 (wavePacket P) ξ = 0 := by
  rw [fourier_wavePacket]
  have h1 : 1 / 8 ≤ |P.spatialLen * (ξ - P.freqLeftCenter)| := by
    rw [abs_mul, abs_of_pos P.spatialLen_pos, Tile.spatialLen_eq]
    have hmul : (2 : ℝ) ^ P.k * (2 : ℝ) ^ (-P.k) = 1 := by
      rw [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
    calc (1 / 8 : ℝ) = (2 : ℝ) ^ P.k * ((1 / 8 : ℝ) * (2 : ℝ) ^ (-P.k)) := by
          rw [← mul_assoc, mul_comm ((2 : ℝ) ^ P.k), mul_assoc, hmul, mul_one]
      _ ≤ (2 : ℝ) ^ P.k * |ξ - P.freqLeftCenter| :=
          mul_le_mul_of_nonneg_left hξ (two_zpow_pos P.k).le
  rw [phiHat_eq_zero_of_abs_ge h1, mul_zero]

lemma fourier_wavePacket_eq_zero_of_not_mem_freqLeft {P : Tile} {ξ : ℝ}
    (hξ : ξ ∉ P.freqLeft) : 𝓕 (wavePacket P) ξ = 0 := by
  refine fourier_wavePacket_eq_zero_of_abs_ge ?_
  rw [Tile.freqLeft_eq, dyadicInt_def, mem_Ico, not_and_or, not_le, not_lt] at hξ
  rw [Tile.freqLeftCenter_eq_formula]
  have h2 : (2 : ℝ) ^ (-P.k - 1) = (2 : ℝ) ^ (-P.k) / 2 := by
    rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_neg_one, div_eq_mul_inv]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-P.k) := two_zpow_pos (-P.k)
  rw [h2, Int.cast_mul, Int.cast_ofNat] at hξ
  rcases hξ with hlt | hge
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith

lemma wavePacket_eq_fourierInv_fourier (P : Tile) (x : ℝ) :
    wavePacket P x =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * (ξ * x)) * Complex.I) * 𝓕 (wavePacket P) ξ := by
  have hlen : (0 : ℝ) < P.spatialLen := P.spatialLen_pos
  have hsub := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun η : ℝ ↦
      Complex.exp (↑(2 * π * ((η + P.freqLeftCenter) * x)) * Complex.I) *
        𝓕 (wavePacket P) (η + P.freqLeftCenter)) P.freqLeftCenter
  have hshift :
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * (ξ * x)) * Complex.I) * 𝓕 (wavePacket P) ξ =
        ∫ η : ℝ, Complex.exp (↑(2 * π * ((η + P.freqLeftCenter) * x)) * Complex.I) *
          𝓕 (wavePacket P) (η + P.freqLeftCenter) := by
    simpa [sub_add_cancel] using hsub
  rw [hshift]
  have hscale := Measure.integral_comp_mul_left
    (fun t : ℝ ↦
      Complex.exp (↑(2 * π * ((P.spatialLen⁻¹ * t + P.freqLeftCenter) * x)) * Complex.I) *
        𝓕 (wavePacket P) (P.spatialLen⁻¹ * t + P.freqLeftCenter)) P.spatialLen
  have hscale' :
      ∫ η : ℝ, Complex.exp (↑(2 * π * ((η + P.freqLeftCenter) * x)) * Complex.I) *
          𝓕 (wavePacket P) (η + P.freqLeftCenter) =
        P.spatialLen⁻¹ •
          ∫ t : ℝ, Complex.exp (↑(2 * π * ((P.spatialLen⁻¹ * t + P.freqLeftCenter) * x)) *
            Complex.I) * 𝓕 (wavePacket P) (P.spatialLen⁻¹ * t + P.freqLeftCenter) := by
    have hcomp :
        (fun η : ℝ ↦
          Complex.exp (↑(2 * π * ((P.spatialLen⁻¹ * (P.spatialLen * η) + P.freqLeftCenter) * x)) *
            Complex.I) *
            𝓕 (wavePacket P) (P.spatialLen⁻¹ * (P.spatialLen * η) + P.freqLeftCenter)) =
        fun η : ℝ ↦
          Complex.exp (↑(2 * π * ((η + P.freqLeftCenter) * x)) * Complex.I) *
            𝓕 (wavePacket P) (η + P.freqLeftCenter) := by
      ext η; rw [inv_mul_cancel_left₀ hlen.ne']
    rw [← hcomp, hscale, abs_of_pos (inv_pos.2 hlen)]
  rw [hscale', wavePacket_def, phi_apply_eq_fourierInv, Complex.real_smul,
    ← integral_const_mul, ← integral_const_mul]
  have hpow : ((P.spatialLen⁻¹ : ℝ) : ℂ) * (((2 : ℝ) ^ ((P.k : ℝ) / 2) : ℝ) : ℂ) =
      (((2 : ℝ) ^ (-(P.k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Tile.spatialLen_eq, ← Real.rpow_intCast, ← Real.rpow_neg two_pos.le,
      ← Real.rpow_add two_pos]
    congr 2; ring
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [fourier_wavePacket, add_sub_cancel_right, mul_inv_cancel_left₀ hlen.ne']
  calc (((2 : ℝ) ^ (-(P.k : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (↑(2 * π * P.freqLeftCenter * x) * Complex.I) *
        (Complex.exp (↑(2 * π * (t * ((x - P.spatialCenter) / P.spatialLen))) * Complex.I) *
          phiHat t)
      = (((2 : ℝ) ^ (-(P.k : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (↑(2 * π * P.freqLeftCenter * x) * Complex.I) *
            Complex.exp (↑(2 * π * (t * ((x - P.spatialCenter) / P.spatialLen))) * Complex.I)) *
          phiHat t := by ring
    _ = (((P.spatialLen⁻¹ : ℝ) : ℂ) * (((2 : ℝ) ^ ((P.k : ℝ) / 2) : ℝ) : ℂ)) *
          (Complex.exp (↑(2 * π * ((P.spatialLen⁻¹ * t + P.freqLeftCenter) * x)) * Complex.I) *
            Complex.exp (↑(-2 * π * P.spatialCenter * (P.spatialLen⁻¹ * t)) * Complex.I)) *
          phiHat t := by
        rw [hpow, ← Complex.exp_add, ← Complex.exp_add]
        congr 3; push_cast; ring
    _ = _ := by ring

lemma integrable_fourier_wavePacket (P : Tile) : Integrable (𝓕 (wavePacket P)) volume := by
  have hcont : Continuous (𝓕 (wavePacket P)) := by
    have : 𝓕 (wavePacket P) = fun ξ ↦
        (((2 : ℝ) ^ ((P.k : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (↑(-2 * π * P.spatialCenter * (ξ - P.freqLeftCenter)) * Complex.I) *
          phiHat (P.spatialLen * (ξ - P.freqLeftCenter)) :=
      funext (fourier_wavePacket P)
    rw [this]
    have h1 : Continuous fun ξ : ℝ ↦
        Complex.exp (↑(-2 * π * P.spatialCenter * (ξ - P.freqLeftCenter)) * Complex.I) := by
      fun_prop
    have h2 : Continuous fun ξ : ℝ ↦ phiHat (P.spatialLen * (ξ - P.freqLeftCenter)) :=
      phiHat.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
    exact (continuous_const.mul h1).mul h2
  have hsupp : HasCompactSupport (𝓕 (wavePacket P)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := P.freqLeftCenter - (2 : ℝ) ^ (-P.k))
        (b := P.freqLeftCenter + (2 : ℝ) ^ (-P.k))) ?_
    intro ξ hξ
    by_contra hnot
    apply hξ
    refine fourier_wavePacket_eq_zero_of_abs_ge ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-P.k) := two_zpow_pos (-P.k)
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Parseval's identity for any pair of wave packets. -/
lemma integral_wavePacket_mul_conj (P P' : Tile) :
    ∫ x : ℝ, wavePacket P x * star (wavePacket P' x) =
      ∫ ξ : ℝ, 𝓕 (wavePacket P) ξ * star (𝓕 (wavePacket P') ξ) := by
  have hconj : ∀ x : ℝ, star (wavePacket P' x) =
      ∫ ξ : ℝ, Complex.exp (↑(-2 * π * (x * ξ)) * Complex.I) * star (𝓕 (wavePacket P') ξ) := by
    intro x
    rw [wavePacket_eq_fourierInv_fourier P' x, Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [map_mul, ← Complex.exp_conj]
    congr 1
    simp [map_ofNat, mul_comm, mul_left_comm, mul_assoc]
  have hfub : Integrable
      (Function.uncurry fun x ξ : ℝ ↦
        wavePacket P x *
          (Complex.exp (↑(-2 * π * (x * ξ)) * Complex.I) * star (𝓕 (wavePacket P') ξ)))
      (volume.prod volume) := by
    have hprod := (integrable_wavePacket P).norm.mul_prod (integrable_fourier_wavePacket P').norm
    refine hprod.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · have h1 : Continuous fun p : ℝ × ℝ ↦ wavePacket P p.1 :=
        (continuous_wavePacket P).comp continuous_fst
      have h2 : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (↑(-2 * π * (p.1 * p.2)) * Complex.I) := by fun_prop
      have h3 : Continuous fun p : ℝ × ℝ ↦ star (𝓕 (wavePacket P') p.2) :=
        (continuous_star.comp (by
          have : 𝓕 (wavePacket P') = fun ξ ↦
              (((2 : ℝ) ^ ((P'.k : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp (↑(-2 * π * P'.spatialCenter * (ξ - P'.freqLeftCenter)) * Complex.I) *
                phiHat (P'.spatialLen * (ξ - P'.freqLeftCenter)) :=
            funext (fourier_wavePacket P')
          rw [this]
          have ha : Continuous fun ξ : ℝ ↦
              Complex.exp (↑(-2 * π * P'.spatialCenter * (ξ - P'.freqLeftCenter)) *
                Complex.I) := by
            fun_prop
          have hb : Continuous fun ξ : ℝ ↦
              phiHat (P'.spatialLen * (ξ - P'.freqLeftCenter)) :=
            phiHat.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
          exact (continuous_const.mul ha).mul hb)).comp continuous_snd
      exact (h1.mul (h2.mul h3)).aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_star]
      exact le_rfl
  calc ∫ x : ℝ, wavePacket P x * star (wavePacket P' x)
      = ∫ x : ℝ, ∫ ξ : ℝ,
          wavePacket P x *
            (Complex.exp (↑(-2 * π * (x * ξ)) * Complex.I) * star (𝓕 (wavePacket P') ξ)) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [hconj x, ← integral_const_mul]
    _ = ∫ ξ : ℝ, ∫ x : ℝ,
          wavePacket P x *
            (Complex.exp (↑(-2 * π * (x * ξ)) * Complex.I) * star (𝓕 (wavePacket P') ξ)) :=
        MeasureTheory.integral_integral_swap hfub
    _ = ∫ ξ : ℝ, 𝓕 (wavePacket P) ξ * star (𝓕 (wavePacket P') ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        conv_rhs => rw [Real.fourier_eq']
        rw [← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm x ξ]
        ring

/-- Wave packets with disjoint lower frequency halves `ω_{P_1}` are orthogonal in `L²(ℝ)`. -/
lemma integral_wavePacket_mul_conj_eq_zero {P P' : Tile}
    (h : Disjoint P.freqLeft P'.freqLeft) :
    ∫ x : ℝ, wavePacket P x * star (wavePacket P' x) = 0 := by
  rw [integral_wavePacket_mul_conj]
  refine MeasureTheory.integral_eq_zero_of_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [Pi.zero_apply]
  by_cases hξ : ξ ∈ P.freqLeft
  · have hnot : ξ ∉ P'.freqLeft := Set.disjoint_left.1 h hξ
    rw [fourier_wavePacket_eq_zero_of_not_mem_freqLeft hnot, star_zero, mul_zero]
  · rw [fourier_wavePacket_eq_zero_of_not_mem_freqLeft hξ, zero_mul]

/-- Off-diagonal inner-product decay bound for wave packets with `P'.k ≤ P.k`. -/
lemma norm_integral_wavePacket_mul_conj_le (N : ℕ) {P P' : Tile} (hk : P'.k ≤ P.k) :
    ‖∫ x : ℝ, wavePacket P x * star (wavePacket P' x)‖ ≤
      (2 * phiDecayConst N * phiDecayConst (N + 2)) *
        (2 : ℝ) ^ (((P'.k : ℝ) - (P.k : ℝ)) / 2) *
        bumpWeight N P.k P.spatialCenter P'.spatialCenter := by
  have hint : Integrable (fun x : ℝ ↦
      (phiDecayConst N * phiDecayConst (N + 2) *
        (2 : ℝ) ^ (-(P.k : ℝ) / 2) * (2 : ℝ) ^ (-(P'.k : ℝ) / 2) *
        bumpWeight N P.k P.spatialCenter P'.spatialCenter) *
        bumpWeight 2 P'.k P'.spatialCenter x) volume :=
    (integrable_bumpWeight le_rfl P'.k P'.spatialCenter).const_mul _
  have hpt : ∀ x : ℝ, ‖wavePacket P x * star (wavePacket P' x)‖ ≤
      (phiDecayConst N * phiDecayConst (N + 2) *
        (2 : ℝ) ^ (-(P.k : ℝ) / 2) * (2 : ℝ) ^ (-(P'.k : ℝ) / 2) *
        bumpWeight N P.k P.spatialCenter P'.spatialCenter) *
        bumpWeight 2 P'.k P'.spatialCenter x := by
    intro x
    rw [norm_mul, norm_star]
    have h1 := norm_wavePacket_le N P x
    have h2 := norm_wavePacket_le (N + 2) P' x
    have htri := bumpWeight_triangle N hk P'.spatialCenter P.spatialCenter x
    rw [Tile.weight_eq] at h1
    rw [Tile.weight_eq, bumpWeight_mul_add N 2] at h2
    have hnn_a : 0 ≤ phiDecayConst N * (2 : ℝ) ^ (-(P.k : ℝ) / 2) *
        bumpWeight N P.k P.spatialCenter x := by
      have := phiDecayConst_pos N
      have := bumpWeight_pos N P.k P.spatialCenter x
      positivity
    calc ‖wavePacket P x‖ * ‖wavePacket P' x‖
        ≤ (phiDecayConst N * (2 : ℝ) ^ (-(P.k : ℝ) / 2) * bumpWeight N P.k P.spatialCenter x) *
            (phiDecayConst (N + 2) * (2 : ℝ) ^ (-(P'.k : ℝ) / 2) *
              (bumpWeight N P'.k P'.spatialCenter x * bumpWeight 2 P'.k P'.spatialCenter x)) :=
          mul_le_mul h1 h2 (norm_nonneg _) hnn_a
      _ = phiDecayConst N * phiDecayConst (N + 2) *
            (2 : ℝ) ^ (-(P.k : ℝ) / 2) * (2 : ℝ) ^ (-(P'.k : ℝ) / 2) *
            (bumpWeight N P.k P.spatialCenter x * bumpWeight N P'.k P'.spatialCenter x) *
            bumpWeight 2 P'.k P'.spatialCenter x := by ring
      _ ≤ phiDecayConst N * phiDecayConst (N + 2) *
            (2 : ℝ) ^ (-(P.k : ℝ) / 2) * (2 : ℝ) ^ (-(P'.k : ℝ) / 2) *
            bumpWeight N P.k P.spatialCenter P'.spatialCenter *
            bumpWeight 2 P'.k P'.spatialCenter x := by
          have hnn : 0 ≤ phiDecayConst N * phiDecayConst (N + 2) *
              (2 : ℝ) ^ (-(P.k : ℝ) / 2) * (2 : ℝ) ^ (-(P'.k : ℝ) / 2) := by
            have := phiDecayConst_pos N
            have := phiDecayConst_pos (N + 2)
            positivity
          have hnn2 : 0 ≤ bumpWeight 2 P'.k P'.spatialCenter x := (bumpWeight_pos 2 _ _ _).le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hnn) hnn2
  have hpow : (2 : ℝ) ^ (-(P.k : ℝ) / 2) * (2 : ℝ) ^ (-(P'.k : ℝ) / 2) * (2 : ℝ) ^ P'.k =
      (2 : ℝ) ^ (((P'.k : ℝ) - (P.k : ℝ)) / 2) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; ring
  calc ‖∫ x : ℝ, wavePacket P x * star (wavePacket P' x)‖
      ≤ ∫ x : ℝ, ‖wavePacket P x * star (wavePacket P' x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, (phiDecayConst N * phiDecayConst (N + 2) *
          (2 : ℝ) ^ (-(P.k : ℝ) / 2) * (2 : ℝ) ^ (-(P'.k : ℝ) / 2) *
          bumpWeight N P.k P.spatialCenter P'.spatialCenter) *
          bumpWeight 2 P'.k P'.spatialCenter x := by
        refine integral_mono ?_ hint hpt
        exact hint.mono' (((continuous_wavePacket P).mul
          (continuous_star.comp (continuous_wavePacket P'))).norm).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt x)
    _ = (phiDecayConst N * phiDecayConst (N + 2) *
          (2 : ℝ) ^ (-(P.k : ℝ) / 2) * (2 : ℝ) ^ (-(P'.k : ℝ) / 2) *
          bumpWeight N P.k P.spatialCenter P'.spatialCenter) *
          (2 * (2 : ℝ) ^ P'.k) := by
        rw [MeasureTheory.integral_const_mul, integral_bumpWeight_two]
    _ = (2 * phiDecayConst N * phiDecayConst (N + 2)) *
          ((2 : ℝ) ^ (-(P.k : ℝ) / 2) * (2 : ℝ) ^ (-(P'.k : ℝ) / 2) * (2 : ℝ) ^ P'.k) *
          bumpWeight N P.k P.spatialCenter P'.spatialCenter := by ring
    _ = (2 * phiDecayConst N * phiDecayConst (N + 2)) *
          (2 : ℝ) ^ (((P'.k : ℝ) - (P.k : ℝ)) / 2) *
          bumpWeight N P.k P.spatialCenter P'.spatialCenter := by rw [hpow]

/-- Parseval's identity for finite linear combinations of wave packets. -/
lemma integral_norm_sq_sum_wavePacket (S : Finset Tile) (c : Tile → ℂ) :
    ∫ x : ℝ, ‖∑ P ∈ S, c P * wavePacket P x‖ ^ 2 =
      ∫ ξ : ℝ, ‖∑ P ∈ S, c P * 𝓕 (wavePacket P) ξ‖ ^ 2 := by
  have hint_prod : ∀ P P' : Tile,
      Integrable (fun x : ℝ ↦ (c P * wavePacket P x) * star (c P' * wavePacket P' x)) volume := by
    intro P P'
    have h2 : Integrable (fun x : ℝ ↦ ‖wavePacket P x‖ * ‖wavePacket P' x‖) volume :=
      (memLp_two_wavePacket P).norm.integrable_mul (memLp_two_wavePacket P').norm
    refine (h2.const_mul (‖c P‖ * ‖c P'‖)).mono'
      (((continuous_const.mul (continuous_wavePacket P)).mul
        (continuous_star.comp
          (continuous_const.mul (continuous_wavePacket P')))).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    simp only [norm_mul, norm_star]
    nlinarith [norm_nonneg (c P), norm_nonneg (c P'), norm_nonneg (wavePacket P x),
      norm_nonneg (wavePacket P' x)]
  have hint_fprod : ∀ P P' : Tile,
      Integrable (fun ξ : ℝ ↦
        (c P * 𝓕 (wavePacket P) ξ) * star (c P' * 𝓕 (wavePacket P') ξ)) volume := by
    intro P P'
    have hbdd : ∀ ξ : ℝ, ‖𝓕 (wavePacket P') ξ‖ ≤ (2 : ℝ) ^ ((P'.k : ℝ) / 2) := by
      intro ξ
      rw [fourier_wavePacket, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      calc (2 : ℝ) ^ ((P'.k : ℝ) / 2) * ‖phiHat (P'.spatialLen * (ξ - P'.freqLeftCenter))‖
          ≤ (2 : ℝ) ^ ((P'.k : ℝ) / 2) * 1 :=
            mul_le_mul_of_nonneg_left (norm_phiHat_le_one _) (Real.rpow_nonneg zero_le_two _)
        _ = (2 : ℝ) ^ ((P'.k : ℝ) / 2) := mul_one _
    refine ((integrable_fourier_wavePacket P).norm.const_mul
      (‖c P‖ * ‖c P'‖ * (2 : ℝ) ^ ((P'.k : ℝ) / 2))).mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · exact (((integrable_fourier_wavePacket P).const_mul (c P)).aestronglyMeasurable.mul
        ((integrable_fourier_wavePacket P').const_mul (c P')).aestronglyMeasurable.star)
    · simp only [norm_mul, norm_star]
      calc ‖c P‖ * ‖𝓕 (wavePacket P) ξ‖ * (‖c P'‖ * ‖𝓕 (wavePacket P') ξ‖)
          ≤ ‖c P‖ * ‖𝓕 (wavePacket P) ξ‖ * (‖c P'‖ * (2 : ℝ) ^ ((P'.k : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbdd ξ) (norm_nonneg _))
              (by positivity)
        _ = ‖c P‖ * ‖c P'‖ * (2 : ℝ) ^ ((P'.k : ℝ) / 2) * ‖𝓕 (wavePacket P) ξ‖ := by ring
  have hcx :
      ((∫ x : ℝ, ‖∑ P ∈ S, c P * wavePacket P x‖ ^ 2 : ℝ) : ℂ) =
        ((∫ ξ : ℝ, ‖∑ P ∈ S, c P * 𝓕 (wavePacket P) ξ‖ ^ 2 : ℝ) : ℂ) := by
    have h1_int := Complex.ofRealCLM.integral_comp_comm
      (φ := fun x : ℝ ↦ ‖∑ P ∈ S, c P * wavePacket P x‖ ^ 2)
      (by
        have hsum : Integrable (fun x : ℝ ↦
            ((‖∑ P ∈ S, c P * wavePacket P x‖ ^ 2 : ℝ) : ℂ)) volume := by
          have heq : (fun x : ℝ ↦ ((‖∑ P ∈ S, c P * wavePacket P x‖ ^ 2 : ℝ) : ℂ)) =
              fun x ↦ ∑ P ∈ S, ∑ P' ∈ S,
                (c P * wavePacket P x) * star (c P' * wavePacket P' x) := by
            ext x
            rw [Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_mul]
            refine Finset.sum_congr rfl fun P _ ↦ ?_
            rw [map_sum, Finset.mul_sum]; rfl
          rw [heq]
          exact MeasureTheory.integrable_finsetSum S fun P _ ↦
            MeasureTheory.integrable_finsetSum S fun P' _ ↦ hint_prod P P'
        simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using hsum.norm)
    have h2_int := Complex.ofRealCLM.integral_comp_comm
      (φ := fun ξ : ℝ ↦ ‖∑ P ∈ S, c P * 𝓕 (wavePacket P) ξ‖ ^ 2)
      (by
        have hsum : Integrable (fun ξ : ℝ ↦
            ((‖∑ P ∈ S, c P * 𝓕 (wavePacket P) ξ‖ ^ 2 : ℝ) : ℂ)) volume := by
          have heq : (fun ξ : ℝ ↦ ((‖∑ P ∈ S, c P * 𝓕 (wavePacket P) ξ‖ ^ 2 : ℝ) : ℂ)) =
              fun ξ ↦ ∑ P ∈ S, ∑ P' ∈ S,
                (c P * 𝓕 (wavePacket P) ξ) * star (c P' * 𝓕 (wavePacket P') ξ) := by
            ext ξ
            rw [Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_mul]
            refine Finset.sum_congr rfl fun P _ ↦ ?_
            rw [map_sum, Finset.mul_sum]; rfl
          rw [heq]
          exact MeasureTheory.integrable_finsetSum S fun P _ ↦
            MeasureTheory.integrable_finsetSum S fun P' _ ↦ hint_fprod P P'
        simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using hsum.norm)
    change Complex.ofRealCLM (∫ x : ℝ, ‖∑ P ∈ S, c P * wavePacket P x‖ ^ 2) =
      Complex.ofRealCLM (∫ ξ : ℝ, ‖∑ P ∈ S, c P * 𝓕 (wavePacket P) ξ‖ ^ 2)
    rw [← h1_int, ← h2_int]
    have hlhs : ∀ x : ℝ, Complex.ofRealCLM (‖∑ P ∈ S, c P * wavePacket P x‖ ^ 2) =
        ∑ P ∈ S, ∑ P' ∈ S, (c P * wavePacket P x) * star (c P' * wavePacket P' x) := by
      intro x
      change ((‖∑ P ∈ S, c P * wavePacket P x‖ ^ 2 : ℝ) : ℂ) = _
      rw [Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_mul]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [map_sum, Finset.mul_sum]; rfl
    have hrhs : ∀ ξ : ℝ, Complex.ofRealCLM (‖∑ P ∈ S, c P * 𝓕 (wavePacket P) ξ‖ ^ 2) =
        ∑ P ∈ S, ∑ P' ∈ S, (c P * 𝓕 (wavePacket P) ξ) * star (c P' * 𝓕 (wavePacket P') ξ) := by
      intro ξ
      change ((‖∑ P ∈ S, c P * 𝓕 (wavePacket P) ξ‖ ^ 2 : ℝ) : ℂ) = _
      rw [Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_mul]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [map_sum, Finset.mul_sum]; rfl
    simp_rw [hlhs, hrhs]
    rw [MeasureTheory.integral_finsetSum S fun P _ ↦
          MeasureTheory.integrable_finsetSum S fun P' _ ↦ hint_prod P P',
        MeasureTheory.integral_finsetSum S fun P _ ↦
          MeasureTheory.integrable_finsetSum S fun P' _ ↦ hint_fprod P P']
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum S fun P' _ ↦ hint_prod P P',
        MeasureTheory.integral_finsetSum S fun P' _ ↦ hint_fprod P P']
    refine Finset.sum_congr rfl fun P' _ ↦ ?_
    have h1 : (fun x : ℝ ↦ (c P * wavePacket P x) * star (c P' * wavePacket P' x)) =
        fun x : ℝ ↦ (c P * star (c P')) * (wavePacket P x * star (wavePacket P' x)) := by
      ext x; simp only [star_mul']; ring
    have h2 : (fun ξ : ℝ ↦ (c P * 𝓕 (wavePacket P) ξ) * star (c P' * 𝓕 (wavePacket P') ξ)) =
        fun ξ : ℝ ↦ (c P * star (c P')) * (𝓕 (wavePacket P) ξ * star (𝓕 (wavePacket P') ξ)) := by
      ext ξ; simp only [star_mul']; ring
    rw [h1, h2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_wavePacket_mul_conj]
  exact Complex.ofReal_injective hcx

/-- The `L²`-norm of a single wave packet is at most `1`. -/
lemma integral_norm_sq_wavePacket_le_one (P : Tile) :
    ∫ x : ℝ, ‖wavePacket P x‖ ^ 2 ≤ 1 := by
  have h1 := integral_norm_sq_sum_wavePacket {P} (fun _ ↦ 1)
  simp only [Finset.sum_singleton, one_mul] at h1
  rw [h1]
  have hpt : ∀ ξ : ℝ, ‖𝓕 (wavePacket P) ξ‖ ^ 2 ≤
      (2 : ℝ) ^ P.k * Set.indicator P.freqLeft (1 : ℝ → ℝ) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ P.freqLeft
    · rw [Set.indicator_of_mem hξ, Pi.one_apply, mul_one, fourier_wavePacket, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
        Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow]
      have hsq : ((2 : ℝ) ^ ((P.k : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ P.k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        norm_num
      rw [hsq]
      calc (2 : ℝ) ^ P.k * ‖phiHat (P.spatialLen * (ξ - P.freqLeftCenter))‖ ^ 2
          ≤ (2 : ℝ) ^ P.k * 1 ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_phiHat_le_one _) 2)
              (two_zpow_pos P.k).le
        _ = (2 : ℝ) ^ P.k := by ring
    · rw [Set.indicator_of_notMem hξ, mul_zero,
        fourier_wavePacket_eq_zero_of_not_mem_freqLeft hξ, norm_zero, sq, zero_mul]
  have hint_ind : Integrable (fun ξ : ℝ ↦
      (2 : ℝ) ^ P.k * Set.indicator P.freqLeft (1 : ℝ → ℝ) ξ) volume := by
    refine (integrable_indicator_iff (measurableSet_dyadicInt _ _)).2 ?_ |>.const_mul _
    exact integrableOn_const (by rw [volume_dyadicInt]; exact ENNReal.ofReal_lt_top.ne)
  have hint_lhs : Integrable (fun ξ : ℝ ↦ ‖𝓕 (wavePacket P) ξ‖ ^ 2) volume :=
    hint_ind.mono' ((integrable_fourier_wavePacket P).norm.aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ξ)
  calc ∫ ξ : ℝ, ‖𝓕 (wavePacket P) ξ‖ ^ 2
      ≤ ∫ ξ : ℝ, (2 : ℝ) ^ P.k * Set.indicator P.freqLeft (1 : ℝ → ℝ) ξ :=
        integral_mono hint_lhs hint_ind hpt
    _ = (2 : ℝ) ^ P.k * (2 : ℝ) ^ (-P.k - 1) := by
        rw [MeasureTheory.integral_const_mul, Tile.freqLeft_eq,
          MeasureTheory.integral_indicator_one (measurableSet_dyadicInt _ _),
          Measure.real_def, volume_dyadicInt,
          ENNReal.toReal_ofReal (two_zpow_pos _).le]
    _ = 1 / 2 := by
        rw [← zpow_add₀ two_ne_zero]
        have : P.k + (-P.k - 1) = -1 := by omega
        rw [this, zpow_neg_one, one_div]
    _ ≤ 1 := by norm_num

end CarlesonHunt

end
