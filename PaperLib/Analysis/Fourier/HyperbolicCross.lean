module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Analysis.InnerProductSpace.MercerKernel
public import TauCeti.Analysis.Fourier.Monomial

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Encodable.Basic
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Step Hyperbolic Crosses, Weighted Torus Hilbert Spaces, and Babenko–Mityagin Tail Bounds

This module develops dyadic frequency blocks $\rho(\mathbf{s})$, step hyperbolic crosses
$\Omega_\ell$, trigonometric polynomial spaces $Q_\ell$, weighted Fourier reproducing kernel Hilbert
spaces $H^w(\mathbb{T}^d)$, non-increasing singular-value rearrangements on $\mathbb{Z}^d$, and the
two-sided Babenko–Mityagin hyperbolic-cross singular-value tail asymptotics on
$H^s_{\mathrm{mix}}(\mathbb{T}^d)$ under standard Lean axioms.

## Main definitions

* `PaperLib.Fourier.torusHaarMeasure`: normalized product Haar probability measure on
  `UnitAddTorus (Fin d)`.
* `PaperLib.Fourier.dyadicIntBlock`, `PaperLib.Fourier.dyadicFreqBlock`,
  `PaperLib.Fourier.profileShell`, `PaperLib.Fourier.stepHyperbolicCross`,
  `PaperLib.Fourier.hyperbolicCrossSubspace`: dyadic blocks $\rho(\mathbf{s})$, step hyperbolic
  crosses $\Omega_\ell$, and trigonometric subspaces $Q_\ell$.
* `PaperLib.Fourier.nonincreasingFreqEquiv`, `PaperLib.Fourier.weightedTorusMercerSeries`:
  non-increasing rearrangement $\pi \colon \mathbb{N} \simeq \mathbb{Z}^d$ of $w(\mathbf{k})^{-1}$
  and canonical `MercerSeries` for $H^w(\mathbb{T}^d)$.
* `PaperLib.Fourier.mixedSobolevWeight`, `PaperLib.Fourier.maxFreqWeight`: mixed Sobolev weight
  $\prod_{j=1}^d (1 + |k_j|)^s$ and maximum-frequency weight $\prod_{j=1}^d \max(1, |k_j|)^r$.

## Main results

* `PaperLib.Fourier.card_dyadicFreqBlock`, `PaperLib.Fourier.card_stepHyperbolicCross_bounds`,
  `PaperLib.Fourier.eChristoffel_sq_hyperbolicCrossSubspace`: exact block size
  $|\rho(\mathbf{s})| = 2^{|\mathbf{s}|_1}$, two-sided step hyperbolic cross cardinality bounds, and
  $\Lambda(Q_\ell)^2 = |\Omega_\ell|$.
* `PaperLib.Fourier.tsum_singularVal_sq_le_compl` and
  `PaperLib.Fourier.card_sub_mul_le_tsum_singularVal_sq`: variational upper and lower bounds for
  the rearranged tail $\sum_{j \ge 0} \sigma_{m+j}^2$.
* `PaperLib.Fourier.babenko_mityagin_mixedSobolev_tail_bounds`: two-sided Babenko–Mityagin tail
  asymptotics $\sum_{j \ge 0} \sigma_{m+j}^2 \asymp_{s, d} m^{-2s+1} (\log_2 m)^{2s(d-1)}$ for all
  $m \ge 2$ and $s > 1/2$.

## References

* K. I. Babenko, *About the approximation of periodic functions of many variables by trigonometric
  polynomials*, Dokl. Akad. Nauk SSSR **132** (1960), 247–250.
* B. S. Mityagin, *Approximation of functions in $L^p$ and $C$ spaces on the torus*, Mat. Sb.
  **58(100)** (1962), 397–414.
* D. Dũng, V. Temlyakov, and T. Ullrich, *Hyperbolic Cross Approximation*, Advanced Courses in
  Mathematics — CRM Barcelona, Birkhäuser/Springer, Cham, 2018,
  `doi:10.1007/978-3-319-92240-9`.
-/

public section

noncomputable section

open MeasureTheory Filter Set PaperLib.Approximation PaperLib.InnerProductSpace
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace PaperLib.Fourier

/-! ### 1. Product Haar probability measure on the $d$-torus -/

/-- Normalized product Haar probability measure on `UnitAddTorus (Fin d)`, agreeing definitionally
with the torus measure used by `UnitAddTorus.mFourierLp` and `UnitAddTorus.mFourierCoeff`. -/
abbrev torusHaarMeasure (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle

/-- `torusHaarMeasure d` is a probability measure for every `d : ℕ`. -/
instance isProbabilityMeasure_torusHaarMeasure (d : ℕ) :
    IsProbabilityMeasure (torusHaarMeasure d) :=
  inferInstance

/-- Membership of `UnitAddTorus.mFourier k` in $L_2(\mathbb{T}^d)$. -/
theorem memLp_mFourier (d : ℕ) (k : Fin d → ℤ) :
    MemLp (UnitAddTorus.mFourier k) 2 (torusHaarMeasure d) :=
  MemLp.of_bound (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ (UnitAddTorus.norm_mFourier_apply k x).le)

/-- Orthonormality of `(UnitAddTorus.mFourier k)_{k ∈ ℤ^d}` in $L_2(\mathbb{T}^d)$. -/
theorem orthonormal_mFourier_torus (d : ℕ) :
    Orthonormal ℂ fun k : Fin d → ℤ ↦
      (memLp_mFourier d k).toLp (UnitAddTorus.mFourier k) := by
  have heq : (fun k : Fin d → ℤ ↦ (memLp_mFourier d k).toLp (UnitAddTorus.mFourier k)) =
      UnitAddTorus.mFourierLp (d := Fin d) 2 := by
    ext1 k
    apply Lp.ext
    filter_upwards [(memLp_mFourier d k).coeFn_toLp,
      UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 k] with x hx1 hx2
    rw [hx1, hx2]
  rw [heq]
  exact UnitAddTorus.orthonormal_mFourier (d := Fin d)

/-! ### 2. Dyadic frequency blocks $\rho(\mathbf{s})$ and step hyperbolic crosses $\Omega_\ell$ -/

private def negNatEmb : ℕ ↪ ℤ :=
  ⟨fun m : ℕ ↦ -((m : ℤ)), fun _a _b h ↦ Nat.cast_injective (neg_inj.mp h)⟩

@[simp]
private lemma negNatEmb_apply (m : ℕ) : negNatEmb m = -((m : ℤ)) := rfl

/-- Univariate dyadic frequency block: `{0}` for `r = 0`, and
`{k ∈ ℤ : 2^(r-1) ≤ |k| < 2^r}` for `r ≥ 1`. -/
def dyadicIntBlock : ℕ → Finset ℤ
  | 0 => {0}
  | r + 1 =>
    let posHalf : Finset ℤ := (Finset.Ico (2 ^ r) (2 ^ (r + 1))).map
      ⟨Nat.cast, Nat.cast_injective⟩
    let negHalf : Finset ℤ := (Finset.Ico (2 ^ r) (2 ^ (r + 1))).map negNatEmb
    posHalf.disjUnion negHalf (by
      rw [Finset.disjoint_left]
      intro z hz_pos hz_neg
      rw [Finset.mem_map] at hz_pos hz_neg
      obtain ⟨a, ha, rfl⟩ := hz_pos
      obtain ⟨b, _, heq⟩ := hz_neg
      have ha_pos : 0 < a := lt_of_lt_of_le (Nat.two_pow_pos r) (Finset.mem_Ico.mp ha).1
      simp only [Function.Embedding.coeFn_mk, negNatEmb_apply] at heq
      omega)

/-- Exact cardinality `|dyadicIntBlock r| = 2^r`. -/
@[simp]
theorem card_dyadicIntBlock (r : ℕ) : (dyadicIntBlock r).card = 2 ^ r := by
  cases r with
  | zero => simp [dyadicIntBlock]
  | succ r =>
    simp only [dyadicIntBlock, Finset.card_disjUnion, Finset.card_map, Nat.card_Ico]
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
    omega

/-- Dyadic level of a single integer frequency `k : ℤ`. -/
def intFreqLevel (k : ℤ) : ℕ :=
  if k = 0 then 0 else Nat.log 2 k.natAbs + 1

/-- Membership in `dyadicIntBlock r` holds if and only if `intFreqLevel k = r`. -/
theorem mem_dyadicIntBlock_iff (r : ℕ) (k : ℤ) :
    k ∈ dyadicIntBlock r ↔ intFreqLevel k = r := by
  cases r with
  | zero =>
    simp only [dyadicIntBlock, Finset.mem_singleton, intFreqLevel]
    split_ifs with hk
    · simp [hk]
    · simp [hk]
  | succ r =>
    simp only [dyadicIntBlock, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_Ico,
      Function.Embedding.coeFn_mk, intFreqLevel]
    constructor
    · rintro (⟨m, ⟨hm1, hm2⟩, rfl⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩)
      · have hm_pos : 0 < m := lt_of_lt_of_le (Nat.two_pow_pos r) hm1
        have hm0 : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        simp only [hm0, ↓reduceIte, Int.natAbs_natCast, add_left_inj]
        exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, hm_pos.ne'⟩)).mpr ⟨hm1, hm2⟩
      · have hm_pos : 0 < m := lt_of_lt_of_le (Nat.two_pow_pos r) hm1
        have hm0 : -((m : ℤ)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hm_pos.ne')
        simp only [negNatEmb_apply, hm0, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast,
          add_left_inj]
        exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, hm_pos.ne'⟩)).mpr ⟨hm1, hm2⟩
    · intro h
      by_cases hk0 : k = 0
      · simp [hk0] at h
      simp only [hk0, ↓reduceIte, add_left_inj] at h
      have hbounds : 2 ^ r ≤ k.natAbs ∧ k.natAbs < 2 ^ (r + 1) := by
        rw [← h]
        exact ⟨Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hk0),
          Nat.lt_pow_succ_log_self (by norm_num) k.natAbs⟩
      rcases le_or_gt 0 k with hnonneg | hneg
      · left
        exact ⟨k.natAbs, hbounds, Int.natAbs_of_nonneg hnonneg⟩
      · right
        refine ⟨k.natAbs, hbounds, ?_⟩
        rw [negNatEmb_apply]
        have hnp := Int.ofNat_natAbs_of_nonpos hneg.le
        linarith

/-- Coordinatewise dyadic profile $\mathbf{s}(\mathbf{k}) \in \mathbb{N}^d$ of $\mathbf{k} \in
\mathbb{Z}^d$. -/
@[expose]
def freqProfile {d : ℕ} (k : Fin d → ℤ) : Fin d → ℕ :=
  fun j ↦ intFreqLevel (k j)

/-- Multivariate dyadic frequency block $\rho(\mathbf{s}) \subseteq \mathbb{Z}^d$. -/
@[expose]
def dyadicFreqBlock {d : ℕ} (s : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j : Fin d ↦ dyadicIntBlock (s j)

/-- Membership in `dyadicFreqBlock s` holds iff `freqProfile k = s`. -/
theorem mem_dyadicFreqBlock_iff {d : ℕ} (s : Fin d → ℕ) (k : Fin d → ℤ) :
    k ∈ dyadicFreqBlock s ↔ freqProfile k = s := by
  simp only [dyadicFreqBlock, Fintype.mem_piFinset, mem_dyadicIntBlock_iff, funext_iff,
    freqProfile]

/-- Coordinatewise characterization of membership in `dyadicFreqBlock s`. -/
theorem mem_dyadicFreqBlock_pi_iff {d : ℕ} (s : Fin d → ℕ) (k : Fin d → ℤ) :
    k ∈ dyadicFreqBlock s ↔ ∀ j : Fin d, k j ∈ dyadicIntBlock (s j) := by
  simp only [dyadicFreqBlock, Fintype.mem_piFinset]

/-- Exact cardinality $|\rho(\mathbf{s})| = 2^{|\mathbf{s}|_1}$. -/
@[simp]
theorem card_dyadicFreqBlock {d : ℕ} (s : Fin d → ℕ) :
    (dyadicFreqBlock s).card = 2 ^ (∑ j : Fin d, s j) := by
  rw [dyadicFreqBlock, Fintype.card_piFinset]
  simp_rw [card_dyadicIntBlock]
  rw [Finset.prod_pow_eq_pow_sum]

/-- Two-sided frequency bounds on `dyadicIntBlock r`:
for `k ∈ dyadicIntBlock r`, `2^r ≤ 2 * max 1 |k|` and `1 + |k| ≤ 2^r` (when `r ≥ 1`; `1` at `r =
  0`). -/
theorem int_bounds_of_mem_dyadicIntBlock {r : ℕ} {k : ℤ} (hk : k ∈ dyadicIntBlock r) :
    (2 : ℝ) ^ r ≤ 2 * (max 1 k.natAbs : ℝ) ∧
      (max 1 k.natAbs : ℝ) ≤ (1 + k.natAbs : ℝ) ∧
      (1 + k.natAbs : ℝ) ≤ (2 : ℝ) ^ r := by
  rw [mem_dyadicIntBlock_iff] at hk
  cases r with
  | zero =>
    have hk0 : k = 0 := by
      by_contra hne
      simp [intFreqLevel, hne] at hk
    subst hk0
    norm_num
  | succ r =>
    have hk0 : k ≠ 0 := by
      intro h0; simp [intFreqLevel, h0] at hk
    simp only [intFreqLevel, hk0, ↓reduceIte, add_left_inj] at hk
    have hlo : 2 ^ r ≤ k.natAbs := hk ▸ Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hk0)
    have hhi : k.natAbs < 2 ^ (r + 1) := hk ▸ Nat.lt_pow_succ_log_self (by norm_num) k.natAbs
    have h1 : 1 ≤ k.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk0)
    have hmax_real : max (1 : ℝ) (k.natAbs : ℝ) = (k.natAbs : ℝ) :=
      max_eq_right (by exact_mod_cast h1)
    refine ⟨?_, ?_, ?_⟩
    · rw [hmax_real, pow_succ']
      have hc : ((2 ^ r : ℕ) : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hlo
      push_cast at hc
      linarith
    · rw [hmax_real]
      linarith
    · have hle_nat : 1 + k.natAbs ≤ 2 ^ (r + 1) := by omega
      exact_mod_cast hle_nat

/-- Finite set of profiles $\mathbf{s} \in \mathbb{N}^d$ with $\sum_{j=1}^d s_j = \ell$. -/
def profileShell (d ℓ : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (ℓ + 1)).filter
    fun s ↦ (∑ j : Fin d, s j) = ℓ

/-- Membership in `profileShell d ℓ` holds iff `∑ j, s j = ℓ`. -/
theorem mem_profileShell_iff {d ℓ : ℕ} (s : Fin d → ℕ) :
    s ∈ profileShell d ℓ ↔ (∑ j : Fin d, s j) = ℓ := by
  simp only [profileShell, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ ?_, h⟩⟩
  have hle : s j ≤ ∑ i : Fin d, s i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- Upper bound `|profileShell d ℓ| ≤ (ℓ + 1) ^ (d - 1)` for `d ≥ 1`. -/
theorem card_profileShell_le {d : ℕ} (hd : 0 < d) (ℓ : ℕ) :
    (profileShell d ℓ).card ≤ (ℓ + 1) ^ (d - 1) := by
  let proj : {s : Fin d → ℕ // s ∈ profileShell d ℓ} → (Fin (d - 1) → Fin (ℓ + 1)) :=
    fun s i ↦ ⟨s.1 ⟨i.1, by omega⟩, by
      have hsum := (mem_profileShell_iff s.1).mp s.2
      have hle : s.1 ⟨i.1, by omega⟩ ≤ ∑ j : Fin d, s.1 j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      omega⟩
  have hinj : Function.Injective proj := by
    intro s₁ s₂ h
    ext1
    have hsum₁ := (mem_profileShell_iff s₁.1).mp s₁.2
    have hsum₂ := (mem_profileShell_iff s₂.1).mp s₂.2
    have hagree : ∀ j : Fin d, j.1 < d - 1 → s₁.1 j = s₂.1 j := by
      intro j hj
      have hi := congrFun h ⟨j.1, hj⟩
      exact Fin.mk.inj hi
    -- Split `Fin d` into `j.1 = d - 1` and `j.1 < d - 1`
    let lastIdx : Fin d := ⟨d - 1, by omega⟩
    have hlast_val : lastIdx.1 = d - 1 := rfl
    have hcompl₁ := Finset.add_sum_erase Finset.univ s₁.1 (Finset.mem_univ lastIdx)
    have hcompl₂ := Finset.add_sum_erase Finset.univ s₂.1 (Finset.mem_univ lastIdx)
    have herase_eq : ∑ j ∈ Finset.univ.erase lastIdx, s₁.1 j =
        ∑ j ∈ Finset.univ.erase lastIdx, s₂.1 j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ lastIdx := (Finset.mem_erase.mp hj).1
      have hlt : j.1 < d - 1 := by
        by_contra hge
        exact hne (Fin.ext (by omega))
      exact hagree j hlt
    have hlast : s₁.1 lastIdx = s₂.1 lastIdx := by omega
    ext j
    by_cases hj : j.1 < d - 1
    · exact hagree j hj
    · have hj_eq : j = lastIdx := Fin.ext (by omega)
      rw [hj_eq, hlast]
  calc
    (profileShell d ℓ).card = Fintype.card {s : Fin d → ℕ // s ∈ profileShell d ℓ} :=
      (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Fin (d - 1) → Fin (ℓ + 1)) := Fintype.card_le_of_injective proj hinj
    _ = (ℓ + 1) ^ (d - 1) := by simp

/-- Lower bound `(ℓ / d + 1) ^ (d - 1) ≤ |profileShell d ℓ|` for `d ≥ 1` and all `ℓ : ℕ`. -/
theorem le_card_profileShell {d : ℕ} (hd : 0 < d) (ℓ : ℕ) :
    (ℓ / d + 1) ^ (d - 1) ≤ (profileShell d ℓ).card := by
  let embed : (Fin (d - 1) → Fin (ℓ / d + 1)) → {s : Fin d → ℕ // s ∈ profileShell d ℓ} :=
    fun u ↦ ⟨fun j ↦ if h : j.1 < d - 1 then (u ⟨j.1, h⟩).1
        else ℓ - ∑ i : Fin (d - 1), (u i).1, by
      rw [mem_profileShell_iff]
      let lastIdx : Fin d := ⟨d - 1, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastIdx)]
      have hlast : ¬ lastIdx.1 < d - 1 := by simp [lastIdx]
      simp only [hlast, ↓reduceDIte]
      have herase : (∑ j ∈ Finset.univ.erase lastIdx,
          if h : j.1 < d - 1 then (u ⟨j.1, h⟩).1 else ℓ - ∑ i : Fin (d - 1), (u i).1) =
          ∑ i : Fin (d - 1), (u i).1 := by
        refine Finset.sum_bij (fun j hj ↦ ⟨j.1, by
            have hne : j ≠ lastIdx := (Finset.mem_erase.mp hj).1
            by_contra hge
            exact hne (Fin.ext (by omega))⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
              have := Fin.mk.inj h; omega, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj ↦ by
            have hne : j ≠ lastIdx := (Finset.mem_erase.mp hj).1
            have hlt : j.1 < d - 1 := by
              by_contra hge; exact hne (Fin.ext (by omega))
            simp [hlt])
      rw [herase]
      have hsum_le : ∑ i : Fin (d - 1), (u i).1 ≤ (d - 1) * (ℓ / d) := by
        calc
          ∑ i : Fin (d - 1), (u i).1 ≤ ∑ _ : Fin (d - 1), (ℓ / d) :=
            Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (u i).2
          _ = (d - 1) * (ℓ / d) := by simp
      have hd_mul : (d - 1) * (ℓ / d) ≤ ℓ :=
        (Nat.mul_le_mul_right _ (Nat.sub_le d 1)).trans (Nat.mul_div_le ℓ d)
      omega⟩
  have hinj : Function.Injective embed := by
    intro u₁ u₂ h
    ext i
    have hval := congrFun (Subtype.mk.inj h) ⟨i.1, by omega⟩
    simpa [embed, i.2] using hval
  calc
    (ℓ / d + 1) ^ (d - 1) = Fintype.card (Fin (d - 1) → Fin (ℓ / d + 1)) := by simp
    _ ≤ Fintype.card {s : Fin d → ℕ // s ∈ profileShell d ℓ} :=
      Fintype.card_le_of_injective embed hinj
    _ = (profileShell d ℓ).card := Fintype.card_coe _

/-- Frequency shell $\bigcup_{|\mathbf{s}|_1 = \ell} \rho(\mathbf{s})$ at exact level $\ell$. -/
@[expose]
def freqShell (d ℓ : ℕ) : Finset (Fin d → ℤ) :=
  (profileShell d ℓ).biUnion dyadicFreqBlock

/-- Membership in `freqShell d ℓ` holds iff `∑ j, freqProfile k j = ℓ`. -/
theorem mem_freqShell_iff {d ℓ : ℕ} (k : Fin d → ℤ) :
    k ∈ freqShell d ℓ ↔ (∑ j : Fin d, freqProfile k j) = ℓ := by
  simp only [freqShell, Finset.mem_biUnion, mem_profileShell_iff, mem_dyadicFreqBlock_iff]
  exact ⟨fun ⟨s, hs, hk⟩ ↦ hk ▸ hs, fun h ↦ ⟨freqProfile k, h, rfl⟩⟩

/-- Exact cardinality of `freqShell d ℓ`: `|profileShell d ℓ| * 2^ℓ`. -/
@[simp]
theorem card_freqShell (d ℓ : ℕ) :
    (freqShell d ℓ).card = (profileShell d ℓ).card * 2 ^ ℓ := by
  rw [freqShell, Finset.card_biUnion]
  · have hterm : ∀ s ∈ profileShell d ℓ, (dyadicFreqBlock s).card = 2 ^ ℓ := by
      intro s hs
      rw [card_dyadicFreqBlock, (mem_profileShell_iff s).mp hs]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  · intro s₁ _ s₂ _ hne
    change Disjoint (dyadicFreqBlock s₁) (dyadicFreqBlock s₂)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [mem_dyadicFreqBlock_iff] at hk₁ hk₂
    exact hne (hk₁.symm.trans hk₂)

/-- Summation over `freqShell d ℓ` decomposes over `s ∈ profileShell d ℓ` and
`dyadicFreqBlock s`. -/
theorem sum_freqShell {M_add : Type*} [AddCommMonoid M_add] (d ℓ : ℕ)
    (g : (Fin d → ℤ) → M_add) :
    ∑ k ∈ freqShell d ℓ, g k =
      ∑ s ∈ profileShell d ℓ, ∑ k ∈ dyadicFreqBlock s, g k := by
  refine Finset.sum_biUnion fun s₁ _ s₂ _ hne ↦ ?_
  change Disjoint (dyadicFreqBlock s₁) (dyadicFreqBlock s₂)
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [mem_dyadicFreqBlock_iff] at hk₁ hk₂
  exact hne (hk₁.symm.trans hk₂)

/-- Step hyperbolic cross $\Omega_\ell := \bigsqcup_{m \le \ell} \bigcup_{|\mathbf{s}|_1 = m}
\rho(\mathbf{s})$. -/
@[expose]
def stepHyperbolicCross (d ℓ : ℕ) : Finset (Fin d → ℤ) :=
  (Finset.range (ℓ + 1)).biUnion (freqShell d)

/-- Membership in `stepHyperbolicCross d ℓ` holds iff `∑ j, freqProfile k j ≤ ℓ`. -/
theorem mem_stepHyperbolicCross_iff {d ℓ : ℕ} (k : Fin d → ℤ) :
    k ∈ stepHyperbolicCross d ℓ ↔ (∑ j : Fin d, freqProfile k j) ≤ ℓ := by
  simp only [stepHyperbolicCross, Finset.mem_biUnion, Finset.mem_range, mem_freqShell_iff]
  exact ⟨fun ⟨m, hm, hk⟩ ↦ by omega, fun h ↦ ⟨_, Nat.lt_succ_of_le h, rfl⟩⟩

/-- Two-sided cardinality bounds on `stepHyperbolicCross d ℓ` (`d ≥ 1`):
`(ℓ / d + 1)^(d - 1) * 2^ℓ ≤ |Ω_ℓ| ≤ 2 * (ℓ + 1)^(d - 1) * 2^ℓ`. -/
theorem card_stepHyperbolicCross_bounds {d : ℕ} (hd : 0 < d) (ℓ : ℕ) :
    (ℓ / d + 1) ^ (d - 1) * 2 ^ ℓ ≤ (stepHyperbolicCross d ℓ).card ∧
      (stepHyperbolicCross d ℓ).card ≤ 2 * (ℓ + 1) ^ (d - 1) * 2 ^ ℓ := by
  have hdisj : ((Finset.range (ℓ + 1) : Set ℕ)).PairwiseDisjoint (freqShell d) := by
    intro m₁ _ m₂ _ hne
    change Disjoint (freqShell d m₁) (freqShell d m₂)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [mem_freqShell_iff] at hk₁ hk₂
    exact hne (hk₁.symm.trans hk₂)
  rw [stepHyperbolicCross, Finset.card_biUnion hdisj]
  simp_rw [card_freqShell]
  refine ⟨?_, ?_⟩
  · have hle_top : (profileShell d ℓ).card * 2 ^ ℓ ≤
        ∑ m ∈ Finset.range (ℓ + 1), (profileShell d m).card * 2 ^ m :=
      Finset.single_le_sum (f := fun m ↦ (profileShell d m).card * 2 ^ m)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self ℓ))
    exact (Nat.mul_le_mul_right _ (le_card_profileShell hd ℓ)).trans hle_top
  · have hgeom : ∑ m ∈ Finset.range (ℓ + 1), 2 ^ m < 2 * 2 ^ ℓ := by
      have hall : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), 2 ^ m < 2 * 2 ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, pow_succ]
          linarith
      exact hall ℓ
    calc
      ∑ m ∈ Finset.range (ℓ + 1), (profileShell d m).card * 2 ^ m
          ≤ ∑ m ∈ Finset.range (ℓ + 1), (ℓ + 1) ^ (d - 1) * 2 ^ m := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        exact Nat.mul_le_mul_right _
          ((card_profileShell_le hd m).trans (Nat.pow_le_pow_left (by omega) _))
      _ = (ℓ + 1) ^ (d - 1) * ∑ m ∈ Finset.range (ℓ + 1), 2 ^ m :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (ℓ + 1) ^ (d - 1) * (2 * 2 ^ ℓ) :=
        Nat.mul_le_mul_left _ hgeom.le
      _ = 2 * (ℓ + 1) ^ (d - 1) * 2 ^ ℓ := by ring

/-- Step hyperbolic cross trigonometric polynomial subspace
$Q_\ell := \mathrm{span}_{\mathbb{C}}\{e^{2\pi i \mathbf{k} \cdot \mathbf{x}} :
\mathbf{k} \in \Omega_\ell\}$. -/
@[expose]
def hyperbolicCrossSubspace (d ℓ : ℕ) : Submodule ℂ (UnitAddTorus (Fin d) → ℂ) :=
  Submodule.span ℂ
    ((fun k : Fin d → ℤ ↦ (UnitAddTorus.mFourier k : UnitAddTorus (Fin d) → ℂ)) ''
      (stepHyperbolicCross d ℓ : Set (Fin d → ℤ)))

/-- Exact Christoffel constant of $Q_\ell$:
`eChristoffel (hyperbolicCrossSubspace d ℓ) (torusHaarMeasure d) ^ 2 =
  |(stepHyperbolicCross d ℓ)|`. -/
theorem eChristoffel_sq_hyperbolicCrossSubspace (d ℓ : ℕ) :
    eChristoffel (hyperbolicCrossSubspace d ℓ) (torusHaarMeasure d) ^ 2 =
      ((stepHyperbolicCross d ℓ).card : ℝ≥0∞) := by
  classical
  set N := (stepHyperbolicCross d ℓ).card
  let eqv : Fin N ≃ {k : Fin d → ℤ // k ∈ stepHyperbolicCross d ℓ} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (stepHyperbolicCross d ℓ))).symm
  let b : Fin N → UnitAddTorus (Fin d) → ℂ := fun i ↦ UnitAddTorus.mFourier (eqv i).1
  have hspan_eq : Submodule.span ℂ (Set.range b) = hyperbolicCrossSubspace d ℓ := by
    rw [hyperbolicCrossSubspace]
    congr 1
    ext f
    simp only [b, Set.mem_range, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨(eqv i).1, (eqv i).2, hi⟩,
      fun ⟨k, hk, hf⟩ ↦ ⟨eqv.symm ⟨k, hk⟩, by simp [hf]⟩⟩
  have hb_mem : ∀ i : Fin N, MemLp (b i) 2 (torusHaarMeasure d) :=
    fun i ↦ memLp_mFourier d (eqv i).1
  have hb_orth : Orthonormal ℂ fun i : Fin N ↦ (hb_mem i).toLp (b i) :=
    (orthonormal_mFourier_torus d).comp (fun i : Fin N ↦ (eqv i).1)
      (fun i₁ i₂ h ↦ eqv.injective (Subtype.ext h))
  rw [← hspan_eq, eChristoffel_sq_eq_eLpNorm_sum_norm_sq hb_mem hb_orth]
  have hconst : (fun x : UnitAddTorus (Fin d) ↦ ∑ i : Fin N, ‖b i x‖ ^ 2) =
      fun _ ↦ (N : ℝ) := by
    ext x
    simp [b, UnitAddTorus.norm_mFourier_apply]
  rw [hconst, eLpNorm_const (N : ℝ) (by simp) (IsProbabilityMeasure.ne_zero _)]
  simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one, ← ofReal_norm,
    Real.norm_natCast, ENNReal.ofReal_natCast]

/-! ### 3. Non-increasing singular-value rearrangement and $H^w(\mathbb{T}^d)$ -/

section Rearrangement

private def freqDenumerableEquiv {d : ℕ} (hd : 0 < d) : ℕ ≃ (Fin d → ℤ) := by
  let emb1 : (Fin d → ℤ) ↪ ℕ :=
    ⟨fun k ↦ Encodable.encode (List.ofFn fun j : Fin d ↦ Encodable.encode (k j)),
      fun k₁ k₂ h ↦ funext fun j ↦ by
        have hlist := Encodable.encode_injective h
        have hj := congrFun (List.ofFn_injective hlist) j
        exact Encodable.encode_injective hj⟩
  let emb2 : ℕ ↪ (Fin d → ℤ) :=
    ⟨fun n _ ↦ (n : ℤ), fun n₁ n₂ h ↦ Int.ofNat.inj (congrFun h ⟨0, hd⟩)⟩
  exact (Classical.choice (Function.Embedding.antisymm emb1 emb2)).symm

/-- **Non-increasing rearrangement bijection** $\pi \colon \mathbb{N} \simeq (\mathrm{Fin}\,d \to
\mathbb{Z})$ for any positive weight `w` with $\sum_{\mathbf{k}} w(\mathbf{k})^{-2} < \infty$
(`d ≥ 1`), ordering $\mathbb{Z}^d$ so that $n \mapsto w(\pi(n))^{-1}$ is antitone. -/
def nonincreasingFreqEquiv {d : ℕ} (hd : 0 < d) {w : (Fin d → ℤ) → ℝ}
    (hw_pos : ∀ k, 0 < w k) (hw_sum : Summable fun k : Fin d → ℤ ↦ (w k)⁻¹ ^ 2) :
    ℕ ≃ (Fin d → ℤ) := by
  classical
  let e₀ := freqDenumerableEquiv hd
  let a : (Fin d → ℤ) → ℝ := fun k ↦ (w k)⁻¹
  have ha_pos : ∀ k, 0 < a k := fun k ↦ inv_pos.mpr (hw_pos k)
  let prec : (Fin d → ℤ) → (Fin d → ℤ) → Prop :=
    fun x y ↦ a y < a x ∨ (a x = a y ∧ e₀.symm x < e₀.symm y)
  have hprec_irrefl : ∀ x, ¬ prec x x := fun x h ↦ by
    rcases h with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
  have hprec_trans : ∀ {x y z}, prec x y → prec y z → prec x z := by
    intro x y z hxy hyz
    rcases hxy with h1 | ⟨he1, hi1⟩ <;> rcases hyz with h2 | ⟨he2, hi2⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, hi1.trans hi2⟩
  have hprec_tri : ∀ x y, prec x y ∨ x = y ∨ prec y x := by
    intro x y
    rcases lt_trichotomy (a y) (a x) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases lt_trichotomy (e₀.symm x) (e₀.symm y) with hlt' | heq' | hgt'
      · exact Or.inl (Or.inr ⟨heq.symm, hlt'⟩)
      · exact Or.inr (Or.inl (e₀.symm.injective heq'))
      · exact Or.inr (Or.inr (Or.inr ⟨heq, hgt'⟩))
    · exact Or.inr (Or.inr (Or.inl hgt))
  have hfin_below : ∀ x : Fin d → ℤ, {y : Fin d → ℤ | prec y x}.Finite := by
    intro x
    have hlim := hw_sum.tendsto_cofinite_zero
    have hev : {y : Fin d → ℤ | a y ^ 2 < a x ^ 2} ∈ Filter.cofinite :=
      hlim (Iio_mem_nhds (sq_pos_of_pos (ha_pos x)))
    have hfin_ge : {y : Fin d → ℤ | a x ^ 2 ≤ a y ^ 2}.Finite :=
      hev.subset fun y (hy : a x ^ 2 ≤ a y ^ 2) ↦ show ¬ a y ^ 2 < a x ^ 2 from not_lt.mpr hy
    refine hfin_ge.subset fun y hy ↦ ?_
    change a x ^ 2 ≤ a y ^ 2
    rcases hy with hlt | ⟨heq, _⟩
    · exact pow_le_pow_left₀ (ha_pos x).le hlt.le 2
    · rw [heq]
  let P : (Fin d → ℤ) → Finset (Fin d → ℤ) := fun x ↦ (hfin_below x).toFinset
  let rk : (Fin d → ℤ) → ℕ := fun x ↦ (P x).card
  have hrk_lt : ∀ {x z}, prec x z → rk x < rk z := by
    intro x z hxz
    refine Finset.card_lt_card ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
    · rw [Set.Finite.mem_toFinset] at hy ⊢
      exact hprec_trans hy hxz
    · have hx_z : x ∈ P z := (Set.Finite.mem_toFinset _).mpr hxz
      have hx_x : x ∈ P x := hsub hx_z
      exact hprec_irrefl x ((Set.Finite.mem_toFinset _).mp hx_x)
  have hrk_inj : Function.Injective rk := by
    intro x z heq
    rcases hprec_tri x z with hlt | rfl | hgt
    · exact absurd (hrk_lt hlt) (by omega)
    · rfl
    · exact absurd (hrk_lt hgt) (by omega)
  have hrk_surj : Function.Surjective rk := by
    intro n
    -- Because `ℕ ≃ (Fin d → ℤ)` is infinite and `rk` is injective, some `x` has `n < rk x`
    have hex_gt : ∃ x : Fin d → ℤ, n < rk x := by
      by_contra hle
      push Not at hle
      let f : Fin (n + 2) → Fin (n + 1) :=
        fun m ↦ ⟨rk (e₀ m.1), Nat.lt_succ_of_le (hle (e₀ m.1))⟩
      have hf_inj : Function.Injective f := fun m₁ m₂ hm ↦
        Fin.ext (e₀.injective (hrk_inj (Fin.mk.inj hm)))
      have hcard := Fintype.card_le_of_injective f hf_inj
      simp only [Fintype.card_fin] at hcard
      omega
    obtain ⟨x, hnx⟩ := hex_gt
    -- `rk` maps `P x` injectively into `Finset.range (rk x)` of equal cardinality `rk x`
    have himg_sub : (P x).image rk ⊆ Finset.range (rk x) := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨y, hy, rfl⟩ := hm
      exact Finset.mem_range.mpr (hrk_lt ((Set.Finite.mem_toFinset _).mp hy))
    have himg_card : ((P x).image rk).card = (Finset.range (rk x)).card := by
      rw [Finset.card_image_of_injective _ hrk_inj, Finset.card_range]
    have himg_eq : (P x).image rk = Finset.range (rk x) :=
      Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
    have hn_mem : n ∈ (P x).image rk := himg_eq ▸ Finset.mem_range.mpr hnx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hn_mem
    exact ⟨y, rfl⟩
  exact (Equiv.ofBijective rk ⟨hrk_inj, hrk_surj⟩).symm

/-- The sequence $n \mapsto w(\pi(n))^{-1}$ under `nonincreasingFreqEquiv` is `Antitone`. -/
theorem antitone_inv_weight_nonincreasingFreqEquiv {d : ℕ} (hd : 0 < d) {w : (Fin d → ℤ) → ℝ}
    (hw_pos : ∀ k, 0 < w k) (hw_sum : Summable fun k : Fin d → ℤ ↦ (w k)⁻¹ ^ 2) :
    Antitone fun n : ℕ ↦ (w (nonincreasingFreqEquiv hd hw_pos hw_sum n))⁻¹ := by
  classical
  intro n₁ n₂ hn
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact le_rfl
  -- Unfold the rank bijection characterization: `rk (π n₁) = n₁ < n₂ = rk (π n₂)`
  set π := nonincreasingFreqEquiv hd hw_pos hw_sum
  by_contra hgt
  push Not at hgt
  -- Reconstruct the exact rank comparison on `{y | prec y x}`
  let e₀ := freqDenumerableEquiv hd
  let a : (Fin d → ℤ) → ℝ := fun k ↦ (w k)⁻¹
  let prec : (Fin d → ℤ) → (Fin d → ℤ) → Prop :=
    fun x y ↦ a y < a x ∨ (a x = a y ∧ e₀.symm x < e₀.symm y)
  have hprec_21 : prec (π n₂) (π n₁) := Or.inl hgt
  -- In `nonincreasingFreqEquiv`, `π.symm x` is the cardinality of `{y | prec y x}`
  have hsymm : ∀ x : Fin d → ℤ,
      ∃ hfin : {y : Fin d → ℤ | prec y x}.Finite, π.symm x = hfin.toFinset.card := by
    intro x
    have hlim := hw_sum.tendsto_cofinite_zero
    have hev : {y : Fin d → ℤ | a y ^ 2 < a (x) ^ 2} ∈ Filter.cofinite :=
      hlim (Iio_mem_nhds (sq_pos_of_pos (inv_pos.mpr (hw_pos x))))
    have hfin_ge : {y : Fin d → ℤ | a x ^ 2 ≤ a y ^ 2}.Finite :=
      hev.subset fun y (hy : a x ^ 2 ≤ a y ^ 2) ↦ show ¬ a y ^ 2 < a x ^ 2 from not_lt.mpr hy
    have hfin : {y : Fin d → ℤ | prec y x}.Finite := hfin_ge.subset fun y hy ↦ by
      change a x ^ 2 ≤ a y ^ 2
      rcases hy with h1 | ⟨he, _⟩
      · exact pow_le_pow_left₀ (inv_pos.mpr (hw_pos x)).le h1.le 2
      · rw [he]
    refine ⟨hfin, ?_⟩
    change (Equiv.ofBijective _ _).symm.symm x = _
    simp only [Equiv.symm_symm]
    rfl
  obtain ⟨hf₁, hcard₁⟩ := hsymm (π n₁)
  obtain ⟨hf₂, hcard₂⟩ := hsymm (π n₂)
  rw [π.symm_apply_apply] at hcard₁ hcard₂
  have hcard_lt : hf₂.toFinset.card < hf₁.toFinset.card := by
    refine Finset.card_lt_card ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
    · rw [Set.Finite.mem_toFinset] at hy ⊢
      rcases hy with h1 | ⟨he, _⟩
      · exact Or.inl (hgt.trans h1)
      · exact Or.inl (he.symm ▸ hgt)
    · have hmem := hsub ((Set.Finite.mem_toFinset _).mpr hprec_21)
      rw [Set.Finite.mem_toFinset] at hmem
      rcases hmem with hlt' | ⟨_, hlt'⟩ <;> exact lt_irrefl _ hlt'
  omega

/-- Canonical `MercerSeries` for the weighted Fourier Hilbert space $H^w(\mathbb{T}^d)$
(`d ≥ 1`, `w > 0`, `∑ w(k)^{-2} < ∞`). -/
@[expose]
def weightedTorusMercerSeries {d : ℕ} (hd : 0 < d) {w : (Fin d → ℤ) → ℝ}
    (hw_pos : ∀ k, 0 < w k) (hw_sum : Summable fun k : Fin d → ℤ ↦ (w k)⁻¹ ^ 2) :
    MercerSeries (torusHaarMeasure d) where
  basisFun n := UnitAddTorus.mFourier (nonincreasingFreqEquiv hd hw_pos hw_sum n)
  singularVal n := (w (nonincreasingFreqEquiv hd hw_pos hw_sum n))⁻¹
  singularVal_nonneg _ := inv_nonneg.mpr (hw_pos _).le
  singularVal_antitone := antitone_inv_weight_nonincreasingFreqEquiv hd hw_pos hw_sum
  summable_singularVal_sq :=
    (Equiv.summable_iff (nonincreasingFreqEquiv hd hw_pos hw_sum)).mpr hw_sum
  memLp_basisFun _ := memLp_mFourier d _
  orthonormal_basisFun :=
    (orthonormal_mFourier_torus d).comp (nonincreasingFreqEquiv hd hw_pos hw_sum)
      (nonincreasingFreqEquiv hd hw_pos hw_sum).injective
  summable_pointwise _ := by
    simp only [UnitAddTorus.norm_mFourier_apply, mul_one]
    exact (Equiv.summable_iff (nonincreasingFreqEquiv hd hw_pos hw_sum)).mpr hw_sum

/-- Every basis function in `weightedTorusMercerSeries` has modulus `1` on $\mathbb{T}^d$. -/
@[simp]
theorem norm_weightedTorusBasisFun {d : ℕ} (hd : 0 < d) {w : (Fin d → ℤ) → ℝ}
    (hw_pos : ∀ k, 0 < w k) (hw_sum : Summable fun k : Fin d → ℤ ↦ (w k)⁻¹ ^ 2)
    (n : ℕ) (x : UnitAddTorus (Fin d)) :
    ‖(weightedTorusMercerSeries hd hw_pos hw_sum).basisFun n x‖ = 1 :=
  UnitAddTorus.norm_mFourier_apply _ x

/-- **Variational upper bound on rearranged singular-value tails**: for any finite frequency set
`F : Finset (Fin d → ℤ)` with `F.card ≤ m`,
`∑' j, σ_{m + j}^2 ≤ ∑' k : {k // k ∉ F}, w(k)^{-2}`. -/
theorem tsum_singularVal_sq_le_compl {d : ℕ} (hd : 0 < d) {w : (Fin d → ℤ) → ℝ}
    (hw_pos : ∀ k, 0 < w k) (hw_sum : Summable fun k : Fin d → ℤ ↦ (w k)⁻¹ ^ 2)
    {m : ℕ} (F : Finset (Fin d → ℤ)) (hF : F.card ≤ m) :
    (∑' j : ℕ, (weightedTorusMercerSeries hd hw_pos hw_sum).singularVal (m + j) ^ 2) ≤
      ∑' k : {k : Fin d → ℤ // k ∉ F}, (w k.1)⁻¹ ^ 2 := by
  classical
  set K := weightedTorusMercerSeries hd hw_pos hw_sum
  set π := nonincreasingFreqEquiv hd hw_pos hw_sum
  -- Let `A = (Finset.range m).map π.toEmbedding` of card `m ≥ F.card`
  let A : Finset (Fin d → ℤ) := (Finset.range m).map π.toEmbedding
  have hA_card : A.card = m := by simp [A]
  -- Compare `∑ k ∈ F, w(k)^{-2} ≤ ∑ k ∈ A, w(k)^{-2}` using `F \ A` vs `A \ F`
  have hFA_le : (∑ k ∈ F, (w k)⁻¹ ^ 2) ≤ ∑ k ∈ A, (w k)⁻¹ ^ 2 := by
    have hF_split : ∑ k ∈ F, (w k)⁻¹ ^ 2 =
        (∑ k ∈ F ∩ A, (w k)⁻¹ ^ 2) + ∑ k ∈ F \ A, (w k)⁻¹ ^ 2 := by
      have hd : Disjoint (F \ A) (F ∩ A) := Finset.disjoint_left.mpr fun x h1 h2 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [add_comm, ← Finset.sum_union hd, Finset.sdiff_union_inter]
    have hA_split : ∑ k ∈ A, (w k)⁻¹ ^ 2 =
        (∑ k ∈ F ∩ A, (w k)⁻¹ ^ 2) + ∑ k ∈ A \ F, (w k)⁻¹ ^ 2 := by
      have hd : Disjoint (A \ F) (A ∩ F) := Finset.disjoint_left.mpr fun x h1 h2 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [Finset.inter_comm, add_comm, ← Finset.sum_union hd, Finset.sdiff_union_inter]
    have hcard_sdiff : (F \ A).card ≤ (A \ F).card := by
      have hc1 := Finset.card_inter_add_card_sdiff F A
      have hc2 := Finset.card_inter_add_card_sdiff A F
      rw [Finset.inter_comm] at hc2
      omega
    rcases Finset.eq_empty_or_nonempty (F \ A) with hemp | hne
    · rw [hF_split, hA_split, hemp, Finset.sum_empty, add_zero]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    -- Every `k ∈ A` has index `< m`, every `k ∉ A` has index `≥ m`, so `(w k_out)⁻¹ ≤ σ_{m-1} ≤ (w
    -- k_in)⁻¹`
    have hm_pos : 0 < m := by
      by_contra hm0
      have hA0 : A = ∅ := by simp [A, Nat.eq_zero_of_not_pos hm0]
      rw [hA0, Finset.sdiff_empty] at hcard_sdiff
      have : F = ∅ := Finset.card_eq_zero.mp (by simpa [hA0] using hcard_sdiff)
      simp [this] at hne
    let τ := K.singularVal (m - 1) ^ 2
    have hout_le : ∀ k ∈ F \ A, (w k)⁻¹ ^ 2 ≤ τ := by
      intro k hk
      have hk_not : k ∉ A := (Finset.mem_sdiff.mp hk).2
      have hidx_ge : m ≤ π.symm k := by
        by_contra hlt
        exact hk_not (Finset.mem_map.mpr ⟨π.symm k, Finset.mem_range.mpr (not_le.mp hlt), by simp⟩)
      have hant := K.singularVal_antitone (by omega : m - 1 ≤ π.symm k)
      have heq : (w k)⁻¹ = K.singularVal (π.symm k) := by simp [K, weightedTorusMercerSeries, π]
      rw [heq]
      exact pow_le_pow_left₀ (K.singularVal_nonneg _) hant 2
    have hin_ge : ∀ k ∈ A \ F, τ ≤ (w k)⁻¹ ^ 2 := by
      intro k hk
      have hk_in : k ∈ A := (Finset.mem_sdiff.mp hk).1
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hk_in
      rw [Finset.mem_range] at hn
      have hant := K.singularVal_antitone (by omega : n ≤ m - 1)
      exact pow_le_pow_left₀ (K.singularVal_nonneg _) hant 2
    have hsum_out : ∑ k ∈ F \ A, (w k)⁻¹ ^ 2 ≤ ((F \ A).card : ℝ) * τ := by
      calc
        ∑ k ∈ F \ A, (w k)⁻¹ ^ 2 ≤ ∑ _ ∈ F \ A, τ := Finset.sum_le_sum hout_le
        _ = ((F \ A).card : ℝ) * τ := by simp
    have hsum_in : ((A \ F).card : ℝ) * τ ≤ ∑ k ∈ A \ F, (w k)⁻¹ ^ 2 := by
      calc
        ((A \ F).card : ℝ) * τ = ∑ _ ∈ A \ F, τ := by simp
        _ ≤ ∑ k ∈ A \ F, (w k)⁻¹ ^ 2 := Finset.sum_le_sum hin_ge
    have hcard_cast : ((F \ A).card : ℝ) * τ ≤ ((A \ F).card : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_sdiff) (sq_nonneg _)
    linarith
  -- Subtract both finite sums from the full convergent series `∑' k, (w k)⁻¹ ^ 2`
  have hfull_A : (∑ k ∈ A, (w k)⁻¹ ^ 2) + ∑' j : ℕ, K.singularVal (m + j) ^ 2 =
      ∑' k : Fin d → ℤ, (w k)⁻¹ ^ 2 := by
    have hsum_range : ∑ k ∈ A, (w k)⁻¹ ^ 2 = ∑ n ∈ Finset.range m, K.singularVal n ^ 2 := by
      rw [Finset.sum_map]
      rfl
    have hcomm_tail : (∑' j : ℕ, K.singularVal (m + j) ^ 2) =
        ∑' j : ℕ, K.singularVal (j + m) ^ 2 :=
      tsum_congr fun j ↦ by rw [add_comm]
    rw [hsum_range, hcomm_tail, K.summable_singularVal_sq.sum_add_tsum_nat_add m]
    exact Equiv.tsum_eq π (fun k ↦ (w k)⁻¹ ^ 2)
  have hfull_F : (∑ k ∈ F, (w k)⁻¹ ^ 2) + ∑' k : {k : Fin d → ℤ // k ∉ F}, (w k.1)⁻¹ ^ 2 =
      ∑' k : Fin d → ℤ, (w k)⁻¹ ^ 2 :=
    hw_sum.sum_add_tsum_compl
  linarith

/-- **Variational lower bound on rearranged singular-value tails**: if `F : Finset (Fin d → ℤ)`
satisfies `m ≤ F.card` and `∀ k ∈ F, τ ≤ (w k)⁻¹ ^ 2` (`0 ≤ τ`), then
`((F.card - m : ℕ) : ℝ) * τ ≤ ∑' j : ℕ, σ_{m + j}^2`. -/
theorem card_sub_mul_le_tsum_singularVal_sq {d : ℕ} (hd : 0 < d) {w : (Fin d → ℤ) → ℝ}
    (hw_pos : ∀ k, 0 < w k) (hw_sum : Summable fun k : Fin d → ℤ ↦ (w k)⁻¹ ^ 2)
    {m : ℕ} (F : Finset (Fin d → ℤ)) (hmF : m ≤ F.card)
    {τ : ℝ} (hτ : 0 ≤ τ) (hF_ge : ∀ k ∈ F, τ ≤ (w k)⁻¹ ^ 2) :
    ((F.card - m : ℕ) : ℝ) * τ ≤
      ∑' j : ℕ, (weightedTorusMercerSeries hd hw_pos hw_sum).singularVal (m + j) ^ 2 := by
  classical
  set K := weightedTorusMercerSeries hd hw_pos hw_sum
  set π := nonincreasingFreqEquiv hd hw_pos hw_sum
  let idxSet : Finset ℕ := (F.map π.symm.toEmbedding).filter (fun n ↦ m ≤ n)
  have hcard_ge : F.card - m ≤ idxSet.card := by
    let allIdx := F.map π.symm.toEmbedding
    have hall_card : allIdx.card = F.card := Finset.card_map _
    have hpart := Finset.card_filter_add_card_filter_not (s := allIdx) (fun n ↦ m ≤ n)
    have hlt_sub : allIdx.filter (fun n ↦ ¬ m ≤ n) ⊆ Finset.range m := by
      intro n hn
      rw [Finset.mem_filter] at hn
      exact Finset.mem_range.mpr (not_le.mp hn.2)
    have hlt_card : (allIdx.filter (fun n ↦ ¬ m ≤ n)).card ≤ m :=
      (Finset.card_le_card hlt_sub).trans_eq (Finset.card_range m)
    change F.card - m ≤ (allIdx.filter (fun n ↦ m ≤ n)).card
    rw [hall_card] at hpart
    omega
  let shiftSet : Finset ℕ := idxSet.image (fun n ↦ n - m)
  have hshift_card : shiftSet.card = idxSet.card := by
    refine Finset.card_image_of_injOn fun n₁ hn₁ n₂ hn₂ h ↦ ?_
    have h₁ : m ≤ n₁ := (Finset.mem_filter.mp hn₁).2
    have h₂ : m ≤ n₂ := (Finset.mem_filter.mp hn₂).2
    omega
  have hshift_ge : ∀ j ∈ shiftSet, τ ≤ K.singularVal (m + j) ^ 2 := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hn_map, hmn⟩ := Finset.mem_filter.mp hn
    rw [Nat.add_sub_of_le hmn]
    obtain ⟨k, hkF, hπk⟩ := Finset.mem_map.mp hn_map
    have hk_eq : π n = k := by simpa using congrArg π hπk.symm
    change τ ≤ (w (π n))⁻¹ ^ 2
    rw [hk_eq]
    exact hF_ge k hkF
  have htail_sum : Summable fun j : ℕ ↦ K.singularVal (m + j) ^ 2 :=
    K.summable_singularVal_sq.comp_injective (add_right_injective m)
  calc
    ((F.card - m : ℕ) : ℝ) * τ
        ≤ (shiftSet.card : ℝ) * τ := by
      rw [hshift_card]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ge) hτ
    _ = ∑ _ ∈ shiftSet, τ := by simp
    _ ≤ ∑ j ∈ shiftSet, K.singularVal (m + j) ^ 2 := Finset.sum_le_sum hshift_ge
    _ ≤ ∑' j : ℕ, K.singularVal (m + j) ^ 2 :=
      htail_sum.sum_le_tsum shiftSet (fun _ _ ↦ sq_nonneg _)

end Rearrangement

/-! ### 4. Mixed Sobolev weights and Babenko–Mityagin hyperbolic-cross tail asymptotics -/

/-- Mixed Sobolev weight $w_s(\mathbf{k}) = \prod_{j=1}^d (1 + |k_j|)^s$ on $\mathbb{Z}^d$. -/
@[expose]
def mixedSobolevWeight {d : ℕ} (s : ℝ) (k : Fin d → ℤ) : ℝ :=
  ∏ j : Fin d, (1 + (k j).natAbs : ℝ) ^ s

/-- Maximum-frequency weight $\prod_{j=1}^d \max(1, |k_j|)^r$ on $\mathbb{Z}^d$. -/
@[expose]
def maxFreqWeight {d : ℕ} (r : ℝ) (k : Fin d → ℤ) : ℝ :=
  ∏ j : Fin d, (max 1 (k j).natAbs : ℝ) ^ r

/-- Positivity of `mixedSobolevWeight`. -/
theorem mixedSobolevWeight_pos {d : ℕ} (s : ℝ) (k : Fin d → ℤ) :
    0 < mixedSobolevWeight s k :=
  Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos (by positivity) _

/-- Positivity of `maxFreqWeight`. -/
theorem maxFreqWeight_pos {d : ℕ} (r : ℝ) (k : Fin d → ℤ) :
    0 < maxFreqWeight r k :=
  Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos (by positivity) _

/-- At zero frequency `k = 0`, `maxFreqWeight r 0 = 1`. -/
@[simp]
theorem maxFreqWeight_zero {d : ℕ} (r : ℝ) : maxFreqWeight r (0 : Fin d → ℤ) = 1 := by
  simp [maxFreqWeight]

/-- When `0 ≤ r`, `1 ≤ maxFreqWeight r k` for all `k ∈ ℤ^d`. -/
theorem one_le_maxFreqWeight {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (k : Fin d → ℤ) :
    1 ≤ maxFreqWeight r k := by
  simpa [maxFreqWeight] using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun _ _ ↦ zero_le_one) fun j _ ↦
      Real.one_le_rpow (by simp : (1 : ℝ) ≤ max 1 (k j).natAbs) hr

/-- Product-power factorization `maxFreqWeight r k = (∏ j, max 1 |k_j|) ^ r`. -/
theorem maxFreqWeight_eq_prod_rpow {d : ℕ} (r : ℝ) (k : Fin d → ℤ) :
    maxFreqWeight r k = (∏ j : Fin d, (max 1 (k j).natAbs : ℝ)) ^ r := by
  rw [maxFreqWeight, ← Real.finsetProd_rpow Finset.univ (fun j : Fin d ↦ (max 1 (k j).natAbs : ℝ))
    (fun _ _ ↦ by positivity) r]

/-- Two-sided dyadic comparison for `(mixedSobolevWeight s k)⁻¹ ^ 2` (`0 ≤ s`) on `freqShell d ℓ`:
`2 ^ (-2 * s * ℓ) ≤ (mixedSobolevWeight s k)⁻¹ ^ 2 ≤ 2 ^ (2 * s * d) * 2 ^ (-2 * s * ℓ)`. -/
theorem mixedSobolevWeight_inv_sq_shell_bounds {d ℓ : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {k : Fin d → ℤ} (hk : k ∈ freqShell d ℓ) :
    (2 : ℝ) ^ (-2 * s * (ℓ : ℝ)) ≤ (mixedSobolevWeight s k)⁻¹ ^ 2 ∧
      (mixedSobolevWeight s k)⁻¹ ^ 2 ≤
        (2 : ℝ) ^ (2 * s * (d : ℝ)) * (2 : ℝ) ^ (-2 * s * (ℓ : ℝ)) := by
  rw [mem_freqShell_iff] at hk
  have hprod_bounds : (2 : ℝ) ^ ((ℓ : ℝ) - (d : ℝ)) ≤ ∏ j : Fin d, (1 + (k j).natAbs : ℝ) ∧
      ∏ j : Fin d, (1 + (k j).natAbs : ℝ) ≤ (2 : ℝ) ^ (ℓ : ℝ) := by
    have hj_bds : ∀ j : Fin d,
        (2 : ℝ) ^ ((freqProfile k j : ℝ) - 1) ≤ (1 + (k j).natAbs : ℝ) ∧
          (1 + (k j).natAbs : ℝ) ≤ (2 : ℝ) ^ (freqProfile k j : ℝ) := by
      intro j
      have hmem : k j ∈ dyadicIntBlock (freqProfile k j) :=
        (mem_dyadicIntBlock_iff _ _).mpr rfl
      obtain ⟨h1, h2, h3⟩ := int_bounds_of_mem_dyadicIntBlock hmem
      refine ⟨?_, ?_⟩
      · rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_natCast]
        linarith
      · rw [Real.rpow_natCast]
        exact h3
    refine ⟨?_, ?_⟩
    · have hprod_lo : ∏ j : Fin d, (2 : ℝ) ^ ((freqProfile k j : ℝ) - 1) ≤
          ∏ j : Fin d, (1 + (k j).natAbs : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ (hj_bds j).1)
      have hsum_exp : (∑ j : Fin d, ((freqProfile k j : ℝ) - 1)) = (ℓ : ℝ) - (d : ℝ) := by
        rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hk]
        simp
      rwa [← Real.rpow_sum_of_pos two_pos, hsum_exp] at hprod_lo
    · have hprod_hi : ∏ j : Fin d, (1 + (k j).natAbs : ℝ) ≤
          ∏ j : Fin d, (2 : ℝ) ^ (freqProfile k j : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ (hj_bds j).2)
      have hsum_exp : (∑ j : Fin d, (freqProfile k j : ℝ)) = (ℓ : ℝ) := by
        rw [← Nat.cast_sum, hk]
      rwa [← Real.rpow_sum_of_pos two_pos, hsum_exp] at hprod_hi
  set P := ∏ j : Fin d, (1 + (k j).natAbs : ℝ)
  have hP_pos : 0 < P := Finset.prod_pos fun _ _ ↦ by positivity
  have hinv_sq : (mixedSobolevWeight s k)⁻¹ ^ 2 = P ^ (-2 * s) := by
    rw [mixedSobolevWeight, Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity),
      ← Real.rpow_neg hP_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]
    ring_nf
  rw [hinv_sq]
  refine ⟨?_, ?_⟩
  · -- Since `P ≤ 2^ℓ` and `2*s ≥ 0`, `P^(-2*s) ≥ (2^ℓ)^(-2*s) = 2^(-2*s*ℓ)`
    have hr := Real.rpow_le_rpow hP_pos.le hprod_bounds.2 (by positivity : 0 ≤ 2 * s)
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos hP_pos (2 * s)) hr
    rw [← Real.rpow_neg hP_pos.le, ← Real.rpow_neg (by positivity),
      ← Real.rpow_mul two_pos.le] at hinv
    convert hinv using 2 <;> ring
  · -- Since `2^(ℓ - d) ≤ P` and `2*s ≥ 0`, `P^(-2*s) ≤ (2^(ℓ - d))^(-2*s) = 2^(2*s*d) * 2^(-2*s*ℓ)`
    have hr := Real.rpow_le_rpow (by positivity) hprod_bounds.1 (by positivity : 0 ≤ 2 * s)
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos two_pos _) _) hr
    rw [← Real.rpow_neg hP_pos.le, ← Real.rpow_neg (by positivity),
      ← Real.rpow_mul two_pos.le, show -(2 * s) = -2 * s by ring] at hinv
    refine hinv.trans_eq ?_
    rw [← Real.rpow_add two_pos]
    congr 1
    ring

private lemma summable_poly_mul_geometric {p : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ p * q ^ n := by
  -- Use `summable_pow_mul_geometric_of_norm_lt_one` after binomial shift `(n + 1)^p`
  have hbase : ∀ k : ℕ, Summable fun n : ℕ ↦ (n : ℝ) ^ k * q ^ n := fun k ↦
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hq0])
  have hexp : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ p * q ^ n) =
      fun n : ℕ ↦ ∑ k ∈ Finset.range (p + 1),
        (p.choose k : ℝ) * ((n : ℝ) ^ k * q ^ n) := by
    ext n
    push_cast
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [one_pow]
    ring
  rw [hexp]
  exact summable_sum fun k _ ↦ (hbase k).mul_left _

/-- Square-summability $\sum_{\mathbf{k} \in \mathbb{Z}^d} w_s(\mathbf{k})^{-2} < \infty$ whenever
$s > 1 / 2$. -/
theorem summable_mixedSobolevWeight_inv_sq {d : ℕ} {s : ℝ} (hs : 1 / 2 < s) :
    Summable fun k : Fin d → ℤ ↦ (mixedSobolevWeight s k)⁻¹ ^ 2 := by
  have h1d : Summable fun k : ℤ ↦ ((1 + k.natAbs : ℝ) ^ (-2 * s)) := by
    have hnat : Summable fun n : ℕ ↦ ((1 + (n : ℝ)) ^ (-2 * s)) := by
      have hp : Summable fun n : ℕ ↦ (n : ℝ) ^ (-2 * s) :=
        Real.summable_nat_rpow.mpr (by linarith)
      have hshift := (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-2 * s)) 1).mpr hp
      refine hshift.congr fun n ↦ ?_
      push_cast; ring_nf
    exact Summable.of_nat_of_neg hnat (hnat.congr fun n ↦ by simp)
  -- Product over `Fin d` of independent 1D summable series
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let splitEquiv : (Fin (d + 1) → ℤ) ≃ ℤ × (Fin d → ℤ) :=
      Fin.consEquiv (fun _ ↦ ℤ) |>.symm
    rw [← Equiv.summable_iff splitEquiv.symm]
    have hprod := h1d.mul_of_nonneg ih (fun _ ↦ by positivity) (fun _ ↦ sq_nonneg _)
    refine hprod.congr fun p ↦ ?_
    rcases p with ⟨k₀, k_rest⟩
    have hcons : splitEquiv.symm (k₀, k_rest) = Fin.cons k₀ k_rest := by
      simp [splitEquiv]
    dsimp only [Function.comp_apply]
    rw [hcons]
    simp only [mixedSobolevWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      mul_inv, mul_pow]
    congr 1
    rw [← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf

/-- **Babenko–Mityagin hyperbolic-cross singular-value tail asymptotics** (under standard Lean
axioms): for every dimension `d ≥ 1` and smoothness `s > 1 / 2`, there exist constants
`0 < c₁ ≤ c₂` (depending only on `d` and `s`) such that for every integer `m ≥ 2`, the
singular-value tail of $H^s_{\mathrm{mix}}(\mathbb{T}^d)$ satisfies
$$c_1 m^{-2s+1} (\log_2 m)^{2s(d-1)}
  \le \sum_{j=0}^\infty \sigma_{m+j}^2
  \le c_2 m^{-2s+1} (\log_2 m)^{2s(d-1)}.$$ -/
theorem babenko_mityagin_mixedSobolev_tail_bounds {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 1 / 2 < s) :
    let hw_pos := mixedSobolevWeight_pos (d := d) s
    let hw_sum := summable_mixedSobolevWeight_inv_sq (d := d) hs
    let K := weightedTorusMercerSeries hd hw_pos hw_sum
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ m : ℕ, 2 ≤ m →
        c₁ * ((m : ℝ) ^ (-2 * s + 1) * (Real.logb 2 (m : ℝ)) ^ (2 * s * (d - 1 : ℕ))) ≤
          (∑' j : ℕ, K.singularVal (m + j) ^ 2) ∧
        (∑' j : ℕ, K.singularVal (m + j) ^ 2) ≤
          c₂ * ((m : ℝ) ^ (-2 * s + 1) * (Real.logb 2 (m : ℝ)) ^ (2 * s * (d - 1 : ℕ))) := by
  classical
  intro hw_pos hw_sum K
  have hs0 : 0 < s := by linarith
  set q : ℝ := (2 : ℝ) ^ (-(2 * s - 1))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hpoly_sum := summable_poly_mul_geometric (p := d - 1) hq_pos.le hq_lt1
  set S_geom : ℝ := ∑' t : ℕ, ((t + 1 : ℕ) : ℝ) ^ (d - 1) * q ^ t
  have hS_geom_pos : 0 < S_geom := by
    have h0 : ((0 + 1 : ℕ) : ℝ) ^ (d - 1) * q ^ 0 ≤ S_geom :=
      hpoly_sum.le_tsum 0 (fun _ _ ↦ by positivity)
    have h1 : (1 : ℝ) ≤ S_geom := by simpa using h0
    linarith
  -- First prove shell-sum tail bound outside `stepHyperbolicCross d ℓ`:
  -- `∑' k : {k // k ∉ Ω_ℓ}, w(k)^{-2} ≤ C_shell * (ℓ + 2)^(d - 1) * 2^(-(2s - 1) * (ℓ + 1))`
  set C_shell : ℝ := (2 : ℝ) ^ (2 * s * (d : ℝ)) * S_geom
  have hC_shell_pos : 0 < C_shell := by positivity
  have hcompl_le : ∀ ℓ : ℕ,
      (∑' k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ}, (mixedSobolevWeight s k.1)⁻¹ ^ 2) ≤
        C_shell * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ (-(2 * s - 1) * ((ℓ + 1 : ℕ) : ℝ)) := by
    intro ℓ
    refine (hw_sum.subtype _).tsum_le_of_sum_le fun F_sub ↦ ?_
    -- Every `k ∈ F_sub` has `freqProfile` level `ℓ + 1 + t` for some `t ≤ T_max`
    let T_max := F_sub.sup (fun k ↦ (∑ j : Fin d, freqProfile k.1 j) - (ℓ + 1)) + 1
    have hsub_union : F_sub.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        (Finset.range T_max).biUnion (fun t ↦ freqShell d (ℓ + 1 + t)) := by
      intro k hk
      obtain ⟨k_sub, hk_mem, rfl⟩ := Finset.mem_map.mp hk
      have hgt : ℓ < ∑ j : Fin d, freqProfile k_sub.1 j :=
        not_le.mp (mt (mem_stepHyperbolicCross_iff k_sub.1).mpr k_sub.2)
      let t := (∑ j : Fin d, freqProfile k_sub.1 j) - (ℓ + 1)
      have ht_lt : t < T_max :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun u ↦ (∑ j, freqProfile u.1 j) - (ℓ + 1)) hk_mem)
      rw [Finset.mem_biUnion]
      refine ⟨t, Finset.mem_range.mpr ht_lt, ?_⟩
      rw [mem_freqShell_iff]
      dsimp only [t, Function.Embedding.coeFn_mk]
      omega
    calc
      ∑ k ∈ F_sub, (mixedSobolevWeight s k.1)⁻¹ ^ 2
          = ∑ k ∈ F_sub.map ⟨Subtype.val, Subtype.val_injective⟩,
              (mixedSobolevWeight s k)⁻¹ ^ 2 :=
        (Finset.sum_map F_sub ⟨Subtype.val, Subtype.val_injective⟩
          (fun k ↦ (mixedSobolevWeight s k)⁻¹ ^ 2)).symm
      _ ≤ ∑ k ∈ (Finset.range T_max).biUnion (fun t ↦ freqShell d (ℓ + 1 + t)),
            (mixedSobolevWeight s k)⁻¹ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun _ _ _ ↦ sq_nonneg _)
      _ = ∑ t ∈ Finset.range T_max,
            ∑ k ∈ freqShell d (ℓ + 1 + t), (mixedSobolevWeight s k)⁻¹ ^ 2 := by
        refine Finset.sum_biUnion fun t₁ _ t₂ _ hne ↦ ?_
        exact Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
          rw [mem_freqShell_iff] at hk₁ hk₂
          omega
      _ ≤ ∑ t ∈ Finset.range T_max,
            (2 : ℝ) ^ (2 * s * (d : ℝ)) * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) *
              (2 : ℝ) ^ (-(2 * s - 1) * ((ℓ + 1 : ℕ) : ℝ)) *
              (((t + 1 : ℕ) : ℝ) ^ (d - 1) * q ^ t) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hshell_each : ∀ k ∈ freqShell d (ℓ + 1 + t),
            (mixedSobolevWeight s k)⁻¹ ^ 2 ≤
              (2 : ℝ) ^ (2 * s * (d : ℝ)) * (2 : ℝ) ^ (-2 * s * ((ℓ + 1 + t : ℕ) : ℝ)) :=
          fun k hk ↦ (mixedSobolevWeight_inv_sq_shell_bounds hs0.le hk).2
        have hcard_le : ((freqShell d (ℓ + 1 + t)).card : ℝ) ≤
            ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) * ((t + 1 : ℕ) : ℝ) ^ (d - 1) *
              (2 : ℝ) ^ ((ℓ + 1 + t : ℕ) : ℝ) := by
          rw [card_freqShell, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hp_le := card_profileShell_le hd (ℓ + 1 + t)
          have hmul_le : ℓ + 1 + t + 1 ≤ (ℓ + 2) * (t + 1) := by nlinarith
          have hpow := Nat.pow_le_pow_left hmul_le (d - 1)
          rw [Nat.mul_pow] at hpow
          exact_mod_cast hp_le.trans hpow
        calc
          ∑ k ∈ freqShell d (ℓ + 1 + t), (mixedSobolevWeight s k)⁻¹ ^ 2
              ≤ ((freqShell d (ℓ + 1 + t)).card : ℝ) *
                  ((2 : ℝ) ^ (2 * s * (d : ℝ)) *
                    (2 : ℝ) ^ (-2 * s * ((ℓ + 1 + t : ℕ) : ℝ))) := by
            refine (Finset.sum_le_sum hshell_each).trans_eq ?_
            simp
          _ ≤ (((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) * ((t + 1 : ℕ) : ℝ) ^ (d - 1) *
                (2 : ℝ) ^ ((ℓ + 1 + t : ℕ) : ℝ)) *
                ((2 : ℝ) ^ (2 * s * (d : ℝ)) *
                  (2 : ℝ) ^ (-2 * s * ((ℓ + 1 + t : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = (2 : ℝ) ^ (2 * s * (d : ℝ)) * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) *
                (2 : ℝ) ^ (-(2 * s - 1) * ((ℓ + 1 : ℕ) : ℝ)) *
                (((t + 1 : ℕ) : ℝ) ^ (d - 1) * q ^ t) := by
            have hpow_q : q ^ t = (2 : ℝ) ^ (-(2 * s - 1) * (t : ℝ)) := by
              rw [← Real.rpow_natCast q, ← Real.rpow_mul two_pos.le]
            rw [hpow_q]
            have hexp_eq : (2 : ℝ) ^ ((ℓ + 1 + t : ℕ) : ℝ) *
                (2 : ℝ) ^ (-2 * s * ((ℓ + 1 + t : ℕ) : ℝ)) =
                (2 : ℝ) ^ (-(2 * s - 1) * ((ℓ + 1 : ℕ) : ℝ)) *
                  (2 : ℝ) ^ (-(2 * s - 1) * (t : ℝ)) := by
              rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
              congr 1; push_cast; ring
            calc
              (((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) * ((t + 1 : ℕ) : ℝ) ^ (d - 1) *
                  (2 : ℝ) ^ ((ℓ + 1 + t : ℕ) : ℝ)) *
                  ((2 : ℝ) ^ (2 * s * (d : ℝ)) *
                    (2 : ℝ) ^ (-2 * s * ((ℓ + 1 + t : ℕ) : ℝ)))
                  = (2 : ℝ) ^ (2 * s * (d : ℝ)) * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) *
                      ((t + 1 : ℕ) : ℝ) ^ (d - 1) *
                      ((2 : ℝ) ^ ((ℓ + 1 + t : ℕ) : ℝ) *
                        (2 : ℝ) ^ (-2 * s * ((ℓ + 1 + t : ℕ) : ℝ))) := by ring
              _ = _ := by rw [hexp_eq]; ring
      _ = ((2 : ℝ) ^ (2 * s * (d : ℝ)) * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) *
            (2 : ℝ) ^ (-(2 * s - 1) * ((ℓ + 1 : ℕ) : ℝ))) *
            ∑ t ∈ Finset.range T_max, ((t + 1 : ℕ) : ℝ) ^ (d - 1) * q ^ t :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ C_shell * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) *
            (2 : ℝ) ^ (-(2 * s - 1) * ((ℓ + 1 : ℕ) : ℝ)) := by
        have htsum := hpoly_sum.sum_le_tsum (Finset.range T_max) (fun _ _ ↦ by positivity)
        have hnonneg : 0 ≤ (2 : ℝ) ^ (2 * s * (d : ℝ)) * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) *
            (2 : ℝ) ^ (-(2 * s - 1) * ((ℓ + 1 : ℕ) : ℝ)) := by positivity
        calc
          ((2 : ℝ) ^ (2 * s * (d : ℝ)) * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) *
              (2 : ℝ) ^ (-(2 * s - 1) * ((ℓ + 1 : ℕ) : ℝ))) *
              ∑ t ∈ Finset.range T_max, ((t + 1 : ℕ) : ℝ) ^ (d - 1) * q ^ t
              ≤ ((2 : ℝ) ^ (2 * s * (d : ℝ)) * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) *
                  (2 : ℝ) ^ (-(2 * s - 1) * ((ℓ + 1 : ℕ) : ℝ))) * S_geom :=
            mul_le_mul_of_nonneg_left htsum hnonneg
          _ = C_shell * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) *
                (2 : ℝ) ^ (-(2 * s - 1) * ((ℓ + 1 : ℕ) : ℝ)) := by
            dsimp only [C_shell]; ring
  -- Match `m ≥ 2` against minimal shell cutoffs `L` for both lower and upper variational bounds.
  set c_hi : ℝ := C_shell * (3 : ℝ) ^ (d - 1) *
    ((2 * (3 : ℝ) ^ (d - 1)) ^ (2 * s - 1))
  set c_lo_raw : ℝ :=
    ((2 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ *
      ((4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ (2 * s - 1)) *
      (((d : ℝ)⁻¹) ^ (2 * s * (d - 1 : ℕ))))
  set c₁ : ℝ := min c_lo_raw c_hi
  set c₂ : ℝ := max c_lo_raw c_hi
  have hc_hi_pos : 0 < c_hi := by positivity
  have hc_lo_pos : 0 < c_lo_raw := by positivity
  refine ⟨c₁, c₂, lt_min hc_lo_pos hc_hi_pos, (min_le_left _ _).trans (le_max_left _ _),
    fun m hm ↦ ⟨?_, ?_⟩⟩
  · -- LOWER BOUND for `m ≥ 2`
    have hex_sh : ∃ L : ℕ, 2 * m ≤ (freqShell d L).card := by
      refine ⟨2 * m, ?_⟩
      rw [card_freqShell]
      have hp1 : 1 ≤ (profileShell d (2 * m)).card :=
        le_trans (Nat.one_le_pow _ _ (Nat.succ_pos _)) (le_card_profileShell hd (2 * m))
      have h2pow : 2 * m ≤ 2 ^ (2 * m) := (Nat.lt_two_pow_self).le
      exact le_trans h2pow (Nat.le_mul_of_pos_left _ hp1)
    let L := Nat.find hex_sh
    have hL_ge : 2 * m ≤ (freqShell d L).card := Nat.find_spec hex_sh
    have hL_pos : 1 ≤ L := by
      by_contra h0
      have hL0 : L = 0 := by omega
      rw [hL0, card_freqShell] at hL_ge
      have hp0 : (profileShell d 0).card ≤ 1 := by simpa using card_profileShell_le hd 0
      omega
    have hL_prev : (freqShell d (L - 1)).card < 2 * m :=
      not_le.mp (Nat.find_min hex_sh (Nat.sub_lt hL_pos zero_lt_one))
    -- Step L1: `logb 2 m ≤ d * (L + 1)`
    have hlog_m_pos : 1 ≤ Real.logb 2 (m : ℝ) := by
      have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have h1 : Real.logb 2 2 ≤ Real.logb 2 (m : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two (by norm_num) hm_real
      rwa [Real.logb_self_eq_one one_lt_two] at h1
    have hL1_ge_log : Real.logb 2 (m : ℝ) / (d : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
      have hcard_le : (freqShell d L).card ≤ 2 ^ (d * (L + 1)) := by
        rw [card_freqShell]
        have h1 : L + 1 ≤ 2 ^ (L + 1) := (Nat.lt_two_pow_self).le
        have h2 : (profileShell d L).card ≤ (2 ^ (L + 1)) ^ (d - 1) :=
          (card_profileShell_le hd L).trans (Nat.pow_le_pow_left h1 _)
        calc
          (profileShell d L).card * 2 ^ L
              ≤ (2 ^ (L + 1)) ^ (d - 1) * 2 ^ (L + 1) :=
            Nat.mul_le_mul h2 (Nat.pow_le_pow_right (by norm_num) (by omega))
          _ = 2 ^ (d * (L + 1)) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            have : (L + 1) * (d - 1) + (L + 1) = (L + 1) * ((d - 1) + 1) := by ring
            rw [this, Nat.sub_add_cancel hd, mul_comm]
      have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ (d * (L + 1)) := by
        have : m ≤ 2 ^ (d * (L + 1)) := by omega
        exact_mod_cast this
      have hm_pos : (0 : ℝ) < m := by positivity
      have hlog := Real.logb_le_logb_of_le one_lt_two hm_pos hm_le_pow
      rw [← Real.rpow_natCast 2, Real.logb_rpow two_pos one_lt_two.ne'] at hlog
      rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
      push_cast at hlog ⊢
      linarith
    -- Step L2: `((L + 1 : ℕ) : ℝ) ^ (d - 1) * 2 ^ L ≤ 4 * (d + 1)^(d - 1) * m`
    let q_div : ℕ := (L - 1) / d + 1
    have hL1_le_q : L + 1 ≤ (d + 1) * q_div := by
      have hlt : L - 1 + 1 ≤ d * q_div := Nat.lt_mul_div_succ (L - 1) hd
      have hq1 : 1 ≤ q_div := Nat.le_add_left 1 _
      calc
        L + 1 = (L - 1 + 1) + 1 := by omega
        _ ≤ d * q_div + q_div := Nat.add_le_add hlt hq1
        _ = (d + 1) * q_div := by ring
    have hprev_lo : q_div ^ (d - 1) * 2 ^ (L - 1) ≤ (freqShell d (L - 1)).card := by
      rw [card_freqShell]
      exact Nat.mul_le_mul_right _ (le_card_profileShell hd (L - 1))
    have hbox_le_m : ((L + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ L ≤
        4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1) * (m : ℝ) := by
      have hnat : (L + 1) ^ (d - 1) * 2 ^ L ≤ 4 * (d + 1) ^ (d - 1) * m := by
        have hpow_le : (L + 1) ^ (d - 1) ≤ (d + 1) ^ (d - 1) * q_div ^ (d - 1) := by
          rw [← Nat.mul_pow]
          exact Nat.pow_le_pow_left hL1_le_q _
        have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
          conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
        calc
          (L + 1) ^ (d - 1) * 2 ^ L
              ≤ ((d + 1) ^ (d - 1) * q_div ^ (d - 1)) * (2 * 2 ^ (L - 1)) := by
            rw [h2L]; exact Nat.mul_le_mul hpow_le le_rfl
          _ = 2 * (d + 1) ^ (d - 1) * (q_div ^ (d - 1) * 2 ^ (L - 1)) := by ring
          _ ≤ 2 * (d + 1) ^ (d - 1) * (2 * m) :=
            Nat.mul_le_mul_left _ (hprev_lo.trans hL_prev.le)
          _ = 4 * (d + 1) ^ (d - 1) * m := by ring
      exact_mod_cast hnat
    -- Step L3: Apply `card_sub_mul_le_tsum_singularVal_sq` on `F = freqShell d L`
    have hm_le_card : m ≤ (freqShell d L).card := by omega
    have hτ_ge : ∀ k ∈ freqShell d L,
        (2 : ℝ) ^ (-2 * s * (L : ℝ)) ≤ (mixedSobolevWeight s k)⁻¹ ^ 2 :=
      fun k hk ↦ (mixedSobolevWeight_inv_sq_shell_bounds hs0.le hk).1
    have hvar_lo := card_sub_mul_le_tsum_singularVal_sq hd hw_pos hw_sum
      (freqShell d L) hm_le_card (by positivity) hτ_ge
    -- Lower-bound `(freqShell d L).card - m ≥ (freqShell d L).card / 2` in ℝ
    have hsub_ge : ((L + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ L /
        (2 * ((d + 1 : ℕ) : ℝ) ^ (d - 1)) ≤ (((freqShell d L).card - m : ℕ) : ℝ) := by
      have hcard_ge_q : (L + 1) ^ (d - 1) * 2 ^ L ≤
          (d + 1) ^ (d - 1) * (freqShell d L).card := by
        rw [card_freqShell]
        have hq_le : (L - 1) / d ≤ L / d := Nat.div_le_div_right (by omega)
        have hpow_le : (L + 1) ^ (d - 1) ≤ (d + 1) ^ (d - 1) * (L / d + 1) ^ (d - 1) := by
          rw [← Nat.mul_pow]
          exact Nat.pow_le_pow_left (hL1_le_q.trans (Nat.mul_le_mul_left _ (by omega))) _
        calc
          (L + 1) ^ (d - 1) * 2 ^ L
              ≤ (d + 1) ^ (d - 1) * (L / d + 1) ^ (d - 1) * 2 ^ L :=
            Nat.mul_le_mul_right _ hpow_le
          _ = (d + 1) ^ (d - 1) * ((L / d + 1) ^ (d - 1) * 2 ^ L) := by ring
          _ ≤ (d + 1) ^ (d - 1) * ((profileShell d L).card * 2 ^ L) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_card_profileShell hd L))
      have hhalf : (freqShell d L).card ≤ 2 * ((freqShell d L).card - m) := by omega
      have hcast1 : ((L + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ L ≤
          2 * ((d + 1 : ℕ) : ℝ) ^ (d - 1) * (((freqShell d L).card - m : ℕ) : ℝ) := by
        have : (L + 1) ^ (d - 1) * 2 ^ L ≤ 2 * (d + 1) ^ (d - 1) * ((freqShell d L).card - m) :=
          calc
            (L + 1) ^ (d - 1) * 2 ^ L ≤ (d + 1) ^ (d - 1) * (freqShell d L).card := hcard_ge_q
            _ ≤ (d + 1) ^ (d - 1) * (2 * ((freqShell d L).card - m)) :=
              Nat.mul_le_mul_left _ hhalf
            _ = 2 * (d + 1) ^ (d - 1) * ((freqShell d L).card - m) := by ring
        exact_mod_cast this
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    -- Combine `hsub_ge` with `2^(-2*s*L) = 2^(-L) * (2^(-L))^(2*s - 1)` and `hbox_le_m`
    have h2negL : (4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ * (m : ℝ)⁻¹ *
        ((L + 1 : ℕ) : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ (-(L : ℝ)) := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
      have hpos1 : 0 < (2 : ℝ) ^ L := by positivity
      have hpos2 : 0 < 4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1) * (m : ℝ) := by positivity
      have hinv := inv_anti₀ (mul_pos (by positivity) hpos1) hbox_le_m
      calc
        (4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ * (m : ℝ)⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (d - 1)
            = (4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1) * (m : ℝ))⁻¹ *
                ((L + 1 : ℕ) : ℝ) ^ (d - 1) := by field_simp
        _ ≤ (((L + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ L)⁻¹ *
              ((L + 1 : ℕ) : ℝ) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = ((2 : ℝ) ^ L)⁻¹ := by field_simp
    have h2negL_pow : ((4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ (2 * s - 1)) *
        (m : ℝ) ^ (-2 * s + 1) * ((L + 1 : ℕ) : ℝ) ^ ((2 * s - 1) * (d - 1 : ℕ)) ≤
        (2 : ℝ) ^ (-(2 * s - 1) * (L : ℝ)) := by
      have hr := Real.rpow_le_rpow (by positivity) h2negL (by linarith : 0 ≤ 2 * s - 1)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ((L + 1 : ℕ) : ℝ),
        ← Real.rpow_mul (by positivity),
        ← Real.rpow_neg_one (m : ℝ), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul two_pos.le] at hr
      refine le_of_eq_of_le ?_ ( hr.trans_eq ?_ )
      · congr 1
        · congr 1
          congr 1; ring
        · congr 1; ring
      · congr 1; ring
    have hlog_pow : (((d : ℝ)⁻¹) ^ (2 * s * (d - 1 : ℕ))) *
        (Real.logb 2 (m : ℝ)) ^ (2 * s * (d - 1 : ℕ)) ≤
        ((L + 1 : ℕ) : ℝ) ^ (2 * s * (d - 1 : ℕ)) := by
      have hr := Real.rpow_le_rpow (by positivity) hL1_ge_log (by positivity : 0 ≤
        2 * s * (d - 1 : ℕ))
      rwa [div_eq_inv_mul, Real.mul_rpow (by positivity) (by positivity)] at hr
    have hprod_chain : c_lo_raw *
        ((m : ℝ) ^ (-2 * s + 1) * (Real.logb 2 (m : ℝ)) ^ (2 * s * (d - 1 : ℕ))) ≤
        (((freqShell d L).card - m : ℕ) : ℝ) * (2 : ℝ) ^ (-2 * s * (L : ℝ)) := by
      have hsplit_exp : (2 : ℝ) ^ (-2 * s * (L : ℝ)) =
          (2 : ℝ) ^ (-(L : ℝ)) * (2 : ℝ) ^ (-(2 * s - 1) * (L : ℝ)) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      rw [hsplit_exp]
      have hcancel_2L : (((L + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ L /
          (2 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))) * (2 : ℝ) ^ (-(L : ℝ)) =
          (2 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (d - 1) := by
        rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
        field_simp
      have hcomb_L : ((L + 1 : ℕ) : ℝ) ^ (d - 1) *
          ((L + 1 : ℕ) : ℝ) ^ ((2 * s - 1) * (d - 1 : ℕ)) =
          ((L + 1 : ℕ) : ℝ) ^ (2 * s * (d - 1 : ℕ)) := by
        rw [← Real.rpow_natCast ((L + 1 : ℕ) : ℝ), ← Real.rpow_add (by positivity)]
        congr 1; ring
      calc
        c_lo_raw * ((m : ℝ) ^ (-2 * s + 1) * (Real.logb 2 (m : ℝ)) ^ (2 * s * (d - 1 : ℕ)))
            = (2 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ *
                ((4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ (2 * s - 1)) *
                (m : ℝ) ^ (-2 * s + 1) *
                ((((d : ℝ)⁻¹) ^ (2 * s * (d - 1 : ℕ))) *
                  (Real.logb 2 (m : ℝ)) ^ (2 * s * (d - 1 : ℕ))) := by
          dsimp only [c_lo_raw]; ring
        _ ≤ (2 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ *
              ((4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ (2 * s - 1)) *
              (m : ℝ) ^ (-2 * s + 1) *
              ((L + 1 : ℕ) : ℝ) ^ (2 * s * (d - 1 : ℕ)) :=
          mul_le_mul_of_nonneg_left hlog_pow (by positivity)
        _ = ((2 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (d - 1)) *
              (((4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ (2 * s - 1)) *
                (m : ℝ) ^ (-2 * s + 1) * ((L + 1 : ℕ) : ℝ) ^ ((2 * s - 1) * (d - 1 : ℕ))) := by
          rw [← hcomb_L]; ring
        _ ≤ ((2 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (d - 1)) *
              (2 : ℝ) ^ (-(2 * s - 1) * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left h2negL_pow (by positivity)
        _ = ((((L + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ L /
              (2 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))) * (2 : ℝ) ^ (-(L : ℝ))) *
              (2 : ℝ) ^ (-(2 * s - 1) * (L : ℝ)) := by rw [hcancel_2L]
        _ ≤ (((freqShell d L).card - m : ℕ) : ℝ) *
              ((2 : ℝ) ^ (-(L : ℝ)) * (2 : ℝ) ^ (-(2 * s - 1) * (L : ℝ))) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsub_ge (by positivity)) (by positivity)
    have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) := by linarith
    have hrate_nn : 0 ≤ (m : ℝ) ^ (-2 * s + 1) *
        (Real.logb 2 (m : ℝ)) ^ (2 * s * (d - 1 : ℕ)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hlog_nn _)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hrate_nn).trans
      (hprod_chain.trans hvar_lo)
  · -- UPPER BOUND for `m ≥ 2`
    have hex_hi : ∃ L : ℕ, m < (stepHyperbolicCross d L).card := by
      refine ⟨m, ?_⟩
      have hb := (card_stepHyperbolicCross_bounds hd m).1
      have hp1 : 1 ≤ (m / d + 1) ^ (d - 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h2m : m < 2 ^ m := Nat.lt_two_pow_self
      exact lt_of_lt_of_le h2m ((Nat.le_mul_of_pos_left _ hp1).trans hb)
    let L := Nat.find hex_hi
    have hL_gt : m < (stepHyperbolicCross d L).card := Nat.find_spec hex_hi
    have hL_pos : 1 ≤ L := by
      by_contra h0
      have hL0 : L = 0 := by omega
      rw [hL0] at hL_gt
      have hb0 := (card_stepHyperbolicCross_bounds hd 0).2
      simp at hb0
      omega
    have hL_prev : (stepHyperbolicCross d (L - 1)).card ≤ m :=
      not_lt.mp (Nat.find_min hex_hi (Nat.sub_lt hL_pos zero_lt_one))
    -- Apply variational upper bound on `F = stepHyperbolicCross d (L - 1)`
    have hvar_hi := (tsum_singularVal_sq_le_compl hd hw_pos hw_sum
      (stepHyperbolicCross d (L - 1)) hL_prev).trans (hcompl_le (L - 1))
    have hidx1 : L - 1 + 1 = L := by omega
    have hidx2 : L - 1 + 2 = L + 1 := by omega
    rw [hidx1, hidx2] at hvar_hi
    -- Bound `L + 1 ≤ 3 * logb 2 m` (since `2^(L - 1) ≤ |Ω_{L - 1}| ≤ m` and `1 ≤ logb 2 m`)
    have hlog_ge1 : 1 ≤ Real.logb 2 (m : ℝ) := by
      have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have h1 := Real.logb_le_logb_of_le one_lt_two (by norm_num) hm_real
      rwa [Real.logb_self_eq_one one_lt_two] at h1
    have hL1_le_log : ((L + 1 : ℕ) : ℝ) ≤ 3 * Real.logb 2 (m : ℝ) := by
      have h2_le_m : 2 ^ (L - 1) ≤ m := by
        have hb := (card_stepHyperbolicCross_bounds hd (L - 1)).1
        have hp1 : 1 ≤ ((L - 1) / d + 1) ^ (d - 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
        exact ((Nat.le_mul_of_pos_left _ hp1).trans hb).trans hL_prev
      have h2_real : (2 : ℝ) ^ ((L - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast h2_le_m
      have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) h2_real
      rw [Real.logb_rpow two_pos one_lt_two.ne'] at hlog
      have hcast : ((L + 1 : ℕ) : ℝ) = ((L - 1 : ℕ) : ℝ) + 2 := by
        have : L + 1 = (L - 1) + 2 := by omega
        rw [this]; push_cast; rfl
      linarith
    -- Bound `2^(-L) ≤ 2 * 3^(d - 1) * m⁻¹ * (logb 2 m)^(d - 1)` from `m < |Ω_L| ≤ 2 * (L + 1)^(d -
    -- 1) * 2^L`
    have hm_lt_card : (m : ℝ) ≤ 2 * (3 : ℝ) ^ (d - 1) *
        (Real.logb 2 (m : ℝ)) ^ (d - 1) * (2 : ℝ) ^ L := by
      have hb := (card_stepHyperbolicCross_bounds hd L).2
      have hm_le_nat : (m : ℝ) ≤ 2 * ((L + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ L := by
        have : m ≤ 2 * (L + 1) ^ (d - 1) * 2 ^ L := hL_gt.le.trans hb
        exact_mod_cast this
      have hpow_log : ((L + 1 : ℕ) : ℝ) ^ (d - 1) ≤
          (3 : ℝ) ^ (d - 1) * (Real.logb 2 (m : ℝ)) ^ (d - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hL1_le_log _
      calc
        (m : ℝ) ≤ 2 * ((L + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ L := hm_le_nat
        _ ≤ 2 * ((3 : ℝ) ^ (d - 1) * (Real.logb 2 (m : ℝ)) ^ (d - 1)) * (2 : ℝ) ^ L := by
          gcongr
        _ = 2 * (3 : ℝ) ^ (d - 1) * (Real.logb 2 (m : ℝ)) ^ (d - 1) * (2 : ℝ) ^ L := by ring
    have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) := by linarith
    have h2negL_le : (2 : ℝ) ^ (-(L : ℝ)) ≤
        2 * (3 : ℝ) ^ (d - 1) * (m : ℝ)⁻¹ * (Real.logb 2 (m : ℝ)) ^ (d - 1) := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
      have hm_pos : (0 : ℝ) < m := by positivity
      have hinv := inv_anti₀ hm_pos hm_lt_card
      have hc_pos : 0 < 2 * (3 : ℝ) ^ (d - 1) * (Real.logb 2 (m : ℝ)) ^ (d - 1) :=
        mul_pos (by positivity) (pow_pos (by linarith) _)
      calc
        ((2 : ℝ) ^ L)⁻¹
            = (2 * (3 : ℝ) ^ (d - 1) * (Real.logb 2 (m : ℝ)) ^ (d - 1)) *
                (2 * (3 : ℝ) ^ (d - 1) * (Real.logb 2 (m : ℝ)) ^ (d - 1) * (2 : ℝ) ^ L)⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
        _ ≤ (2 * (3 : ℝ) ^ (d - 1) * (Real.logb 2 (m : ℝ)) ^ (d - 1)) * (m : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hc_pos.le
        _ = 2 * (3 : ℝ) ^ (d - 1) * (m : ℝ)⁻¹ * (Real.logb 2 (m : ℝ)) ^ (d - 1) := by ring
    have h2negL_pow : (2 : ℝ) ^ (-(2 * s - 1) * (L : ℝ)) ≤
        ((2 * (3 : ℝ) ^ (d - 1)) ^ (2 * s - 1)) * (m : ℝ) ^ (-2 * s + 1) *
          (Real.logb 2 (m : ℝ)) ^ ((2 * s - 1) * (d - 1 : ℕ)) := by
      have hexp : (2 : ℝ) ^ (-(2 * s - 1) * (L : ℝ)) = ((2 : ℝ) ^ (-(L : ℝ))) ^ (2 * s - 1) := by
        rw [← Real.rpow_mul two_pos.le]; congr 1; ring
      rw [hexp]
      have hc_nn : 0 ≤ 2 * (3 : ℝ) ^ (d - 1) * (m : ℝ)⁻¹ := by positivity
      have hl_nn : 0 ≤ (Real.logb 2 (m : ℝ)) ^ (d - 1) := pow_nonneg hlog_nn _
      refine (Real.rpow_le_rpow (by positivity) h2negL_le (by linarith)).trans_eq ?_
      rw [Real.mul_rpow hc_nn hl_nn,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_neg_one (m : ℝ), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (Real.logb 2 (m : ℝ)), ← Real.rpow_mul hlog_nn]
      congr 1
      · congr 1
        congr 1; ring
      · congr 1; ring
    have hpow_L1 : ((L + 1 : ℕ) : ℝ) ^ (d - 1) ≤
        (3 : ℝ) ^ (d - 1) * (Real.logb 2 (m : ℝ)) ^ (d - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hL1_le_log _
    have hcomb_log : (Real.logb 2 (m : ℝ)) ^ (d - 1) *
        (Real.logb 2 (m : ℝ)) ^ ((2 * s - 1) * (d - 1 : ℕ)) =
        (Real.logb 2 (m : ℝ)) ^ (2 * s * (d - 1 : ℕ)) := by
      rw [← Real.rpow_natCast (Real.logb 2 (m : ℝ)), ← Real.rpow_add (by linarith)]
      congr 1; ring
    have htot_hi : C_shell * ((L + 1 : ℕ) : ℝ) ^ (d - 1) *
        (2 : ℝ) ^ (-(2 * s - 1) * (L : ℝ)) ≤
        c_hi * ((m : ℝ) ^ (-2 * s + 1) * (Real.logb 2 (m : ℝ)) ^ (2 * s * (d - 1 : ℕ))) := by
      have h2_nn : 0 ≤ ((2 * (3 : ℝ) ^ (d - 1)) ^ (2 * s - 1)) * (m : ℝ) ^ (-2 * s + 1) *
          (Real.logb 2 (m : ℝ)) ^ ((2 * s - 1) * (d - 1 : ℕ)) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hlog_nn _)
      calc
        C_shell * ((L + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ (-(2 * s - 1) * (L : ℝ))
            ≤ C_shell * ((3 : ℝ) ^ (d - 1) * (Real.logb 2 (m : ℝ)) ^ (d - 1)) *
                (((2 * (3 : ℝ) ^ (d - 1)) ^ (2 * s - 1)) * (m : ℝ) ^ (-2 * s + 1) *
                  (Real.logb 2 (m : ℝ)) ^ ((2 * s - 1) * (d - 1 : ℕ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_L1 hC_shell_pos.le)
            h2negL_pow (by positivity) (mul_nonneg hC_shell_pos.le
              (mul_nonneg (by positivity) (pow_nonneg hlog_nn _)))
        _ = c_hi * ((m : ℝ) ^ (-2 * s + 1) *
              ((Real.logb 2 (m : ℝ)) ^ (d - 1) *
                (Real.logb 2 (m : ℝ)) ^ ((2 * s - 1) * (d - 1 : ℕ)))) := by
          dsimp only [c_hi]; ring
        _ = c_hi * ((m : ℝ) ^ (-2 * s + 1) *
              (Real.logb 2 (m : ℝ)) ^ (2 * s * (d - 1 : ℕ))) := by rw [hcomb_log]
    have hrate_nn : 0 ≤ (m : ℝ) ^ (-2 * s + 1) *
        (Real.logb 2 (m : ℝ)) ^ (2 * s * (d - 1 : ℕ)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hlog_nn _)
    exact hvar_hi.trans (htot_hi.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hrate_nn))

end PaperLib.Fourier
