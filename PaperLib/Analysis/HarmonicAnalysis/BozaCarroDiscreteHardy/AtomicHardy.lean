/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.DiscretePQAtoms
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing
import TauCeti.Analysis.MeanInequalities

/-!
# Discrete Atomic Hardy Spaces `H^{p, q, s}_{at}(ℤ^n)`: Quasinorm, Embeddings, and Completeness

Foundational theory of discrete atomic Hardy spaces on `ℤ^n` (`Fin n → ℤ`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Atomic decompositions and Hardy quasinorm**:
   `PaperLib.BozaCarroDiscreteHardy.IsDiscreteAtomicDecomp`,
   `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyEPow` (`‖f‖_{H^{p,q,s}}^p` as infimum of
   `∑_k |λ_k|^p`), `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyENorm`,
   `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyNorm`, and
   membership `PaperLib.BozaCarroDiscreteHardy.MemDiscreteAtomicHardy`.
2. **Vector-space and F-space completeness**: `p`-triangle inequality
   (`discreteAtomicHardyEPow_add_le`), homogeneity (`discreteAtomicHardyEPow_smul`,
   `discreteAtomicHardyNorm_smul`), translation invariance (`discreteAtomicHardyEPow_translate`),
   exponent/moment monotonicity (`discreteAtomicHardyEPow_le_of_le`), and the metric F-space
   structure `PaperLib.BozaCarroDiscreteHardy.DiscreteAtomicHardySpace` (`MetricSpace`,
   `CompleteSpace`,
   `ContinuousAdd`, `ContinuousSMul`).
3. **Embeddings and vanishing-integral obstruction**: continuous embeddings into `ℓ^p`, `ℓ^r`
   (`p ≤ r ≤ ∞`), and `ℓ^∞`, summability of every `f ∈ H^{p,q,s}_{at}`, vanishing total mass
   `∑' j, f j = 0`, nonzero witness
   (`PaperLib.BozaCarroDiscreteHardy.exists_nonzero_memDiscreteAtomicHardy`), and
   point-mass exclusion (`PaperLib.BozaCarroDiscreteHardy.not_memDiscreteAtomicHardy_single`).

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.IsDiscreteAtomicDecomp`,
  `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyEPow`,
  `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyENorm`,
  `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyNorm`,
  `PaperLib.BozaCarroDiscreteHardy.MemDiscreteAtomicHardy`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteAtomicHardySpace`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteAtomicHardySpace.ofAtom`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyEPow_add_le`,
  `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyNorm_smul`,
  `PaperLib.BozaCarroDiscreteHardy.eLpNorm_le_discreteAtomicHardyENorm`,
  `PaperLib.BozaCarroDiscreteHardy.norm_apply_le_discreteAtomicHardyNorm`,
  `PaperLib.BozaCarroDiscreteHardy.tsum_eq_zero_of_memDiscreteAtomicHardy`,
  `PaperLib.BozaCarroDiscreteHardy.exists_nonzero_memDiscreteAtomicHardy`,
  `PaperLib.BozaCarroDiscreteHardy.not_memDiscreteAtomicHardy_single`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

section AtomicDecomp

/-- Valid `(p, q, s)`-atomic decomposition `f = ∑' k, lam k • a k` on `ℤ^n` with
`Summable (fun k ↦ ‖lam k‖ ^ p)` and pointwise convergence at every site `j : Fin n → ℤ`. -/
structure IsDiscreteAtomicDecomp {n : ℕ} (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℤ) → ℂ) (lam : ℕ → ℂ) (Q : ℕ → Finset (Fin n → ℤ))
    (a : ℕ → (Fin n → ℤ) → ℂ) : Prop where
  /-- Each `a k` is a discrete `(p, q, s)`-atom centered at `Q k`. -/
  atom : ∀ k : ℕ, IsDiscretePQAtom p q s (Q k) (a k)
  /-- The `ℓ^p` energy of the coefficients `lam` is finite. -/
  summable_rpow : Summable fun k : ℕ ↦ ‖lam k‖ ^ p
  /-- Pointwise convergence of `∑' k, lam k * a k j` to `f j` at every lattice site. -/
  hasSum : ∀ j : Fin n → ℤ, HasSum (fun k : ℕ ↦ lam k * a k j) (f j)

/-- Equivalence unfolding the fields of `IsDiscreteAtomicDecomp`. -/
theorem isDiscreteAtomicDecomp_def {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {f : (Fin n → ℤ) → ℂ} {lam : ℕ → ℂ} {Q : ℕ → Finset (Fin n → ℤ)}
    {a : ℕ → (Fin n → ℤ) → ℂ} :
    IsDiscreteAtomicDecomp p q s f lam Q a ↔
      (∀ k : ℕ, IsDiscretePQAtom p q s (Q k) (a k)) ∧
      (Summable fun k : ℕ ↦ ‖lam k‖ ^ p) ∧
      (∀ j : Fin n → ℤ, HasSum (fun k : ℕ ↦ lam k * a k j) (f j)) :=
  ⟨fun h ↦ ⟨h.atom, h.summable_rpow, h.hasSum⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Extended `p`-th power of the discrete atomic Hardy quasinorm:
`inf { ∑' k, ‖lam k‖ₑ ^ p | f = ∑_k lam k a_k }`. -/
@[expose] noncomputable def discreteAtomicHardyEPow (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℤ) → ℂ) : ℝ≥0∞ :=
  ⨅ (lam : ℕ → ℂ) (Q : ℕ → Finset (Fin n → ℤ)) (a : ℕ → (Fin n → ℤ) → ℂ)
    (_ : IsDiscreteAtomicDecomp p q s f lam Q a),
    ∑' k : ℕ, ‖lam k‖ₑ ^ p

/-- Extended discrete atomic Hardy quasinorm `(discreteAtomicHardyEPow n p q s f) ^ (1 / p)`. -/
@[expose] noncomputable def discreteAtomicHardyENorm (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℤ) → ℂ) : ℝ≥0∞ :=
  (discreteAtomicHardyEPow n p q s f) ^ (1 / p)

/-- Definitional equation for `discreteAtomicHardyENorm`. -/
theorem discreteAtomicHardyENorm_def (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℤ) → ℂ) :
    discreteAtomicHardyENorm n p q s f = (discreteAtomicHardyEPow n p q s f) ^ (1 / p) := rfl

/-- Real-valued discrete atomic Hardy quasinorm `(discreteAtomicHardyENorm n p q s f).toReal`. -/
@[expose] noncomputable def discreteAtomicHardyNorm (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℤ) → ℂ) : ℝ :=
  (discreteAtomicHardyENorm n p q s f).toReal

/-- Definitional equation for `discreteAtomicHardyNorm`. -/
theorem discreteAtomicHardyNorm_def (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℤ) → ℂ) :
    discreteAtomicHardyNorm n p q s f = (discreteAtomicHardyENorm n p q s f).toReal := rfl

/-- Membership predicate for the discrete atomic Hardy space `H^{p, q, s}_{at}(ℤ^n)`. -/
@[expose] def MemDiscreteAtomicHardy (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℤ) → ℂ) : Prop :=
  discreteAtomicHardyEPow n p q s f < ⊤

/-- Upper bound on `discreteAtomicHardyEPow` from any valid atomic decomposition. -/
theorem discreteAtomicHardyEPow_le_of_decomp {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {f : (Fin n → ℤ) → ℂ} {lam : ℕ → ℂ} {Q : ℕ → Finset (Fin n → ℤ)}
    {a : ℕ → (Fin n → ℤ) → ℂ} (h : IsDiscreteAtomicDecomp p q s f lam Q a) :
    discreteAtomicHardyEPow n p q s f ≤ ∑' k : ℕ, ‖lam k‖ₑ ^ p :=
  iInf₂_le_of_le lam Q (iInf₂_le a h)

private lemma tsum_enorm_rpow_eq_ofReal {p : ℝ} (hp₀ : 0 ≤ p) {lam : ℕ → ℂ}
    (hs : Summable fun k : ℕ ↦ ‖lam k‖ ^ p) :
    (∑' k : ℕ, ‖lam k‖ₑ ^ p) = ENNReal.ofReal (∑' k : ℕ, ‖lam k‖ ^ p) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.rpow_nonneg (norm_nonneg _) _) hs]
  refine tsum_congr fun k ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀]

/-- A sequence belongs to `H^{p, q, s}_{at}(ℤ^n)` iff it admits an atomic decomposition. -/
theorem memDiscreteAtomicHardy_iff {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) {q : ℝ≥0∞} {s : ℕ}
    {f : (Fin n → ℤ) → ℂ} :
    MemDiscreteAtomicHardy n p q s f ↔
      ∃ lam Q a, IsDiscreteAtomicDecomp p q s f lam Q a := by
  constructor
  · intro hf
    by_contra hnone
    push Not at hnone
    have htop : discreteAtomicHardyEPow n p q s f = ⊤ := by
      simp [discreteAtomicHardyEPow, hnone]
    exact hf.ne htop
  · rintro ⟨lam, Q, a, h⟩
    refine (discreteAtomicHardyEPow_le_of_decomp h).trans_lt ?_
    rw [tsum_enorm_rpow_eq_ofReal hp₀ h.summable_rpow]
    exact ENNReal.ofReal_lt_top

/-- Existence of a near-optimal atomic decomposition within `ε` of `discreteAtomicHardyEPow`. -/
theorem exists_decomp_lt_add {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {f : (Fin n → ℤ) → ℂ} (hf : MemDiscreteAtomicHardy n p q s f) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (lam : ℕ → ℂ) (Q : ℕ → Finset (Fin n → ℤ)) (a : ℕ → (Fin n → ℤ) → ℂ),
      IsDiscreteAtomicDecomp p q s f lam Q a ∧
      ∑' k : ℕ, ‖lam k‖ₑ ^ p < discreteAtomicHardyEPow n p q s f + ε := by
  have hlt : discreteAtomicHardyEPow n p q s f < discreteAtomicHardyEPow n p q s f + ε :=
    ENNReal.lt_add_right hf.ne hε.ne'
  obtain ⟨lam, hlam⟩ := iInf_lt_iff.mp hlt
  obtain ⟨Q, hQ⟩ := iInf_lt_iff.mp hlam
  obtain ⟨a, ha⟩ := iInf_lt_iff.mp hQ
  obtain ⟨hdec, hval⟩ := iInf_lt_iff.mp ha
  exact ⟨lam, Q, a, hdec, hval⟩

/-- Trivial atomic decomposition of the zero sequence. -/
theorem isDiscreteAtomicDecomp_zero {n : ℕ} (p : ℝ) (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ) :
    IsDiscreteAtomicDecomp p q s (0 : (Fin n → ℤ) → ℂ)
      (fun _ ↦ 0) (fun _ ↦ discreteCube 0 1) (fun _ _ ↦ 0) where
  atom _ := isDiscretePQAtom_zero p q s (isDiscreteCube_discreteCube 0 le_rfl)
  summable_rpow := by simp [Real.zero_rpow hp₀.ne', summable_zero]
  hasSum j := by simp

/-- The extended `p`-energy of the zero sequence is `0`. -/
theorem discreteAtomicHardyEPow_zero {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ) :
    discreteAtomicHardyEPow n p q s 0 = 0 := by
  refine le_antisymm ?_ bot_le
  refine (discreteAtomicHardyEPow_le_of_decomp (isDiscreteAtomicDecomp_zero p hp₀ q s)).trans_eq ?_
  simp [ENNReal.zero_rpow_of_pos hp₀]

/-- The extended Hardy quasinorm of the zero sequence is `0`. -/
theorem discreteAtomicHardyENorm_zero {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ) :
    discreteAtomicHardyENorm n p q s 0 = 0 := by
  rw [discreteAtomicHardyENorm, discreteAtomicHardyEPow_zero hp₀,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp₀)]

/-- The real-valued Hardy quasinorm of the zero sequence is `0`. -/
theorem discreteAtomicHardyNorm_zero {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ) :
    discreteAtomicHardyNorm n p q s 0 = 0 := by
  simp [discreteAtomicHardyNorm, discreteAtomicHardyENorm_zero hp₀]

/-- The zero sequence belongs to `H^{p, q, s}_{at}(ℤ^n)`. -/
theorem memDiscreteAtomicHardy_zero {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ) :
    MemDiscreteAtomicHardy n p q s 0 := by
  simp [MemDiscreteAtomicHardy, discreteAtomicHardyEPow_zero hp₀]

/-- Extended `p`-energy bound for a scalar multiple `c • a₀` of a single atom. -/
theorem discreteAtomicHardyEPow_single_atom {n : ℕ} {p : ℝ} (hp₀ : 0 < p) {q : ℝ≥0∞} {s : ℕ}
    {Q₀ : Finset (Fin n → ℤ)} {a₀ : (Fin n → ℤ) → ℂ} (ha₀ : IsDiscretePQAtom p q s Q₀ a₀)
    (c : ℂ) :
    discreteAtomicHardyEPow n p q s (c • a₀) ≤ ‖c‖ₑ ^ p := by
  let lam : ℕ → ℂ := fun k ↦ if k = 0 then c else 0
  let Q : ℕ → Finset (Fin n → ℤ) := fun k ↦ if k = 0 then Q₀ else discreteCube 0 1
  let a : ℕ → (Fin n → ℤ) → ℂ := fun k ↦ if k = 0 then a₀ else 0
  have hdec : IsDiscreteAtomicDecomp p q s (c • a₀) lam Q a :=
    { atom := fun k ↦ by
        rcases k with _ | k
        · simpa [Q, a] using ha₀
        · simpa [Q, a] using isDiscretePQAtom_zero p q s (isDiscreteCube_discreteCube 0 le_rfl)
      summable_rpow := by
        refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
        simp [lam, Finset.mem_singleton.not.mp hk, Real.zero_rpow hp₀.ne']
      hasSum := fun j ↦ by
        have heq : (fun k : ℕ ↦ lam k * a k j) = fun k ↦ if k = 0 then c * a₀ j else 0 := by
          ext k; rcases k with _ | k <;> simp [lam, a]
        rw [heq]
        simpa [Pi.smul_apply, smul_eq_mul] using hasSum_ite_eq 0 (c * a₀ j) }
  refine (discreteAtomicHardyEPow_le_of_decomp hdec).trans_eq ?_
  have heq : (fun k : ℕ ↦ ‖lam k‖ₑ ^ p) = fun k ↦ if k = 0 then ‖c‖ₑ ^ p else 0 := by
    ext k; rcases k with _ | k <;> simp [lam, ENNReal.zero_rpow_of_pos hp₀]
  rw [heq, tsum_ite_eq]

/-- Monotonicity of `discreteAtomicHardyEPow` as `q` and `s` decrease. -/
theorem discreteAtomicHardyEPow_le_of_le {n : ℕ} (p : ℝ) {q₁ q₂ : ℝ≥0∞} (hq₁ : 1 ≤ q₁)
    (hq₁₂ : q₁ ≤ q₂) {s₁ s₂ : ℕ} (hs₁₂ : s₁ ≤ s₂) (f : (Fin n → ℤ) → ℂ) :
    discreteAtomicHardyEPow n p q₁ s₁ f ≤ discreteAtomicHardyEPow n p q₂ s₂ f := by
  refine le_iInf fun lam ↦ le_iInf fun Q ↦ le_iInf fun a ↦ le_iInf fun hdec ↦ ?_
  have hdec₁ : IsDiscreteAtomicDecomp p q₁ s₁ f lam Q a :=
    { atom := fun k ↦ (hdec.atom k).mono hq₁ hq₁₂ hs₁₂
      summable_rpow := hdec.summable_rpow
      hasSum := hdec.hasSum }
  exact discreteAtomicHardyEPow_le_of_decomp hdec₁

/-- Monotonicity of membership in `H^{p, q, s}_{at}(ℤ^n)` in `q` and `s`. -/
theorem MemDiscreteAtomicHardy.mono {n : ℕ} {p : ℝ} {q₁ q₂ : ℝ≥0∞} (hq₁ : 1 ≤ q₁)
    (hq₁₂ : q₁ ≤ q₂) {s₁ s₂ : ℕ} (hs₁₂ : s₁ ≤ s₂) {f : (Fin n → ℤ) → ℂ}
    (hf : MemDiscreteAtomicHardy n p q₂ s₂ f) : MemDiscreteAtomicHardy n p q₁ s₁ f :=
  (discreteAtomicHardyEPow_le_of_le p hq₁ hq₁₂ hs₁₂ f).trans_lt hf

/-- Translation invariance of `discreteAtomicHardyEPow` on `ℤ^n`. -/
theorem discreteAtomicHardyEPow_translate {n : ℕ} (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℤ) → ℂ) (v : Fin n → ℤ) :
    discreteAtomicHardyEPow n p q s (fun j ↦ f (j - v)) = discreteAtomicHardyEPow n p q s f := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun lam ↦ le_iInf fun Q ↦ le_iInf fun a ↦ le_iInf fun hdec ↦ ?_
    have hdec' : IsDiscreteAtomicDecomp p q s (fun j ↦ f (j - v))
        lam (fun k ↦ (Q k).image (· + v)) (fun k j ↦ a k (j - v)) :=
      { atom := fun k ↦ (hdec.atom k).translate v
        summable_rpow := hdec.summable_rpow
        hasSum := fun j ↦ hdec.hasSum (j - v) }
    exact discreteAtomicHardyEPow_le_of_decomp hdec'
  · refine le_iInf fun lam ↦ le_iInf fun Q ↦ le_iInf fun a ↦ le_iInf fun hdec ↦ ?_
    have hdec' : IsDiscreteAtomicDecomp p q s f
        lam (fun k ↦ (Q k).image (· + (-v))) (fun k j ↦ a k (j - (-v))) :=
      { atom := fun k ↦ (hdec.atom k).translate (-v)
        summable_rpow := hdec.summable_rpow
        hasSum := fun j ↦ by
          simpa [sub_neg_eq_add, add_sub_cancel_right] using hdec.hasSum (j + v) }
    exact discreteAtomicHardyEPow_le_of_decomp hdec'

/-- Membership in `H^{p, q, s}_{at}(ℤ^n)` is invariant under lattice translations. -/
theorem MemDiscreteAtomicHardy.translate {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {f : (Fin n → ℤ) → ℂ} (hf : MemDiscreteAtomicHardy n p q s f) (v : Fin n → ℤ) :
    MemDiscreteAtomicHardy n p q s (fun j ↦ f (j - v)) := by
  simpa [MemDiscreteAtomicHardy, discreteAtomicHardyEPow_translate] using hf

private def interleaveSeq {α : Type*} (u v : ℕ → α) (k : ℕ) : α :=
  if k % 2 = 0 then u (k / 2) else v (k / 2)

@[simp] private lemma interleaveSeq_two_mul {α : Type*} (u v : ℕ → α) (k : ℕ) :
    interleaveSeq u v (2 * k) = u k := by
  simp [interleaveSeq]

@[simp] private lemma interleaveSeq_two_mul_add_one {α : Type*} (u v : ℕ → α) (k : ℕ) :
    interleaveSeq u v (2 * k + 1) = v k := by
  simp [interleaveSeq, Nat.add_div]

/-- `p`-triangle inequality for `discreteAtomicHardyEPow`. -/
theorem discreteAtomicHardyEPow_add_le {n : ℕ} (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (f g : (Fin n → ℤ) → ℂ) :
    discreteAtomicHardyEPow n p q s (f + g) ≤
      discreteAtomicHardyEPow n p q s f + discreteAtomicHardyEPow n p q s g := by
  by_cases hf : MemDiscreteAtomicHardy n p q s f
  · by_cases hg : MemDiscreteAtomicHardy n p q s g
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hhalf : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne'
        ENNReal.ofNat_ne_top
      obtain ⟨lam₁, Q₁, a₁, h₁, hlt₁⟩ := exists_decomp_lt_add hf hhalf
      obtain ⟨lam₂, Q₂, a₂, h₂, hlt₂⟩ := exists_decomp_lt_add hg hhalf
      let lam := interleaveSeq lam₁ lam₂
      let Q := interleaveSeq Q₁ Q₂
      let a := interleaveSeq a₁ a₂
      have hdec : IsDiscreteAtomicDecomp p q s (f + g) lam Q a :=
        { atom := fun k ↦ by
            dsimp only [Q, a, interleaveSeq]
            split_ifs
            · exact h₁.atom _
            · exact h₂.atom _
          summable_rpow := by
            have he_eq : (fun k ↦ ‖lam (2 * k)‖ ^ p) = fun k ↦ ‖lam₁ k‖ ^ p :=
              funext fun k ↦ by dsimp only [lam]; rw [interleaveSeq_two_mul]
            have ho_eq : (fun k ↦ ‖lam (2 * k + 1)‖ ^ p) = fun k ↦ ‖lam₂ k‖ ^ p :=
              funext fun k ↦ by dsimp only [lam]; rw [interleaveSeq_two_mul_add_one]
            exact Summable.even_add_odd (f := fun k : ℕ ↦ ‖lam k‖ ^ p)
              (he_eq ▸ h₁.summable_rpow) (ho_eq ▸ h₂.summable_rpow)
          hasSum := fun j ↦ by
            have he_eq : (fun k ↦ lam (2 * k) * a (2 * k) j) = fun k ↦ lam₁ k * a₁ k j :=
              funext fun k ↦ by dsimp only [lam, a]; rw [interleaveSeq_two_mul,
                interleaveSeq_two_mul]
            have ho_eq : (fun k ↦ lam (2 * k + 1) * a (2 * k + 1) j) = fun k ↦ lam₂ k * a₂ k j :=
              funext fun k ↦ by
                dsimp only [lam, a]; rw [interleaveSeq_two_mul_add_one,
                  interleaveSeq_two_mul_add_one]
            have he : HasSum (fun k ↦ lam (2 * k) * a (2 * k) j) (f j) :=
              he_eq ▸ h₁.hasSum j
            have ho : HasSum (fun k ↦ lam (2 * k + 1) * a (2 * k + 1) j) (g j) :=
              ho_eq ▸ h₂.hasSum j
            have hs : Summable (fun k ↦ lam k * a k j) :=
              Summable.even_add_odd (f := fun k ↦ lam k * a k j) he.summable ho.summable
            have hsum := tsum_even_add_odd (f := fun k ↦ lam k * a k j) he.summable ho.summable
            rw [he.tsum_eq, ho.tsum_eq] at hsum
            have hhas := hs.hasSum
            rw [← hsum] at hhas
            exact hhas }
      have hsum_en : (∑' k : ℕ, ‖lam k‖ₑ ^ p) =
          (∑' k : ℕ, ‖lam₁ k‖ₑ ^ p) + ∑' k : ℕ, ‖lam₂ k‖ₑ ^ p := by
        have he_en : (fun k : ℕ ↦ ‖lam (2 * k)‖ₑ ^ p) = fun k ↦ ‖lam₁ k‖ₑ ^ p :=
          funext fun k ↦ by dsimp only [lam]; rw [interleaveSeq_two_mul]
        have ho_en : (fun k : ℕ ↦ ‖lam (2 * k + 1)‖ₑ ^ p) = fun k ↦ ‖lam₂ k‖ₑ ^ p :=
          funext fun k ↦ by dsimp only [lam]; rw [interleaveSeq_two_mul_add_one]
        have h := tsum_even_add_odd (f := fun k : ℕ ↦ ‖lam k‖ₑ ^ p)
          CompleteLattice.summable CompleteLattice.summable
        rw [he_en, ho_en] at h
        exact h.symm
      calc
        discreteAtomicHardyEPow n p q s (f + g) ≤ ∑' k : ℕ, ‖lam k‖ₑ ^ p :=
          discreteAtomicHardyEPow_le_of_decomp hdec
        _ = (∑' k : ℕ, ‖lam₁ k‖ₑ ^ p) + ∑' k : ℕ, ‖lam₂ k‖ₑ ^ p := hsum_en
        _ ≤ (discreteAtomicHardyEPow n p q s f + (ε : ℝ≥0∞) / 2) +
              (discreteAtomicHardyEPow n p q s g + (ε : ℝ≥0∞) / 2) :=
            add_le_add hlt₁.le hlt₂.le
        _ = discreteAtomicHardyEPow n p q s f + discreteAtomicHardyEPow n p q s g + ε := by
            rw [add_add_add_comm, ENNReal.add_halves]
    · have : discreteAtomicHardyEPow n p q s g = ⊤ := eq_top_iff.mpr (not_lt.mp hg)
      simp [this]
  · have : discreteAtomicHardyEPow n p q s f = ⊤ := eq_top_iff.mpr (not_lt.mp hf)
    simp [this]

private lemma discreteAtomicHardyEPow_smul_le {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ)
    (c : ℂ) (f : (Fin n → ℤ) → ℂ) :
    discreteAtomicHardyEPow n p q s (c • f) ≤ ‖c‖ₑ ^ p * discreteAtomicHardyEPow n p q s f := by
  by_cases hc : c = 0
  · subst hc; simp [discreteAtomicHardyEPow_zero hp₀, ENNReal.zero_rpow_of_pos hp₀]
  · let M : ℝ≥0∞ := ‖c‖ₑ ^ p
    have hM0 : M ≠ 0 := by
      rw [ne_eq, ENNReal.rpow_eq_zero_iff]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hc (eNorm_eq_zero.mp h1)
      · exact eNorm_ne_top h1
    have hMtop : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp₀.le eNorm_ne_top
    have hinv_le : M⁻¹ * discreteAtomicHardyEPow n p q s (c • f) ≤
        discreteAtomicHardyEPow n p q s f := by
      refine le_iInf fun lam ↦ le_iInf fun Q ↦ le_iInf fun a ↦ le_iInf fun hdec ↦ ?_
      have hdec' : IsDiscreteAtomicDecomp p q s (c • f) (fun k ↦ c * lam k) Q a :=
        { atom := hdec.atom
          summable_rpow := by
            have heq : (fun k : ℕ ↦ ‖c * lam k‖ ^ p) = fun k ↦ ‖c‖ ^ p * ‖lam k‖ ^ p := by
              ext k; rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
            rw [heq]
            exact hdec.summable_rpow.mul_left _
          hasSum := fun j ↦ by
            simpa [mul_assoc, Pi.smul_apply, smul_eq_mul] using (hdec.hasSum j).const_smul c }
      have h1 := discreteAtomicHardyEPow_le_of_decomp hdec'
      have heq : (∑' k : ℕ, ‖c * lam k‖ₑ ^ p) = M * ∑' k : ℕ, ‖lam k‖ₑ ^ p := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
      rw [heq] at h1
      calc
        M⁻¹ * discreteAtomicHardyEPow n p q s (c • f)
          ≤ M⁻¹ * (M * ∑' k : ℕ, ‖lam k‖ₑ ^ p) := mul_le_mul_of_nonneg_left h1 bot_le
        _ = (M⁻¹ * M) * ∑' k : ℕ, ‖lam k‖ₑ ^ p := (mul_assoc _ _ _).symm
        _ = ∑' k : ℕ, ‖lam k‖ₑ ^ p := by rw [ENNReal.inv_mul_cancel hM0 hMtop, one_mul]
    calc
      discreteAtomicHardyEPow n p q s (c • f)
        = (M * M⁻¹) * discreteAtomicHardyEPow n p q s (c • f) := by
          rw [ENNReal.mul_inv_cancel hM0 hMtop, one_mul]
      _ = M * (M⁻¹ * discreteAtomicHardyEPow n p q s (c • f)) := mul_assoc _ _ _
      _ ≤ M * discreteAtomicHardyEPow n p q s f := mul_le_mul_of_nonneg_left hinv_le bot_le

/-- `p`-homogeneity of `discreteAtomicHardyEPow` under scalar multiplication. -/
theorem discreteAtomicHardyEPow_smul {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ)
    (c : ℂ) (f : (Fin n → ℤ) → ℂ) :
    discreteAtomicHardyEPow n p q s (c • f) = ‖c‖ₑ ^ p * discreteAtomicHardyEPow n p q s f := by
  by_cases hc : c = 0
  · subst hc; simp [discreteAtomicHardyEPow_zero hp₀, ENNReal.zero_rpow_of_pos hp₀]
  · refine le_antisymm (discreteAtomicHardyEPow_smul_le hp₀ q s c f) ?_
    have hinv := discreteAtomicHardyEPow_smul_le hp₀ q s c⁻¹ (c • f)
    rw [inv_smul_smul₀ hc] at hinv
    have hmul : ‖c‖ₑ ^ p * discreteAtomicHardyEPow n p q s f ≤
        ‖c‖ₑ ^ p * (‖c⁻¹‖ₑ ^ p * discreteAtomicHardyEPow n p q s (c • f)) :=
      mul_le_mul_of_nonneg_left hinv bot_le
    have hprod : ‖c‖ₑ ^ p * ‖c⁻¹‖ₑ ^ p = 1 := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one,
        ENNReal.one_rpow]
    rwa [← mul_assoc, hprod, one_mul] at hmul

/-- Homogeneity of `discreteAtomicHardyENorm` under scalar multiplication. -/
theorem discreteAtomicHardyENorm_smul {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ)
    (c : ℂ) (f : (Fin n → ℤ) → ℂ) :
    discreteAtomicHardyENorm n p q s (c • f) = ‖c‖ₑ * discreteAtomicHardyENorm n p q s f := by
  simp only [discreteAtomicHardyENorm, discreteAtomicHardyEPow_smul hp₀,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one]

/-- Homogeneity of `discreteAtomicHardyNorm` under scalar multiplication. -/
theorem discreteAtomicHardyNorm_smul {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ)
    (c : ℂ) (f : (Fin n → ℤ) → ℂ) :
    discreteAtomicHardyNorm n p q s (c • f) = ‖c‖ * discreteAtomicHardyNorm n p q s f := by
  simp [discreteAtomicHardyNorm, discreteAtomicHardyENorm_smul hp₀, ENNReal.toReal_mul,
    ← ofReal_norm]

/-- Symmetry of `discreteAtomicHardyEPow` under negation. -/
theorem discreteAtomicHardyEPow_neg {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℤ) → ℂ) :
    discreteAtomicHardyEPow n p q s (-f) = discreteAtomicHardyEPow n p q s f := by
  rw [← neg_one_smul ℂ f, discreteAtomicHardyEPow_smul hp₀]
  simp [ENNReal.one_rpow]

/-- Symmetry of `discreteAtomicHardyENorm` under negation. -/
theorem discreteAtomicHardyENorm_neg {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℤ) → ℂ) :
    discreteAtomicHardyENorm n p q s (-f) = discreteAtomicHardyENorm n p q s f := by
  simp [discreteAtomicHardyENorm, discreteAtomicHardyEPow_neg hp₀]

/-- Symmetry of `discreteAtomicHardyNorm` under negation. -/
theorem discreteAtomicHardyNorm_neg {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (q : ℝ≥0∞) (s : ℕ)
    (f : (Fin n → ℤ) → ℂ) :
    discreteAtomicHardyNorm n p q s (-f) = discreteAtomicHardyNorm n p q s f := by
  simp [discreteAtomicHardyNorm, discreteAtomicHardyENorm_neg hp₀]

/-- Closure of `H^{p, q, s}_{at}(ℤ^n)` under pointwise addition. -/
theorem MemDiscreteAtomicHardy.add {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {f g : (Fin n → ℤ) → ℂ} (hf : MemDiscreteAtomicHardy n p q s f)
    (hg : MemDiscreteAtomicHardy n p q s g) : MemDiscreteAtomicHardy n p q s (f + g) :=
  (discreteAtomicHardyEPow_add_le p q s f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

/-- Closure of `H^{p, q, s}_{at}(ℤ^n)` under scalar multiplication. -/
theorem MemDiscreteAtomicHardy.smul {n : ℕ} {p : ℝ} (hp₀ : 0 < p) {q : ℝ≥0∞} {s : ℕ}
    (c : ℂ) {f : (Fin n → ℤ) → ℂ} (hf : MemDiscreteAtomicHardy n p q s f) :
    MemDiscreteAtomicHardy n p q s (c • f) := by
  rw [MemDiscreteAtomicHardy, discreteAtomicHardyEPow_smul hp₀]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp₀.le eNorm_ne_top) hf

/-- Closure of `H^{p, q, s}_{at}(ℤ^n)` under negation. -/
theorem MemDiscreteAtomicHardy.neg {n : ℕ} {p : ℝ} (hp₀ : 0 < p) {q : ℝ≥0∞} {s : ℕ}
    {f : (Fin n → ℤ) → ℂ} (hf : MemDiscreteAtomicHardy n p q s f) :
    MemDiscreteAtomicHardy n p q s (-f) := by
  simpa [MemDiscreteAtomicHardy, discreteAtomicHardyEPow_neg hp₀] using hf

/-- Closure of `H^{p, q, s}_{at}(ℤ^n)` under subtraction. -/
theorem MemDiscreteAtomicHardy.sub {n : ℕ} {p : ℝ} (hp₀ : 0 < p) {q : ℝ≥0∞} {s : ℕ}
    {f g : (Fin n → ℤ) → ℂ} (hf : MemDiscreteAtomicHardy n p q s f)
    (hg : MemDiscreteAtomicHardy n p q s g) : MemDiscreteAtomicHardy n p q s (f - g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.neg hp₀)

end AtomicDecomp

section Embeddings

/-- For `0 < p ≤ 1`, atomic coefficients are absolutely summable in `ℓ¹`. -/
theorem IsDiscreteAtomicDecomp.summable_lam {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} {s : ℕ} {f : (Fin n → ℤ) → ℂ} {lam : ℕ → ℂ}
    {Q : ℕ → Finset (Fin n → ℤ)} {a : ℕ → (Fin n → ℤ) → ℂ}
    (h : IsDiscreteAtomicDecomp p q s f lam Q a) :
    Summable fun k : ℕ ↦ ‖lam k‖ := by
  have ht := Metric.tendsto_atTop.mp h.summable_rpow.tendsto_atTop_zero 1 zero_lt_one
  obtain ⟨N, hN⟩ := ht
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_nat_add_iff N).mpr h.summable_rpow)
  have hk1 : ‖lam (k + N)‖ ^ p < 1 := by
    have := hN (k + N) (Nat.le_add_left N k)
    simpa [Real.dist_eq, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using this
  have hn1 : ‖lam (k + N)‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h1 : (1 : ℝ) ≤ ‖lam (k + N)‖ ^ p := Real.one_le_rpow hgt.le hp₀.le
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (lam (k + N))) with hz | hpos
  · rw [← hz, Real.zero_rpow hp₀.ne']
  · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hn1 hp₁

/-- Joint summability of `lam k * a k j` over `ℕ × ℤ^n` for `0 < p ≤ 1 ≤ q`. -/
theorem IsDiscreteAtomicDecomp.summable_prod {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {s : ℕ} {f : (Fin n → ℤ) → ℂ} {lam : ℕ → ℂ}
    {Q : ℕ → Finset (Fin n → ℤ)} {a : ℕ → (Fin n → ℤ) → ℂ}
    (h : IsDiscreteAtomicDecomp p q s f lam Q a) :
    Summable fun x : ℕ × (Fin n → ℤ) ↦ lam x.1 * a x.1 x.2 := by
  refine Summable.of_norm ?_
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun k ↦ ?_, ?_⟩
  · simpa [norm_mul] using ((h.atom k).summable.norm.mul_left ‖lam k‖)
  · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (h.summable_lam hp₀ hp₁)
    rw [tsum_eq_sum (s := Q k) fun j hj ↦ by simp [(h.atom k).eq_zero_of_notMem j hj]]
    simp_rw [norm_mul, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (norm_nonneg _) ((h.atom k).sum_norm_le_one hp₀ hp₁ hq)

/-- The `ℓ^p` energy of `f` is bounded by `discreteAtomicHardyEPow n p q s f`. -/
theorem tsum_enorm_rpow_le_discreteAtomicHardyEPow {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (s : ℕ) (f : (Fin n → ℤ) → ℂ) :
    (∑' j : Fin n → ℤ, ‖f j‖ₑ ^ p) ≤ discreteAtomicHardyEPow n p q s f := by
  refine le_iInf fun lam ↦ le_iInf fun Q ↦ le_iInf fun a ↦ le_iInf fun hdec ↦ ?_
  have hsum_lam := hdec.summable_lam hp₀ hp₁
  have hterm : ∀ j : Fin n → ℤ, ‖f j‖ₑ ^ p ≤ ∑' k : ℕ, ‖lam k‖ₑ ^ p * ‖a k j‖ₑ ^ p := by
    intro j
    have hs_j : Summable fun k : ℕ ↦ ‖lam k * a k j‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_lam
      rw [norm_mul]
      have ha1 : ‖a k j‖ ≤ 1 := by
        by_cases hj : j ∈ Q k
        · exact (Finset.single_le_sum (f := fun i ↦ ‖a k i‖) (fun _ _ ↦ norm_nonneg _) hj).trans
            ((hdec.atom k).sum_norm_le_one hp₀ hp₁ hq)
        · simp [(hdec.atom k).eq_zero_of_notMem j hj]
      exact mul_le_of_le_one_right (norm_nonneg _) ha1
    have hnorm_le : ‖f j‖ ≤ ∑' k : ℕ, ‖lam k * a k j‖ := by
      rw [← (hdec.hasSum j).tsum_eq]
      exact norm_tsum_le_tsum_norm hs_j
    have henorm_le : ‖f j‖ₑ ≤ ∑' k : ℕ, ‖lam k * a k j‖ₑ := by
      rw [← ofReal_norm]
      have hts : (∑' k : ℕ, ‖lam k * a k j‖ₑ) = ENNReal.ofReal (∑' k : ℕ, ‖lam k * a k j‖) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs_j]
        refine tsum_congr fun k ↦ ?_; rw [ofReal_norm]
      rw [hts]
      exact ENNReal.ofReal_le_ofReal hnorm_le
    have hpow := ENNReal.rpow_le_rpow henorm_le hp₀.le
    have hlq := ENNReal.Lq_le_Lp_tsum (fun k ↦ ‖lam k * a k j‖ₑ) hp₀ hp₁
    simp only [ENNReal.rpow_one, one_div_one] at hlq
    have hpow2 : (∑' k : ℕ, ‖lam k * a k j‖ₑ) ^ p ≤ ∑' k : ℕ, ‖lam k * a k j‖ₑ ^ p := by
      have h2 := ENNReal.rpow_le_rpow hlq hp₀.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one] at h2
    refine hpow.trans (hpow2.trans_eq ?_)
    refine tsum_congr fun k ↦ ?_
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
  calc
    (∑' j : Fin n → ℤ, ‖f j‖ₑ ^ p)
      ≤ ∑' j : Fin n → ℤ, ∑' k : ℕ, ‖lam k‖ₑ ^ p * ‖a k j‖ₑ ^ p := tsum_le_tsum hterm
    _ = ∑' k : ℕ, ∑' j : Fin n → ℤ, ‖lam k‖ₑ ^ p * ‖a k j‖ₑ ^ p := tsum_comm
    _ = ∑' k : ℕ, ‖lam k‖ₑ ^ p * ∑' j : Fin n → ℤ, ‖a k j‖ₑ ^ p := by
        refine tsum_congr fun k ↦ ENNReal.tsum_mul_left
    _ ≤ ∑' k : ℕ, ‖lam k‖ₑ ^ p * 1 := by
        refine tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left ?_ bot_le
        have hqp : ENNReal.ofReal p ≤ q := (ENNReal.ofReal_le_ofReal hp₁).trans (by simpa using hq)
        have hlp := (hdec.atom k).eLpNorm_p_le_one hp₀ hqp
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp₀).ne'
          ENNReal.ofReal_ne_top (measurable_of_countable _).aestronglyMeasurable,
          lintegral_count, ENNReal.toReal_ofReal hp₀.le] at hlp
        have hpow := ENNReal.rpow_le_rpow hlp hp₀.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one,
          ENNReal.one_rpow] at hpow
    _ = ∑' k : ℕ, ‖lam k‖ₑ ^ p := by simp

/-- Continuous embedding `H^{p, q, s}_{at}(ℤ^n) ↪ ℓ^p(ℤ^n)`. -/
theorem eLpNorm_p_le_discreteAtomicHardyENorm {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (s : ℕ) (f : (Fin n → ℤ) → ℂ) :
    eLpNorm f (ENNReal.ofReal p) Measure.count ≤ discreteAtomicHardyENorm n p q s f := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp₀).ne'
    ENNReal.ofReal_ne_top (measurable_of_countable f).aestronglyMeasurable,
    lintegral_count, ENNReal.toReal_ofReal hp₀.le]
  exact ENNReal.rpow_le_rpow (tsum_enorm_rpow_le_discreteAtomicHardyEPow hp₀ hp₁ hq s f)
    (one_div_nonneg.mpr hp₀.le)

/-- Continuous embedding `H^{p, q, s}_{at}(ℤ^n) ↪ ℓ^r(ℤ^n)` for all `p ≤ r ≤ ∞`. -/
theorem eLpNorm_le_discreteAtomicHardyENorm {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : ENNReal.ofReal p ≤ r) (s : ℕ) (f : (Fin n → ℤ) → ℂ) :
    eLpNorm f r Measure.count ≤ discreteAtomicHardyENorm n p q s f := by
  by_cases hr_top : r = ∞
  · subst hr_top
    rw [eLpNorm_exponent_top (measurable_of_countable f).aestronglyMeasurable,
      eLpNormEssSup_eq_iSup (by simp)]
    refine iSup_le fun j ↦ ?_
    have h1 : ‖f j‖ₑ ^ p ≤ discreteAtomicHardyEPow n p q s f :=
      (le_tsum _ j).trans (tsum_enorm_rpow_le_discreteAtomicHardyEPow hp₀ hp₁ hq s f)
    have h2 := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hp₀.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one] at h2
  · have hr_ge : p ≤ r.toReal := by
      have h1 := ENNReal.toReal_mono hr_top hr
      rwa [ENNReal.toReal_ofReal hp₀.le] at h1
    have hr_pos : 0 < r.toReal := hp₀.trans_le hr_ge
    have hr0 : r ≠ 0 := by intro h0; simp [h0] at hr_pos
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top
      (measurable_of_countable f).aestronglyMeasurable, lintegral_count]
    have hlq := ENNReal.Lq_le_Lp_tsum (fun j ↦ ‖f j‖ₑ) hp₀ hr_ge
    exact hlq.trans (eLpNorm_p_le_discreteAtomicHardyENorm hp₀ hp₁ hq s f |>.trans_eq' (by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp₀).ne'
        ENNReal.ofReal_ne_top (measurable_of_countable f).aestronglyMeasurable,
        lintegral_count, ENNReal.toReal_ofReal hp₀.le]))

/-- Pointwise `ℓ^∞` bound `‖f j‖ ≤ discreteAtomicHardyNorm n p q s f`. -/
theorem norm_apply_le_discreteAtomicHardyNorm {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {s : ℕ} {f : (Fin n → ℤ) → ℂ}
    (hf : MemDiscreteAtomicHardy n p q s f) (j : Fin n → ℤ) :
    ‖f j‖ ≤ discreteAtomicHardyNorm n p q s f := by
  have h1 : ‖f j‖ₑ ^ p ≤ discreteAtomicHardyEPow n p q s f :=
    (le_tsum _ j).trans (tsum_enorm_rpow_le_discreteAtomicHardyEPow hp₀ hp₁ hq s f)
  have h2 : ‖f j‖ₑ ≤ discreteAtomicHardyENorm n p q s f := by
    have h := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hp₀.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one] at h
  rw [← ofReal_norm] at h2
  have hnt : discreteAtomicHardyENorm n p q s f ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp₀.le) hf.ne
  have htr := ENNReal.toReal_mono hnt h2
  rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at htr

/-- Every element of `H^{p, q, s}_{at}(ℤ^n)` (`0 < p ≤ 1 ≤ q`) is summable on `ℤ^n`. -/
theorem MemDiscreteAtomicHardy.summable {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {s : ℕ} {f : (Fin n → ℤ) → ℂ}
    (hf : MemDiscreteAtomicHardy n p q s f) : Summable f := by
  obtain ⟨lam, Q, a, hdec⟩ := (memDiscreteAtomicHardy_iff hp₀.le).mp hf
  have hprod := hdec.summable_prod hp₀ hp₁ hq
  have hsig : Summable fun j : Fin n → ℤ ↦ ∑' k : ℕ, lam k * a k j :=
    ((Equiv.sigmaEquivProd (Fin n → ℤ) ℕ).summable_iff.mpr hprod.prod_symm).sigma
  refine hsig.congr fun j ↦ (hdec.hasSum j).tsum_eq

/-- Every element of `H^{p, q, s}_{at}(ℤ^n)` has vanishing total sum over `ℤ^n`. -/
theorem tsum_eq_zero_of_memDiscreteAtomicHardy {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {s : ℕ} {f : (Fin n → ℤ) → ℂ}
    (hf : MemDiscreteAtomicHardy n p q s f) : ∑' j : Fin n → ℤ, f j = 0 := by
  obtain ⟨lam, Q, a, hdec⟩ := (memDiscreteAtomicHardy_iff hp₀.le).mp hf
  have hprod := hdec.summable_prod hp₀ hp₁ hq
  have hfg : f = fun j ↦ ∑' k : ℕ, lam k * a k j := funext fun j ↦ (hdec.hasSum j).tsum_eq.symm
  rw [hfg, hprod.tsum_comm]
  have hzero : ∀ k : ℕ, (∑' j : Fin n → ℤ, lam k * a k j) = 0 := fun k ↦ by
    rw [tsum_mul_left, tsum_eq_sum (s := Q k) fun j hj ↦ (hdec.atom k).eq_zero_of_notMem j hj]
    have hm := (hdec.atom k).moment_eq_zero 0 (by simp)
    simp only [multiPow_zero_exp, one_mul] at hm
    rw [hm, mul_zero]
  simp [hzero]

/-- Positivity: `discreteAtomicHardyEPow n p q s f = 0` iff `f = 0`. -/
theorem discreteAtomicHardyEPow_eq_zero_iff {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (s : ℕ) {f : (Fin n → ℤ) → ℂ} :
    discreteAtomicHardyEPow n p q s f = 0 ↔ f = 0 := by
  constructor
  · intro hz
    ext j
    have hle : ‖f j‖ₑ ^ p ≤ 0 := by
      rw [← hz]
      exact (le_tsum _ j).trans (tsum_enorm_rpow_le_discreteAtomicHardyEPow hp₀ hp₁ hq s f)
    have h0 : ‖f j‖ₑ ^ p = 0 := le_antisymm hle bot_le
    rw [ENNReal.rpow_eq_zero_iff] at h0
    rcases h0 with ⟨h1, _⟩ | ⟨h1, hneg⟩
    · exact eNorm_eq_zero.mp h1
    · linarith
  · rintro rfl
    exact discreteAtomicHardyEPow_zero hp₀ q s

end Embeddings

section CompleteFSpace

/-- The discrete atomic Hardy space `H^{p, q, s}_{at}(ℤ^n)` bundled as a subtype of sequences
on `ℤ^n`. Equipped with the `p`-energy metric `dist f g = (‖f - g‖_{H^{p,q,s}}^p).toReal`,
vector operations, `ContinuousAdd`, `ContinuousSMul`, and `CompleteSpace`. -/
@[ext] structure DiscreteAtomicHardySpace (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ) where
  /-- Underlying sequence on `ℤ^n`. -/
  toFun : (Fin n → ℤ) → ℂ
  /-- Proof that `toFun` lies in `H^{p, q, s}_{at}(ℤ^n)`. -/
  mem : MemDiscreteAtomicHardy n p q s toFun

namespace DiscreteAtomicHardySpace

instance instCoeFun {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} :
    CoeFun (DiscreteAtomicHardySpace n p q s) (fun _ ↦ (Fin n → ℤ) → ℂ) where
  coe := DiscreteAtomicHardySpace.toFun

@[simp] theorem coe_mk {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    (f : (Fin n → ℤ) → ℂ) (hf : MemDiscreteAtomicHardy n p q s f) :
    ((⟨f, hf⟩ : DiscreteAtomicHardySpace n p q s) : (Fin n → ℤ) → ℂ) = f := rfl

section AlgebraicInstances

variable {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}

instance instZero [Fact (0 < p)] : Zero (DiscreteAtomicHardySpace n p q s) where
  zero := ⟨0, memDiscreteAtomicHardy_zero Fact.out q s⟩

instance instAdd : Add (DiscreteAtomicHardySpace n p q s) where
  add f g := ⟨f.toFun + g.toFun, f.mem.add g.mem⟩

instance instNeg [Fact (0 < p)] : Neg (DiscreteAtomicHardySpace n p q s) where
  neg f := ⟨-f.toFun, f.mem.neg Fact.out⟩

instance instSub [Fact (0 < p)] : Sub (DiscreteAtomicHardySpace n p q s) where
  sub f g := ⟨f.toFun - g.toFun, f.mem.sub Fact.out g.mem⟩

instance instSMul [Fact (0 < p)] : SMul ℂ (DiscreteAtomicHardySpace n p q s) where
  smul c f := ⟨c • f.toFun, f.mem.smul Fact.out c⟩

@[simp] theorem zero_toFun [Fact (0 < p)] :
    (0 : DiscreteAtomicHardySpace n p q s).toFun = 0 := rfl

@[simp] theorem add_toFun (f g : DiscreteAtomicHardySpace n p q s) :
    (f + g).toFun = f.toFun + g.toFun := rfl

@[simp] theorem neg_toFun [Fact (0 < p)] (f : DiscreteAtomicHardySpace n p q s) :
    (-f).toFun = -f.toFun := rfl

@[simp] theorem sub_toFun [Fact (0 < p)] (f g : DiscreteAtomicHardySpace n p q s) :
    (f - g).toFun = f.toFun - g.toFun := rfl

@[simp] theorem smul_toFun [Fact (0 < p)] (c : ℂ) (f : DiscreteAtomicHardySpace n p q s) :
    (c • f).toFun = c • f.toFun := rfl

instance instAddCommGroup [Fact (0 < p)] : AddCommGroup (DiscreteAtomicHardySpace n p q s) where
  add_assoc a b c := by ext j; simp [add_assoc]
  zero_add a := by ext j; simp
  add_zero a := by ext j; simp
  neg_add_cancel a := by ext j; simp
  add_comm a b := by ext j; simp [add_comm]
  sub_eq_add_neg a b := by ext j; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule [Fact (0 < p)] : Module ℂ (DiscreteAtomicHardySpace n p q s) where
  one_smul a := by ext j; simp
  mul_smul c d a := by ext j; simp [mul_assoc]
  smul_zero c := by ext j; simp
  smul_add c a b := by ext j; simp [mul_add]
  add_smul c d a := by ext j; simp [add_mul]
  zero_smul a := by ext j; simp

end AlgebraicInstances

section MetricInstances

variable {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}

variable [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] [hq : Fact (1 ≤ q)]

noncomputable instance instDist : Dist (DiscreteAtomicHardySpace n p q s) where
  dist f g := (discreteAtomicHardyEPow n p q s (f.toFun - g.toFun)).toReal

omit hp₀ hp₁ hq in
/-- Definitional equation for the `p`-energy metric on `DiscreteAtomicHardySpace`. -/
theorem dist_def (f g : DiscreteAtomicHardySpace n p q s) :
    dist f g = (discreteAtomicHardyEPow n p q s (f.toFun - g.toFun)).toReal := rfl

omit hp₀ hp₁ hq in
private lemma ePow_lt_top (f : DiscreteAtomicHardySpace n p q s) :
    discreteAtomicHardyEPow n p q s f.toFun < ⊤ := f.mem

noncomputable instance instMetricSpace : MetricSpace (DiscreteAtomicHardySpace n p q s) where
  dist_self f := by
    simp [dist_def, discreteAtomicHardyEPow_zero hp₀.out]
  dist_comm f g := by
    simp only [dist_def, ← neg_sub f.toFun g.toFun, discreteAtomicHardyEPow_neg hp₀.out]
  dist_triangle f g h := by
    simp only [dist_def]
    have hadd : f.toFun - h.toFun = (f.toFun - g.toFun) + (g.toFun - h.toFun) := by
      ext j; simp
    rw [hadd]
    have hfg : discreteAtomicHardyEPow n p q s (f.toFun - g.toFun) ≠ ⊤ :=
      (f.mem.sub hp₀.out g.mem).ne
    have hgh : discreteAtomicHardyEPow n p q s (g.toFun - h.toFun) ≠ ⊤ :=
      (g.mem.sub hp₀.out h.mem).ne
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfg, hgh⟩)
      (discreteAtomicHardyEPow_add_le p q s _ _)).trans_eq (ENNReal.toReal_add hfg hgh)
  eq_of_dist_eq_zero {f g} hfg := by
    simp only [dist_def] at hfg
    have hne : discreteAtomicHardyEPow n p q s (f.toFun - g.toFun) ≠ ⊤ :=
      (f.mem.sub hp₀.out g.mem).ne
    have hz : discreteAtomicHardyEPow n p q s (f.toFun - g.toFun) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hfg |>.resolve_right hne
    have hsub : f.toFun - g.toFun = 0 :=
      (discreteAtomicHardyEPow_eq_zero_iff hp₀.out hp₁.out hq.out s).mp hz
    ext j
    exact sub_eq_zero.mp (congrFun hsub j)

instance instContinuousAdd : ContinuousAdd (DiscreteAtomicHardySpace n p q s) where
  continuous_add := by
    rw [Metric.continuous_iff]
    rintro ⟨f₀, g₀⟩ ε hε
    refine ⟨ε / 2, half_pos hε, fun ⟨f, g⟩ hdist ↦ ?_⟩
    have hf : dist f f₀ < ε / 2 := (le_max_left _ _).trans_lt hdist
    have hg : dist g g₀ < ε / 2 := (le_max_right _ _).trans_lt hdist
    have htri : dist (f + g) (f₀ + g₀) ≤ dist f f₀ + dist g g₀ := by
      simp only [dist_def, add_toFun]
      have heq : (f.toFun + g.toFun) - (f₀.toFun + g₀.toFun) =
          (f.toFun - f₀.toFun) + (g.toFun - g₀.toFun) := by
        ext j; simp; ring
      rw [heq]
      have h1 : discreteAtomicHardyEPow n p q s (f.toFun - f₀.toFun) ≠ ⊤ :=
        (f.mem.sub hp₀.out f₀.mem).ne
      have h2 : discreteAtomicHardyEPow n p q s (g.toFun - g₀.toFun) ≠ ⊤ :=
        (g.mem.sub hp₀.out g₀.mem).ne
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
        (discreteAtomicHardyEPow_add_le p q s _ _)).trans_eq (ENNReal.toReal_add h1 h2)
    linarith

instance instContinuousSMul : ContinuousSMul ℂ (DiscreteAtomicHardySpace n p q s) where
  continuous_smul := by
    rw [Metric.continuous_iff]
    rintro ⟨c₀, f₀⟩ ε hε
    have hc_tend : Tendsto (fun x : ℝ ↦ x ^ p) (𝓝 0) (𝓝 0) := by
      have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp₀.out.ne'
      conv_rhs => rw [← h0]
      exact (Real.continuous_rpow_const hp₀.out.le).tendsto 0
    have hMpos : 0 < dist f₀ 0 + 1 := add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one
    obtain ⟨δ₁, hδ₁, hδ₁_le⟩ := Metric.tendsto_nhds_nhds.mp hc_tend
      ((ε / 2) / (dist f₀ 0 + 1)) (div_pos (half_pos hε) hMpos)
    let δ₂ : ℝ := min 1 ((ε / 2) / (‖c₀‖ ^ p + 1))
    have hδ₂ : 0 < δ₂ := lt_min zero_lt_one (div_pos (half_pos hε) (by positivity))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨c, f⟩ hdist ↦ ?_⟩
    have hcd : dist c c₀ < δ₁ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
    have hfd : dist f f₀ < δ₂ := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
    have hfd1 : dist f f₀ < 1 := hfd.trans_le (min_le_left _ _)
    have hcp : ‖c - c₀‖ ^ p < (ε / 2) / (dist f₀ 0 + 1) := by
      have hcd' : dist ‖c - c₀‖ 0 < δ₁ := by
        simpa [Real.dist_eq, Complex.dist_eq, abs_of_nonneg (norm_nonneg _)] using hcd
      have h1 := hδ₁_le hcd'
      simpa [Real.dist_eq, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using h1
    have htri : dist (c • f) (c₀ • f₀) ≤
        ‖c - c₀‖ ^ p * dist f 0 + ‖c₀‖ ^ p * dist f f₀ := by
      simp only [dist_def, smul_toFun, zero_toFun, sub_zero]
      have heq : c • f.toFun - c₀ • f₀.toFun =
          (c - c₀) • f.toFun + c₀ • (f.toFun - f₀.toFun) := by
        ext j; simp [sub_smul, smul_sub]
      rw [heq]
      have h1 : discreteAtomicHardyEPow n p q s ((c - c₀) • f.toFun) ≠ ⊤ :=
        (f.mem.smul hp₀.out _).ne
      have h2 : discreteAtomicHardyEPow n p q s (c₀ • (f.toFun - f₀.toFun)) ≠ ⊤ :=
        ((f.mem.sub hp₀.out f₀.mem).smul hp₀.out _).ne
      have hle := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
        (discreteAtomicHardyEPow_add_le p q s _ _)).trans_eq (ENNReal.toReal_add h1 h2)
      rw [discreteAtomicHardyEPow_smul hp₀.out, discreteAtomicHardyEPow_smul hp₀.out,
        ENNReal.toReal_mul, ENNReal.toReal_mul] at hle
      have hcr : (‖c - c₀‖ₑ ^ p).toReal = ‖c - c₀‖ ^ p := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.out.le,
          ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
      have hc0r : (‖c₀‖ₑ ^ p).toReal = ‖c₀‖ ^ p := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.out.le,
          ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
      rwa [hcr, hc0r] at hle
    have hf0 : dist f 0 ≤ dist f₀ 0 + 1 := (dist_triangle f f₀ 0).trans (by linarith)
    have hterm1 : ‖c - c₀‖ ^ p * dist f 0 < ε / 2 := by
      calc
        ‖c - c₀‖ ^ p * dist f 0 ≤ ‖c - c₀‖ ^ p * (dist f₀ 0 + 1) :=
          mul_le_mul_of_nonneg_left hf0 (Real.rpow_nonneg (norm_nonneg _) _)
        _ < ((ε / 2) / (dist f₀ 0 + 1)) * (dist f₀ 0 + 1) :=
          mul_lt_mul_of_pos_right hcp hMpos
        _ = ε / 2 := div_mul_cancel₀ _ hMpos.ne'
    have hterm2 : ‖c₀‖ ^ p * dist f f₀ < ε / 2 := by
      have hpos : 0 < ‖c₀‖ ^ p + 1 := by positivity
      calc
        ‖c₀‖ ^ p * dist f f₀ ≤ (‖c₀‖ ^ p + 1) * dist f f₀ :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (‖c₀‖ ^ p + 1) * ((ε / 2) / (‖c₀‖ ^ p + 1)) :=
          mul_lt_mul_of_pos_left (hfd.trans_le (min_le_right _ _)) hpos
        _ = ε / 2 := mul_div_cancel₀ _ hpos.ne'
    linarith

instance instCompleteSpace : CompleteSpace (DiscreteAtomicHardySpace n p q s) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hN_exists : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ r ≥ N,
      dist (u m) (u r) < (1 / 2 : ℝ) ^ (k + 1) :=
    fun k ↦ Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  choose N hN using hN_exists
  let φ : ℕ → ℕ := fun k ↦ Nat.rec (N 0) (fun m prev ↦ max (prev + 1) (N (m + 1))) k
  have hφ_ge : ∀ k : ℕ, N k ≤ φ k := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k _ => exact le_max_right _ _
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  let v : ℕ → DiscreteAtomicHardySpace n p q s := fun k ↦ u (φ (k + 1)) - u (φ k)
  have hv_dist : ∀ k : ℕ, dist (u (φ (k + 1))) (u (φ k)) < (1 / 2 : ℝ) ^ (k + 1) := fun k ↦
    hN k (φ (k + 1)) ((hφ_ge k).trans (hφ_strict.monotone (Nat.le_succ k))) (φ k) (hφ_ge k)
  have hhalf_pos : ∀ k : ℕ, (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := fun k ↦
    ENNReal.ofReal_pos.mpr (by positivity)
  have hv_dec_exists : ∀ k : ℕ,
      ∃ (lam : ℕ → ℂ) (Q : ℕ → Finset (Fin n → ℤ)) (a : ℕ → (Fin n → ℤ) → ℂ),
        IsDiscreteAtomicDecomp p q s (v k).toFun lam Q a ∧
        ∑' r : ℕ, ‖lam r‖ₑ ^ p < ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k ↦ by
    obtain ⟨lam, Q, a, hdec, hlt⟩ := exists_decomp_lt_add (v k).mem (hhalf_pos k)
    have hpow_le : discreteAtomicHardyEPow n p q s (v k).toFun ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
      rw [← ENNReal.ofReal_toReal (v k).mem.ne]
      exact ENNReal.ofReal_le_ofReal (hv_dist k).le
    have hsum_eq : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    exact ⟨lam, Q, a, hdec, hlt.trans_le ((add_le_add_left hpow_le _).trans_eq hsum_eq)⟩
  choose lam Q a hdec_v hlam_lt using hv_dec_exists
  have hv_norm_lt : ∀ k : ℕ, ∀ j : Fin n → ℤ, ‖(v k).toFun j‖ < (1 / 2 : ℝ) ^ (k + 1) := by
    intro k j
    have h1 : ‖(v k).toFun j‖ₑ ^ p ≤ discreteAtomicHardyEPow n p q s (v k).toFun :=
      (le_tsum _ j).trans
        (tsum_enorm_rpow_le_discreteAtomicHardyEPow hp₀.out hp₁.out hq.out s (v k).toFun)
    have h2 : ‖(v k).toFun j‖ ^ p ≤ dist (u (φ (k + 1))) (u (φ k)) := by
      have hne : discreteAtomicHardyEPow n p q s (v k).toFun ≠ ⊤ := (v k).mem.ne
      have htr := ENNReal.toReal_mono hne h1
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.out.le,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] at htr
      exact htr
    have h3 : ‖(v k).toFun j‖ ^ p < (1 / 2 : ℝ) ^ (k + 1) := h2.trans_lt (hv_dist k)
    have hlt1 : ‖(v k).toFun j‖ ^ p < 1 :=
      h3.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
    have hn1 : ‖(v k).toFun j‖ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact hlt1.not_ge (Real.one_le_rpow hgt.le hp₀.out.le)
    have hle_pow : ‖(v k).toFun j‖ ≤ ‖(v k).toFun j‖ ^ p := by
      rcases eq_or_lt_of_le (norm_nonneg ((v k).toFun j)) with hz | hpos
      · rw [← hz, Real.zero_rpow hp₀.out.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hn1 hp₁.out
    exact hle_pow.trans_lt h3
  have hv_summable : ∀ j : Fin n → ℤ, Summable fun k : ℕ ↦ (v k).toFun j := fun j ↦ by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) ?_
      fun k ↦ (hv_norm_lt k j).le
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      Nat.succ_injective
  let R : ℕ → (Fin n → ℤ) → ℂ := fun m j ↦ ∑' k : ℕ, (v (k + m)).toFun j
  have hR_decomp : ∀ m : ℕ,
      ∃ (lam' : ℕ → ℂ) (Q' : ℕ → Finset (Fin n → ℤ)) (a' : ℕ → (Fin n → ℤ) → ℂ),
        IsDiscreteAtomicDecomp p q s (R m) lam' Q' a' ∧
        ∑' t : ℕ, ‖lam' t‖ₑ ^ p ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m) := fun m ↦ by
    let e := Nat.pairEquiv.symm
    let lam' : ℕ → ℂ := fun t ↦ lam ((e t).1 + m) (e t).2
    let Q' : ℕ → Finset (Fin n → ℤ) := fun t ↦ Q ((e t).1 + m) (e t).2
    let a' : ℕ → (Fin n → ℤ) → ℂ := fun t ↦ a ((e t).1 + m) (e t).2
    have he_apply : ∀ x : ℕ × ℕ, e (Nat.pairEquiv x) = x := fun x ↦
      Nat.pairEquiv.symm_apply_apply x
    have hrow_sum : ∀ k : ℕ, ∑' r : ℕ, ‖lam (k + m) r‖ ^ p ≤ (1 / 2 : ℝ) ^ (k + m) := fun k ↦ by
      have hts := tsum_enorm_rpow_eq_ofReal hp₀.out.le (hdec_v (k + m)).summable_rpow
      have hlt : ENNReal.ofReal (∑' r : ℕ, ‖lam (k + m) r‖ ^ p) <
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + m)) := by
        simpa [hts] using hlam_lt (k + m)
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt |>.le
    have hprod_summable_rpow :
        Summable fun x : ℕ × ℕ ↦ ‖lam (x.1 + m) x.2‖ ^ p := by
      rw [summable_prod_of_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
      refine ⟨fun k ↦ (hdec_v (k + m)).summable_rpow, ?_⟩
      refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) hrow_sum ?_
      exact (summable_nat_add_iff m).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    have hlam'_comp : (fun x : ℕ × ℕ ↦ ‖lam' (Nat.pairEquiv x)‖ ^ p) =
        fun x : ℕ × ℕ ↦ ‖lam (x.1 + m) x.2‖ ^ p := by
      ext x; dsimp only [lam']; rw [he_apply]
    have hlam'_summable_rpow : Summable fun t : ℕ ↦ ‖lam' t‖ ^ p := by
      refine (Nat.pairEquiv.summable_iff).mp ?_
      change Summable fun x : ℕ × ℕ ↦ ‖lam' (Nat.pairEquiv x)‖ ^ p
      rwa [hlam'_comp]
    have hlam_norm_le_one : ∀ k r : ℕ, ‖lam (k + m) r‖ ≤ 1 := fun k r ↦ by
      have h1 : ‖lam (k + m) r‖ ^ p ≤ ∑' r' : ℕ, ‖lam (k + m) r'‖ ^ p :=
        (hdec_v (k + m)).summable_rpow.le_tsum r fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      have h2 : ‖lam (k + m) r‖ ^ p ≤ 1 :=
        h1.trans ((hrow_sum k).trans (pow_le_one₀ (by norm_num) (by norm_num)))
      by_contra hgt
      push Not at hgt
      exact h2.not_gt (Real.one_lt_rpow hgt hp₀.out)
    have hdec' : IsDiscreteAtomicDecomp p q s (R m) lam' Q' a' :=
      { atom := fun t ↦ (hdec_v ((e t).1 + m)).atom (e t).2
        summable_rpow := hlam'_summable_rpow
        hasSum := fun j ↦ by
          have hprod_j : Summable fun x : ℕ × ℕ ↦ lam (x.1 + m) x.2 * a (x.1 + m) x.2 j := by
            refine Summable.of_norm_bounded hprod_summable_rpow fun x ↦ ?_
            have ha1 : ‖a (x.1 + m) x.2 j‖ ≤ 1 := by
              by_cases hj : j ∈ Q (x.1 + m) x.2
              · exact (Finset.single_le_sum (f := fun i ↦ ‖a (x.1 + m) x.2 i‖)
                  (fun _ _ ↦ norm_nonneg _) hj).trans
                  (((hdec_v (x.1 + m)).atom x.2).sum_norm_le_one hp₀.out hp₁.out hq.out)
              · simp [(((hdec_v (x.1 + m)).atom x.2).eq_zero_of_notMem j hj)]
            have hnorm_le_one : ‖lam (x.1 + m) x.2‖ ≤ 1 := hlam_norm_le_one x.1 x.2
            have hle_pow : ‖lam (x.1 + m) x.2‖ ≤ ‖lam (x.1 + m) x.2‖ ^ p := by
              rcases eq_or_lt_of_le (norm_nonneg (lam (x.1 + m) x.2)) with hz | hpos
              · rw [← hz, Real.zero_rpow hp₀.out.ne']
              · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hnorm_le_one hp₁.out
            calc
              ‖lam (x.1 + m) x.2 * a (x.1 + m) x.2 j‖
                = ‖lam (x.1 + m) x.2‖ * ‖a (x.1 + m) x.2 j‖ := norm_mul _ _
              _ ≤ ‖lam (x.1 + m) x.2‖ * 1 := mul_le_mul_of_nonneg_left ha1 (norm_nonneg _)
              _ = ‖lam (x.1 + m) x.2‖ := mul_one _
              _ ≤ ‖lam (x.1 + m) x.2‖ ^ p := hle_pow
          have htsum_eq : ∑' x : ℕ × ℕ, lam (x.1 + m) x.2 * a (x.1 + m) x.2 j = R m j := by
            rw [hprod_j.tsum_prod]
            refine tsum_congr fun k ↦ ?_
            exact ((hdec_v (k + m)).hasSum j).tsum_eq
          have hhas : HasSum (fun x : ℕ × ℕ ↦ lam (x.1 + m) x.2 * a (x.1 + m) x.2 j) (R m j) :=
            htsum_eq ▸ hprod_j.hasSum
          have hcomp_j : (fun x : ℕ × ℕ ↦ lam' (Nat.pairEquiv x) * a' (Nat.pairEquiv x) j) =
              fun x : ℕ × ℕ ↦ lam (x.1 + m) x.2 * a (x.1 + m) x.2 j := by
            ext x; dsimp only [lam', a']; rw [he_apply]
          refine (Nat.pairEquiv.hasSum_iff).mp ?_
          change HasSum (fun x : ℕ × ℕ ↦ lam' (Nat.pairEquiv x) * a' (Nat.pairEquiv x) j) (R m j)
          rwa [hcomp_j] }
    refine ⟨lam', Q', a', hdec', ?_⟩
    rw [tsum_enorm_rpow_eq_ofReal hp₀.out.le hlam'_summable_rpow]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq_t : ∑' t : ℕ, ‖lam' t‖ ^ p = ∑' x : ℕ × ℕ, ‖lam (x.1 + m) x.2‖ ^ p := by
      rw [← (Nat.pairEquiv.tsum_eq (fun t ↦ ‖lam' t‖ ^ p)), hlam'_comp]
    rw [heq_t, hprod_summable_rpow.tsum_prod]
    have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + m) :=
      (summable_nat_add_iff m).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    have hsum_geom : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + m) = 2 * (1 / 2 : ℝ) ^ m := by
      have hmul : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + m)) = fun k ↦ (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ k :=
        funext fun k ↦ by rw [pow_add, mul_comm]
      rw [hmul, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num; ring
    rw [← hsum_geom]
    refine Summable.tsum_le_tsum hrow_sum ?_ hgeom
    exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hrow_sum hgeom
  have hR_pow : ∀ m : ℕ,
      discreteAtomicHardyEPow n p q s (R m) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m) := fun m ↦ by
    obtain ⟨lam', Q', a', hdec', hle⟩ := hR_decomp m
    exact (discreteAtomicHardyEPow_le_of_decomp hdec').trans hle
  have hR_mem : ∀ m : ℕ, MemDiscreteAtomicHardy n p q s (R m) := fun m ↦
    (hR_pow m).trans_lt ENNReal.ofReal_lt_top
  let fLimFun : (Fin n → ℤ) → ℂ := (u (φ 0)).toFun + R 0
  have hfLim_mem : MemDiscreteAtomicHardy n p q s fLimFun := (u (φ 0)).mem.add (hR_mem 0)
  let fLim : DiscreteAtomicHardySpace n p q s := ⟨fLimFun, hfLim_mem⟩
  have hsub_eq : ∀ m : ℕ, fLim.toFun - (u (φ m)).toFun = R m := fun m ↦ by
    ext j
    simp only [fLim, fLimFun, Pi.sub_apply, Pi.add_apply]
    have hsplit := (hv_summable j).sum_add_tsum_nat_add m
    have htele : ∑ k ∈ Finset.range m, (v k).toFun j =
        (u (φ m)).toFun j - (u (φ 0)).toFun j := by
      have hterm : (fun k : ℕ ↦ (v k).toFun j) =
          fun k ↦ (u (φ (k + 1))).toFun j - (u (φ k)).toFun j :=
        funext fun k ↦ rfl
      rw [hterm]
      exact Finset.sum_range_sub (fun k ↦ (u (φ k)).toFun j) m
    have hR0 : R 0 j = ∑' k : ℕ, (v k).toFun j := by simp [R]
    have hRm : R m j = ∑' k : ℕ, (v (k + m)).toFun j := rfl
    rw [hR0, ← hsplit, htele, hRm]
    ring
  have hsub_tend : Tendsto (fun m : ℕ ↦ u (φ m)) atTop (𝓝 fLim) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht0 : Tendsto (fun m : ℕ ↦ 2 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ht0 ε hε
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [dist_comm, dist_def, hsub_eq m]
    have hdist_le : (discreteAtomicHardyEPow n p q s (R m)).toReal ≤ 2 * (1 / 2 : ℝ) ^ m := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hR_pow m)
      rwa [ENNReal.toReal_ofReal (by positivity)] at htr
    have hM' : 2 * (1 / 2 : ℝ) ^ m < ε := by
      have h1 := hM m hm
      simpa [Real.dist_eq, abs_of_nonneg (show 0 ≤ 2 * (1 / 2 : ℝ) ^ m by positivity)] using h1
    exact hdist_le.trans_lt hM'
  exact ⟨fLim, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_strict.tendsto_atTop hsub_tend⟩

end MetricInstances

section AtomicSpan

variable {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}

/-- Embed a discrete `(p, q, s)`-atom into `DiscreteAtomicHardySpace n p q s`. -/
@[expose] noncomputable def ofAtom (hp₀ : 0 < p) {Q : Finset (Fin n → ℤ)}
    {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p q s Q a) :
    DiscreteAtomicHardySpace n p q s where
  toFun := a
  mem := by
    have hle := discreteAtomicHardyEPow_single_atom hp₀ ha (1 : ℂ)
    rw [one_smul, eNorm_one, ENNReal.one_rpow] at hle
    exact hle.trans_lt ENNReal.one_lt_top

@[simp] theorem coe_ofAtom (hp₀ : 0 < p) {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom p q s Q a) :
    (ofAtom hp₀ ha : (Fin n → ℤ) → ℂ) = a := rfl

/-- Every embedded atom has distance at most `1` from `0` in `DiscreteAtomicHardySpace`. -/
theorem dist_ofAtom_zero_le_one [Fact (0 < p)]
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p q s Q a) :
    dist (ofAtom Fact.out ha) 0 ≤ 1 := by
  rw [dist_def, coe_ofAtom, zero_toFun, sub_zero]
  have hle := discreteAtomicHardyEPow_single_atom (Fact.out : 0 < p) ha (1 : ℂ)
  rw [one_smul, eNorm_one, ENNReal.one_rpow] at hle
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

/-- Finite partial sums of any atomic decomposition converge to `f` in the `p`-energy metric. -/
theorem tendsto_sub_sum_range [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] [hq : Fact (1 ≤ q)]
    {f : (Fin n → ℤ) → ℂ} (hf : MemDiscreteAtomicHardy n p q s f)
    {lam : ℕ → ℂ} {Q : ℕ → Finset (Fin n → ℤ)} {a : ℕ → (Fin n → ℤ) → ℂ}
    (hdec : IsDiscreteAtomicDecomp p q s f lam Q a) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, lam k • ofAtom hp₀.out (hdec.atom k))
      atTop (𝓝 (⟨f, hf⟩ : DiscreteAtomicHardySpace n p q s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖lam (k + N)‖ ^ p) atTop (𝓝 0) := by
    have hsum := hdec.summable_rpow
    have hpart := hsum.hasSum.tendsto_sum_nat
    have heq : ∀ N : ℕ,
        (∑' k : ℕ, ‖lam (k + N)‖ ^ p) =
          (∑' k : ℕ, ‖lam k‖ ^ p) - ∑ k ∈ Finset.range N, ‖lam k‖ ^ p := fun N ↦ by
      have hsp := hsum.sum_add_tsum_nat_add N
      linarith
    simp_rw [heq]
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' k : ℕ, ‖lam k‖ ^ p)).sub hpart
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hsub_dec :
      IsDiscreteAtomicDecomp p q s
        (f - (∑ k ∈ Finset.range N, lam k • ofAtom hp₀.out (hdec.atom k)).toFun)
        (fun k ↦ lam (k + N)) (fun k ↦ Q (k + N)) (fun k ↦ a (k + N)) :=
    { atom := fun k ↦ hdec.atom (k + N)
      summable_rpow := (summable_nat_add_iff N).mpr hdec.summable_rpow
      hasSum := fun j ↦ by
        have hsum_j := (hdec.hasSum j).summable
        have hsp := hsum_j.sum_add_tsum_nat_add N
        have hfin : ∀ M : ℕ,
            (∑ k ∈ Finset.range M, lam k • ofAtom hp₀.out (hdec.atom k)).toFun j =
              ∑ k ∈ Finset.range M, lam k * a k j := fun M ↦ by
          induction M with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, add_toFun, Pi.add_apply, ihm]
            simp
        have hts : HasSum (fun k : ℕ ↦ lam (k + N) * a (k + N) j)
            (∑' k : ℕ, lam (k + N) * a (k + N) j) :=
          ((summable_nat_add_iff N).mpr hsum_j).hasSum
        have heq_rhs : (∑' k : ℕ, lam (k + N) * a (k + N) j) =
            f j - (∑ k ∈ Finset.range N, lam k • ofAtom hp₀.out (hdec.atom k)).toFun j := by
          rw [hfin N, ← (hdec.hasSum j).tsum_eq, ← hsp]
          ring
        simpa [Pi.sub_apply, heq_rhs] using hts }
  have hle_epow :
      discreteAtomicHardyEPow n p q s
        ((∑ k ∈ Finset.range N, lam k • ofAtom hp₀.out (hdec.atom k)).toFun - f) ≤
        ENNReal.ofReal (∑' k : ℕ, ‖lam (k + N)‖ ^ p) := by
    rw [← neg_sub f _, discreteAtomicHardyEPow_neg hp₀.out]
    refine (discreteAtomicHardyEPow_le_of_decomp hsub_dec).trans_eq ?_
    exact tsum_enorm_rpow_eq_ofReal hp₀.out.le ((summable_nat_add_iff N).mpr hdec.summable_rpow)
  have hdist_le : dist (∑ k ∈ Finset.range N, lam k • ofAtom hp₀.out (hdec.atom k)) ⟨f, hf⟩ ≤
      ∑' k : ℕ, ‖lam (k + N)‖ ^ p := by
    rw [dist_def]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_epow
    rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at htr
  have hlt : ∑' k : ℕ, ‖lam (k + N)‖ ^ p < ε := by
    have h1 := hN₀ N hN
    simpa [Real.dist_eq, abs_of_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      using h1
  exact hdist_le.trans_lt hlt

end AtomicSpan

end DiscreteAtomicHardySpace

end CompleteFSpace

section FinsetSupportAndWitnesses

/-- Every discrete `(p, q, s)`-atom belongs to `H^{p, q, s}_{at}(ℤ^n)`. -/
theorem IsDiscretePQAtom.memDiscreteAtomicHardy {n : ℕ} {p : ℝ} (hp₀ : 0 < p)
    {q : ℝ≥0∞} {s : ℕ} {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom p q s Q a) : MemDiscreteAtomicHardy n p q s a := by
  rw [MemDiscreteAtomicHardy]
  have hle := discreteAtomicHardyEPow_single_atom hp₀ ha (1 : ℂ)
  rw [one_smul, eNorm_one, ENNReal.one_rpow] at hle
  exact hle.trans_lt ENNReal.one_lt_top

/-- Any sequence supported in a discrete cube `Q` with vanishing moments up to order `s` belongs to
`H^{p, q, s}_{at}(ℤ^n)`. -/
theorem memDiscreteAtomicHardy_of_support_cube {n : ℕ} {p : ℝ} (hp₀ : 0 < p) {q : ℝ≥0∞}
    {s : ℕ} {Q : Finset (Fin n → ℤ)} (hQ : IsDiscreteCube Q) {f : (Fin n → ℤ) → ℂ}
    (hsupp : ∀ j, j ∉ Q → f j = 0)
    (hmom : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s → ∑ j ∈ Q, multiPow j β * f j = 0) :
    MemDiscreteAtomicHardy n p q s f := by
  have hq_lt : eLpNorm f q Measure.count < ⊤ := by
    by_cases hq0 : q = 0
    · rw [hq0, eLpNorm_exponent_zero (measurable_of_countable f).aestronglyMeasurable]
      exact bot_lt_top
    · by_cases hqtop : q = ⊤
      · subst hqtop
        have hbd : ∀ᵐ j ∂(Measure.count : Measure (Fin n → ℤ)),
            ‖f j‖ ≤ ∑ i ∈ Q, ‖f i‖ := Filter.Eventually.of_forall fun j ↦ by
          by_cases hj : j ∈ Q
          · exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hj
          · simp [hsupp j hj, Finset.sum_nonneg]
        refine (eLpNorm_le_of_ae_bound (measurable_of_countable f).aestronglyMeasurable
          hbd).trans_lt ?_
        simp
      · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
        rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hqtop
          (measurable_of_countable f).aestronglyMeasurable, lintegral_count,
          tsum_eq_sum (s := Q) fun j hj ↦ by
            simp [hsupp j hj, ENNReal.zero_rpow_of_pos hq_pos]]
        exact ENNReal.sum_lt_top.mpr fun j _ ↦
          ENNReal.rpow_lt_top_of_nonneg hq_pos.le eNorm_ne_top
  let M : ℝ := (eLpNorm f q Measure.count).toReal * (Q.card : ℝ) ^ (p⁻¹ - q.toReal⁻¹) + 1
  have hM_pos : 0 < M := by positivity
  let a : (Fin n → ℤ) → ℂ := (M⁻¹ : ℂ) • f
  have ha : IsDiscretePQAtom p q s Q a :=
    { isDiscreteCube := hQ
      eq_zero_of_notMem := fun j hj ↦ by simp [a, hsupp j hj]
      eLpNorm_le := by
        rw [eLpNorm_const_smul (M⁻¹ : ℂ) f q Measure.count]
        have hM_ge : (eLpNorm f q Measure.count).toReal * (Q.card : ℝ) ^ (p⁻¹ - q.toReal⁻¹) ≤ M :=
          by linarith
        have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast hQ.card_pos
        rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos,
          ← ENNReal.ofReal_toReal hq_lt.ne, ← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_mul_le_iff₀ hM_pos]
        have hmul : (Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹) * (Q.card : ℝ) ^ (p⁻¹ - q.toReal⁻¹) = 1 := by
          rw [← Real.rpow_add hQ_pos, show (q.toReal⁻¹ - p⁻¹) + (p⁻¹ - q.toReal⁻¹) = 0 by ring,
            Real.rpow_zero]
        calc
          (eLpNorm f q Measure.count).toReal
            = ((eLpNorm f q Measure.count).toReal * (Q.card : ℝ) ^ (p⁻¹ - q.toReal⁻¹)) *
                (Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹) := by
              rw [mul_assoc, mul_comm ((Q.card : ℝ) ^ (p⁻¹ - q.toReal⁻¹)), hmul, mul_one]
          _ ≤ M * (Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹) :=
              mul_le_mul_of_nonneg_right hM_ge (Real.rpow_nonneg hQ_pos.le _)
      moment_eq_zero := fun β hβ ↦ by
        simp_rw [a, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (M⁻¹ : ℂ), ← Finset.mul_sum,
          hmom β hβ, mul_zero] }
  have hf_eq : f = (M : ℂ) • a := by
    ext j
    simp [a, hM_pos.ne']
  rw [hf_eq]
  exact (ha.memDiscreteAtomicHardy hp₀).smul hp₀ (M : ℂ)

/-- Positive witness (`n ≥ 1`): for any `0 < p ≤ 1`, `1 ≤ q`, `s : ℕ`, there exists a nonzero
element of `H^{p, q, s}_{at}(ℤ^n)`. -/
theorem exists_nonzero_memDiscreteAtomicHardy {n : ℕ} (hn : 0 < n) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (s : ℕ) :
    ∃ f : (Fin n → ℤ) → ℂ, f ≠ 0 ∧ MemDiscreteAtomicHardy n p q s f := by
  obtain ⟨Q, a, ha_ne, ha⟩ := exists_nonzero_isDiscretePQAtom (n := n) hn hp₀ hp₁ hq s
  exact ⟨a, ha_ne, ha.memDiscreteAtomicHardy hp₀⟩

/-- Negative witness: for `0 < p ≤ 1`, `1 ≤ q`, `s : ℕ`, the point mass `δ₀` does not belong to
`H^{p, q, s}_{at}(ℤ^n)` because every element has vanishing total sum. -/
theorem not_memDiscreteAtomicHardy_single {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (s : ℕ) :
    ¬ MemDiscreteAtomicHardy n p q s (Pi.single (M := fun _ : Fin n → ℤ ↦ ℂ) 0 1) := by
  intro hf
  have h0 := tsum_eq_zero_of_memDiscreteAtomicHardy hp₀ hp₁ hq hf
  have h1 : ∑' j : Fin n → ℤ, Pi.single (M := fun _ : Fin n → ℤ ↦ ℂ) 0 1 j = 1 := by
    have hsupp : ∀ j : Fin n → ℤ, j ∉ ({0} : Finset (Fin n → ℤ)) →
        Pi.single (M := fun _ : Fin n → ℤ ↦ ℂ) 0 1 j = 0 := by
      intro j hj
      exact Pi.single_eq_of_ne (Finset.mem_singleton.not.mp hj) _
    rw [tsum_eq_sum (s := ({0} : Finset (Fin n → ℤ))) hsupp, Finset.sum_singleton,
      Pi.single_eq_same]
  rw [h1] at h0
  exact one_ne_zero h0

end FinsetSupportAndWitnesses

end PaperLib.BozaCarroDiscreteHardy
