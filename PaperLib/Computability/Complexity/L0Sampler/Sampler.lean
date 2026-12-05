/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Computability.Complexity.L0Sampler.SparseRecovery

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Cormode--Jowhari Linear $\ell_0$-Sampling Sketch

This module formalizes the Cormode--Jowhari linear (mergeable) randomized $\ell_0$-sampling
sketch over signed unit vectors $X \in \{-1, 0, 1\}^N$ for dimension $N \ge 2$ and failure
probability $\delta \in (0, 1)$, storing at most
$1095 \, (\log_2 N)^2 \log_2(2/\delta)$ bits (and hence $O(\log^2 N \cdot \log(1/\delta))$ bits
for $\delta \in (0, 1/2]$ and $O(\log^2 N \cdot \log(2/\delta))$ bits for all $\delta \in (0, 1)$),
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.L0Sample`, `PaperLib.Computability.L0SketchGroup`,
  `PaperLib.Computability.l0SketchMap`, `PaperLib.Computability.l0Query`,
  `PaperLib.Computability.l0SamplerScheme`: the Cormode--Jowhari linear $\ell_0$-sampler.
* `PaperLib.Computability.idealOracle`: ideal level-recovery oracle used in the failure analysis.

## Main results

* `PaperLib.Computability.card_l0SketchGroup_le`: finite group size bound
  $|G| \le 2^{(L + 1)(2 s \lceil \log_2 p \rceil + m)}$.
* `PaperLib.Computability.l0Sampler_zero`, `PaperLib.Computability.l0Sampler_support_prob_ge`,
  `PaperLib.Computability.l0Sampler_coord_prob_eq`,
  `PaperLib.Computability.l0Sampler_coord_prob_ge`,
  `PaperLib.Computability.l0Sampler_exists_coupling`,
  `PaperLib.Computability.l0Sampler_tv_le`: correctness, exact coordinate symmetry on the support,
  and $(1 - \delta)$-coupling / $\delta$-total-variation uniformity.

## References

* Graham Cormode and Hossein Jowhari, *$\ell_p$ samplers and their applications: A survey*,
  ACM Computing Surveys **52** (2019), no. 1, Section 3.1.
* Hossein Jowhari, Mert Sağlam, and Gábor Tardos, *Tight bounds for $L_p$ samplers, finding
  duplicates in streams, and related problems*, Proceedings of PODS 2011, pp. 49--58.
* Michael Mitzenmacher and Eli Upfal, *Probability and Computing: Randomized Algorithms and
  Probabilistic Analysis*, Cambridge University Press, 2005.
-/

public section

namespace PaperLib.Computability

open scoped BigOperators ENNReal
open Cslib.Probability

section Construction

/-- Shared randomness sample `ω = (π, ξ, h, w)` for the Cormode--Jowhari `ℓ₀`-sampler:
`perm : S_N`, `sign : [N] → Bool` (encoding `{-1, 1}`), `hash : [N] → [2^L]`, and
`fp : Fin (L + 1) → [N] → 𝔽₂^m`. -/
@[ext]
structure L0Sample (N m L : ℕ) where
  /-- Coordinate permutation `π ∈ S_N`. -/
  perm : Equiv.Perm (Fin N)
  /-- Coordinate sign flips `ξ ∈ {-1, 1}^N` (represented as `Bool`). -/
  sign : Fin N → Bool
  /-- Level subsampling hash `h : Fin N → Fin (2 ^ L)`. -/
  hash : Fin N → Fin (2 ^ L)
  /-- Per-level binary linear fingerprint weights `w_ℓ : Fin N → Fin m → ZMod 2`. -/
  fp : Fin (L + 1) → Fin N → Fin m → ZMod 2

instance instFintypeL0Sample (N m L : ℕ) : Fintype (L0Sample N m L) :=
  Fintype.ofEquiv
    (Equiv.Perm (Fin N) × (Fin N → Bool) × (Fin N → Fin (2 ^ L)) ×
      (Fin (L + 1) → Fin N → Fin m → ZMod 2))
    { toFun := fun (perm, sign, hash, fp) ↦ ⟨perm, sign, hash, fp⟩
      invFun := fun ω ↦ (ω.perm, ω.sign, ω.hash, ω.fp)
      left_inv := fun (_, _, _, _) ↦ rfl
      right_inv := fun ω ↦ by cases ω; rfl }

instance instNonemptyL0Sample (N m L : ℕ) : Nonempty (L0Sample N m L) :=
  ⟨⟨1, fun _ ↦ true, fun _ ↦ 0, 0⟩⟩

/-- Sketch group `G = (𝔽_p^{2s} × 𝔽₂^m)^{L + 1}` with coordinatewise addition. -/
abbrev L0SketchGroup (s m L p : ℕ) : Type :=
  Fin (L + 1) → (Fin (2 * s) → ZMod p) × (Fin m → ZMod 2)

/-- Sign encoding `true ↦ 1`, `false ↦ -1` in `ℤ`. -/
@[expose]
def signToInt (b : Bool) : ℤ :=
  if b then 1 else -1

@[simp]
lemma signToInt_mul_self (b : Bool) : signToInt b * signToInt b = 1 := by
  cases b <;> rfl

@[simp]
lemma abs_signToInt (b : Bool) : |signToInt b| = 1 := by
  cases b <;> rfl

/-- Signed permuted vector `X̃^{π, ξ}_t = ξ_{π⁻¹(t)} * X_{π⁻¹(t)}`. -/
@[expose]
def signedPermutedVec {N : ℕ} (π : Equiv.Perm (Fin N)) (ξ : Fin N → Bool)
    (X : Fin N → ℤ) : Fin N → ℤ :=
  fun t ↦ signToInt (ξ (π.symm t)) * X (π.symm t)

lemma signedPermutedVec_add {N : ℕ} (π : Equiv.Perm (Fin N)) (ξ : Fin N → Bool)
    (X₁ X₂ : Fin N → ℤ) :
    signedPermutedVec π ξ (X₁ + X₂) = signedPermutedVec π ξ X₁ + signedPermutedVec π ξ X₂ := by
  ext t
  simp only [signedPermutedVec, Pi.add_apply, mul_add]

lemma isSignedUnitVec_signedPermutedVec {N : ℕ} (π : Equiv.Perm (Fin N)) (ξ : Fin N → Bool)
    {X : Fin N → ℤ} (hX : IsSignedUnitVec X) :
    IsSignedUnitVec (signedPermutedVec π ξ X) := by
  intro t
  cases hξ : ξ (π.symm t) <;> rcases hX (π.symm t) with h | h | h <;>
    simp [signedPermutedVec, signToInt, hξ, h]

lemma mem_l0Support_signedPermutedVec {N : ℕ} (π : Equiv.Perm (Fin N)) (ξ : Fin N → Bool)
    (X : Fin N → ℤ) (t : Fin N) :
    t ∈ l0Support (signedPermutedVec π ξ X) ↔ π.symm t ∈ l0Support X := by
  simp only [mem_l0Support_iff, signedPermutedVec, mul_ne_zero_iff]
  have hs : signToInt (ξ (π.symm t)) ≠ 0 := by cases ξ (π.symm t) <;> decide
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hs, h⟩⟩

/-- Sampled coordinate set `S_ℓ(h) = {t ∈ Fin N | h t < 2 ^ (L - ℓ)}`. -/
@[expose]
def sampledCoords {N : ℕ} (L : ℕ) (h : Fin N → Fin (2 ^ L)) (ℓ : Fin (L + 1)) :
    Finset (Fin N) :=
  Finset.univ.filter fun t ↦ (h t).val < 2 ^ (L - ℓ.val)

@[simp]
lemma mem_sampledCoords_iff {N : ℕ} (L : ℕ) (h : Fin N → Fin (2 ^ L)) (ℓ : Fin (L + 1))
    (t : Fin N) :
    t ∈ sampledCoords L h ℓ ↔ (h t).val < 2 ^ (L - ℓ.val) := by
  simp only [sampledCoords, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Level-`ℓ` restricted vector `Y_ℓ(ω, X)` agreeing with `X̃^{π, ξ}` on `S_ℓ(h)` and `0`
elsewhere. -/
@[expose]
def levelRestrictedVec {N m L : ℕ} (ω : L0Sample N m L) (ℓ : Fin (L + 1))
    (X : Fin N → ℤ) : Fin N → ℤ :=
  fun t ↦ if t ∈ sampledCoords L ω.hash ℓ then signedPermutedVec ω.perm ω.sign X t else 0

lemma isSignedUnitVec_levelRestrictedVec {N m L : ℕ} (ω : L0Sample N m L) (ℓ : Fin (L + 1))
    {X : Fin N → ℤ} (hX : IsSignedUnitVec X) :
    IsSignedUnitVec (levelRestrictedVec ω ℓ X) := by
  intro t
  by_cases ht : t ∈ sampledCoords L ω.hash ℓ
  · simp only [levelRestrictedVec, ht, ↓reduceIte]
    exact isSignedUnitVec_signedPermutedVec ω.perm ω.sign hX t
  · simp [levelRestrictedVec, ht]

lemma l0Support_levelRestrictedVec {N m L : ℕ} (ω : L0Sample N m L) (ℓ : Fin (L + 1))
    (X : Fin N → ℤ) :
    l0Support (levelRestrictedVec ω ℓ X) =
      sampledCoords L ω.hash ℓ ∩ l0Support (signedPermutedVec ω.perm ω.sign X) := by
  ext t
  simp only [mem_l0Support_iff, Finset.mem_inter, levelRestrictedVec]
  by_cases ht : t ∈ sampledCoords L ω.hash ℓ
  · simp [ht]
  · simp [ht]

/-- The additive sketching homomorphism `S_ω : (Fin N → ℤ) →+ L0SketchGroup s m L p`. -/
@[expose]
def l0SketchMap (N s m L p : ℕ) (ω : L0Sample N m L) :
    (Fin N → ℤ) →+ L0SketchGroup s m L p where
  toFun X ℓ :=
    (powerSumMap N s p (levelRestrictedVec ω ℓ X),
      binaryFingerprint (ω.fp ℓ) (levelRestrictedVec ω ℓ X))
  map_zero' := by
    ext ℓ
    · have hzero : levelRestrictedVec ω ℓ 0 = 0 := by
        ext t
        simp [levelRestrictedVec, signedPermutedVec]
      simp only [hzero, map_zero]
      rfl
    · have hzero : levelRestrictedVec ω ℓ 0 = 0 := by
        ext t
        simp [levelRestrictedVec, signedPermutedVec]
      simp only [hzero, map_zero]
      rfl
  map_add' X₁ X₂ := by
    ext ℓ
    · have hadd : levelRestrictedVec ω ℓ (X₁ + X₂) =
          levelRestrictedVec ω ℓ X₁ + levelRestrictedVec ω ℓ X₂ := by
        ext t
        by_cases ht : t ∈ sampledCoords L ω.hash ℓ <;>
          simp [levelRestrictedVec, ht, signedPermutedVec_add]
      simp [hadd, map_add]
    · have hadd : levelRestrictedVec ω ℓ (X₁ + X₂) =
          levelRestrictedVec ω ℓ X₁ + levelRestrictedVec ω ℓ X₂ := by
        ext t
        by_cases ht : t ∈ sampledCoords L ω.hash ℓ <;>
          simp [levelRestrictedVec, ht, signedPermutedVec_add]
      simp [hadd, map_add]

private def findBoolOption {n : ℕ} (p : Fin n → Bool) : Option (Fin n) :=
  if h : ∃ ℓ : Fin n, p ℓ = true then
    some (Fin.find (fun ℓ ↦ p ℓ = true) h)
  else
    none

private lemma findBoolOption_eq_none_of_forall {n : ℕ} {p : Fin n → Bool}
    (hp : ∀ ℓ, p ℓ = false) : findBoolOption p = none := by
  unfold findBoolOption
  split_ifs with h
  · obtain ⟨ℓ, hℓ⟩ := h
    exact absurd hℓ (by simp [hp ℓ])
  · rfl

private lemma findBoolOption_isSome_spec {n : ℕ} (p : Fin n → Bool)
    (h : ∃ ℓ : Fin n, p ℓ = true) :
    ∃ ℓ₀ : Fin n, findBoolOption p = some ℓ₀ ∧ p ℓ₀ = true := by
  refine ⟨Fin.find (fun ℓ ↦ p ℓ = true) h, ?_, Fin.find_spec h⟩
  unfold findBoolOption
  exact dite_eq_left h

private noncomputable def l0QueryLevel (N s m L p : ℕ) (ω : L0Sample N m L)
    (g : L0SketchGroup s m L p) : Option (Fin (L + 1)) :=
  findBoolOption fun ℓ ↦
    have : DecidablePred (fun Y : Fin N → ℤ ↦ Y ≠ 0) := fun _ ↦ Classical.propDecidable _
    match sparseDecode N s m p (ω.fp ℓ) (g ℓ) with
    | some Y => decide (Y ≠ 0)
    | none => false

/-- Deterministic query algorithm `Q(ω, g)`: finds the smallest level `ℓ ∈ {0, ..., L}` whose
`s`-sparse decoding `Ỹ` is nonzero, and returns `some (π⁻¹(min(supp(Ỹ))))` (or `none` if no such
level exists). -/
noncomputable def l0Query (N s m L p : ℕ) (ω : L0Sample N m L)
    (g : L0SketchGroup s m L p) : Option (Fin N) :=
  match l0QueryLevel N s m L p ω g with
  | none => none
  | some ℓ =>
      match sparseDecode N s m p (ω.fp ℓ) (g ℓ) with
      | none => none
      | some Y =>
          if hne : (l0Support Y).Nonempty then
            some (ω.perm.symm ((l0Support Y).min' hne))
          else
            none

/-- Space bound `|L0SketchGroup s m L p| ≤ 2 ^ ((L + 1) * (2 * s * ⌈log₂ p⌉ + m))`. -/
theorem card_l0SketchGroup_le (s m L p : ℕ) [NeZero p] :
    Fintype.card (L0SketchGroup s m L p) ≤ 2 ^ ((L + 1) * (2 * s * Nat.clog 2 p + m)) := by
  have hp_le : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by decide) p
  have h1 : p ^ (2 * s) ≤ (2 ^ Nat.clog 2 p) ^ (2 * s) := Nat.pow_le_pow_left hp_le (2 * s)
  have h2 : p ^ (2 * s) * 2 ^ m ≤ 2 ^ (2 * s * Nat.clog 2 p + m) := by
    calc
      p ^ (2 * s) * 2 ^ m ≤ (2 ^ Nat.clog 2 p) ^ (2 * s) * 2 ^ m :=
        Nat.mul_le_mul_right _ h1
      _ = 2 ^ (2 * s * Nat.clog 2 p) * 2 ^ m := by
        rw [← pow_mul, mul_comm (Nat.clog 2 p) (2 * s)]
      _ = 2 ^ (2 * s * Nat.clog 2 p + m) := by rw [← pow_add]
  calc
    Fintype.card (L0SketchGroup s m L p) = (p ^ (2 * s) * 2 ^ m) ^ (L + 1) := by
      simp only [L0SketchGroup, Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    _ ≤ (2 ^ (2 * s * Nat.clog 2 p + m)) ^ (L + 1) := Nat.pow_le_pow_left h2 (L + 1)
    _ = 2 ^ ((L + 1) * (2 * s * Nat.clog 2 p + m)) := by
      rw [← pow_mul, mul_comm (2 * s * Nat.clog 2 p + m) (L + 1)]

/-- Explicit Cormode--Jowhari `LinearSketchingScheme` for dimension `N` and failure parameter
`δ`. -/
@[expose]
noncomputable def l0SamplerScheme (N : ℕ) (δ : ℝ) :
    LinearSketchingScheme N (l0BitBudget N δ) :=
  have : NeZero (l0Modulus N) := ⟨(l0Modulus_prime N).ne_zero⟩
  { Ω := L0Sample N (l0FingerprintBits N δ) (l0LevelCount N)
    μ := PMF.uniformOfFintype (L0Sample N (l0FingerprintBits N δ) (l0LevelCount N))
    G := L0SketchGroup (l0Sparsity δ) (l0FingerprintBits N δ) (l0LevelCount N) (l0Modulus N)
    cardGLe :=
      card_l0SketchGroup_le (l0Sparsity δ) (l0FingerprintBits N δ) (l0LevelCount N) (l0Modulus N)
    sketch := l0SketchMap N (l0Sparsity δ) (l0FingerprintBits N δ) (l0LevelCount N) (l0Modulus N)
    query := l0Query N (l0Sparsity δ) (l0FingerprintBits N δ) (l0LevelCount N) (l0Modulus N) }

end Construction

section Analysis

private lemma pmf_toOuterMeasure_univ {α : Type*} (q : PMF α) :
    q.toOuterMeasure Set.univ = 1 := by
  rw [PMF.toOuterMeasure_apply]
  simp [q.tsum_coe]

private lemma card_fin_filter_lt {M K : ℕ} (hKM : K ≤ M) :
    (Finset.univ.filter fun c : Fin M ↦ c.val < K).card = K := by
  have h1 : Finset.univ.filter (fun c : Fin M ↦ c.val < K) =
      Finset.univ.map (Fin.castLEEmb hKM) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.coe_castLEEmb]
    exact ⟨fun hc ↦ ⟨⟨c.val, hc⟩, Fin.ext rfl⟩, fun ⟨d, hd⟩ ↦ hd ▸ d.isLt⟩
  rw [h1, Finset.card_map, Finset.card_fin]

/-- Exactness on the zero vector: when `ℓ₀(X) = 0`, `l0Query` deterministically returns `none`. -/
theorem l0Query_l0SketchMap_of_l0Norm_eq_zero {N s m L p : ℕ} [Fact (Nat.Prime p)]
    (hNp : N ≤ p) (hp5 : 5 ≤ p) (ω : L0Sample N m L) {X : Fin N → ℤ}
    (hX0 : l0Norm X = 0) :
    l0Query N s m L p ω (l0SketchMap N s m L p ω X) = none := by
  have hXeq0 : X = 0 := l0Norm_eq_zero_iff.mp hX0
  subst hXeq0
  have hmap0 : l0SketchMap N s m L p ω 0 = 0 := (l0SketchMap N s m L p ω).map_zero
  rw [hmap0]
  have hdec0 : ∀ ℓ : Fin (L + 1),
      sparseDecode N s m p (ω.fp ℓ) ((0 : L0SketchGroup s m L p) ℓ) = some 0 := by
    intro ℓ
    have hz : IsSignedUnitVec (0 : Fin N → ℤ) := fun _ ↦ Or.inr (Or.inl rfl)
    have hn : l0Norm (0 : Fin N → ℤ) ≤ s := by
      rw [l0Norm_zero]; exact Nat.zero_le s
    have hps := sparseDecode_self (N := N) (s := s) (m := m) (p := p) hNp hp5 (ω.fp ℓ) hz hn
    change sparseDecode N s m p (ω.fp ℓ) (0, 0) = some 0
    simpa only [map_zero] using hps
  have hfind : l0QueryLevel N s m L p ω 0 = none := by
    unfold l0QueryLevel
    refine findBoolOption_eq_none_of_forall fun ℓ ↦ ?_
    rw [hdec0 ℓ]
    convert decide_eq_false (not_not.mpr rfl)
  simp [l0Query, hfind]

/-- Ideal level-recovery oracle `Q_ideal(ω, X)`: finds the smallest level `ℓ` with
`1 ≤ |S_ℓ(h) ∩ supp(X̃^{π, ξ})| ≤ s` and returns `some (π⁻¹(min(S_ℓ(h) ∩ supp(X̃^{π, ξ}))))`,
or `none` if no such level exists. -/
noncomputable def idealOracle {N m L : ℕ} (s : ℕ) (ω : L0Sample N m L)
    (X : Fin N → ℤ) : Option (Fin N) :=
  let T := l0Support (signedPermutedVec ω.perm ω.sign X)
  match findBoolOption fun ℓ : Fin (L + 1) ↦
      decide (1 ≤ (sampledCoords L ω.hash ℓ ∩ T).card ∧ (sampledCoords L ω.hash ℓ ∩ T).card ≤ s)
  with
  | none => none
  | some ℓ =>
      if hne : (sampledCoords L ω.hash ℓ ∩ T).Nonempty then
        some (ω.perm.symm ((sampledCoords L ω.hash ℓ ∩ T).min' hne))
      else
        none

lemma mem_l0Support_of_idealOracle_eq_some {N m L s : ℕ} (ω : L0Sample N m L)
    (X : Fin N → ℤ) {i : Fin N} (hi : idealOracle s ω X = some i) :
    i ∈ l0Support X := by
  dsimp only [idealOracle] at hi
  split at hi
  · cases hi
  · split_ifs at hi with hne
    simp only [Option.some.injEq] at hi
    rw [← hi, ← mem_l0Support_signedPermutedVec ω.perm ω.sign X]
    exact (Finset.mem_inter.mp (Finset.min'_mem _ hne)).2

private def l0SampleHashEquiv (N m L : ℕ) :
    L0Sample N m L ≃
      (Equiv.Perm (Fin N) × (Fin N → Bool) × (Fin (L + 1) → Fin N → Fin m → ZMod 2)) ×
        (Fin N → Fin (2 ^ L)) where
  toFun ω := ((ω.perm, ω.sign, ω.fp), ω.hash)
  invFun := fun ((perm, sign, fp), hash) ↦ ⟨perm, sign, hash, fp⟩
  left_inv ω := by cases ω; rfl
  right_inv := fun ((_, _, _), _) ↦ rfl

private def l0SampleFpEquiv (N m L : ℕ) :
    L0Sample N m L ≃
      (Equiv.Perm (Fin N) × (Fin N → Bool) × (Fin N → Fin (2 ^ L))) ×
        (Fin (L + 1) → Fin N → Fin m → ZMod 2) where
  toFun ω := ((ω.perm, ω.sign, ω.hash), ω.fp)
  invFun := fun ((perm, sign, hash), fp) ↦ ⟨perm, sign, hash, fp⟩
  left_inv ω := by cases ω; rfl
  right_inv := fun ((_, _, _), _) ↦ rfl

private lemma uniformOfFintype_eq_bind_equiv {Ω A B : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : Ω ≃ A × B) :
    PMF.uniformOfFintype Ω =
      (PMF.uniformOfFintype A).bind fun a ↦
        (PMF.uniformOfFintype B).map fun b ↦ e.symm (a, b) := by
  have h1 : (PMF.uniformOfFintype A).bind (fun a ↦ (PMF.uniformOfFintype B).map fun b ↦
      e.symm (a, b)) =
      (PMF.uniformOfFintype (A × B)).map e.symm := by
    rw [PMF.uniformOfFintype_bind_map (fun a b ↦ e.symm (a, b))]
  rw [h1, PMF.uniformOfFintype_map_equiv]

private lemma card_l0Support_signedPermutedVec {N : ℕ} (π : Equiv.Perm (Fin N))
    (ξ : Fin N → Bool) (X : Fin N → ℤ) :
    (l0Support (signedPermutedVec π ξ X)).card = l0Norm X := by
  refine Finset.card_bij (fun t _ ↦ π.symm t) ?_ ?_ ?_
  · intro t ht
    exact (mem_l0Support_signedPermutedVec π ξ X t).mp ht
  · intro t₁ _ t₂ _ heq
    exact π.symm.injective heq
  · intro j hj
    refine ⟨π j, ?_, by simp⟩
    rw [mem_l0Support_signedPermutedVec]
    simpa using hj

/-- Chernoff success bound for the ideal oracle: for every `X` with `0 < ℓ₀(X)` and parameters
`L = ⌈log₂ N⌉`, `s = 12 * ⌈log₂(4 / δ)⌉₊`, `idealOracle` succeeds with probability at least
`1 - δ / 2`. -/
theorem le_toReal_toOuterMeasure_idealOracle_ne_none {N m : ℕ} (_hN : 2 ≤ N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {X : Fin N → ℤ} (hXpos : 0 < l0Norm X) :
    1 - δ / 2 ≤
      ((PMF.uniformOfFintype (L0Sample N m (l0LevelCount N))).toOuterMeasure
        {ω | idealOracle (l0Sparsity δ) ω X ≠ none}).toReal := by
  classical
  let L := l0LevelCount N
  let s := l0Sparsity δ
  let e := l0SampleHashEquiv N m L
  have h_unif := uniformOfFintype_eq_bind_equiv e
  rw [h_unif]
  have hstep : ∀ a : Equiv.Perm (Fin N) × (Fin N → Bool) × (Fin (L + 1) → Fin N → Fin m → ZMod 2),
      a ∈ (PMF.uniformOfFintype _).support → a ∈ Set.univ →
      1 - δ / 2 ≤
        (((PMF.uniformOfFintype (Fin N → Fin (2 ^ L))).map fun h ↦ e.symm (a, h)).toOuterMeasure
          {ω | idealOracle s ω X ≠ none}).toReal := by
    intro ⟨π, ξ, w⟩ _ _
    rw [PMF.toOuterMeasure_map_apply]
    let T := l0Support (signedPermutedVec π ξ X)
    have hTcard : T.card = l0Norm X := card_l0Support_signedPermutedVec π ξ X
    have hNL : N ≤ 2 ^ L := le_two_pow_l0LevelCount N
    have hTle : T.card ≤ N := by
      rw [hTcard]; exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)
    by_cases hk : T.card ≤ s
    · have hall : (fun h ↦ e.symm ((π, ξ, w), h)) ⁻¹' {ω | idealOracle s ω X ≠ none} =
          Set.univ := by
        ext h
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hS0 : sampledCoords L h 0 = Finset.univ := by
          ext t
          simp only [mem_sampledCoords_iff, Fin.val_zero, Nat.sub_zero, Fin.isLt, Finset.mem_univ]
        have hcard0 : (sampledCoords L h 0 ∩ T).card = T.card := by
          rw [hS0, Finset.univ_inter]
        have hcond0 : 1 ≤ (sampledCoords L h 0 ∩ T).card ∧
            (sampledCoords L h 0 ∩ T).card ≤ s := by
          omega
        have hex : ∃ ℓ : Fin (L + 1), decide (1 ≤ (sampledCoords L h ℓ ∩ T).card ∧
            (sampledCoords L h ℓ ∩ T).card ≤ s) = true :=
          ⟨0, decide_eq_true hcond0⟩
        obtain ⟨ℓ₀, hfind₀, hspec₀⟩ := findBoolOption_isSome_spec _ hex
        dsimp only [idealOracle, e, l0SampleHashEquiv]
        change (match findBoolOption fun ℓ : Fin (L + 1) ↦
            decide (1 ≤ (sampledCoords L h ℓ ∩ T).card ∧ (sampledCoords L h ℓ ∩ T).card ≤ s)
          with
          | none => none
          | some ℓ =>
              if hne : (sampledCoords L h ℓ ∩ T).Nonempty then
                some (π.symm ((sampledCoords L h ℓ ∩ T).min' hne))
              else none) ≠ none
        rw [hfind₀]
        have hne : (sampledCoords L h ℓ₀ ∩ T).Nonempty := by
          have hspec := decide_eq_true_iff.mp hspec₀
          exact Finset.card_pos.mp (by omega)
        dsimp only
        rw [dite_eq_left hne]
        exact Option.some_ne_none _
      rw [hall, pmf_toOuterMeasure_univ, ENNReal.toReal_one]
      linarith
    · push Not at hk
      have hs36 : 36 ≤ s := thirtysix_le_l0Sparsity hδ0 hδ1
      have hL_cond : (T.card : ℝ) / (2 : ℝ) ^ L ≤ (s : ℝ) / 2 := by
        have hTN : (T.card : ℝ) ≤ (2 ^ L : ℝ) := by
          exact_mod_cast hTle.trans hNL
        have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
        have hdiv1 : (T.card : ℝ) / (2 : ℝ) ^ L ≤ 1 := (div_le_one h2L).mpr hTN
        have hs2 : (1 : ℝ) ≤ (s : ℝ) / 2 := by
          have : (36 : ℝ) ≤ s := by exact_mod_cast hs36
          linarith
        exact hdiv1.trans hs2
      let P_ℓ : Fin (L + 1) → Prop := fun ℓ ↦
        (T.card : ℝ) / (2 : ℝ) ^ ℓ.val ≤ (s : ℝ) / 2
      have hex_ℓ : ∃ ℓ : Fin (L + 1), P_ℓ ℓ :=
        ⟨Fin.last L, by simpa [P_ℓ, Fin.val_last] using hL_cond⟩
      let ℓstar : Fin (L + 1) := Fin.find P_ℓ hex_ℓ
      have hℓstar_spec : (T.card : ℝ) / (2 : ℝ) ^ ℓstar.val ≤ (s : ℝ) / 2 :=
        Fin.find_spec hex_ℓ
      have hℓstar_ne0 : ℓstar ≠ 0 := by
        intro h0
        have hspec0 := hℓstar_spec
        rw [h0] at hspec0
        simp only [Fin.val_zero, pow_zero, div_one] at hspec0
        have hks : (s : ℝ) < (T.card : ℝ) := by exact_mod_cast hk
        linarith
      have hℓstar_pos : 0 < ℓstar.val := Fin.pos_of_ne_zero hℓstar_ne0
      let ℓprev : Fin (L + 1) := ⟨ℓstar.val - 1, by omega⟩
      have hℓprev_lt : ℓprev < ℓstar := by
        change ℓstar.val - 1 < ℓstar.val; omega
      have hℓprev_false : ¬ P_ℓ ℓprev := Fin.find_min hex_ℓ hℓprev_lt
      have hℓprev_gt : (s : ℝ) / 2 < (T.card : ℝ) / (2 : ℝ) ^ (ℓstar.val - 1) := by
        dsimp only [P_ℓ] at hℓprev_false
        linarith
      let μ : ℝ := (T.card : ℝ) / (2 : ℝ) ^ ℓstar.val
      have hμ_le : μ ≤ (s : ℝ) / 2 := hℓstar_spec
      have hμ_gt : (s : ℝ) / 4 < μ := by
        have hpow : (2 : ℝ) ^ ℓstar.val = 2 * (2 : ℝ) ^ (ℓstar.val - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hℓstar_pos, pow_add, pow_one, mul_comm]
        dsimp only [μ]
        rw [hpow, div_mul_eq_div_div_swap]
        linarith
      let p : Fin N → PMF (Fin (2 ^ L)) := fun _ ↦ PMF.uniformOfFintype (Fin (2 ^ L))
      let score : Fin N → Fin (2 ^ L) → ℝ := fun t c ↦
        if t ∈ T ∧ c.val < 2 ^ (L - ℓstar.val) then 1 else 0
      have hscore : ∀ t c, c ∈ (p t).support → score t c ∈ Set.Icc 0 1 := by
        intro t c _
        dsimp only [score]
        split_ifs <;> simp
      have hmean : ∑ t : Fin N, ∑ c : Fin (2 ^ L), ((p t) c).toReal * score t c = μ := by
        have hinner_sum : ∀ t : Fin N,
            ∑ c : Fin (2 ^ L), ((p t) c).toReal * score t c =
              if t ∈ T then (2 : ℝ) ^ (L - ℓstar.val) / (2 : ℝ) ^ L else 0 := by
          intro t
          by_cases ht : t ∈ T
          · simp only [ht, ↓reduceIte, score, true_and, p, PMF.uniformOfFintype_apply,
              Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
              Nat.cast_pow, Nat.cast_ofNat, mul_ite, mul_one, mul_zero]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
              card_fin_filter_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le L ℓstar.val))]
            simp only [Nat.cast_pow, Nat.cast_ofNat, ← div_eq_mul_inv]
          · simp [ht, score]
        simp_rw [hinner_sum, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (· ∈ T) = T := by
          ext t; simp
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        have hdiv_pow : (2 : ℝ) ^ (L - ℓstar.val) / (2 : ℝ) ^ L = 1 / (2 : ℝ) ^ ℓstar.val := by
          have hpow_mul : (2 : ℝ) ^ (L - ℓstar.val) * (2 : ℝ) ^ ℓstar.val = (2 : ℝ) ^ L := by
            rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp ℓstar.isLt)]
          rw [div_eq_div_iff (by positivity) (by positivity)]
          nlinarith [hpow_mul]
        rw [hdiv_pow, mul_one_div]
      have h_pi : PMF.uniformOfFintype (Fin N → Fin (2 ^ L)) = Cslib.Probability.PMF.pi p :=
        Cslib.Probability.PMF.pi_uniformOfFintype.symm
      have hlower_tail :
          ((PMF.uniformOfFintype (Fin N → Fin (2 ^ L))).toOuterMeasure
            {h | (sampledCoords L h ℓstar ∩ T).card = 0}).toReal ≤ Real.exp (-μ / 2) := by
        rw [h_pi]
        have hsub : {h | (sampledCoords L h ℓstar ∩ T).card = 0} ⊆
            {h | ∑ t : Fin N, score t (h t) ≤ (1 - 1) * μ} := by
          intro h hh
          simp only [Set.mem_ofPred_eq] at hh ⊢
          have hsum_eq : ∑ t : Fin N, score t (h t) = ((sampledCoords L h ℓstar ∩ T).card : ℝ) := by
            simp only [score, ← mem_sampledCoords_iff]
            have : ∀ t : Fin N, (if t ∈ T ∧ t ∈ sampledCoords L h ℓstar then (1 : ℝ) else 0) =
                if t ∈ sampledCoords L h ℓstar ∩ T then 1 else 0 := by
              intro t; simp only [Finset.mem_inter, and_comm]
            simp_rw [this, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hsum_eq, hh]
          norm_num
        have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (PMF.toOuterMeasure_mono (Cslib.Probability.PMF.pi p) (Set.inter_subset_left.trans hsub))
        have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul p score hscore
          (le_of_eq hmean.symm) zero_le_one
        calc
          ((Cslib.Probability.PMF.pi p).toOuterMeasure
              {h | (sampledCoords L h ℓstar ∩ T).card = 0}).toReal ≤
            ((Cslib.Probability.PMF.pi p).toOuterMeasure
              {h | ∑ t : Fin N, score t (h t) ≤ (1 - 1) * μ}).toReal := hmono
          _ ≤ Real.exp (-(1 ^ 2 * μ / 2)) := hch
          _ = Real.exp (-μ / 2) := by ring_nf
      have hupper_tail :
          ((PMF.uniformOfFintype (Fin N → Fin (2 ^ L))).toOuterMeasure
            {h | s < (sampledCoords L h ℓstar ∩ T).card}).toReal ≤ Real.exp (-μ / 3) := by
        rw [h_pi]
        have hsub : {h | s < (sampledCoords L h ℓstar ∩ T).card} ⊆
            {h | (1 + 1) * μ ≤ ∑ t : Fin N, score t (h t)} := by
          intro h hh
          simp only [Set.mem_ofPred_eq] at hh ⊢
          have hsum_eq : ∑ t : Fin N, score t (h t) = ((sampledCoords L h ℓstar ∩ T).card : ℝ) := by
            simp only [score, ← mem_sampledCoords_iff]
            have : ∀ t : Fin N, (if t ∈ T ∧ t ∈ sampledCoords L h ℓstar then (1 : ℝ) else 0) =
                if t ∈ sampledCoords L h ℓstar ∩ T then 1 else 0 := by
              intro t; simp only [Finset.mem_inter, and_comm]
            simp_rw [this, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hsum_eq]
          have hhR : (s : ℝ) < ((sampledCoords L h ℓstar ∩ T).card : ℝ) := by exact_mod_cast hh
          linarith
        have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (PMF.toOuterMeasure_mono (Cslib.Probability.PMF.pi p) (Set.inter_subset_left.trans hsub))
        have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one p score hscore
          (le_of_eq hmean) zero_le_one le_rfl
        calc
          ((Cslib.Probability.PMF.pi p).toOuterMeasure
              {h | s < (sampledCoords L h ℓstar ∩ T).card}).toReal ≤
            ((Cslib.Probability.PMF.pi p).toOuterMeasure
              {h | (1 + 1) * μ ≤ ∑ t : Fin N, score t (h t)}).toReal := hmono
          _ ≤ Real.exp (-(1 ^ 2 * μ / 3)) := hch
          _ = Real.exp (-μ / 3) := by ring_nf
      have hs_log : 12 * Real.log (4 / δ) ≤ (s : ℝ) := by
        have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hceil : Real.logb 2 (4 / δ) ≤ (⌈Real.logb 2 (4 / δ)⌉₊ : ℝ) := Nat.le_ceil _
        have hlog4δ : 0 ≤ Real.log (4 / δ) :=
          Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
        have hdiv_ge : Real.log (4 / δ) ≤ Real.logb 2 (4 / δ) := by
          rw [Real.logb]
          exact le_div_iff₀ hlog2_pos |>.mpr (mul_le_of_le_one_right hlog4δ hlog2_le)
        have hs_eq : (s : ℝ) = 12 * (⌈Real.logb 2 (4 / δ)⌉₊ : ℝ) := by
          dsimp only [s]; rw [l0Sparsity_eq]; push_cast; rfl
        linarith
      have hexp_bound : Real.exp (-μ / 3) ≤ δ / 4 := by
        have hle_neg : -μ / 3 ≤ -Real.log (4 / δ) := by linarith
        calc
          Real.exp (-μ / 3) ≤ Real.exp (-Real.log (4 / δ)) := Real.exp_le_exp.mpr hle_neg
          _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      have hexp_bound2 : Real.exp (-μ / 2) ≤ δ / 4 := by
        have hle : -μ / 2 ≤ -μ / 3 := by linarith
        exact (Real.exp_le_exp.mpr hle).trans hexp_bound
      have hbad_sub :
          ((fun h ↦ e.symm ((π, ξ, w), h)) ⁻¹' {ω | idealOracle s ω X ≠ none})ᶜ ⊆
            {h | (sampledCoords L h ℓstar ∩ T).card = 0} ∪
              {h | s < (sampledCoords L h ℓstar ∩ T).card} := by
        intro h hh
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_not] at hh
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
        have hcond : 1 ≤ (sampledCoords L h ℓstar ∩ T).card ∧
            (sampledCoords L h ℓstar ∩ T).card ≤ s := by
          omega
        have hex : ∃ ℓ : Fin (L + 1), decide (1 ≤ (sampledCoords L h ℓ ∩ T).card ∧
            (sampledCoords L h ℓ ∩ T).card ≤ s) = true :=
          ⟨ℓstar, decide_eq_true hcond⟩
        obtain ⟨ℓ₀, hfind₀, hspec₀⟩ := findBoolOption_isSome_spec _ hex
        have hne : (sampledCoords L h ℓ₀ ∩ T).Nonempty := by
          have hspec := decide_eq_true_iff.mp hspec₀
          exact Finset.card_pos.mp (by omega)
        dsimp only [idealOracle, e, l0SampleHashEquiv] at hh
        change (match findBoolOption fun ℓ : Fin (L + 1) ↦
            decide (1 ≤ (sampledCoords L h ℓ ∩ T).card ∧ (sampledCoords L h ℓ ∩ T).card ≤ s)
          with
          | none => none
          | some ℓ =>
              if hne : (sampledCoords L h ℓ ∩ T).Nonempty then
                some (π.symm ((sampledCoords L h ℓ ∩ T).min' hne))
              else none) = none at hh
        rw [hfind₀] at hh
        dsimp only at hh
        rw [dite_eq_left hne] at hh
        cases hh
      let μh := PMF.uniformOfFintype (Fin N → Fin (2 ^ L))
      have hcompl_le :
          (μh.toOuterMeasure (((fun h ↦ e.symm ((π, ξ, w), h)) ⁻¹'
            {ω | idealOracle s ω X ≠ none})ᶜ)).toReal ≤ δ / 2 := by
        have h1 : μh.toOuterMeasure (((fun h ↦ e.symm ((π, ξ, w), h)) ⁻¹'
              {ω | idealOracle s ω X ≠ none})ᶜ) ≤
            μh.toOuterMeasure {h | (sampledCoords L h ℓstar ∩ T).card = 0} +
              μh.toOuterMeasure {h | s < (sampledCoords L h ℓstar ∩ T).card} := by
          calc
            _ ≤ μh.toOuterMeasure ({h | (sampledCoords L h ℓstar ∩ T).card = 0} ∪
                  {h | s < (sampledCoords L h ℓstar ∩ T).card}) :=
              PMF.toOuterMeasure_mono μh (Set.inter_subset_left.trans hbad_sub)
            _ ≤ _ := MeasureTheory.measure_union_le _ _
        have h1R := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
            Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) h1
        rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at h1R
        linarith
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μh
        ((fun h ↦ e.symm ((π, ξ, w), h)) ⁻¹' {ω | idealOracle s ω X ≠ none})
      linarith
  have h1 : 1 ≤ ((PMF.uniformOfFintype
      (Equiv.Perm (Fin N) × (Fin N → Bool) × (Fin (L + 1) → Fin N → Fin m → ZMod 2))).toOuterMeasure
        Set.univ).toReal := by
    rw [pmf_toOuterMeasure_univ, ENNReal.toReal_one]
  have hmul := Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul
    (PMF.uniformOfFintype
      (Equiv.Perm (Fin N) × (Fin N → Bool) × (Fin (L + 1) → Fin N → Fin m → ZMod 2)))
    (fun a ↦ (PMF.uniformOfFintype (Fin N → Fin (2 ^ L))).map fun h ↦ e.symm (a, h))
    Set.univ {ω | idealOracle s ω X ≠ none} (by linarith) h1 hstep
  simpa only [one_mul, s, L, e] using hmul

/-- Agreement of the query algorithm and the ideal oracle outside false positives:
`Pr[Q(ω, S_ω(X)) ≠ Q_ideal(ω, X)] ≤ δ / 2`. -/
theorem toReal_toOuterMeasure_l0Query_ne_idealOracle_le {N : ℕ} (_hN : 2 ≤ N)
    {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1) {X : Fin N → ℤ} (hX : IsSignedUnitVec X) :
    ((PMF.uniformOfFintype (L0Sample N (l0FingerprintBits N δ) (l0LevelCount N))).toOuterMeasure
      {ω | l0Query N (l0Sparsity δ) (l0FingerprintBits N δ) (l0LevelCount N) (l0Modulus N)
          ω (l0SketchMap N (l0Sparsity δ) (l0FingerprintBits N δ) (l0LevelCount N) (l0Modulus N)
            ω X) ≠
        idealOracle (l0Sparsity δ) ω X}).toReal ≤ δ / 2 := by
  classical
  let L := l0LevelCount N
  let s := l0Sparsity δ
  let m := l0FingerprintBits N δ
  let p := l0Modulus N
  have : Fact (Nat.Prime p) := ⟨l0Modulus_prime N⟩
  have hNp : N ≤ p := le_l0Modulus N
  have hp5 : 5 ≤ p := five_le_l0Modulus N
  let e := l0SampleFpEquiv N m L
  have h_unif := uniformOfFintype_eq_bind_equiv e
  rw [h_unif]
  have hfail : ∀ a ∈ (PMF.uniformOfFintype
      (Equiv.Perm (Fin N) × (Fin N → Bool) × (Fin N → Fin (2 ^ L)))).support,
      a ∈ Set.univ →
      (((PMF.uniformOfFintype (Fin (L + 1) → Fin N → Fin m → ZMod 2)).map fun w ↦
        e.symm (a, w)).toOuterMeasure
          {ω | l0Query N s m L p ω (l0SketchMap N s m L p ω X) ≠
            idealOracle s ω X}).toReal ≤ δ / 2 := by
    intro ⟨π, ξ, h⟩ _ _
    rw [PMF.toOuterMeasure_map_apply]
    let Yℓ : Fin (L + 1) → Fin N → ℤ := fun ℓ ↦
      levelRestrictedVec (⟨π, ξ, h, 0⟩ : L0Sample N m L) ℓ X
    let F : Fin (L + 1) → Set (Fin (L + 1) → Fin N → Fin m → ZMod 2) := fun ℓ ↦
      {w | s < l0Norm (Yℓ ℓ) ∧
        sparseDecode N s m p (w ℓ) (powerSumMap N s p (Yℓ ℓ),
          binaryFingerprint (w ℓ) (Yℓ ℓ)) ≠ none}
    have hsub :
        (fun w ↦ e.symm ((π, ξ, h), w)) ⁻¹'
          {ω | l0Query N s m L p ω (l0SketchMap N s m L p ω X) ≠ idealOracle s ω X} ⊆
          ⋃ ℓ : Fin (L + 1), F ℓ := by
      intro w hw
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_and, not_not, F] at hnot
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq] at hw
      apply hw
      let ω : L0Sample N m L := e.symm ((π, ξ, h), w)
      have hsupp_eq : ∀ ℓ, l0Support (Yℓ ℓ) =
          sampledCoords L h ℓ ∩ l0Support (signedPermutedVec π ξ X) := fun ℓ ↦
        l0Support_levelRestrictedVec (⟨π, ξ, h, 0⟩ : L0Sample N m L) ℓ X
      have hpred : ∀ ℓ : Fin (L + 1),
          (have : DecidablePred (fun Y : Fin N → ℤ ↦ Y ≠ 0) := fun _ ↦ Classical.propDecidable _
           match sparseDecode N s m p (w ℓ) (l0SketchMap N s m L p ω X ℓ) with
            | some Y => decide (Y ≠ 0)
            | none => false) =
          decide (1 ≤ (sampledCoords L h ℓ ∩ l0Support (signedPermutedVec π ξ X)).card ∧
            (sampledCoords L h ℓ ∩ l0Support (signedPermutedVec π ξ X)).card ≤ s) := by
        intro ℓ
        have hsketch : l0SketchMap N s m L p ω X ℓ =
            (powerSumMap N s p (Yℓ ℓ), binaryFingerprint (w ℓ) (Yℓ ℓ)) := rfl
        rw [hsketch]
        by_cases hle : l0Norm (Yℓ ℓ) ≤ s
        · have hdec := sparseDecode_self (N := N) (s := s) (m := m) (p := p) hNp hp5 (w ℓ)
            (isSignedUnitVec_levelRestrictedVec (⟨π, ξ, h, 0⟩ : L0Sample N m L) ℓ hX) hle
          rw [hdec]
          have hne0 : Yℓ ℓ ≠ 0 ↔ 1 ≤ l0Norm (Yℓ ℓ) := by
            rw [ne_eq, ← l0Norm_eq_zero_iff]; omega
          have hcard : (sampledCoords L h ℓ ∩ l0Support (signedPermutedVec π ξ X)).card =
              l0Norm (Yℓ ℓ) := by
            rw [← hsupp_eq ℓ]; rfl
          dsimp only
          refine decide_eq_decide.mpr ?_
          rw [hcard]
          exact ⟨fun h ↦ ⟨hne0.mp h, hle⟩, fun h ↦ hne0.mpr h.1⟩
        · have hgt : s < l0Norm (Yℓ ℓ) := Nat.lt_of_not_le hle
          have hdec := hnot ℓ hgt
          rw [hdec]
          have hcard : (sampledCoords L h ℓ ∩ l0Support (signedPermutedVec π ξ X)).card =
              l0Norm (Yℓ ℓ) := by
            rw [← hsupp_eq ℓ]; rfl
          rw [hcard]
          simp [Nat.not_le_of_lt hgt]
      have hfind_eq : l0QueryLevel N s m L p ω (l0SketchMap N s m L p ω X) =
          findBoolOption (fun ℓ : Fin (L + 1) ↦
            decide (1 ≤ (sampledCoords L h ℓ ∩ l0Support (signedPermutedVec π ξ X)).card ∧
              (sampledCoords L h ℓ ∩ l0Support (signedPermutedVec π ξ X)).card ≤ s)) := by
        unfold l0QueryLevel
        exact congrArg findBoolOption (funext hpred)
      dsimp only [l0Query, idealOracle]
      change (match l0QueryLevel N s m L p ω (l0SketchMap N s m L p ω X) with
          | none => none
          | some ℓ =>
              match sparseDecode N s m p (ω.fp ℓ) (l0SketchMap N s m L p ω X ℓ) with
              | none => none
              | some Y =>
                  if hne : (l0Support Y).Nonempty then
                    some (ω.perm.symm ((l0Support Y).min' hne))
                  else none) =
        match findBoolOption fun ℓ : Fin (L + 1) ↦
            decide (1 ≤ (sampledCoords L ω.hash ℓ ∩
              l0Support (signedPermutedVec ω.perm ω.sign X)).card ∧
              (sampledCoords L ω.hash ℓ ∩
                l0Support (signedPermutedVec ω.perm ω.sign X)).card ≤ s) with
        | none => none
        | some ℓ =>
            if hne : (sampledCoords L ω.hash ℓ ∩
                l0Support (signedPermutedVec ω.perm ω.sign X)).Nonempty then
              some (ω.perm.symm ((sampledCoords L ω.hash ℓ ∩
                l0Support (signedPermutedVec ω.perm ω.sign X)).min' hne))
            else none
      have hω_perm : ω.perm = π := rfl
      have hω_sign : ω.sign = ξ := rfl
      have hω_hash : ω.hash = h := rfl
      have hω_fp : ω.fp = w := rfl
      rw [hω_perm, hω_sign, hω_hash, hω_fp, hfind_eq]
      let cond : Fin (L + 1) → Bool := fun ℓ ↦
        decide (1 ≤ (sampledCoords L h ℓ ∩ l0Support (signedPermutedVec π ξ X)).card ∧
          (sampledCoords L h ℓ ∩ l0Support (signedPermutedVec π ξ X)).card ≤ s)
      by_cases hex : ∃ ℓ : Fin (L + 1), cond ℓ = true
      · obtain ⟨ℓ, hfind_some, hspec_true⟩ := findBoolOption_isSome_spec cond hex
        change (match findBoolOption cond with
            | none => none
            | some ℓ =>
                match sparseDecode N s m p (w ℓ) (l0SketchMap N s m L p ω X ℓ) with
                | none => none
                | some Y =>
                    if hne : (l0Support Y).Nonempty then
                      some (π.symm ((l0Support Y).min' hne))
                    else none) =
          match findBoolOption cond with
          | none => none
          | some ℓ =>
              if hne : (sampledCoords L h ℓ ∩
                  l0Support (signedPermutedVec π ξ X)).Nonempty then
                some (π.symm ((sampledCoords L h ℓ ∩
                  l0Support (signedPermutedVec π ξ X)).min' hne))
              else none
        rw [hfind_some]
        dsimp only
        have hspec := decide_eq_true_iff.mp hspec_true
        have hle : l0Norm (Yℓ ℓ) ≤ s := by
          rw [l0Norm_eq_card_l0Support, hsupp_eq ℓ]
          exact hspec.2
        have hdec := sparseDecode_self (N := N) (s := s) (m := m) (p := p) hNp hp5 (w ℓ)
          (isSignedUnitVec_levelRestrictedVec (⟨π, ξ, h, 0⟩ : L0Sample N m L) ℓ hX) hle
        have hsketch : l0SketchMap N s m L p ω X ℓ =
            (powerSumMap N s p (Yℓ ℓ), binaryFingerprint (w ℓ) (Yℓ ℓ)) := rfl
        have hsupp_ℓ :
            l0Support (levelRestrictedVec { perm := π, sign := ξ, hash := h, fp := 0 } ℓ X) =
              sampledCoords L h ℓ ∩ l0Support (signedPermutedVec π ξ X) := hsupp_eq ℓ
        rw [hsketch, hdec]
        simp only [hsupp_ℓ]
      · have hnone : findBoolOption cond = none := by
          unfold findBoolOption
          exact dite_eq_right hex
        change (match findBoolOption cond with
            | none => none
            | some ℓ =>
                match sparseDecode N s m p (w ℓ) (l0SketchMap N s m L p ω X ℓ) with
                | none => none
                | some Y =>
                    if hne : (l0Support Y).Nonempty then
                      some (π.symm ((l0Support Y).min' hne))
                    else none) =
          match findBoolOption cond with
          | none => none
          | some ℓ =>
              if hne : (sampledCoords L h ℓ ∩
                  l0Support (signedPermutedVec π ξ X)).Nonempty then
                some (π.symm ((sampledCoords L h ℓ ∩
                  l0Support (signedPermutedVec π ξ X)).min' hne))
              else none
        rw [hnone]
    let μw := PMF.uniformOfFintype (Fin (L + 1) → Fin N → Fin m → ZMod 2)
    have hF_le : ∀ ℓ : Fin (L + 1), (μw.toOuterMeasure (F ℓ)).toReal ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      intro ℓ
      by_cases hgt : s < l0Norm (Yℓ ℓ)
      · have hpi : μw = Cslib.Probability.PMF.pi (fun _ : Fin (L + 1) ↦
            PMF.uniformOfFintype (Fin N → Fin m → ZMod 2)) :=
          Cslib.Probability.PMF.pi_uniformOfFintype.symm
        have hmarg : μw.map (fun w ↦ w ℓ) = PMF.uniformOfFintype (Fin N → Fin m → ZMod 2) := by
          rw [hpi, Cslib.Probability.PMF.pi_map_eval]
        have hrew : μw.toOuterMeasure (F ℓ) =
            (PMF.uniformOfFintype (Fin N → Fin m → ZMod 2)).toOuterMeasure
              {wℓ | sparseDecode N s m p wℓ (powerSumMap N s p (Yℓ ℓ),
                binaryFingerprint wℓ (Yℓ ℓ)) ≠ none} := by
          rw [← hmarg, PMF.toOuterMeasure_map_apply]
          congr 1
          ext w
          simp [F, hgt]
        rw [hrew]
        exact toReal_toOuterMeasure_sparseDecode_ne_none_le hNp hp5
          (isSignedUnitVec_levelRestrictedVec (⟨π, ξ, h, 0⟩ : L0Sample N m L) ℓ hX) hgt
      · have hF_empty : F ℓ = ∅ := by
          ext w
          simp [F, hgt]
        rw [hF_empty]
        have h0 : μw.toOuterMeasure ∅ = 0 := by simp
        rw [h0, ENNReal.toReal_zero]
        positivity
    have hunion_enn : μw.toOuterMeasure (⋃ ℓ : Fin (L + 1), F ℓ) ≤
        ∑ ℓ : Fin (L + 1), μw.toOuterMeasure (F ℓ) := by
      rw [show (⋃ ℓ : Fin (L + 1), F ℓ) = ⋃ ℓ ∈ (Finset.univ : Finset (Fin (L + 1))), F ℓ by simp]
      exact MeasureTheory.measure_biUnion_finset_le Finset.univ F
    have hunion : (μw.toOuterMeasure (⋃ ℓ : Fin (L + 1), F ℓ)).toReal ≤
        ∑ ℓ : Fin (L + 1), (μw.toOuterMeasure (F ℓ)).toReal := by
      have hfin : ∑ ℓ : Fin (L + 1), μw.toOuterMeasure (F ℓ) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun ℓ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      have h1 := ENNReal.toReal_mono hfin hunion_enn
      rwa [ENNReal.toReal_sum (fun ℓ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at h1
    have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono μw (Set.inter_subset_left.trans hsub))
    have hsum_le : ∑ ℓ : Fin (L + 1), (μw.toOuterMeasure (F ℓ)).toReal ≤
        ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
      calc
        ∑ ℓ : Fin (L + 1), (μw.toOuterMeasure (F ℓ)).toReal ≤
            ∑ _ℓ : Fin (L + 1), (2 : ℝ) ^ (-(m : ℤ)) := Finset.sum_le_sum fun ℓ _ ↦ hF_le ℓ
        _ = ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by simp
    have hm_bound : ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ≤ δ / 2 := by
      have hm_ge : Real.logb 2 (2 * ((L : ℝ) + 1) / δ) ≤ (m : ℝ) := Nat.le_ceil _
      have hpow_ge : 2 * ((L : ℝ) + 1) / δ ≤ (2 : ℝ) ^ (m : ℝ) :=
        (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp hm_ge
      rw [Real.rpow_natCast] at hpow_ge
      have hdiv : (2 : ℝ) ^ (-(m : ℤ)) = ((2 : ℝ) ^ m)⁻¹ := by
        rw [zpow_neg, zpow_natCast]
      rw [hdiv]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hL_cast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; rfl
      rw [hL_cast, mul_inv_le_iff₀ hpow_pos]
      have h2 := (div_le_iff₀ hδ0).mp hpow_ge
      linarith
    exact hmono.trans (hunion.trans (hsum_le.trans hm_bound))
  have hcompl :
      ((PMF.uniformOfFintype
        (Equiv.Perm (Fin N) × (Fin N → Bool) × (Fin N → Fin (2 ^ L)))).toOuterMeasure
        Set.univᶜ).toReal = 0 := by
    simp
  have hbound := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (PMF.uniformOfFintype (Equiv.Perm (Fin N) × (Fin N → Bool) × (Fin N → Fin (2 ^ L))))
    (fun a ↦ (PMF.uniformOfFintype (Fin (L + 1) → Fin N → Fin m → ZMod 2)).map fun w ↦
      e.symm (a, w))
    Set.univ _ (by positivity) hfail
  rw [hcompl, zero_add] at hbound
  exact hbound

private lemma bool_xor_self (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

private noncomputable def coordSwapInvolution {N m L : ℕ} (X : Fin N → ℤ)
    (i₁ i₂ : Fin N) : Equiv.Perm (L0Sample N m L) where
  toFun ω :=
    { perm := ω.perm * Equiv.swap i₁ i₂
      sign := fun j ↦
        if j = i₁ then xor (ω.sign i₂) (decide (X i₁ ≠ X i₂))
        else if j = i₂ then xor (ω.sign i₁) (decide (X i₁ ≠ X i₂))
        else ω.sign j
      hash := ω.hash
      fp := ω.fp }
  invFun ω :=
    { perm := ω.perm * Equiv.swap i₁ i₂
      sign := fun j ↦
        if j = i₁ then xor (ω.sign i₂) (decide (X i₁ ≠ X i₂))
        else if j = i₂ then xor (ω.sign i₁) (decide (X i₁ ≠ X i₂))
        else ω.sign j
      hash := ω.hash
      fp := ω.fp }
  left_inv ω := by
    ext t
    · simp [mul_assoc]
    · dsimp only
      by_cases h12 : i₁ = i₂
      · rw [h12]
        by_cases h2 : t = i₂ <;> simp [h2]
      · by_cases h1 : t = i₁
        · simp only [h1, ↓reduceIte, Ne.symm h12, bool_xor_self]
        · by_cases h2 : t = i₂
          · simp only [↓reduceIte, h2, Ne.symm h12, bool_xor_self]
          · simp only [h1, h2, ↓reduceIte]
    · rfl
    · rfl
  right_inv ω := by
    ext t
    · simp [mul_assoc]
    · dsimp only
      by_cases h12 : i₁ = i₂
      · rw [h12]
        by_cases h2 : t = i₂ <;> simp [h2]
      · by_cases h1 : t = i₁
        · simp only [h1, ↓reduceIte, Ne.symm h12, bool_xor_self]
        · by_cases h2 : t = i₂
          · simp only [↓reduceIte, h2, Ne.symm h12, bool_xor_self]
          · simp only [h1, h2, ↓reduceIte]
    · rfl
    · rfl

private lemma signedPermutedVec_coordSwapInvolution {N m L : ℕ} {X : Fin N → ℤ}
    (hX : IsSignedUnitVec X) {i₁ i₂ : Fin N} (hi₁ : i₁ ∈ l0Support X) (hi₂ : i₂ ∈ l0Support X)
    (ω : L0Sample N m L) :
    signedPermutedVec (coordSwapInvolution (m := m) (L := L) X i₁ i₂ ω).perm
      (coordSwapInvolution (m := m) (L := L) X i₁ i₂ ω).sign X =
      signedPermutedVec ω.perm ω.sign X := by
  ext t
  dsimp only [signedPermutedVec, coordSwapInvolution, Equiv.coe_fn_mk]
  have hsymm : (ω.perm * Equiv.swap i₁ i₂).symm t = Equiv.swap i₁ i₂ (ω.perm.symm t) := by
    simp [Equiv.Perm.mul_def]
  rw [hsymm]
  set j₀ := ω.perm.symm t
  have hX1 : X i₁ = -1 ∨ X i₁ = 1 := by
    rcases hX i₁ with h | h | h
    · exact Or.inl h
    · exact absurd h (mem_l0Support_iff.mp hi₁)
    · exact Or.inr h
  have hX2 : X i₂ = -1 ∨ X i₂ = 1 := by
    rcases hX i₂ with h | h | h
    · exact Or.inl h
    · exact absurd h (mem_l0Support_iff.mp hi₂)
    · exact Or.inr h
  by_cases hj1 : j₀ = i₁
  · rw [hj1, Equiv.swap_apply_left]
    by_cases h12 : i₂ = i₁
    · simp [h12]
    · simp only [h12, ↓reduceIte]
      rcases hX1 with h1 | h1 <;> rcases hX2 with h2 | h2 <;>
        cases ω.sign i₁ <;> simp [h1, h2, signToInt]
  · by_cases hj2 : j₀ = i₂
    · rw [hj2, Equiv.swap_apply_right]
      simp only [↓reduceIte]
      rcases hX1 with h1 | h1 <;> rcases hX2 with h2 | h2 <;>
        cases ω.sign i₂ <;> simp [h1, h2, signToInt]
    · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      simp [hj1, hj2]

/-- Exact coordinate symmetry on the support: for every signed unit vector `X` and all
`i₁, i₂ ∈ supp(X)`, `Q(ω, S_ω(X))` outputs `some i₁` and `some i₂` with equal probability. -/
theorem toReal_toOuterMeasure_l0Query_eq_some_eq {N s m L p : ℕ} {X : Fin N → ℤ}
    (hX : IsSignedUnitVec X) {i₁ i₂ : Fin N} (hi₁ : i₁ ∈ l0Support X) (hi₂ : i₂ ∈ l0Support X) :
    ((PMF.uniformOfFintype (L0Sample N m L)).toOuterMeasure
      {ω | l0Query N s m L p ω (l0SketchMap N s m L p ω X) = some i₁}).toReal =
    ((PMF.uniformOfFintype (L0Sample N m L)).toOuterMeasure
      {ω | l0Query N s m L p ω (l0SketchMap N s m L p ω X) = some i₂}).toReal := by
  let Ψ := coordSwapInvolution (m := m) (L := L) X i₁ i₂
  have hvec_eq : ∀ ω ℓ, levelRestrictedVec (Ψ ω) ℓ X = levelRestrictedVec ω ℓ X := by
    intro ω ℓ
    ext t
    have hh : (coordSwapInvolution (m := m) (L := L) X i₁ i₂ ω).hash = ω.hash := rfl
    have hsp := signedPermutedVec_coordSwapInvolution hX hi₁ hi₂ ω
    dsimp only [Ψ]
    simp only [levelRestrictedVec, hh, hsp]
  have hsketch_eq : ∀ ω : L0Sample N m L,
      l0SketchMap N s m L p (Ψ ω) X = l0SketchMap N s m L p ω X := by
    intro ω
    ext ℓ
    · simp only [l0SketchMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hvec_eq ω ℓ]
    · have hfp : (Ψ ω).fp = ω.fp := rfl
      simp only [l0SketchMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hvec_eq ω ℓ, hfp]
  have hevent : Ψ ⁻¹' {ω | l0Query N s m L p ω (l0SketchMap N s m L p ω X) = some i₂} =
      {ω | l0Query N s m L p ω (l0SketchMap N s m L p ω X) = some i₁} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hsketch_eq ω]
    have hfp : (Ψ ω).fp = ω.fp := rfl
    have hql : l0QueryLevel N s m L p (Ψ ω) (l0SketchMap N s m L p ω X) =
        l0QueryLevel N s m L p ω (l0SketchMap N s m L p ω X) := by
      simp only [l0QueryLevel, hfp]
    dsimp only [l0Query]
    rw [hql, hfp]
    cases hql_val : l0QueryLevel N s m L p ω (l0SketchMap N s m L p ω X) with
    | none => simp
    | some ℓ =>
        dsimp only
        cases hdec : sparseDecode N s m p (ω.fp ℓ) (l0SketchMap N s m L p ω X ℓ) with
        | none => simp
        | some Y =>
            dsimp only
            by_cases hne : (l0Support Y).Nonempty
            · rw [dite_eq_left hne, dite_eq_left hne]
              simp only [Option.some.injEq]
              have hperm : (Ψ ω).perm.symm ((l0Support Y).min' hne) =
                  Equiv.swap i₁ i₂ (ω.perm.symm ((l0Support Y).min' hne)) := by
                simp [Ψ, coordSwapInvolution, Equiv.Perm.mul_def]
              rw [hperm, ← Equiv.eq_symm_apply (Equiv.swap i₁ i₂), Equiv.symm_swap,
                Equiv.swap_apply_right]
            · simp [dite_eq_right hne]
  have hmap_eq : (PMF.uniformOfFintype (L0Sample N m L)).map Ψ =
      PMF.uniformOfFintype (L0Sample N m L) :=
    PMF.uniformOfFintype_map_equiv Ψ
  calc
    ((PMF.uniformOfFintype (L0Sample N m L)).toOuterMeasure
        {ω | l0Query N s m L p ω (l0SketchMap N s m L p ω X) = some i₁}).toReal =
      ((PMF.uniformOfFintype (L0Sample N m L)).toOuterMeasure
        (Ψ ⁻¹' {ω | l0Query N s m L p ω (l0SketchMap N s m L p ω X) = some i₂})).toReal := by
          rw [hevent]
    _ = (((PMF.uniformOfFintype (L0Sample N m L)).map Ψ).toOuterMeasure
        {ω | l0Query N s m L p ω (l0SketchMap N s m L p ω X) = some i₂}).toReal := by
          rw [PMF.toOuterMeasure_map_apply]
    _ = ((PMF.uniformOfFintype (L0Sample N m L)).toOuterMeasure
        {ω | l0Query N s m L p ω (l0SketchMap N s m L p ω X) = some i₂}).toReal := by
          rw [hmap_eq]

end Analysis

section MainTheorem

/-- Cormode--Jowhari Theorem (zero-vector case): for `N ≥ 2`, `δ ∈ (0, 1)`, and any signed
unit vector `X` with `ℓ₀(X) = 0`, `l0SamplerScheme N δ` returns `none` with probability `1`. -/
theorem l0Sampler_zero {N : ℕ} (_hN : 2 ≤ N) {δ : ℝ} (_hδ0 : 0 < δ) (_hδ1 : δ < 1)
    {X : Fin N → ℤ} (hX0 : l0Norm X = 0) :
    let S := l0SamplerScheme N δ
    (S.μ.toOuterMeasure {ω | S.query ω (S.sketch ω X) = none}).toReal = 1 := by
  intro S
  have : Fact (Nat.Prime (l0Modulus N)) := ⟨l0Modulus_prime N⟩
  have hall : {ω | S.query ω (S.sketch ω X) = none} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact l0Query_l0SketchMap_of_l0Norm_eq_zero (le_l0Modulus N) (five_le_l0Modulus N) ω hX0
  rw [hall, pmf_toOuterMeasure_univ, ENNReal.toReal_one]

/-- Cormode--Jowhari Theorem (support-recovery probability): for `N ≥ 2`, `δ ∈ (0, 1)`, and any
nonzero signed unit vector `X`, `l0SamplerScheme N δ` outputs `some i` for some `i ∈ supp(X)`
with probability at least `1 - δ`. -/
theorem l0Sampler_support_prob_ge {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {X : Fin N → ℤ} (hX : IsSignedUnitVec X) (hXpos : 0 < l0Norm X) :
    let S := l0SamplerScheme N δ
    1 - δ ≤
      (S.μ.toOuterMeasure {ω | ∃ i ∈ l0Support X, S.query ω (S.sketch ω X) = some i}).toReal := by
  intro S
  have hideal := le_toReal_toOuterMeasure_idealOracle_ne_none (m := l0FingerprintBits N δ)
    hN hδ0 hδ1 hXpos
  have hagree := toReal_toOuterMeasure_l0Query_ne_idealOracle_le hN hδ0 hδ1 hX
  let E_supp : Set S.Ω := {ω | ∃ i ∈ l0Support X, S.query ω (S.sketch ω X) = some i}
  let E_ideal : Set S.Ω := {ω | idealOracle (l0Sparsity δ) ω X ≠ none}
  let E_diff : Set S.Ω := {ω | S.query ω (S.sketch ω X) ≠ idealOracle (l0Sparsity δ) ω X}
  change 1 - δ / 2 ≤ (S.μ.toOuterMeasure E_ideal).toReal at hideal
  change (S.μ.toOuterMeasure E_diff).toReal ≤ δ / 2 at hagree
  have hsub : E_ideal ⊆ E_supp ∪ E_diff := by
    intro ω hω
    by_cases heq : S.query ω (S.sketch ω X) = idealOracle (l0Sparsity δ) ω X
    · left
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hω
      refine ⟨i, mem_l0Support_of_idealOracle_eq_some ω X hi, heq.trans hi⟩
    · right
      exact heq
  have hunion_enn :
      S.μ.toOuterMeasure E_ideal ≤ S.μ.toOuterMeasure E_supp + S.μ.toOuterMeasure E_diff := by
    calc
      S.μ.toOuterMeasure E_ideal ≤ S.μ.toOuterMeasure (E_supp ∪ E_diff) :=
        PMF.toOuterMeasure_mono S.μ (Set.inter_subset_left.trans hsub)
      _ ≤ S.μ.toOuterMeasure E_supp + S.μ.toOuterMeasure E_diff :=
        MeasureTheory.measure_union_le E_supp E_diff
  have hunion := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
      Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) hunion_enn
  rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hunion
  linarith

/-- Cormode--Jowhari Theorem (exact conditional uniformity on `supp(X)`): for every `i ∈ supp(X)`,
`Pr[Q(ω, S_ω(X)) = some i] = Pr[Q(ω, S_ω(X)) ∈ some (supp(X))] / ℓ₀(X)`. -/
theorem l0Sampler_coord_prob_eq {N : ℕ} {δ : ℝ} {X : Fin N → ℤ} (hX : IsSignedUnitVec X)
    {i : Fin N} (hi : i ∈ l0Support X) :
    let S := l0SamplerScheme N δ
    (S.μ.toOuterMeasure {ω | S.query ω (S.sketch ω X) = some i}).toReal =
      (S.μ.toOuterMeasure {ω | ∃ j ∈ l0Support X, S.query ω (S.sketch ω X) = some j}).toReal /
        (l0Norm X : ℝ) := by
  classical
  intro S
  have hsymm : ∀ j ∈ l0Support X,
      (S.μ.toOuterMeasure {ω | S.query ω (S.sketch ω X) = some j}).toReal =
        (S.μ.toOuterMeasure {ω | S.query ω (S.sketch ω X) = some i}).toReal := fun j hj ↦
    toReal_toOuterMeasure_l0Query_eq_some_eq hX hj hi
  have hsum_enn :
      S.μ.toOuterMeasure {ω | ∃ j ∈ l0Support X, S.query ω (S.sketch ω X) = some j} =
        ∑ j ∈ l0Support X, S.μ.toOuterMeasure {ω | S.query ω (S.sketch ω X) = some j} := by
    simp only [PMF.toOuterMeasure_apply, tsum_fintype, Set.indicator_apply, Set.mem_ofPred_eq]
    trans ∑ ω : S.Ω, ∑ j ∈ l0Support X,
        (if S.query ω (S.sketch ω X) = some j then S.μ ω else 0)
    · refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hex : ∃ j ∈ l0Support X, S.query ω (S.sketch ω X) = some j
      · obtain ⟨j₀, hj₀, hq₀⟩ := hex
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨j₀, hj₀, hq₀⟩ hnot]
        symm
        refine (Finset.sum_eq_single_of_mem j₀ hj₀ fun j _ hne ↦ ?_).trans ?_
        · exact ite_eq_right_iff.mpr fun hq ↦ absurd (Option.some.inj (hq.symm.trans hq₀)) hne
        · exact ite_eq_left_iff.mpr fun hne ↦ absurd hq₀ hne
      · rw [ite_eq_right_iff.mpr fun hnot ↦ absurd hnot hex]
        symm
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        exact ite_eq_right_iff.mpr fun hq ↦ absurd ⟨j, hj, hq⟩ hex
    · exact Finset.sum_comm
  have hsum_real :
      (S.μ.toOuterMeasure {ω | ∃ j ∈ l0Support X, S.query ω (S.sketch ω X) = some j}).toReal =
        ∑ j ∈ l0Support X,
          (S.μ.toOuterMeasure {ω | S.query ω (S.sketch ω X) = some j}).toReal := by
    rw [hsum_enn, ENNReal.toReal_sum (fun j _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  rw [Finset.sum_congr rfl hsymm, Finset.sum_const, nsmul_eq_mul] at hsum_real
  have hl0_pos : (0 : ℝ) < (l0Norm X : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  change _ = _ / (l0Norm X : ℝ)
  rw [hsum_real, ← l0Norm_eq_card_l0Support, mul_div_cancel_left₀ _ hl0_pos.ne']

/-- Cormode--Jowhari Theorem (per-coordinate lower bound): for `N ≥ 2`, `δ ∈ (0, 1)`, and every
`i ∈ supp(X)`, `Pr[Q(ω, S_ω(X)) = some i] ≥ (1 - δ) / ℓ₀(X)`. -/
theorem l0Sampler_coord_prob_ge {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {X : Fin N → ℤ} (hX : IsSignedUnitVec X) {i : Fin N} (hi : i ∈ l0Support X) :
    let S := l0SamplerScheme N δ
    (1 - δ) / (l0Norm X : ℝ) ≤
      (S.μ.toOuterMeasure {ω | S.query ω (S.sketch ω X) = some i}).toReal := by
  intro S
  have hpos : 0 < l0Norm X := Finset.card_pos.mpr ⟨i, hi⟩
  have hsupp := l0Sampler_support_prob_ge hN hδ0 hδ1 hX hpos
  rw [l0Sampler_coord_prob_eq hX hi]
  exact div_le_div_of_nonneg_right hsupp (Nat.cast_nonneg _)

/-- Cormode--Jowhari Theorem (coupling characterization): for `N ≥ 2`, `δ ∈ (0, 1)`, and any
nonzero signed unit vector `X`, there exists a coupling `π : PMF (Option (Fin N) × l0Support X)`
whose first marginal is the law of `Q(ω, S_ω(X))`, whose second marginal is the uniform
distribution on `supp(X)`, and satisfying `Pr[(A, U) ~ π, A = some U] ≥ 1 - δ`. -/
theorem l0Sampler_exists_coupling {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {X : Fin N → ℤ} (hX : IsSignedUnitVec X) (hXpos : 0 < l0Norm X) :
    let S := l0SamplerScheme N δ
    have : Nonempty (l0Support X) := ⟨⟨(Finset.card_pos.mp hXpos).choose,
      (Finset.card_pos.mp hXpos).choose_spec⟩⟩
    ∃ π : PMF (Option (Fin N) × l0Support X),
      π.map Prod.fst = S.μ.map (fun ω ↦ S.query ω (S.sketch ω X)) ∧
      π.map Prod.snd = PMF.uniformOfFintype (l0Support X) ∧
      1 - δ ≤ (π.toOuterMeasure {p | p.fst = some p.snd.val}).toReal := by
  classical
  intro S _hne
  let uSupp := PMF.uniformOfFintype (l0Support X)
  let out : S.Ω → Option (Fin N) := fun ω ↦ S.query ω (S.sketch ω X)
  let pickU : S.Ω → l0Support X → l0Support X := fun ω v ↦
    match out ω with
    | some i => if hi : i ∈ l0Support X then ⟨i, hi⟩ else v
    | none => v
  let π : PMF (Option (Fin N) × l0Support X) :=
    S.μ.bind fun ω ↦ uSupp.map fun v ↦ (out ω, pickU ω v)
  refine ⟨π, ?_, ?_, ?_⟩
  · have hfst : π.map Prod.fst = S.μ.bind fun ω ↦ uSupp.map (Function.const _ (out ω)) := by
      simp only [π, PMF.map_bind, PMF.map_comp, Function.comp_def]
      rfl
    rw [hfst]
    simp_rw [PMF.map_const]
    rfl
  · have hbind_snd : π.map Prod.snd = S.μ.bind fun ω ↦ uSupp.map (pickU ω) := by
      simp only [π, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [hbind_snd]
    ext i
    rw [PMF.bind_apply, tsum_fintype]
    have hinner : ∀ ω : S.Ω, (uSupp.map (pickU ω)) i =
        (if out ω = some i.val then 1 else 0) +
          (if ¬ ∃ j ∈ l0Support X, out ω = some j then uSupp i else 0) := by
      intro ω
      cases hq : out ω with
      | none =>
          have hpick : pickU ω = id := by
            funext v
            simp [pickU, hq]
          rw [hpick, PMF.map_id]
          simp
      | some a =>
          by_cases ha : a ∈ l0Support X
          · have hpick : pickU ω = Function.const _ ⟨a, ha⟩ := by
              funext v
              dsimp only [pickU, Function.const]
              rw [hq]
              dsimp only
              rw [dite_eq_left ha]
            rw [hpick, PMF.map_const, PMF.pure_apply]
            have hex : ∃ j ∈ l0Support X, some a = some j := ⟨a, ha, rfl⟩
            by_cases hai : i = ⟨a, ha⟩
            · simp only [hai, ↓reduceIte, hex, not_true_eq_false, add_zero]
            · have hne : some a ≠ some i.val := fun h ↦ hai (Subtype.ext (Option.some.inj h).symm)
              simp only [hai, hne, ↓reduceIte, hex, not_true_eq_false, add_zero]
          · have hpick : pickU ω = id := by
              funext v
              dsimp only [pickU, id]
              rw [hq]
              dsimp only
              rw [dite_eq_right ha]
            rw [hpick, PMF.map_id]
            have hnot : ¬ ∃ j ∈ l0Support X, some a = some j := by
              rintro ⟨j, hj, hja⟩
              exact ha (Option.some.inj hja ▸ hj)
            have hne : some a ≠ some i.val := fun h ↦ ha (Option.some.inj h ▸ i.prop)
            simp only [hne, hnot, not_false_eq_true, ↓reduceIte, zero_add]
    have hsum_split :
        ∑ ω : S.Ω, S.μ ω * (uSupp.map (pickU ω)) i =
          S.μ.toOuterMeasure {ω | out ω = some i.val} +
            S.μ.toOuterMeasure ({ω | ∃ j ∈ l0Support X, out ω = some j}ᶜ) * uSupp i := by
      simp_rw [hinner, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [PMF.toOuterMeasure_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases h : out ω = some i.val
        · simp [h]
        · simp [h]
      · rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases h : ∃ j ∈ l0Support X, out ω = some j
        · simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq, h, ↓reduceIte,
            not_true_eq_false, mul_zero, zero_mul]
        · simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq, h, ↓reduceIte,
            not_false_eq_true]
    rw [hsum_split]
    have hne_top_lhs :
        S.μ.toOuterMeasure {ω | out ω = some i.val} +
          S.μ.toOuterMeasure ({ω | ∃ j ∈ l0Support X, out ω = some j}ᶜ) * uSupp i ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
          ENNReal.mul_ne_top (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (uSupp.apply_ne_top i)⟩
    have hne_top_rhs : uSupp i ≠ ⊤ := uSupp.apply_ne_top i
    refine (ENNReal.toReal_eq_toReal_iff' hne_top_lhs hne_top_rhs).mp ?_
    rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (ENNReal.mul_ne_top (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (uSupp.apply_ne_top i)),
      ENNReal.toReal_mul]
    have hcoord := l0Sampler_coord_prob_eq (δ := δ) hX i.prop
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl S.μ
      {ω | ∃ j ∈ l0Support X, out ω = some j}
    have hu_val : (uSupp i).toReal = ((l0Norm X : ℝ))⁻¹ := by
      simp only [uSupp, PMF.uniformOfFintype_apply, Fintype.card_coe, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ← l0Norm_eq_card_l0Support]
    dsimp only [out]
    rw [hcoord, hu_val]
    have hcomp_eq : (S.μ.toOuterMeasure ({ω | ∃ j ∈ l0Support X, out ω = some j}ᶜ)).toReal =
        1 - (S.μ.toOuterMeasure {ω | ∃ j ∈ l0Support X, out ω = some j}).toReal := by
      linarith
    rw [hcomp_eq]
    have hl0_ne : (l0Norm X : ℝ) ≠ 0 := by exact_mod_cast hXpos.ne'
    field_simp [hl0_ne]
    ring
  · have hsupp := l0Sampler_support_prob_ge hN hδ0 hδ1 hX hXpos
    have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul S.μ
      (fun ω ↦ uSupp.map fun v ↦ (out ω, pickU ω v))
      {ω | ∃ j ∈ l0Support X, out ω = some j}
      {p | p.fst = some p.snd.val}
      (s₁ := 1 - δ) (s₂ := 1) zero_le_one hsupp (fun ω _ hω ↦ ?_)
    · simpa only [mul_one] using hbind
    · obtain ⟨j, hj, hq⟩ := hω
      have hall : (fun v ↦ (out ω, pickU ω v)) ⁻¹' {p | p.fst = some p.snd.val} = Set.univ := by
        ext v
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        dsimp only [pickU]
        rw [hq]
        dsimp only
        rw [dite_eq_left hj]
      rw [PMF.toOuterMeasure_map_apply, hall, pmf_toOuterMeasure_univ, ENNReal.toReal_one]

/-- Cormode--Jowhari Theorem (total-variation bound): for `N ≥ 2`, `δ ∈ (0, 1)`, and any nonzero
signed unit vector `X`, every event `E ⊆ Option (Fin N)` satisfies
`|Pr[Q(ω, S_ω(X)) ∈ E] - Pr_{U ~ Unif(supp(X))}[some U ∈ E]| ≤ δ`. -/
theorem l0Sampler_tv_le {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {X : Fin N → ℤ} (hX : IsSignedUnitVec X) (hXpos : 0 < l0Norm X)
    (E : Set (Option (Fin N))) :
    let S := l0SamplerScheme N δ
    have : Nonempty (l0Support X) := ⟨⟨(Finset.card_pos.mp hXpos).choose,
      (Finset.card_pos.mp hXpos).choose_spec⟩⟩
    |((S.μ.map fun ω ↦ S.query ω (S.sketch ω X)).toOuterMeasure E).toReal -
      (((PMF.uniformOfFintype (l0Support X)).map fun u ↦ some u.val).toOuterMeasure E).toReal| ≤
      δ := by
  classical
  intro S _hne
  obtain ⟨π, hfst, hsnd, hmatch⟩ := l0Sampler_exists_coupling hN hδ0 hδ1 hX hXpos
  let E_diff : Set (Option (Fin N) × l0Support X) := {p | p.fst ≠ some p.snd.val}
  have hcompl :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl π {p | p.fst = some p.snd.val}
  have hdiff_le : (π.toOuterMeasure E_diff).toReal ≤ δ := by
    have heq : E_diff = ({p : Option (Fin N) × l0Support X | p.fst = some p.snd.val})ᶜ := by
      ext p; simp [E_diff]
    rw [heq]
    linarith
  have hfst_E : ((S.μ.map fun ω ↦ S.query ω (S.sketch ω X)).toOuterMeasure E).toReal =
      (π.toOuterMeasure {p | p.fst ∈ E}).toReal := by
    rw [← hfst, PMF.toOuterMeasure_map_apply]; rfl
  have hsnd_E :
      (((PMF.uniformOfFintype (l0Support X)).map fun u ↦ some u.val).toOuterMeasure E).toReal =
        (π.toOuterMeasure {p | some p.snd.val ∈ E}).toReal := by
    rw [← hsnd, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]; rfl
  rw [hfst_E, hsnd_E, abs_le]
  have h1 : {p : Option (Fin N) × l0Support X | p.fst ∈ E} ⊆
      {p | some p.snd.val ∈ E} ∪ E_diff := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    by_cases h : p.fst = some p.snd.val
    · left; simp only [Set.mem_ofPred_eq]; rw [← h]; exact hp
    · right; exact h
  have h2 : {p : Option (Fin N) × l0Support X | some p.snd.val ∈ E} ⊆
      {p | p.fst ∈ E} ∪ E_diff := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    by_cases h : p.fst = some p.snd.val
    · left; simp only [Set.mem_ofPred_eq]; rw [h]; exact hp
    · right; exact h
  have hle1 : (π.toOuterMeasure {p | p.fst ∈ E}).toReal ≤
      (π.toOuterMeasure {p | some p.snd.val ∈ E}).toReal + (π.toOuterMeasure E_diff).toReal := by
    have he := MeasureTheory.measure_union_le (μ := π.toOuterMeasure)
      {p | some p.snd.val ∈ E} E_diff
    have hm := PMF.toOuterMeasure_mono π (Set.inter_subset_left.trans h1)
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
        Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) (hm.trans he)
    rwa [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at ht
  have hle2 : (π.toOuterMeasure {p | some p.snd.val ∈ E}).toReal ≤
      (π.toOuterMeasure {p | p.fst ∈ E}).toReal + (π.toOuterMeasure E_diff).toReal := by
    have he := MeasureTheory.measure_union_le (μ := π.toOuterMeasure)
      {p | p.fst ∈ E} E_diff
    have hm := PMF.toOuterMeasure_mono π (Set.inter_subset_left.trans h2)
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
        Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) (hm.trans he)
    rwa [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at ht
  constructor <;> linarith

/- Non-vacuity check on `N = 2`, `δ = 1 / 2`, `X = ![1, 0]`. -/
example :
    let X : Fin 2 → ℤ := ![1, 0]
    let S := l0SamplerScheme 2 (1 / 2)
    0 < l0Norm X ∧
      IsSignedUnitVec X ∧
      (l0BitBudget 2 (1 / 2) : ℝ) ≤ 1095 * (Real.logb 2 2) ^ 2 * Real.logb 2 (2 / (1 / 2)) ∧
      ((S.μ.map fun ω ↦ S.query ω (S.sketch ω X)).toOuterMeasure {some 0}).toReal ≥
        1 - (1 / 2 : ℝ) := by
  have hX : IsSignedUnitVec ![1, 0] := by
    intro j; fin_cases j <;> simp
  have hpos : 0 < l0Norm ![1, 0] := by
    refine Finset.card_pos.mpr ⟨0, ?_⟩
    simp
  have hbit := l0BitBudget_le (N := 2) (δ := (1 / 2 : ℝ)) le_rfl (by norm_num) (by norm_num)
  have hcoord := l0Sampler_coord_prob_ge (N := 2) (δ := (1 / 2 : ℝ)) le_rfl (by norm_num)
    (by norm_num) hX (i := 0) (by simp)
  have hnorm1 : l0Norm (![1, 0] : Fin 2 → ℤ) = 1 := by
    have : l0Support (![1, 0] : Fin 2 → ℤ) = {0} := by
      ext j; fin_cases j <;> simp
    rw [l0Norm_eq_card_l0Support, this, Finset.card_singleton]
  refine ⟨hpos, hX, hbit, ?_⟩
  rw [PMF.toOuterMeasure_map_apply]
  have hpre : (fun ω ↦ (l0SamplerScheme 2 (1 / 2)).query ω
      ((l0SamplerScheme 2 (1 / 2)).sketch ω ![1, 0])) ⁻¹' {some 0} =
      {ω | (l0SamplerScheme 2 (1 / 2)).query ω
        ((l0SamplerScheme 2 (1 / 2)).sketch ω ![1, 0]) = some 0} := by
    ext ω; simp
  rw [hpre]
  simpa [hnorm1] using hcoord

end MainTheorem

end PaperLib.Computability
