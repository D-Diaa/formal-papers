/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.InformationTheory.Coding.NetworkCoding.Channel
public import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Error-Correction and Error-Detection Distances for Generalized Network Codes

This module (`PaperLib.InformationTheory.Coding.NetworkCoding.Distance`) develops minimum-weight
and bounded-weight decoding, pairwise error-correction and error-detection distances, minimum
distances, and comparison theorems over generalized network channels:

1. **Extended-natural halving**: `PaperLib.InformationTheory.floorHalf` and
   `PaperLib.InformationTheory.ceilHalf` on `ℕ∞`, with `@[simp]` evaluation lemmas on `ℕ` and `⊤`
   and monotonicity (`floorHalf_mono`, `ceilHalf_mono`).
2. **Minimum-weight and bounded-weight decoders**: `PaperLib.InformationTheory.IsMinWeightSolution`,
   `PaperLib.InformationTheory.minWeightDecode`,
   `PaperLib.InformationTheory.AreDecodingBallsDisjoint`,
   `PaperLib.InformationTheory.boundedWeightDecode`,
   `PaperLib.InformationTheory.IsCorrectableError`,
   `PaperLib.InformationTheory.IsDetectableError`, `PaperLib.InformationTheory.CanCorrectErrors`,
   and `PaperLib.InformationTheory.CanDetectErrors`.
3. **Pairwise distances**: `PaperLib.InformationTheory.errorCorrectionDist` ($D_0$) and
   `PaperLib.InformationTheory.errorDetectionDist` ($D_1$) in `ℕ∞` with infimum characterizations,
   finite attainment, symmetry of `errorCorrectionDist`, and zero-distance identities on codewords.
4. **Minimum distances**: `PaperLib.InformationTheory.errorCorrectionMinDist` ($d_0^{\min}$) and
   `PaperLib.InformationTheory.errorDetectionMinDist` ($d_1^{\min}$), positivity
   `1 ≤ d_0^{\min}` and `1 ≤ d_1^{\min}`, and `canCorrectErrors_iff_le_errorCorrectionMinDist`.
5. **Comparison theorems**: equality $D_0 = D_1$ and $d_0^{\min} = d_1^{\min}$ for error-linear
   channels, and general bounds `floorHalf_add_one_le_errorDetectionDist` and
   `floorHalf_add_one_le_errorDetectionMinDist`.

## Main declarations

- `PaperLib.InformationTheory.floorHalf`, `PaperLib.InformationTheory.ceilHalf`,
  `PaperLib.InformationTheory.floorHalf_mono`, `PaperLib.InformationTheory.ceilHalf_mono`:
  extended-natural halving operations and monotonicity.
- `PaperLib.InformationTheory.IsMinWeightSolution`, `PaperLib.InformationTheory.minWeightDecode`,
  `PaperLib.InformationTheory.minWeightDecode_eq_some_iff`,
  `PaperLib.InformationTheory.AreDecodingBallsDisjoint`,
  `PaperLib.InformationTheory.areDecodingBallsDisjoint_zero`,
  `PaperLib.InformationTheory.boundedWeightDecode`,
  `PaperLib.InformationTheory.boundedWeightDecode_eq_some_of_mem`,
  `PaperLib.InformationTheory.boundedWeightDecode_eq_none_iff`,
  `PaperLib.InformationTheory.IsCorrectableError`, `PaperLib.InformationTheory.IsDetectableError`,
  `PaperLib.InformationTheory.CanCorrectErrors`, `PaperLib.InformationTheory.CanDetectErrors`:
  decoders and error-control predicates.
- `PaperLib.InformationTheory.errorCorrectionDist`,
  `PaperLib.InformationTheory.errorCorrectionDist_le`,
  `PaperLib.InformationTheory.le_errorCorrectionDist_iff`,
  `PaperLib.InformationTheory.exists_of_errorCorrectionDist_eq_natCast`,
  `PaperLib.InformationTheory.errorCorrectionDist_comm`,
  `PaperLib.InformationTheory.errorCorrectionDist_self`,
  `PaperLib.InformationTheory.errorCorrectionDist_eq_zero_iff`: pairwise error-correction distance.
- `PaperLib.InformationTheory.errorDetectionDist`,
  `PaperLib.InformationTheory.errorDetectionDist_le`,
  `PaperLib.InformationTheory.le_errorDetectionDist_iff`,
  `PaperLib.InformationTheory.exists_of_errorDetectionDist_eq_natCast`,
  `PaperLib.InformationTheory.errorDetectionDist_self`,
  `PaperLib.InformationTheory.errorDetectionDist_eq_zero_iff`: pairwise error-detection distance.
- `PaperLib.InformationTheory.errorCorrectionMinDist`,
  `PaperLib.InformationTheory.errorDetectionMinDist`,
  `PaperLib.InformationTheory.one_le_errorCorrectionMinDist`,
  `PaperLib.InformationTheory.one_le_errorDetectionMinDist`,
  `PaperLib.InformationTheory.canCorrectErrors_iff_le_errorCorrectionMinDist`: minimum distances and
  error-correction characterization.
- `PaperLib.InformationTheory.errorCorrectionDist_eq_errorDetectionDist_of_isErrorLinear`,
  `PaperLib.InformationTheory.errorCorrectionDist_eq_errorDetectionDist_of_isAddErrorLinear`,
  `PaperLib.InformationTheory.errorCorrectionMinDist_eq_errorDetectionMinDist_of_isErrorLinear`,
  `PaperLib.InformationTheory.errorCorrectionMinDist_eq_errorDetectionMinDist_of_isAddErrorLinear`,
  `PaperLib.InformationTheory.floorHalf_add_one_le_errorDetectionDist`,
  `PaperLib.InformationTheory.floorHalf_add_one_le_errorDetectionMinDist`: main distance comparison
  theorems.
-/

public section

namespace PaperLib.InformationTheory

section Halving

/-- Floor half $\lfloor d / 2 \rfloor$ on extended natural numbers `ℕ∞`, sending `⊤` to `⊤`. -/
@[expose]
def floorHalf (d : ℕ∞) : ℕ∞ :=
  WithTop.map (· / 2) d

/-- Ceiling half $\lceil d / 2 \rceil$ on extended natural numbers `ℕ∞`, sending `⊤` to `⊤`. -/
@[expose]
def ceilHalf (d : ℕ∞) : ℕ∞ :=
  WithTop.map (fun n => (n + 1) / 2) d

/-- Evaluating `floorHalf` on a natural number cast to `ℕ∞`. -/
@[simp]
lemma floorHalf_natCast (n : ℕ) : floorHalf (n : ℕ∞) = ((n / 2 : ℕ) : ℕ∞) :=
  rfl

/-- `floorHalf` fixes `⊤`. -/
@[simp]
lemma floorHalf_top : floorHalf ⊤ = ⊤ :=
  rfl

/-- Evaluating `ceilHalf` on a natural number cast to `ℕ∞`. -/
@[simp]
lemma ceilHalf_natCast (n : ℕ) : ceilHalf (n : ℕ∞) = (((n + 1) / 2 : ℕ) : ℕ∞) :=
  rfl

/-- `ceilHalf` fixes `⊤`. -/
@[simp]
lemma ceilHalf_top : ceilHalf ⊤ = ⊤ :=
  rfl

private lemma withTop_map_mono_of {f : ℕ → ℕ} (hf : Monotone f) : Monotone (WithTop.map f) := by
  intro a b hab
  cases a with
  | top =>
    obtain rfl : b = ⊤ := top_le_iff.mp hab
    simp
  | coe a =>
    cases b with
    | top => simp
    | coe b => exact WithTop.coe_le_coe.mpr (hf (WithTop.coe_le_coe.mp hab))

/-- `floorHalf` is monotone on `ℕ∞`. -/
@[simp]
lemma floorHalf_mono : Monotone floorHalf :=
  withTop_map_mono_of fun _ _ hab => Nat.div_le_div_right hab

/-- `ceilHalf` is monotone on `ℕ∞`. -/
@[simp]
lemma ceilHalf_mono : Monotone ceilHalf :=
  withTop_map_mono_of fun _ _ hab => Nat.div_le_div_right (Nat.add_le_add_right hab 1)

end Halving

section Decoders

variable {C E Y : Type*}

/-- A pair `(x, z)` is a **minimum-weight solution** for received output `y` in code `G` if
`x ∈ G.code`, `G.channel.transfer x z = y`, and `z` achieves the minimum channel error weight among
all pairs `(x', z')` with `x' ∈ G.code` and `G.channel.transfer x' z' = y`. -/
def IsMinWeightSolution (G : GeneralizedNetworkCode C E Y) (y : Y) (x : C) (z : E) : Prop :=
  x ∈ G.code ∧ G.channel.transfer x z = y ∧
    ∀ x' ∈ G.code, ∀ z' : E, G.channel.transfer x' z' = y →
      G.channel.weight z ≤ G.channel.weight z'

/-- Minimum-weight decoder for `G`: returns `some x` if `x` is the unique codeword appearing in a
minimum-weight solution for `y`, and `none` otherwise. -/
noncomputable def minWeightDecode (G : GeneralizedNetworkCode C E Y) (y : Y) : Option C := by
  classical
  exact if h : ∃ x, (∃ z, IsMinWeightSolution G y x z) ∧
      ∀ x' z', IsMinWeightSolution G y x' z' → x' = x then
    some h.choose
  else
    none

/-- `minWeightDecode G y = some x` if and only if `x` has a minimum-weight solution for `y` and
every minimum-weight solution for `y` has codeword `x`. -/
lemma minWeightDecode_eq_some_iff (G : GeneralizedNetworkCode C E Y) (y : Y) (x : C) :
    minWeightDecode G y = some x ↔
      (∃ z, IsMinWeightSolution G y x z) ∧
        ∀ x' z', IsMinWeightSolution G y x' z' → x' = x := by
  classical
  rw [minWeightDecode]
  split_ifs with h
  · constructor
    · intro hsome
      have hch : h.choose = x := Option.some.inj hsome
      rw [← hch]
      exact h.choose_spec
    · intro hx
      obtain ⟨z', hz'⟩ := h.choose_spec.1
      rw [hx.2 h.choose z' hz']
  · constructor
    · intro hnone
      exact absurd hnone (by simp)
    · intro hx
      exact absurd ⟨x, hx⟩ h

/-- Minimum-weight decoding recovers every codeword `x ∈ G.code` under zero error. -/
lemma minWeightDecode_transfer_zeroError (G : GeneralizedNetworkCode C E Y) {x : C}
    (hx : x ∈ G.code) :
    minWeightDecode G (G.channel.transfer x G.channel.zeroError) = some x := by
  rw [minWeightDecode_eq_some_iff]
  refine ⟨⟨G.channel.zeroError, hx, rfl, fun _ _ _ _ => by simp⟩, fun x' z' hx' => ?_⟩
  have hle : G.channel.weight z' ≤ G.channel.weight G.channel.zeroError :=
    hx'.2.2 x hx G.channel.zeroError rfl
  simp only [weight_zeroError, Nat.le_zero] at hle
  have hz' : z' = G.channel.zeroError := (G.channel.weight_eq_zero_iff z').mp hle
  exact (transfer_zeroError_inj G hx'.1 hx).mp (hz' ▸ hx'.2.1)

/-- Predicate stating that the radius-`c` decoding balls centered at codewords of `G` are pairwise
disjoint. -/
def AreDecodingBallsDisjoint (G : GeneralizedNetworkCode C E Y) (c : ℕ) : Prop :=
  G.code.PairwiseDisjoint (fun x => decodingBall G.channel x c)

/-- Radius-`0` decoding balls of any generalized network code are pairwise disjoint. -/
@[simp]
lemma areDecodingBallsDisjoint_zero (G : GeneralizedNetworkCode C E Y) :
    AreDecodingBallsDisjoint G 0 :=
  pairwiseDisjoint_decodingBall_zero G

/-- Bounded-weight decoder of radius `c` for `G`: returns `some x` if `x ∈ G.code` is the unique
codeword whose radius-`c` decoding ball contains `y`, and `none` otherwise. -/
noncomputable def boundedWeightDecode (G : GeneralizedNetworkCode C E Y) (c : ℕ) (y : Y) :
    Option C := by
  classical
  exact if h : ∃ x ∈ G.code, y ∈ decodingBall G.channel x c ∧
      ∀ x' ∈ G.code, y ∈ decodingBall G.channel x' c → x' = x then
    some h.choose
  else
    none

/-- Characterization of `boundedWeightDecode G c y = some x`. -/
lemma boundedWeightDecode_eq_some_iff (G : GeneralizedNetworkCode C E Y) (c : ℕ) (y : Y)
    (x : C) :
    boundedWeightDecode G c y = some x ↔
      x ∈ G.code ∧ y ∈ decodingBall G.channel x c ∧
        ∀ x' ∈ G.code, y ∈ decodingBall G.channel x' c → x' = x := by
  classical
  rw [boundedWeightDecode]
  split_ifs with h
  · constructor
    · intro hsome
      have hch : h.choose = x := Option.some.inj hsome
      rw [← hch]
      exact h.choose_spec
    · intro hx
      rw [hx.2.2 h.choose h.choose_spec.1 h.choose_spec.2.1]
  · constructor
    · intro hnone
      exact absurd hnone (by simp)
    · intro hx
      exact absurd ⟨x, hx⟩ h

/-- When radius-`c` decoding balls of `G` are pairwise disjoint, `boundedWeightDecode G c` decodes
every element of `decodingBall G.channel x c` to `some x` for `x ∈ G.code`. -/
lemma boundedWeightDecode_eq_some_of_mem (G : GeneralizedNetworkCode C E Y) {c : ℕ}
    (hdisj : AreDecodingBallsDisjoint G c) {x : C} (hx : x ∈ G.code) {y : Y}
    (hy : y ∈ decodingBall G.channel x c) :
    boundedWeightDecode G c y = some x := by
  rw [boundedWeightDecode_eq_some_iff]
  refine ⟨hx, hy, fun x' hx' hy' => ?_⟩
  by_contra hne
  exact (Set.disjoint_left.mp (hdisj hx' hx hne) hy') hy

/-- Characterization of when `boundedWeightDecode G c y` returns `none`. -/
lemma boundedWeightDecode_eq_none_iff (G : GeneralizedNetworkCode C E Y) (c : ℕ) (y : Y) :
    boundedWeightDecode G c y = none ↔
      ¬ ∃ x ∈ G.code, y ∈ decodingBall G.channel x c ∧
        ∀ x' ∈ G.code, y ∈ decodingBall G.channel x' c → x' = x := by
  rw [Option.eq_none_iff_forall_ne_some]
  simp [boundedWeightDecode_eq_some_iff]

/-- An error pattern `z : E` is **correctable** by `G` if minimum-weight decoding recovers every
codeword `x ∈ G.code` from `G.channel.transfer x z`. -/
def IsCorrectableError (G : GeneralizedNetworkCode C E Y) (z : E) : Prop :=
  ∀ x ∈ G.code, minWeightDecode G (G.channel.transfer x z) = some x

/-- An error pattern `z : E` is **detectable** by `G` if `z ≠ G.channel.zeroError` and for all
codewords `x, x' ∈ G.code`, `G.channel.transfer x z ≠ G.channel.transfer x' G.channel.zeroError`. -/
def IsDetectableError (G : GeneralizedNetworkCode C E Y) (z : E) : Prop :=
  z ≠ G.channel.zeroError ∧
    ∀ x ∈ G.code, ∀ x' ∈ G.code,
      G.channel.transfer x z ≠ G.channel.transfer x' G.channel.zeroError

/-- A generalized network code `G` can **correct `t` errors** if every error pattern of weight at
most `t` is correctable by `G`. -/
def CanCorrectErrors (G : GeneralizedNetworkCode C E Y) (t : ℕ) : Prop :=
  ∀ z : E, G.channel.weight z ≤ t → IsCorrectableError G z

/-- A code can correct `t` errors if and only if its radius-`t` decoding balls are pairwise
disjoint. -/
lemma canCorrectErrors_iff_areDecodingBallsDisjoint (G : GeneralizedNetworkCode C E Y)
    (t : ℕ) :
    CanCorrectErrors G t ↔ AreDecodingBallsDisjoint G t := by
  classical
  constructor
  · intro hcan x₁ hx₁ x₂ hx₂ hne
    change Disjoint (decodingBall G.channel x₁ t) (decodingBall G.channel x₂ t)
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨z₁, hz₁, rfl⟩ := (mem_decodingBall_iff G.channel x₁ t y).mp hy₁
    obtain ⟨z₂, hz₂, hy₂_eq⟩ :=
      (mem_decodingBall_iff G.channel x₂ t (G.channel.transfer x₁ z₁)).mp hy₂
    have h1 : minWeightDecode G (G.channel.transfer x₁ z₁) = some x₁ := hcan z₁ hz₁ x₁ hx₁
    have h2 : minWeightDecode G (G.channel.transfer x₁ z₁) = some x₂ := by
      rw [← hy₂_eq]
      exact hcan z₂ hz₂ x₂ hx₂
    exact hne (Option.some.inj (h1.symm.trans h2))
  · intro hdisj z hz x hx
    rw [minWeightDecode_eq_some_iff]
    have hex : ∃ m : ℕ, ∃ z₀ : E,
        G.channel.weight z₀ = m ∧ G.channel.transfer x z₀ = G.channel.transfer x z :=
      ⟨G.channel.weight z, z, rfl, rfl⟩
    obtain ⟨z₀, hz₀_w, hz₀_tr⟩ := Nat.find_spec hex
    have hm_le : Nat.find hex ≤ G.channel.weight z := Nat.find_min' hex ⟨z, rfl, rfl⟩
    have hz₀_le : G.channel.weight z₀ ≤ t := hz₀_w ▸ hm_le.trans hz
    have hmem₁ : G.channel.transfer x z ∈ decodingBall G.channel x t :=
      hz₀_tr ▸ transfer_mem_decodingBall G.channel x z₀ hz₀_le
    have hmin : IsMinWeightSolution G (G.channel.transfer x z) x z₀ := by
      refine ⟨hx, hz₀_tr, fun x' hx' z' hz' => ?_⟩
      by_cases hx_eq : x' = x
      · subst hx_eq
        rw [hz₀_w]
        exact Nat.find_min' hex ⟨z', rfl, hz'⟩
      · by_contra! hlt
        have hz'_le : G.channel.weight z' ≤ t := Nat.le_of_lt (hlt.trans_le hz₀_le)
        exact (Set.disjoint_left.mp (hdisj hx hx' (Ne.symm hx_eq)) hmem₁)
          (hz' ▸ transfer_mem_decodingBall G.channel x' z' hz'_le)
    refine ⟨⟨z₀, hmin⟩, fun x' z' hx' => ?_⟩
    by_contra hx_ne
    have hw_le : G.channel.weight z' ≤ G.channel.weight z₀ := hx'.2.2 x hx z₀ hz₀_tr
    exact (Set.disjoint_left.mp (hdisj hx hx'.1 (Ne.symm hx_ne)) hmem₁)
      (hx'.2.1 ▸ transfer_mem_decodingBall G.channel x' z' (hw_le.trans hz₀_le))

/-- A generalized network code `G` can **detect `t` errors** if every nonzero error pattern of
weight at most `t` is detectable by `G`. -/
def CanDetectErrors (G : GeneralizedNetworkCode C E Y) (t : ℕ) : Prop :=
  ∀ z : E, 0 < G.channel.weight z → G.channel.weight z ≤ t → IsDetectableError G z

end Decoders

section PairwiseDistance

variable {C E Y : Type*}

/-- Pairwise **error-correction distance** $D_0(x_1, x_2)$ in `ℕ∞`, defined as the infimum of
`c₁ + c₂` over natural numbers `c₁, c₂` with `|c₁ - c₂| ≤ 1` whose decoding balls
`decodingBall ch x₁ c₁` and `decodingBall ch x₂ c₂` intersect. -/
noncomputable def errorCorrectionDist (ch : GeneralizedNetworkChannel C E Y) (x₁ x₂ : C) : ℕ∞ :=
  ⨅ (c₁ : ℕ) (c₂ : ℕ) (_ : Int.natAbs ((c₁ : ℤ) - (c₂ : ℤ)) ≤ 1)
    (_ : ¬ Disjoint (decodingBall ch x₁ c₁) (decodingBall ch x₂ c₂)), ((c₁ + c₂ : ℕ) : ℕ∞)

/-- Definitional unfolding of `errorCorrectionDist`. -/
lemma errorCorrectionDist_def (ch : GeneralizedNetworkChannel C E Y) (x₁ x₂ : C) :
    errorCorrectionDist ch x₁ x₂ =
      ⨅ (c₁ : ℕ) (c₂ : ℕ) (_ : Int.natAbs ((c₁ : ℤ) - (c₂ : ℤ)) ≤ 1)
        (_ : ¬ Disjoint (decodingBall ch x₁ c₁) (decodingBall ch x₂ c₂)),
        ((c₁ + c₂ : ℕ) : ℕ∞) := by
  rfl

/-- Upper bound on `errorCorrectionDist ch x₁ x₂` from intersecting decoding balls of radii
`c₁, c₂` differing by at most `1`. -/
lemma errorCorrectionDist_le {ch : GeneralizedNetworkChannel C E Y} {x₁ x₂ : C} {c₁ c₂ : ℕ}
    (hdiff : Int.natAbs ((c₁ : ℤ) - (c₂ : ℤ)) ≤ 1)
    (hnd : ¬ Disjoint (decodingBall ch x₁ c₁) (decodingBall ch x₂ c₂)) :
    errorCorrectionDist ch x₁ x₂ ≤ ((c₁ + c₂ : ℕ) : ℕ∞) :=
  iInf_le_of_le c₁ <| iInf_le_of_le c₂ <| iInf_le_of_le hdiff <| iInf_le _ hnd

/-- Lower-bound characterization of `d ≤ errorCorrectionDist ch x₁ x₂`. -/
lemma le_errorCorrectionDist_iff {ch : GeneralizedNetworkChannel C E Y} {x₁ x₂ : C} {d : ℕ∞} :
    d ≤ errorCorrectionDist ch x₁ x₂ ↔
      ∀ c₁ c₂ : ℕ, Int.natAbs ((c₁ : ℤ) - (c₂ : ℤ)) ≤ 1 →
        ¬ Disjoint (decodingBall ch x₁ c₁) (decodingBall ch x₂ c₂) →
        d ≤ ((c₁ + c₂ : ℕ) : ℕ∞) := by
  simp only [errorCorrectionDist_def, le_iInf_iff]

/-- If `errorCorrectionDist ch x₁ x₂ = (n : ℕ∞)`, then `n` is attained as `c₁ + c₂` for some
intersecting decoding balls with `|c₁ - c₂| ≤ 1`. -/
lemma exists_of_errorCorrectionDist_eq_natCast {ch : GeneralizedNetworkChannel C E Y}
    {x₁ x₂ : C} {n : ℕ} (h : errorCorrectionDist ch x₁ x₂ = (n : ℕ∞)) :
    ∃ c₁ c₂ : ℕ, Int.natAbs ((c₁ : ℤ) - (c₂ : ℤ)) ≤ 1 ∧ c₁ + c₂ = n ∧
      ¬ Disjoint (decodingBall ch x₁ c₁) (decodingBall ch x₂ c₂) := by
  by_contra hne
  push Not at hne
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ errorCorrectionDist ch x₁ x₂ := by
    rw [le_errorCorrectionDist_iff]
    intro c₁ c₂ hdiff hnd
    have hge_nat : n ≤ c₁ + c₂ := Nat.cast_le.mp (h ▸ errorCorrectionDist_le hdiff hnd)
    have hne_nat : c₁ + c₂ ≠ n := fun heq => hnd (hne c₁ c₂ hdiff heq)
    exact Nat.cast_le.mpr (by omega)
  have hlt : n + 1 ≤ n := Nat.cast_le.mp (h ▸ hle)
  omega

private lemma errorCorrectionDist_le_comm (ch : GeneralizedNetworkChannel C E Y) (x₁ x₂ : C) :
    errorCorrectionDist ch x₁ x₂ ≤ errorCorrectionDist ch x₂ x₁ := by
  rw [le_errorCorrectionDist_iff]
  intro c₁ c₂ hdiff hnd
  have hdiff' : Int.natAbs ((c₂ : ℤ) - (c₁ : ℤ)) ≤ 1 := by omega
  have hnd' : ¬ Disjoint (decodingBall ch x₁ c₂) (decodingBall ch x₂ c₁) := by
    rwa [disjoint_comm]
  simpa [Nat.add_comm] using errorCorrectionDist_le hdiff' hnd'

/-- `errorCorrectionDist` is symmetric in its two inputs `x₁` and `x₂`. -/
lemma errorCorrectionDist_comm (ch : GeneralizedNetworkChannel C E Y) (x₁ x₂ : C) :
    errorCorrectionDist ch x₁ x₂ = errorCorrectionDist ch x₂ x₁ :=
  le_antisymm (errorCorrectionDist_le_comm ch x₁ x₂) (errorCorrectionDist_le_comm ch x₂ x₁)

/-- The error-correction distance from any input `x` to itself is `0`. -/
@[simp]
lemma errorCorrectionDist_self (ch : GeneralizedNetworkChannel C E Y) (x : C) :
    errorCorrectionDist ch x x = 0 := by
  have hnd : ¬ Disjoint (decodingBall ch x 0) (decodingBall ch x 0) :=
    Set.not_disjoint_iff_nonempty_inter.mpr (by simp)
  simpa using errorCorrectionDist_le (c₁ := 0) (c₂ := 0) (by simp) hnd

/-- On codewords of `G`, `errorCorrectionDist G.channel x₁ x₂ = 0` if and only if `x₁ = x₂`. -/
lemma errorCorrectionDist_eq_zero_iff (G : GeneralizedNetworkCode C E Y) {x₁ x₂ : C}
    (hx₁ : x₁ ∈ G.code) (hx₂ : x₂ ∈ G.code) :
    errorCorrectionDist G.channel x₁ x₂ = 0 ↔ x₁ = x₂ := by
  constructor
  · intro h
    obtain ⟨c₁, c₂, _, hadd, hnd⟩ := exists_of_errorCorrectionDist_eq_natCast (n := 0) h
    obtain ⟨rfl, rfl⟩ : c₁ = 0 ∧ c₂ = 0 := by omega
    by_contra hne
    exact hnd (pairwiseDisjoint_decodingBall_zero G hx₁ hx₂ hne)
  · rintro rfl
    exact errorCorrectionDist_self G.channel x₁

/-- Passing to `Multiplicative E` preserves `errorCorrectionDist`. -/
@[simp]
lemma errorCorrectionDist_toMultiplicative (ch : GeneralizedNetworkChannel C E Y) (x₁ x₂ : C) :
    errorCorrectionDist ch.toMultiplicative x₁ x₂ = errorCorrectionDist ch x₁ x₂ := by
  simp only [errorCorrectionDist_def, decodingBall_toMultiplicative]

/-- Pairwise **error-detection distance** $D_1(x_1, x_2)$ in `ℕ∞`, defined as the infimum of `c`
over natural numbers `c` for which `decodingBall ch x₁ 0` and `decodingBall ch x₂ c` intersect. -/
noncomputable def errorDetectionDist (ch : GeneralizedNetworkChannel C E Y) (x₁ x₂ : C) : ℕ∞ :=
  ⨅ (c : ℕ) (_ : ¬ Disjoint (decodingBall ch x₁ 0) (decodingBall ch x₂ c)), (c : ℕ∞)

/-- Definitional unfolding of `errorDetectionDist`. -/
lemma errorDetectionDist_def (ch : GeneralizedNetworkChannel C E Y) (x₁ x₂ : C) :
    errorDetectionDist ch x₁ x₂ =
      ⨅ (c : ℕ) (_ : ¬ Disjoint (decodingBall ch x₁ 0) (decodingBall ch x₂ c)), (c : ℕ∞) := by
  rfl

/-- Upper bound on `errorDetectionDist ch x₁ x₂` from any radius `c` whose decoding ball around
`x₂` intersects `decodingBall ch x₁ 0`. -/
lemma errorDetectionDist_le {ch : GeneralizedNetworkChannel C E Y} {x₁ x₂ : C} {c : ℕ}
    (hnd : ¬ Disjoint (decodingBall ch x₁ 0) (decodingBall ch x₂ c)) :
    errorDetectionDist ch x₁ x₂ ≤ (c : ℕ∞) :=
  iInf_le_of_le c <| iInf_le _ hnd

/-- Lower-bound characterization of `d ≤ errorDetectionDist ch x₁ x₂`. -/
lemma le_errorDetectionDist_iff {ch : GeneralizedNetworkChannel C E Y} {x₁ x₂ : C} {d : ℕ∞} :
    d ≤ errorDetectionDist ch x₁ x₂ ↔
      ∀ c : ℕ, ¬ Disjoint (decodingBall ch x₁ 0) (decodingBall ch x₂ c) → d ≤ (c : ℕ∞) := by
  simp only [errorDetectionDist_def, le_iInf_iff]

/-- If `errorDetectionDist ch x₁ x₂ = (n : ℕ∞)`, then `n` is attained by a radius `c = n` whose
decoding ball around `x₂` intersects `decodingBall ch x₁ 0`. -/
lemma exists_of_errorDetectionDist_eq_natCast {ch : GeneralizedNetworkChannel C E Y}
    {x₁ x₂ : C} {n : ℕ} (h : errorDetectionDist ch x₁ x₂ = (n : ℕ∞)) :
    ∃ c : ℕ, c = n ∧ ¬ Disjoint (decodingBall ch x₁ 0) (decodingBall ch x₂ c) := by
  by_contra hne
  push Not at hne
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ errorDetectionDist ch x₁ x₂ := by
    rw [le_errorDetectionDist_iff]
    intro c hnd
    have hge_nat : n ≤ c := Nat.cast_le.mp (h ▸ errorDetectionDist_le hnd)
    have hne_nat : c ≠ n := fun heq => hnd (hne c heq)
    exact Nat.cast_le.mpr (by omega)
  have hlt : n + 1 ≤ n := Nat.cast_le.mp (h ▸ hle)
  omega

/-- The error-detection distance from any input `x` to itself is `0`. -/
@[simp]
lemma errorDetectionDist_self (ch : GeneralizedNetworkChannel C E Y) (x : C) :
    errorDetectionDist ch x x = 0 := by
  have hnd : ¬ Disjoint (decodingBall ch x 0) (decodingBall ch x 0) :=
    Set.not_disjoint_iff_nonempty_inter.mpr (by simp)
  simpa using errorDetectionDist_le (c := 0) hnd

/-- On codewords of `G`, `errorDetectionDist G.channel x₁ x₂ = 0` if and only if `x₁ = x₂`. -/
lemma errorDetectionDist_eq_zero_iff (G : GeneralizedNetworkCode C E Y) {x₁ x₂ : C}
    (hx₁ : x₁ ∈ G.code) (hx₂ : x₂ ∈ G.code) :
    errorDetectionDist G.channel x₁ x₂ = 0 ↔ x₁ = x₂ := by
  constructor
  · intro h
    obtain ⟨c, rfl, hnd⟩ := exists_of_errorDetectionDist_eq_natCast (n := 0) h
    by_contra hne
    exact hnd (pairwiseDisjoint_decodingBall_zero G hx₁ hx₂ hne)
  · rintro rfl
    exact errorDetectionDist_self G.channel x₁

/-- Passing to `Multiplicative E` preserves `errorDetectionDist`. -/
@[simp]
lemma errorDetectionDist_toMultiplicative (ch : GeneralizedNetworkChannel C E Y) (x₁ x₂ : C) :
    errorDetectionDist ch.toMultiplicative x₁ x₂ = errorDetectionDist ch x₁ x₂ := by
  simp only [errorDetectionDist_def, decodingBall_toMultiplicative]

end PairwiseDistance

section MinDistance

variable {C E Y : Type*}

/-- Minimum **error-correction distance** $d_0^{\min}(G)$ of a generalized network code `G` in
`ℕ∞`. -/
noncomputable def errorCorrectionMinDist (G : GeneralizedNetworkCode C E Y) : ℕ∞ :=
  ⨅ (x₁ : C) (_ : x₁ ∈ G.code) (x₂ : C) (_ : x₂ ∈ G.code) (_ : x₁ ≠ x₂),
    errorCorrectionDist G.channel x₁ x₂

/-- Definitional unfolding of `errorCorrectionMinDist`. -/
lemma errorCorrectionMinDist_def (G : GeneralizedNetworkCode C E Y) :
    errorCorrectionMinDist G =
      ⨅ (x₁ : C) (_ : x₁ ∈ G.code) (x₂ : C) (_ : x₂ ∈ G.code) (_ : x₁ ≠ x₂),
        errorCorrectionDist G.channel x₁ x₂ := by
  rfl

/-- `errorCorrectionMinDist G` is at most `errorCorrectionDist G.channel x₁ x₂` for any distinct
codewords `x₁, x₂ ∈ G.code`. -/
lemma errorCorrectionMinDist_le (G : GeneralizedNetworkCode C E Y) {x₁ x₂ : C}
    (hx₁ : x₁ ∈ G.code) (hx₂ : x₂ ∈ G.code) (hne : x₁ ≠ x₂) :
    errorCorrectionMinDist G ≤ errorCorrectionDist G.channel x₁ x₂ :=
  iInf_le_of_le x₁ <| iInf_le_of_le hx₁ <| iInf_le_of_le x₂ <| iInf_le_of_le hx₂ <|
    iInf_le _ hne

/-- Lower-bound characterization of `d ≤ errorCorrectionMinDist G`. -/
lemma le_errorCorrectionMinDist_iff (G : GeneralizedNetworkCode C E Y) {d : ℕ∞} :
    d ≤ errorCorrectionMinDist G ↔
      ∀ x₁ ∈ G.code, ∀ x₂ ∈ G.code, x₁ ≠ x₂ → d ≤ errorCorrectionDist G.channel x₁ x₂ := by
  simp only [errorCorrectionMinDist_def, le_iInf_iff]

/-- Every generalized network code has minimum error-correction distance at least `1`. -/
lemma one_le_errorCorrectionMinDist (G : GeneralizedNetworkCode C E Y) :
    1 ≤ errorCorrectionMinDist G := by
  rw [le_errorCorrectionMinDist_iff]
  intro x₁ hx₁ x₂ hx₂ hne
  rw [le_errorCorrectionDist_iff]
  intro c₁ c₂ _ hnd
  have hsum_ne : c₁ + c₂ ≠ 0 := by
    intro hsum
    obtain ⟨rfl, rfl⟩ : c₁ = 0 ∧ c₂ = 0 := by omega
    exact hnd (pairwiseDisjoint_decodingBall_zero G hx₁ hx₂ hne)
  exact Nat.cast_le.mpr (Nat.pos_of_ne_zero hsum_ne)

/-- Minimum **error-detection distance** $d_1^{\min}(G)$ of a generalized network code `G` in `ℕ∞`.
-/
noncomputable def errorDetectionMinDist (G : GeneralizedNetworkCode C E Y) : ℕ∞ :=
  ⨅ (x₁ : C) (_ : x₁ ∈ G.code) (x₂ : C) (_ : x₂ ∈ G.code) (_ : x₁ ≠ x₂),
    errorDetectionDist G.channel x₁ x₂

/-- Definitional unfolding of `errorDetectionMinDist`. -/
lemma errorDetectionMinDist_def (G : GeneralizedNetworkCode C E Y) :
    errorDetectionMinDist G =
      ⨅ (x₁ : C) (_ : x₁ ∈ G.code) (x₂ : C) (_ : x₂ ∈ G.code) (_ : x₁ ≠ x₂),
        errorDetectionDist G.channel x₁ x₂ := by
  rfl

/-- `errorDetectionMinDist G` is at most `errorDetectionDist G.channel x₁ x₂` for any distinct
codewords `x₁, x₂ ∈ G.code`. -/
lemma errorDetectionMinDist_le (G : GeneralizedNetworkCode C E Y) {x₁ x₂ : C}
    (hx₁ : x₁ ∈ G.code) (hx₂ : x₂ ∈ G.code) (hne : x₁ ≠ x₂) :
    errorDetectionMinDist G ≤ errorDetectionDist G.channel x₁ x₂ :=
  iInf_le_of_le x₁ <| iInf_le_of_le hx₁ <| iInf_le_of_le x₂ <| iInf_le_of_le hx₂ <|
    iInf_le _ hne

/-- Lower-bound characterization of `d ≤ errorDetectionMinDist G`. -/
lemma le_errorDetectionMinDist_iff (G : GeneralizedNetworkCode C E Y) {d : ℕ∞} :
    d ≤ errorDetectionMinDist G ↔
      ∀ x₁ ∈ G.code, ∀ x₂ ∈ G.code, x₁ ≠ x₂ → d ≤ errorDetectionDist G.channel x₁ x₂ := by
  simp only [errorDetectionMinDist_def, le_iInf_iff]

/-- Every generalized network code has minimum error-detection distance at least `1`. -/
lemma one_le_errorDetectionMinDist (G : GeneralizedNetworkCode C E Y) :
    1 ≤ errorDetectionMinDist G := by
  rw [le_errorDetectionMinDist_iff]
  intro x₁ hx₁ x₂ hx₂ hne
  rw [le_errorDetectionDist_iff]
  intro c hnd
  have hc_ne : c ≠ 0 := by
    rintro rfl
    exact hnd (pairwiseDisjoint_decodingBall_zero G hx₁ hx₂ hne)
  exact Nat.cast_le.mpr (Nat.pos_of_ne_zero hc_ne)

/-- Pairwise disjointness of radius-`t` decoding balls is equivalent to
`2 * t + 1 ≤ errorCorrectionMinDist G`. -/
lemma areDecodingBallsDisjoint_iff_le_errorCorrectionMinDist
    (G : GeneralizedNetworkCode C E Y) (t : ℕ) :
    AreDecodingBallsDisjoint G t ↔ ((2 * t + 1 : ℕ) : ℕ∞) ≤ errorCorrectionMinDist G := by
  constructor
  · intro hdisj
    rw [le_errorCorrectionMinDist_iff]
    intro x₁ hx₁ x₂ hx₂ hne
    rw [le_errorCorrectionDist_iff]
    intro c₁ c₂ hdiff hnd
    have hgt : t < c₁ ∨ t < c₂ := by
      by_contra! hle
      exact hnd ((hdisj hx₁ hx₂ hne).mono
        (decodingBall_mono G.channel x₁ hle.1) (decodingBall_mono G.channel x₂ hle.2))
    have hsum : 2 * t + 1 ≤ c₁ + c₂ := by
      rcases hgt with hc₁ | hc₂ <;> omega
    exact Nat.cast_le.mpr hsum
  · intro hle x₁ hx₁ x₂ hx₂ hne
    by_contra hnd
    have hdist : errorCorrectionDist G.channel x₁ x₂ ≤ ((t + t : ℕ) : ℕ∞) :=
      errorCorrectionDist_le (c₁ := t) (c₂ := t) (by simp) hnd
    have hnat : 2 * t + 1 ≤ t + t :=
      Nat.cast_le.mp (hle.trans ((errorCorrectionMinDist_le G hx₁ hx₂ hne).trans hdist))
    omega

/-- A generalized network code `G` can correct `t` errors if and only if
`2 * t + 1 ≤ errorCorrectionMinDist G`. -/
theorem canCorrectErrors_iff_le_errorCorrectionMinDist (G : GeneralizedNetworkCode C E Y)
    (t : ℕ) :
    CanCorrectErrors G t ↔ ((2 * t + 1 : ℕ) : ℕ∞) ≤ errorCorrectionMinDist G :=
  (canCorrectErrors_iff_areDecodingBallsDisjoint G t).trans
    (areDecodingBallsDisjoint_iff_le_errorCorrectionMinDist G t)

end MinDistance

section MainTheorems

variable {C E Y : Type*}

/-- For any multiplicatively error-linear channel, the pairwise error-correction distance and
error-detection distance coincide for all pairs of inputs `x₁, x₂`. -/
theorem errorCorrectionDist_eq_errorDetectionDist_of_isErrorLinear
    {C E Y : Type*} [Group E] [AddCommGroup Y]
    {ch : GeneralizedNetworkChannel C E Y} (hch : IsErrorLinear ch) (x₁ x₂ : C) :
    errorCorrectionDist ch x₁ x₂ = errorDetectionDist ch x₁ x₂ := by
  obtain ⟨hzero, ⟨f, h, hhom, htransfer⟩, hmul, hinv, hsplit⟩ := (isErrorLinear_iff ch).mp hch
  refine le_antisymm ?_ ?_
  · rw [le_errorDetectionDist_iff]
    intro c hnd
    obtain ⟨y, hy₁, hy₂⟩ := Set.not_disjoint_iff.mp hnd
    rw [decodingBall_zero, Set.mem_singleton_iff] at hy₁
    obtain ⟨z, hz, hy₂_eq⟩ := (mem_decodingBall_iff ch x₂ c y).mp hy₂
    have hf_eq : f x₁ = f x₂ + h z := by
      calc
        f x₁ = ch.transfer x₁ ch.zeroError := by
          rw [htransfer, hzero, IsErrorLinear.hom_one hhom, add_zero]
        _ = y := hy₁.symm
        _ = ch.transfer x₂ z := hy₂_eq.symm
        _ = f x₂ + h z := htransfer x₂ z
    let c₁ : ℕ := ch.weight z / 2
    let c₂ : ℕ := (ch.weight z + 1) / 2
    have hsum : c₁ + c₂ = ch.weight z := by omega
    have hdiff : Int.natAbs ((c₁ : ℤ) - (c₂ : ℤ)) ≤ 1 := by omega
    obtain ⟨z₁, z₂, hz₁, hz₂, hmul_eq⟩ := hsplit z c₁ c₂ hsum
    have htr_eq : ch.transfer x₁ z₁⁻¹ = ch.transfer x₂ z₂ := by
      rw [htransfer, htransfer, IsErrorLinear.hom_inv hhom z₁, hf_eq, ← hmul_eq, hhom]
      abel
    have hnd' : ¬ Disjoint (decodingBall ch x₁ c₁) (decodingBall ch x₂ c₂) :=
      Set.not_disjoint_iff.mpr ⟨ch.transfer x₁ z₁⁻¹,
        transfer_mem_decodingBall ch x₁ z₁⁻¹ (by rw [hinv, hz₁]),
        htr_eq ▸ transfer_mem_decodingBall ch x₂ z₂ (by rw [hz₂])⟩
    exact (errorCorrectionDist_le hdiff hnd').trans (Nat.cast_le.mpr (hsum ▸ hz))
  · rw [le_errorCorrectionDist_iff]
    intro c₁ c₂ _ hnd
    obtain ⟨y, hy₁, hy₂⟩ := Set.not_disjoint_iff.mp hnd
    obtain ⟨z₁, hz₁, hy₁_eq⟩ := (mem_decodingBall_iff ch x₁ c₁ y).mp hy₁
    obtain ⟨z₂, hz₂, hy₂_eq⟩ := (mem_decodingBall_iff ch x₂ c₂ y).mp hy₂
    have hf_eq : f x₁ + h z₁ = f x₂ + h z₂ := by
      rw [← htransfer x₁ z₁, ← htransfer x₂ z₂, hy₁_eq, hy₂_eq]
    have hw_le : ch.weight (z₁⁻¹ * z₂) ≤ c₁ + c₂ :=
      (hmul z₁⁻¹ z₂).trans (by rw [hinv]; exact Nat.add_le_add hz₁ hz₂)
    have htr_eq : ch.transfer x₂ (z₁⁻¹ * z₂) = ch.transfer x₁ ch.zeroError := by
      rw [htransfer, hhom, IsErrorLinear.hom_inv hhom z₁, htransfer, hzero,
        IsErrorLinear.hom_one hhom, add_zero]
      calc
        f x₂ + (-h z₁ + h z₂) = (f x₂ + h z₂) + -h z₁ := by abel
        _ = (f x₁ + h z₁) + -h z₁ := by rw [hf_eq]
        _ = f x₁ := by abel
    have hnd' : ¬ Disjoint (decodingBall ch x₁ 0) (decodingBall ch x₂ (c₁ + c₂)) :=
      Set.not_disjoint_iff.mpr ⟨ch.transfer x₁ ch.zeroError,
        transfer_zeroError_mem_decodingBall ch x₁ 0,
        htr_eq ▸ transfer_mem_decodingBall ch x₂ (z₁⁻¹ * z₂) hw_le⟩
    exact errorDetectionDist_le hnd'

/-- For any additively error-linear channel, the pairwise error-correction distance and
error-detection distance coincide for all pairs of inputs `x₁, x₂`. -/
theorem errorCorrectionDist_eq_errorDetectionDist_of_isAddErrorLinear
    {C E Y : Type*} [AddGroup E] [AddCommGroup Y]
    {ch : GeneralizedNetworkChannel C E Y} (hch : IsAddErrorLinear ch) (x₁ x₂ : C) :
    errorCorrectionDist ch x₁ x₂ = errorDetectionDist ch x₁ x₂ := by
  rw [← errorCorrectionDist_toMultiplicative, ← errorDetectionDist_toMultiplicative]
  exact errorCorrectionDist_eq_errorDetectionDist_of_isErrorLinear hch.toMultiplicative x₁ x₂

/-- For any $K$-linear network channel, the pairwise error-correction distance and error-detection
distance coincide for all pairs of inputs `x₁, x₂`. -/
theorem errorCorrectionDist_eq_errorDetectionDist_of_isLinearChannel
    {K : Type*} [Field K] {V E Y : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E] [AddCommGroup Y] [Module K Y]
    {ch : GeneralizedNetworkChannel V E Y} (hch : IsLinearChannel K ch) (x₁ x₂ : V) :
    errorCorrectionDist ch x₁ x₂ = errorDetectionDist ch x₁ x₂ :=
  errorCorrectionDist_eq_errorDetectionDist_of_isAddErrorLinear hch.toAddErrorLinear x₁ x₂

/-- For any code over a multiplicatively error-linear channel, the minimum error-correction distance
equals the minimum error-detection distance. -/
theorem errorCorrectionMinDist_eq_errorDetectionMinDist_of_isErrorLinear
    {C E Y : Type*} [Group E] [AddCommGroup Y]
    (G : GeneralizedNetworkCode C E Y) (hch : IsErrorLinear G.channel) :
    errorCorrectionMinDist G = errorDetectionMinDist G := by
  simp only [errorCorrectionMinDist_def, errorDetectionMinDist_def,
    errorCorrectionDist_eq_errorDetectionDist_of_isErrorLinear hch]

/-- For any code over an additively error-linear channel, the minimum error-correction distance
equals the minimum error-detection distance. -/
theorem errorCorrectionMinDist_eq_errorDetectionMinDist_of_isAddErrorLinear
    {C E Y : Type*} [AddGroup E] [AddCommGroup Y]
    (G : GeneralizedNetworkCode C E Y) (hch : IsAddErrorLinear G.channel) :
    errorCorrectionMinDist G = errorDetectionMinDist G := by
  simp only [errorCorrectionMinDist_def, errorDetectionMinDist_def,
    errorCorrectionDist_eq_errorDetectionDist_of_isAddErrorLinear hch]

/-- For any code over a $K$-linear network channel, the minimum error-correction distance equals the
minimum error-detection distance. -/
theorem errorCorrectionMinDist_eq_errorDetectionMinDist_of_isLinearChannel
    {K : Type*} [Field K] {V E Y : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E] [AddCommGroup Y] [Module K Y]
    (G : GeneralizedNetworkCode V E Y) (hch : IsLinearChannel K G.channel) :
    errorCorrectionMinDist G = errorDetectionMinDist G :=
  errorCorrectionMinDist_eq_errorDetectionMinDist_of_isAddErrorLinear G hch.toAddErrorLinear

/-- For any distinct codewords `x₁, x₂ ∈ G.code` of a generalized network code `G`,
`floorHalf (errorCorrectionDist G.channel x₁ x₂) + 1 ≤ errorDetectionDist G.channel x₁ x₂`. -/
theorem floorHalf_add_one_le_errorDetectionDist (G : GeneralizedNetworkCode C E Y)
    {x₁ x₂ : C} (hx₁ : x₁ ∈ G.code) (hx₂ : x₂ ∈ G.code) (hne : x₁ ≠ x₂) :
    floorHalf (errorCorrectionDist G.channel x₁ x₂) + 1 ≤
      errorDetectionDist G.channel x₁ x₂ := by
  rw [le_errorDetectionDist_iff]
  intro c hnd
  have hc_ne : c ≠ 0 := by
    rintro rfl
    exact hnd (pairwiseDisjoint_decodingBall_zero G hx₁ hx₂ hne)
  have hdiff : Int.natAbs (((c - 1 : ℕ) : ℤ) - (c : ℤ)) ≤ 1 := by omega
  have hnd' : ¬ Disjoint (decodingBall G.channel x₁ (c - 1)) (decodingBall G.channel x₂ c) :=
    fun hdisj => hnd (hdisj.mono_left (decodingBall_mono G.channel x₁ (Nat.zero_le (c - 1))))
  have hdist : errorCorrectionDist G.channel x₁ x₂ ≤ (((c - 1) + c : ℕ) : ℕ∞) :=
    errorCorrectionDist_le hdiff hnd'
  have hfloor : floorHalf (errorCorrectionDist G.channel x₁ x₂) ≤ ((c - 1 : ℕ) : ℕ∞) := by
    have hm : floorHalf (errorCorrectionDist G.channel x₁ x₂) ≤
        floorHalf (((c - 1) + c : ℕ) : ℕ∞) :=
      floorHalf_mono hdist
    rw [floorHalf_natCast, show ((c - 1) + c) / 2 = c - 1 by omega] at hm
    exact hm
  have hrhs : ((c - 1 : ℕ) : ℕ∞) + 1 = (c : ℕ∞) := by
    norm_cast
    omega
  exact hrhs ▸ add_le_add hfloor le_rfl

/-- For any generalized network code `G`,
`floorHalf (errorCorrectionMinDist G) + 1 ≤ errorDetectionMinDist G`. -/
theorem floorHalf_add_one_le_errorDetectionMinDist (G : GeneralizedNetworkCode C E Y) :
    floorHalf (errorCorrectionMinDist G) + 1 ≤ errorDetectionMinDist G := by
  rw [le_errorDetectionMinDist_iff]
  intro x₁ hx₁ x₂ hx₂ hne
  have hfloor : floorHalf (errorCorrectionMinDist G) ≤
      floorHalf (errorCorrectionDist G.channel x₁ x₂) :=
    floorHalf_mono (errorCorrectionMinDist_le G hx₁ hx₂ hne)
  exact (add_le_add hfloor le_rfl).trans (floorHalf_add_one_le_errorDetectionDist G hx₁ hx₂ hne)

end MainTheorems

end PaperLib.InformationTheory
