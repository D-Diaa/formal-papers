/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.EpsilonBalanced

import Mathlib.Tactic.Positivity

/-!
# Direct-Sum Lifting and Parity-Sampling Walks

This module develops direct-sum (XOR) lifting of binary words and binary codes along arbitrary
$k$-tuple index maps (`walks : W → Fin k → ι`), linear direct-sum lifting on
`TauCeti.LinearCode (ZMod 2) ι`, $(\varepsilon_0, \varepsilon)$-parity-sampling walk families,
dimension and rate preservation when $\varepsilon < 1$, tensor-power bias amplification for
complete $k$-tuple and pair families, and concrete non-vacuity and sharpness witnesses on `Fin 3`,
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace PaperLib.Coding`.

## Main definitions

* `PaperLib.Coding.directSumLiftWord`, `PaperLib.Coding.directSumLiftLin`,
  `PaperLib.Coding.directSumLift`, `PaperLib.Coding.directSumLiftLinear`: direct-sum word
  lifting $w \mapsto \sum_{j < k} z(\pi(w)_j)$, the induced $\mathbb{F}_2$-linear map, set-code
  image lifting, and linear-code image lifting.
* `PaperLib.Coding.IsParitySampler`: $(\varepsilon_0, \varepsilon)$-parity-sampling walk
  families.
* `PaperLib.Coding.pairWalks`, `PaperLib.Coding.diagWalks`: complete ordered-pair and diagonal
  $1$-tuple walk families.

## Main results

* `PaperLib.Coding.signEncode_directSumLiftWord`,
  `PaperLib.Coding.uniformExpect_signEncode_directSumLiftWord`,
  `PaperLib.Coding.wordBias_directSumLiftWord`: signed character product formula
  $(-1)^{\mathrm{Lift}(z)_w} = \prod_{j < k} (-1)^{z_{\pi(w)_j}}$ and induced word-bias formula.
* `PaperLib.Coding.IsParitySampler.isEpsilonBalanced`,
  `PaperLib.Coding.IsParitySampler.isEpsilonBalanced_linearCode`,
  `PaperLib.Coding.IsParitySampler.injOn_of_lt_one`,
  `PaperLib.Coding.IsParitySampler.ker_disjoint_of_lt_one`,
  `PaperLib.Coding.IsParitySampler.finrank_directSumLiftLinear`,
  `PaperLib.Coding.IsParitySampler.codeRate_directSumLiftLinear`: $\varepsilon$-balanced lifting,
  injectivity and kernel-disjointness for $\varepsilon < 1$, and dimension and rate preservation.
* `PaperLib.Coding.isParitySampler_complete`, `PaperLib.Coding.isParitySampler_pairWalks`,
  `PaperLib.Coding.wordBias_directSumLiftWord_diagWalks`: tensor-power bias amplification
  $\varepsilon_0^k$ and $\varepsilon_0^2$ for complete $k$-tuple and pair families, and bias
  invariance under diagonal $1$-tuple walks.
* `PaperLib.Coding.isParitySampler_pairWalks_fin_three`,
  `PaperLib.Coding.isEpsilonBalanced_directSumLiftLinear_pairWalks_spc3`,
  `PaperLib.Coding.finrank_directSumLiftLinear_pairWalks_spc3`,
  `PaperLib.Coding.codeRate_directSumLiftLinear_pairWalks_spc3`,
  `PaperLib.Coding.four_ninths_le_codeRelDist_directSumLiftLinear_pairWalks_spc3`,
  `PaperLib.Coding.not_isParitySampler_diagWalks_fin_three`,
  `PaperLib.Coding.not_isParitySampler_pairWalks_fin_three`: non-vacuity and sharpness witnesses on
  the length-$3$ binary single-parity-check code.

## References

* A. Ta-Shma, *Explicit, almost optimal, epsilon-balanced codes*, Proceedings of the 49th Annual
  ACM SIGACT Symposium on Theory of Computing (STOC 2017), 238–251,
  doi:10.1145/3055399.3055408.
* R. M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
  doi:10.1017/cbo9780511808968, ISBN 0-521-84504-1.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library 16, North-Holland, 1977, doi:10.1016/s0924-6509(08)x7030-8,
  ISBN 0-444-85193-3.

## Tags

coding theory, direct-sum lifting, parity sampler, epsilon-balanced code, bias amplification
-/

public section

open Coding

namespace PaperLib.Coding

section DirectSumDefinitions

private lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _ | _, ha⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp at ha

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod_two_cases a with rfl | rfl <;> rfl

private lemma zmod_two_fun_add_self {α : Type*} (x : α → ZMod 2) : x + x = 0 := by
  ext i
  exact zmod_two_add_self (x i)

private lemma bit_sign_add (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℝ) else -1) =
      (if a = 0 then (1 : ℝ) else -1) * (if b = 0 then (1 : ℝ) else -1) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp only [zero_add, add_zero, h11, one_ne_zero, ↓reduceIte] <;> norm_num

private lemma bit_sign_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (if ∑ j ∈ s, f j = 0 then (1 : ℝ) else -1) =
      ∏ j ∈ s, (if f j = 0 then (1 : ℝ) else -1) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, bit_sign_add, ih]

/-- Direct-sum (XOR) lift of a binary word `z : ι → ZMod 2` along a `k`-tuple walk family
`walks : W → (Fin k → ι)`, evaluating at `w : W` to `∑ j : Fin k, z (walks w j)`. -/
def directSumLiftWord {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    (z : ι → ZMod 2) : W → ZMod 2 :=
  fun w ↦ ∑ j : Fin k, z (walks w j)

/-- Definitional unfolding of `PaperLib.Coding.directSumLiftWord`. -/
theorem directSumLiftWord_def {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    (z : ι → ZMod 2) :
    directSumLiftWord walks z = fun w ↦ ∑ j : Fin k, z (walks w j) := by
  rfl

/-- Coordinate evaluation of `PaperLib.Coding.directSumLiftWord`. -/
@[simp]
theorem directSumLiftWord_apply {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    (z : ι → ZMod 2) (w : W) :
    directSumLiftWord walks z w = ∑ j : Fin k, z (walks w j) := by
  rfl

/-- Direct-sum lifting maps the zero word to the zero word. -/
@[simp]
theorem directSumLiftWord_zero {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι)) :
    directSumLiftWord walks 0 = 0 := by
  ext w
  simp [directSumLiftWord_apply]

/-- Additivity of `PaperLib.Coding.directSumLiftWord` over `ZMod 2`. -/
theorem directSumLiftWord_add {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    (z z' : ι → ZMod 2) :
    directSumLiftWord walks (z + z') =
      directSumLiftWord walks z + directSumLiftWord walks z' := by
  ext w
  simp [directSumLiftWord_apply, Finset.sum_add_distrib]

/-- Scalar homogeneity of `PaperLib.Coding.directSumLiftWord` over `ZMod 2`. -/
theorem directSumLiftWord_smul {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    (c : ZMod 2) (z : ι → ZMod 2) :
    directSumLiftWord walks (c • z) = c • directSumLiftWord walks z := by
  ext w
  simp only [directSumLiftWord_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

/-- When `k = 0`, the empty sum defines the constant zero lifted word. -/
theorem directSumLiftWord_zero_arity {ι W : Type*} (walks : W → (Fin 0 → ι))
    (z : ι → ZMod 2) :
    directSumLiftWord walks z = 0 := by
  ext w
  simp [directSumLiftWord_apply]

/-- Signed encoding of a direct-sum lifted word factors as the coordinatewise product of signed
encodings along each walk: `(-1)^{\mathrm{Lift}(z)_w} = \prod_{j < k} (-1)^{z_{\pi(w)_j}}`. -/
theorem signEncode_directSumLiftWord {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    (z : ι → ZMod 2) (w : W) :
    signEncode (directSumLiftWord walks z) w = ∏ j : Fin k, signEncode z (walks w j) := by
  simp only [signEncode_apply, directSumLiftWord_apply]
  exact bit_sign_sum Finset.univ (fun j ↦ z (walks w j))

/-- Uniform expectation of the signed encoding of a direct-sum lifted word. -/
theorem uniformExpect_signEncode_directSumLiftWord {ι W : Type*} [Fintype W] {k : ℕ}
    (walks : W → (Fin k → ι)) (z : ι → ZMod 2) :
    ProductFourier.uniformExpect (signEncode (directSumLiftWord walks z)) =
      ProductFourier.uniformExpect (fun w : W ↦ ∏ j : Fin k, signEncode z (walks w j)) :=
  ProductFourier.uniformExpect_congr (signEncode_directSumLiftWord walks z)

/-- Word bias of a direct-sum lifted word expressed via character products along walks. -/
theorem wordBias_directSumLiftWord {ι W : Type*} [Fintype W] {k : ℕ}
    (walks : W → (Fin k → ι)) (z : ι → ZMod 2) :
    wordBias (directSumLiftWord walks z) =
      |ProductFourier.uniformExpect (fun w : W ↦ ∏ j : Fin k, signEncode z (walks w j))| := by
  rw [wordBias_def, uniformExpect_signEncode_directSumLiftWord]

/-- The `ZMod 2`-linear map induced by `PaperLib.Coding.directSumLiftWord`. -/
def directSumLiftLin {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι)) :
    (ι → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2) where
  toFun := directSumLiftWord walks
  map_add' := directSumLiftWord_add walks
  map_smul' := directSumLiftWord_smul walks

/-- Definitional unfolding of `PaperLib.Coding.directSumLiftLin`. -/
theorem directSumLiftLin_def {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι)) :
    directSumLiftLin walks =
      { toFun := directSumLiftWord walks
        map_add' := directSumLiftWord_add walks
        map_smul' := directSumLiftWord_smul walks } := by
  rfl

/-- Evaluation of `PaperLib.Coding.directSumLiftLin` coincides with
`PaperLib.Coding.directSumLiftWord`. -/
@[simp]
theorem directSumLiftLin_apply {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    (z : ι → ZMod 2) :
    directSumLiftLin walks z = directSumLiftWord walks z := by
  rfl

/-- Underlying function coercion of `PaperLib.Coding.directSumLiftLin`. -/
theorem directSumLiftLin_toFun_eq {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι)) :
    (directSumLiftLin walks : (ι → ZMod 2) → (W → ZMod 2)) = directSumLiftWord walks := by
  rfl

/-- Kernel membership characterization for `PaperLib.Coding.directSumLiftLin`. -/
theorem mem_ker_directSumLiftLin_iff {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    {z : ι → ZMod 2} :
    z ∈ LinearMap.ker (directSumLiftLin walks) ↔ directSumLiftWord walks z = 0 := by
  rfl

/-- Direct-sum lift of a binary code `C : Set (ι → ZMod 2)` along `walks`. -/
def directSumLift {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    (C : Set (ι → ZMod 2)) : Set (W → ZMod 2) :=
  directSumLiftWord walks '' C

/-- Definitional unfolding of `PaperLib.Coding.directSumLift`. -/
theorem directSumLift_def {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    (C : Set (ι → ZMod 2)) :
    directSumLift walks C = directSumLiftWord walks '' C := by
  rfl

/-- Membership characterization for `PaperLib.Coding.directSumLift`. -/
@[simp]
theorem mem_directSumLift {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    (C : Set (ι → ZMod 2)) (y : W → ZMod 2) :
    y ∈ directSumLift walks C ↔ ∃ z ∈ C, directSumLiftWord walks z = y := by
  rfl

/-- Image membership in `PaperLib.Coding.directSumLift`. -/
theorem directSumLiftWord_mem_directSumLift {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    {C : Set (ι → ZMod 2)} {z : ι → ZMod 2} (hz : z ∈ C) :
    directSumLiftWord walks z ∈ directSumLift walks C :=
  ⟨z, hz, rfl⟩

/-- The direct-sum lift of the empty code is empty. -/
@[simp]
theorem directSumLift_empty {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι)) :
    directSumLift walks (∅ : Set (ι → ZMod 2)) = ∅ := by
  ext y
  simp

/-- Monotonicity of `PaperLib.Coding.directSumLift` under code inclusion. -/
@[gcongr]
theorem directSumLift_mono {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    {C C' : Set (ι → ZMod 2)} (h : C ⊆ C') :
    directSumLift walks C ⊆ directSumLift walks C' :=
  fun _ ⟨z, hz, hy⟩ ↦ ⟨z, h hz, hy⟩

/-- If `0 ∈ C`, then `0 ∈ directSumLift walks C`. -/
theorem zero_mem_directSumLift {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    {C : Set (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∈ C) :
    (0 : W → ZMod 2) ∈ directSumLift walks C :=
  ⟨0, h0, directSumLiftWord_zero walks⟩

/-- Direct-sum lift of a binary linear code `C : TauCeti.LinearCode (ZMod 2) ι` along `walks`. -/
def directSumLiftLinear {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    (C : TauCeti.LinearCode (ZMod 2) ι) : TauCeti.LinearCode (ZMod 2) W :=
  C.map (directSumLiftLin walks)

/-- Definitional unfolding of `PaperLib.Coding.directSumLiftLinear`. -/
theorem directSumLiftLinear_def {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    (C : TauCeti.LinearCode (ZMod 2) ι) :
    directSumLiftLinear walks C = C.map (directSumLiftLin walks) := by
  rfl

/-- Underlying set coercion of `PaperLib.Coding.directSumLiftLinear` equals
`PaperLib.Coding.directSumLift`. -/
@[simp]
theorem coe_directSumLiftLinear {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    (C : TauCeti.LinearCode (ZMod 2) ι) :
    ((directSumLiftLinear walks C : TauCeti.LinearCode (ZMod 2) W) : Set (W → ZMod 2)) =
      directSumLift walks (C : Set (ι → ZMod 2)) := by
  ext y
  simp [directSumLiftLinear_def, directSumLift_def]

/-- Membership characterization for `PaperLib.Coding.directSumLiftLinear`. -/
@[simp]
theorem mem_directSumLiftLinear {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι))
    (C : TauCeti.LinearCode (ZMod 2) ι) (y : W → ZMod 2) :
    y ∈ directSumLiftLinear walks C ↔ ∃ z ∈ C, directSumLiftWord walks z = y := by
  simp [directSumLiftLinear_def, Submodule.mem_map]

/-- Direct-sum lifting maps the trivial zero linear code to `⊥`. -/
@[simp]
theorem directSumLiftLinear_bot {ι W : Type*} {k : ℕ} (walks : W → (Fin k → ι)) :
    directSumLiftLinear walks (⊥ : TauCeti.LinearCode (ZMod 2) ι) = ⊥ := by
  simp [directSumLiftLinear_def]

end DirectSumDefinitions

section ParitySamplers

/-- A `k`-tuple walk family `walks : W → (Fin k → ι)` is an `(ε₀, ε)`-parity sampler if every
binary word `z : ι → ZMod 2` with `wordBias z ≤ ε₀` lifts to `wordBias (directSumLiftWord
walks z) ≤ ε`. -/
def IsParitySampler {ι W : Type*} [Fintype ι] [Fintype W] {k : ℕ}
    (walks : W → (Fin k → ι)) (ε₀ ε : ℝ) : Prop :=
  ∀ z : ι → ZMod 2, wordBias z ≤ ε₀ → wordBias (directSumLiftWord walks z) ≤ ε

/-- Definitional unfolding of `PaperLib.Coding.IsParitySampler`. -/
theorem isParitySampler_def {ι W : Type*} [Fintype ι] [Fintype W] {k : ℕ}
    (walks : W → (Fin k → ι)) (ε₀ ε : ℝ) :
    IsParitySampler walks ε₀ ε =
      ∀ z : ι → ZMod 2, wordBias z ≤ ε₀ → wordBias (directSumLiftWord walks z) ≤ ε := by
  rfl

/-- Logical characterization of `PaperLib.Coding.IsParitySampler`. -/
theorem isParitySampler_iff {ι W : Type*} [Fintype ι] [Fintype W] {k : ℕ}
    (walks : W → (Fin k → ι)) (ε₀ ε : ℝ) :
    IsParitySampler walks ε₀ ε ↔
      ∀ z : ι → ZMod 2, wordBias z ≤ ε₀ → wordBias (directSumLiftWord walks z) ≤ ε := by
  rfl

/-- Monotonicity of `PaperLib.Coding.IsParitySampler`: shrinking the input bias threshold `ε₀` and
relaxing the output bias bound `ε` preserves the parity-sampling property. -/
theorem IsParitySampler.mono {ι W : Type*} [Fintype ι] [Fintype W] {k : ℕ}
    {walks : W → (Fin k → ι)} {ε₀ ε₀' ε ε' : ℝ}
    (h : IsParitySampler walks ε₀ ε) (h₀ : ε₀' ≤ ε₀) (h₁ : ε ≤ ε') :
    IsParitySampler walks ε₀' ε' :=
  fun z hz ↦ (h z (hz.trans h₀)).trans h₁

/-- Applying an `(ε₀, ε)`-parity sampler to a word of bias at most `ε₀`. -/
theorem IsParitySampler.wordBias_le {ι W : Type*} [Fintype ι] [Fintype W] {k : ℕ}
    {walks : W → (Fin k → ι)} {ε₀ ε : ℝ} (h : IsParitySampler walks ε₀ ε)
    {z : ι → ZMod 2} (hz : wordBias z ≤ ε₀) :
    wordBias (directSumLiftWord walks z) ≤ ε :=
  h z hz

/-- An `(ε₀, ε)`-parity sampler lifts any `ε₀`-balanced binary code to an `ε`-balanced binary
code. -/
theorem IsParitySampler.isEpsilonBalanced {ι W : Type*} [Fintype ι] [Fintype W] {k : ℕ}
    {walks : W → (Fin k → ι)} {ε₀ ε : ℝ} (hs : IsParitySampler walks ε₀ ε)
    {C : Set (ι → ZMod 2)} (hC : IsEpsilonBalanced C ε₀) :
    IsEpsilonBalanced (directSumLift walks C) ε := by
  rw [isEpsilonBalanced_iff] at hC ⊢
  rintro y ⟨z, hz, rfl⟩ y' ⟨z', hz', rfl⟩ hne
  have hzz' : z ≠ z' := fun h ↦ hne (congrArg (directSumLiftWord walks) h)
  rw [← directSumLiftWord_add]
  exact hs.wordBias_le (hC z hz z' hz' hzz')

/-- An `(ε₀, ε)`-parity sampler lifts any `ε₀`-balanced binary linear code to an `ε`-balanced
binary linear code. -/
theorem IsParitySampler.isEpsilonBalanced_linearCode {ι W : Type*} [Fintype ι] [Fintype W]
    {k : ℕ} {walks : W → (Fin k → ι)} {ε₀ ε : ℝ} (hs : IsParitySampler walks ε₀ ε)
    {C : TauCeti.LinearCode (ZMod 2) ι}
    (hC : IsEpsilonBalanced (C : Set (ι → ZMod 2)) ε₀) :
    IsEpsilonBalanced
      ((directSumLiftLinear walks C : TauCeti.LinearCode (ZMod 2) W) : Set (W → ZMod 2)) ε := by
  rw [coe_directSumLiftLinear]
  exact hs.isEpsilonBalanced hC

/-- When `0 ≤ ε`, lifting an `ε₀`-balanced linear code by an `(ε₀, ε)`-parity sampler yields
code bias at most `ε`. -/
theorem IsParitySampler.codeBias_directSumLiftLinear_le {ι W : Type*} [Fintype ι] [Fintype W]
    {k : ℕ} {walks : W → (Fin k → ι)} {ε₀ ε : ℝ} (hs : IsParitySampler walks ε₀ ε)
    (hε : 0 ≤ ε) {C : TauCeti.LinearCode (ZMod 2) ι}
    (hC : IsEpsilonBalanced (C : Set (ι → ZMod 2)) ε₀) :
    codeBias
      ((directSumLiftLinear walks C : TauCeti.LinearCode (ZMod 2) W) : Set (W → ZMod 2)) ≤ ε :=
  (isEpsilonBalanced_linearCode_iff_codeBias_le (directSumLiftLinear walks C) hε).mp
    (hs.isEpsilonBalanced_linearCode hC)

/-- When `W` is nonempty and `ε < 1`, an `(ε₀, ε)`-parity sampler maps any `ε₀`-balanced code
injectively into `W → ZMod 2`. -/
theorem IsParitySampler.injOn_of_lt_one {ι W : Type*} [Fintype ι] [Fintype W] [Nonempty W]
    {k : ℕ} {walks : W → (Fin k → ι)} {ε₀ ε : ℝ} (hs : IsParitySampler walks ε₀ ε)
    (hε : ε < 1) {C : Set (ι → ZMod 2)} (hC : IsEpsilonBalanced C ε₀) :
    Set.InjOn (directSumLiftWord walks) C := by
  intro z hz z' hz' hEq
  by_contra hne
  have hbias_in : wordBias (z + z') ≤ ε₀ := (isEpsilonBalanced_iff C ε₀).mp hC z hz z' hz' hne
  have hbias_out : wordBias (directSumLiftWord walks (z + z')) ≤ ε := hs.wordBias_le hbias_in
  have hsum : directSumLiftWord walks (z + z') = 0 := by
    rw [directSumLiftWord_add, hEq, zmod_two_fun_add_self]
  rw [hsum, wordBias_zero] at hbias_out
  linarith

/-- Cardinality preservation under direct-sum lifting for an `ε₀`-balanced code when `W` is
nonempty and `ε < 1`. -/
theorem IsParitySampler.natCard_directSumLift_of_lt_one {ι W : Type*} [Fintype ι] [Fintype W]
    [Nonempty W] {k : ℕ} {walks : W → (Fin k → ι)} {ε₀ ε : ℝ}
    (hs : IsParitySampler walks ε₀ ε) (hε : ε < 1) {C : Set (ι → ZMod 2)}
    (hC : IsEpsilonBalanced C ε₀) :
    Nat.card (directSumLift walks C) = Nat.card C := by
  have hinj : Set.InjOn (directSumLiftWord walks) C := hs.injOn_of_lt_one hε hC
  exact Nat.card_congr (Equiv.Set.imageOfInjOn (directSumLiftWord walks) C hinj).symm

/-- Rate scaling `R(Lift(C)) = R(C) * |ι| / |W|` for an `ε₀`-balanced code when `ι` and `W` are
nonempty and `ε < 1`. -/
theorem IsParitySampler.codeRate_directSumLift_of_lt_one {ι W : Type*} [Fintype ι] [Fintype W]
    [Nonempty ι] [Nonempty W] {k : ℕ} {walks : W → (Fin k → ι)} {ε₀ ε : ℝ}
    (hs : IsParitySampler walks ε₀ ε) (hε : ε < 1) {C : Set (ι → ZMod 2)}
    (hC : IsEpsilonBalanced C ε₀) :
    codeRate (directSumLift walks C) =
      codeRate C * ((Fintype.card ι : ℝ) / (Fintype.card W : ℝ)) := by
  have hcard : Nat.card (directSumLift walks C) = Nat.card C :=
    hs.natCard_directSumLift_of_lt_one hε hC
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [codeRate_def, codeRate_def, hcard]
  field_simp [hn_ne]

/-- Relative minimum distance lower bound `1 / 2 - ε / 2 ≤ codeRelDist (directSumLift walks C)`
for a nontrivial `ε₀`-balanced code when `W` is nonempty and `ε < 1`. -/
theorem IsParitySampler.half_sub_half_le_codeRelDist_directSumLift {ι W : Type*} [Fintype ι]
    [Fintype W] [Nonempty W] {k : ℕ} {walks : W → (Fin k → ι)} {ε₀ ε : ℝ}
    (hs : IsParitySampler walks ε₀ ε) (hε : ε < 1) {C : Set (ι → ZMod 2)}
    (hC : IsEpsilonBalanced C ε₀) (hnt : C.Nontrivial) :
    1 / 2 - ε / 2 ≤ codeRelDist (directSumLift walks C) := by
  have hnt' : (directSumLift walks C).Nontrivial := by
    obtain ⟨z, hz, z', hz', hne⟩ := hnt
    refine ⟨directSumLiftWord walks z, ⟨z, hz, rfl⟩,
      directSumLiftWord walks z', ⟨z', hz', rfl⟩, fun hEq ↦ ?_⟩
    exact hne (hs.injOn_of_lt_one hε hC hz hz' hEq)
  exact (hs.isEpsilonBalanced hC).half_sub_half_le_codeRelDist hnt'

/-- When `W` is nonempty and `ε < 1`, the kernel of `directSumLiftLin walks` meets any
`ε₀`-balanced linear code trivially. -/
theorem IsParitySampler.ker_disjoint_of_lt_one {ι W : Type*} [Fintype ι] [Fintype W]
    [Nonempty W] {k : ℕ} {walks : W → (Fin k → ι)} {ε₀ ε : ℝ}
    (hs : IsParitySampler walks ε₀ ε) (hε : ε < 1) {C : TauCeti.LinearCode (ZMod 2) ι}
    (hC : IsEpsilonBalanced (C : Set (ι → ZMod 2)) ε₀) :
    Disjoint (LinearMap.ker (directSumLiftLin walks)) C := by
  rw [Submodule.disjoint_def]
  intro z hz_ker hz_C
  have hz_word : directSumLiftWord walks z = 0 := (mem_ker_directSumLiftLin_iff walks).mp hz_ker
  exact hs.injOn_of_lt_one hε hC hz_C C.zero_mem
    (hz_word.trans (directSumLiftWord_zero walks).symm)

/-- Dimension preservation under direct-sum lifting for an `ε₀`-balanced linear code when `W`
is nonempty and `ε < 1`. -/
theorem IsParitySampler.finrank_directSumLiftLinear {ι W : Type*} [Fintype ι] [Fintype W]
    [Nonempty W] {k : ℕ} {walks : W → (Fin k → ι)} {ε₀ ε : ℝ}
    (hs : IsParitySampler walks ε₀ ε) (hε : ε < 1) {C : TauCeti.LinearCode (ZMod 2) ι}
    (hC : IsEpsilonBalanced (C : Set (ι → ZMod 2)) ε₀) :
    Module.finrank (ZMod 2) (directSumLiftLinear walks C) = Module.finrank (ZMod 2) C := by
  let f : C →ₗ[ZMod 2] directSumLiftLinear walks C :=
    { toFun := fun z ↦ ⟨directSumLiftLin walks z.1, Submodule.mem_map_of_mem z.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (directSumLiftLin walks) x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (directSumLiftLin walks) c x.1) }
  have hinj : Function.Injective f := by
    intro x y hxy
    have hEq : directSumLiftWord walks x.1 = directSumLiftWord walks y.1 := by
      simpa [f] using congrArg Subtype.val hxy
    exact Subtype.ext (hs.injOn_of_lt_one hε hC x.2 y.2 hEq)
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [mem_directSumLiftLinear] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨⟨z, hz⟩, Subtype.ext rfl⟩
  exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq.symm

/-- Rate of a direct-sum lifted linear code equals `finrank C / |W|` when `W` is nonempty and
`ε < 1`. -/
theorem IsParitySampler.codeRate_directSumLiftLinear {ι W : Type*} [Fintype ι] [Fintype W]
    [Nonempty W] {k : ℕ} {walks : W → (Fin k → ι)} {ε₀ ε : ℝ}
    (hs : IsParitySampler walks ε₀ ε) (hε : ε < 1) {C : TauCeti.LinearCode (ZMod 2) ι}
    (hC : IsEpsilonBalanced (C : Set (ι → ZMod 2)) ε₀) :
    codeRate
      ((directSumLiftLinear walks C : TauCeti.LinearCode (ZMod 2) W) : Set (W → ZMod 2)) =
      (Module.finrank (ZMod 2) C : ℝ) / (Fintype.card W : ℝ) := by
  rw [codeRate_linearCode, hs.finrank_directSumLiftLinear hε hC]

/-- Rate scaling `R(Lift(C)) = R(C) * |ι| / |W|` for an `ε₀`-balanced linear code when `ι` and
`W` are nonempty and `ε < 1`. -/
theorem IsParitySampler.codeRate_directSumLiftLinear_eq_mul {ι W : Type*} [Fintype ι]
    [Fintype W] [Nonempty ι] [Nonempty W] {k : ℕ} {walks : W → (Fin k → ι)} {ε₀ ε : ℝ}
    (hs : IsParitySampler walks ε₀ ε) (hε : ε < 1) {C : TauCeti.LinearCode (ZMod 2) ι}
    (hC : IsEpsilonBalanced (C : Set (ι → ZMod 2)) ε₀) :
    codeRate
      ((directSumLiftLinear walks C : TauCeti.LinearCode (ZMod 2) W) : Set (W → ZMod 2)) =
      codeRate (C : Set (ι → ZMod 2)) * ((Fintype.card ι : ℝ) / (Fintype.card W : ℝ)) := by
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hs.codeRate_directSumLiftLinear hε hC, codeRate_linearCode]
  field_simp [hn_ne]

end ParitySamplers

section ConcreteWalkFamilies

/-- Uniform expectation of the signed encoding under the complete `k`-tuple walk family
`id : (Fin k → ι) → (Fin k → ι)` equals the `k`-th power of the input expectation. -/
theorem uniformExpect_signEncode_directSumLiftWord_complete {ι : Type*} [Fintype ι] (k : ℕ)
    (z : ι → ZMod 2) :
    ProductFourier.uniformExpect
        (signEncode (directSumLiftWord (id : (Fin k → ι) → Fin k → ι) z)) =
      (ProductFourier.uniformExpect (signEncode z)) ^ k := by
  rw [uniformExpect_signEncode_directSumLiftWord]
  have hprod := ProductFourier.uniformExpect_prod (fun (_ : Fin k) ↦ signEncode z)
  simpa [id, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod

/-- Word bias under the complete `k`-tuple walk family equals `(wordBias z) ^ k`. -/
theorem wordBias_directSumLiftWord_complete {ι : Type*} [Fintype ι] (k : ℕ) (z : ι → ZMod 2) :
    wordBias (directSumLiftWord (id : (Fin k → ι) → Fin k → ι) z) = (wordBias z) ^ k := by
  rw [wordBias_def, uniformExpect_signEncode_directSumLiftWord_complete, abs_pow, wordBias_def]

/-- The complete `k`-tuple walk family is an `(ε₀, ε₀ ^ k)`-parity sampler for every
`ε₀ : ℝ` and `k : ℕ`. -/
theorem isParitySampler_complete {ι : Type*} [Fintype ι] (k : ℕ) (ε₀ : ℝ) :
    IsParitySampler (id : (Fin k → ι) → Fin k → ι) ε₀ (ε₀ ^ k) := by
  intro z hz
  rw [wordBias_directSumLiftWord_complete]
  exact pow_le_pow_left₀ (wordBias_nonneg z) hz k

/-- Complete ordered-pair walk family `ι × ι → (Fin 2 → ι)` sending `(i, j)` to `(i, j)`. -/
def pairWalks (ι : Type*) : ι × ι → (Fin 2 → ι) :=
  fun p j ↦ if j = 0 then p.1 else p.2

/-- Definitional unfolding of `PaperLib.Coding.pairWalks`. -/
theorem pairWalks_def (ι : Type*) :
    pairWalks ι = fun p j ↦ if j = 0 then p.1 else p.2 := by
  rfl

/-- Coordinate evaluation of `PaperLib.Coding.pairWalks`. -/
@[simp]
theorem pairWalks_apply (ι : Type*) (p : ι × ι) (j : Fin 2) :
    pairWalks ι p j = if j = 0 then p.1 else p.2 := by
  rfl

/-- Zeroth coordinate evaluation of `PaperLib.Coding.pairWalks`. -/
theorem pairWalks_apply_zero (ι : Type*) (p : ι × ι) :
    pairWalks ι p 0 = p.1 := by
  rfl

/-- First coordinate evaluation of `PaperLib.Coding.pairWalks`. -/
theorem pairWalks_apply_one (ι : Type*) (p : ι × ι) :
    pairWalks ι p 1 = p.2 := by
  simp [pairWalks_apply]

/-- Uniform expectation of the signed encoding under `PaperLib.Coding.pairWalks ι` equals the
square of the input expectation. -/
theorem uniformExpect_signEncode_directSumLiftWord_pairWalks {ι : Type*} [Fintype ι]
    (z : ι → ZMod 2) :
    ProductFourier.uniformExpect (signEncode (directSumLiftWord (pairWalks ι) z)) =
      (ProductFourier.uniformExpect (signEncode z)) ^ 2 := by
  rw [uniformExpect_signEncode_directSumLiftWord, ProductFourier.uniformExpect_def,
    ProductFourier.uniformExpect_def]
  have hprod : ∀ p : ι × ι, (∏ j : Fin 2, signEncode z (pairWalks ι p j)) =
      signEncode z p.1 * signEncode z p.2 := fun p ↦ by
    rw [Fin.prod_univ_two, pairWalks_apply_zero, pairWalks_apply_one]
  simp_rw [hprod, Fintype.sum_prod_type, ← Finset.sum_mul_sum, Fintype.card_prod, Nat.cast_mul]
  ring

/-- Word bias under `PaperLib.Coding.pairWalks ι` equals `(wordBias z) ^ 2`. -/
theorem wordBias_directSumLiftWord_pairWalks {ι : Type*} [Fintype ι] (z : ι → ZMod 2) :
    wordBias (directSumLiftWord (pairWalks ι) z) = (wordBias z) ^ 2 := by
  rw [wordBias_def, uniformExpect_signEncode_directSumLiftWord_pairWalks, abs_pow, wordBias_def]

/-- The ordered-pair walk family `PaperLib.Coding.pairWalks ι` is an `(ε₀, ε₀ ^ 2)`-parity
sampler for every `ε₀ : ℝ`. -/
theorem isParitySampler_pairWalks {ι : Type*} [Fintype ι] (ε₀ : ℝ) :
    IsParitySampler (pairWalks ι) ε₀ (ε₀ ^ 2) := by
  intro z hz
  rw [wordBias_directSumLiftWord_pairWalks]
  exact pow_le_pow_left₀ (wordBias_nonneg z) hz 2

/-- Trivial `1`-tuple diagonal walk family `ι → (Fin 1 → ι)` sending `i` to the constant `1`-tuple
`fun _ ↦ i`. -/
def diagWalks (ι : Type*) : ι → (Fin 1 → ι) :=
  fun i _ ↦ i

/-- Definitional unfolding of `PaperLib.Coding.diagWalks`. -/
theorem diagWalks_def (ι : Type*) :
    diagWalks ι = fun i _ ↦ i := by
  rfl

/-- Coordinate evaluation of `PaperLib.Coding.diagWalks`. -/
@[simp]
theorem diagWalks_apply (ι : Type*) (i : ι) (j : Fin 1) :
    diagWalks ι i j = i := by
  rfl

/-- Direct-sum lifting along `PaperLib.Coding.diagWalks` is the identity on binary words. -/
theorem directSumLiftWord_diagWalks {ι : Type*} (z : ι → ZMod 2) :
    directSumLiftWord (diagWalks ι) z = z := by
  ext i
  simp [directSumLiftWord_apply]

/-- Direct-sum lifting along `PaperLib.Coding.diagWalks` preserves word bias identically. -/
theorem wordBias_directSumLiftWord_diagWalks {ι : Type*} [Fintype ι] (z : ι → ZMod 2) :
    wordBias (directSumLiftWord (diagWalks ι) z) = wordBias z := by
  rw [directSumLiftWord_diagWalks]

end ConcreteWalkFamilies

section NonVacuityAndSharpness

/-- Non-vacuity witness: `PaperLib.Coding.pairWalks (Fin 3)` is a `(1 / 3, 1 / 9)`-parity
sampler. -/
theorem isParitySampler_pairWalks_fin_three :
    IsParitySampler (pairWalks (Fin 3)) (1 / 3) (1 / 9) := by
  have h := isParitySampler_pairWalks (ι := Fin 3) (1 / 3)
  norm_num at h
  exact h

/-- Lifting the `(1 / 3)`-balanced length-`3` single-parity-check code along
`PaperLib.Coding.pairWalks (Fin 3)` produces a `(1 / 9)`-balanced linear code of length `9`. -/
theorem isEpsilonBalanced_directSumLiftLinear_pairWalks_spc3 :
    IsEpsilonBalanced
      ((directSumLiftLinear (pairWalks (Fin 3))
        (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) :
        TauCeti.LinearCode (ZMod 2) (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3 → ZMod 2))
      (1 / 9) :=
  isParitySampler_pairWalks_fin_three.isEpsilonBalanced_linearCode
    isEpsilonBalanced_singleParityCheckCode_fin_three

private lemma finrank_spc3 :
    Module.finrank (ZMod 2) (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) = 2 := by
  have hcard : Nat.card (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) = 2 ^ 2 := by
    rw [TauCeti.natCard_singleParityCheckCode]
    simp
  let b := Module.finBasis (ZMod 2) (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3))
  have hpow : 2 ^ Module.finrank (ZMod 2) (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) =
      2 ^ 2 := by
    rw [← hcard, Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, ZMod.card]
  exact Nat.pow_right_injective (by norm_num) hpow

/-- Lifting the length-`3` single-parity-check code along `PaperLib.Coding.pairWalks (Fin 3)`
preserves dimension (`2`). -/
theorem finrank_directSumLiftLinear_pairWalks_spc3 :
    Module.finrank (ZMod 2)
      (directSumLiftLinear (pairWalks (Fin 3))
        (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3))) = 2 := by
  rw [isParitySampler_pairWalks_fin_three.finrank_directSumLiftLinear (by norm_num)
    isEpsilonBalanced_singleParityCheckCode_fin_three, finrank_spc3]

/-- Rate of the length-`9` pair-lifted single-parity-check code equals `2 / 9`. -/
theorem codeRate_directSumLiftLinear_pairWalks_spc3 :
    codeRate
      ((directSumLiftLinear (pairWalks (Fin 3))
        (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) :
        TauCeti.LinearCode (ZMod 2) (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3 → ZMod 2)) =
      2 / 9 := by
  have hr := isParitySampler_pairWalks_fin_three.codeRate_directSumLiftLinear (by norm_num)
    isEpsilonBalanced_singleParityCheckCode_fin_three
  rw [hr, finrank_spc3]
  norm_num

/-- Relative minimum distance of the length-`9` pair-lifted single-parity-check code is at least
`4 / 9`. -/
theorem four_ninths_le_codeRelDist_directSumLiftLinear_pairWalks_spc3 :
    (4 / 9 : ℝ) ≤
      codeRelDist
        ((directSumLiftLinear (pairWalks (Fin 3))
          (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)) :
          TauCeti.LinearCode (ZMod 2) (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3 → ZMod 2)) := by
  let z : Fin 3 → ZMod 2 := fun i ↦ if i = 2 then 0 else 1
  have hz : z ∈ (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) := by
    rw [SetLike.mem_coe, TauCeti.mem_singleParityCheckCode, Fin.sum_univ_three]
    decide
  have h0 : (0 : Fin 3 → ZMod 2) ∈
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) :=
    (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)).zero_mem
  have hz0 : z ≠ 0 := by
    intro h
    have hval := congr_fun h 0
    simp [z] at hval
  have hnt : (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).Nontrivial :=
    ⟨z, hz, 0, h0, hz0⟩
  have hdist := isParitySampler_pairWalks_fin_three.half_sub_half_le_codeRelDist_directSumLift
    (by norm_num) isEpsilonBalanced_singleParityCheckCode_fin_three hnt
  rw [← coe_directSumLiftLinear] at hdist
  linarith

private lemma fin_three_witness_wordBias :
    wordBias (fun i : Fin 3 ↦ if i = 2 then (0 : ZMod 2) else 1) = 1 / 3 := by
  have hexp : ProductFourier.uniformExpect
      (signEncode (fun i : Fin 3 ↦ if i = 2 then (0 : ZMod 2) else 1)) = -(1 / 3 : ℝ) := by
    rw [ProductFourier.uniformExpect_def, Fin.sum_univ_three]
    simp only [signEncode_apply, Fintype.card_fin, Nat.cast_ofNat]
    norm_num
  rw [wordBias_def, hexp, abs_neg]
  norm_num

/-- Sharpness witness: the trivial `1`-tuple diagonal walk `PaperLib.Coding.diagWalks (Fin 3)`
fails to be a `(1 / 3, 1 / 4)`-parity sampler. -/
theorem not_isParitySampler_diagWalks_fin_three :
    ¬ IsParitySampler (diagWalks (Fin 3)) (1 / 3) (1 / 4) := by
  intro h
  let z : Fin 3 → ZMod 2 := fun i ↦ if i = 2 then 0 else 1
  have hz : wordBias z ≤ 1 / 3 := fin_three_witness_wordBias.le
  have hlift := h.wordBias_le hz
  rw [wordBias_directSumLiftWord_diagWalks, fin_three_witness_wordBias] at hlift
  norm_num at hlift

/-- Sharpness witness: the bound `ε = 1 / 9` for `PaperLib.Coding.pairWalks (Fin 3)` at
`ε₀ = 1 / 3` cannot be improved to `1 / 10`. -/
theorem not_isParitySampler_pairWalks_fin_three :
    ¬ IsParitySampler (pairWalks (Fin 3)) (1 / 3) (1 / 10) := by
  intro h
  let z : Fin 3 → ZMod 2 := fun i ↦ if i = 2 then 0 else 1
  have hz : wordBias z ≤ 1 / 3 := fin_three_witness_wordBias.le
  have hlift := h.wordBias_le hz
  rw [wordBias_directSumLiftWord_pairWalks, fin_three_witness_wordBias] at hlift
  norm_num at hlift

end NonVacuityAndSharpness

end PaperLib.Coding
