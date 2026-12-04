/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Linear Dynamics: Neighborhood Chains, Perturbation Telescoping, and Permanence

This module develops topological neighborhood chains, chain reachability, and chain recurrence for
continuous linear endomorphisms `T : X →L[𝕜] X` on topological modules, topological additive group
modules, and seminormed spaces under standard Lean axioms:

- **Neighborhood chains and chain recurrence**: finite `U`-chains (`Dynamics.IsNhdsChain`), chain
  reachability (`Dynamics.ChainReaches`), chain recurrent vectors
  (`Dynamics.IsTopChainRecurrentVector`), and chain recurrent operators
  (`Dynamics.IsTopChainRecurrent`), with monotonicity (`Dynamics.IsNhdsChain.mono`), constant zero
  chains, exact orbit chains, concatenation (`Dynamics.IsNhdsChain.append`,
  `Dynamics.ChainReaches.trans`), and right and left zero-padding.
- **Perturbation telescoping**: exact finite-horizon identities expressing `u m - (T ^ m) (u 0)`
  via one-step defects `u (i + 1) - T (u i)` in zero-based (`Finset.range m`) and one-based
  (`Finset.Icc 1 m`, `Dynamics.IsNhdsChain.exists_perturbation_Icc`) forms.
- **Intertwining, conjugacy, closedness, and inversion symmetry**: pushforward along intertwining
  continuous linear maps, invariance under topological and isometric linear conjugacy, lift from
  `T`-invariant submodules, inversion symmetry for continuous linear equivalences
  (`Dynamics.chainReaches_symm_iff`, `Dynamics.isTopChainRecurrentVector_symm_iff`), closedness of
  the chain recurrent locus (`Dynamics.isClosed_setOf_isTopChainRecurrentVector`), and promotion of
  operator chain recurrence from dense `T`-invariant submodules
  (`Dynamics.IsTopChainRecurrent.of_restrict_of_dense`).

## Main declarations

- `Dynamics.IsNhdsChain`, `Dynamics.ChainReaches`, `Dynamics.IsTopChainRecurrentVector`,
  `Dynamics.IsTopChainRecurrent`: topological neighborhood chains, chain reachability, and chain
  recurrence for `T : X →L[𝕜] X`.
- `Dynamics.eq_pow_add_sum_range_perturbation`, `Dynamics.eq_pow_add_sum_range_pow_perturbation`,
  `Dynamics.eq_pow_add_sum_Icc_perturbation`, `Dynamics.IsNhdsChain.exists_perturbation_Icc`:
  exact telescoping perturbation formulas for finite chains.
- `Dynamics.ChainReaches.map_of_intertwine`, `Dynamics.chainReaches_iff_of_conjugate`,
  `Dynamics.isTopChainRecurrent_iff_of_conjugate`,
  `Dynamics.isTopChainRecurrent_iff_of_linearIsometryEquiv`: intertwining pushforward and
  topological and isometric conjugacy invariance.
- `Dynamics.chainReaches_symm_iff`, `Dynamics.isTopChainRecurrentVector_symm_iff`,
  `Dynamics.isTopChainRecurrent_symm_iff`: inversion symmetry for `e : X ≃L[𝕜] X`.
- `Dynamics.isClosed_setOf_isTopChainRecurrentVector`,
  `Dynamics.IsTopChainRecurrent.of_restrict_of_dense`: closedness of the set of chain recurrent
  vectors and dense invariant submodule promotion.
-/

public section

open Filter Set Topology

namespace Dynamics

/-! ### Topological neighborhood chains and chain recurrence -/

section NhdsChains
variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- A finite sequence `u : ℕ → X` of length `m ≥ 1` is a `U`-chain for `T : X →L[𝕜] X` from `x` to
`y` if `u 0 = x`, `u m = y`, and `u (i + 1) - T (u i) ∈ U` for all `0 ≤ i < m`. -/
def IsNhdsChain (T : X →L[𝕜] X) (U : Set X) (x y : X) (m : ℕ) (u : ℕ → X) : Prop :=
  1 ≤ m ∧ u 0 = x ∧ u m = y ∧ ∀ i < m, u (i + 1) - T (u i) ∈ U

/-- Definitional equality for `Dynamics.IsNhdsChain`. -/
lemma isNhdsChain_def (T : X →L[𝕜] X) (U : Set X) (x y : X) (m : ℕ) (u : ℕ → X) :
    IsNhdsChain T U x y m u = (1 ≤ m ∧ u 0 = x ∧ u m = y ∧ ∀ i < m, u (i + 1) - T (u i) ∈ U) := by
  rfl

/-- Equivalence characterizing `Dynamics.IsNhdsChain`. -/
@[simp, grind =] lemma isNhdsChain_iff {T : X →L[𝕜] X} {U : Set X} {x y : X} {m : ℕ} {u : ℕ → X} :
    IsNhdsChain T U x y m u ↔ 1 ≤ m ∧ u 0 = x ∧ u m = y ∧ ∀ i < m, u (i + 1) - T (u i) ∈ U :=
  Iff.rfl

/-- One-based index characterization of `Dynamics.IsNhdsChain` over `Finset.Icc 1 m`. -/
lemma isNhdsChain_iff_Icc {T : X →L[𝕜] X} {U : Set X} {x y : X} {m : ℕ} {u : ℕ → X} :
    IsNhdsChain T U x y m u ↔
      1 ≤ m ∧ u 0 = x ∧ u m = y ∧ ∀ l ∈ Finset.Icc 1 m, u l - T (u (l - 1)) ∈ U := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h l hl; rw [Finset.mem_Icc] at hl
    simpa only [show l - 1 + 1 = l by omega] using h (l - 1) (by omega)
  · intro h i hi
    simpa only [Nat.add_sub_cancel] using h (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Enlarging the step set `U ⊆ V` preserves `Dynamics.IsNhdsChain`. -/
lemma IsNhdsChain.mono {T : X →L[𝕜] X} {U V : Set X} {x y : X} {m : ℕ} {u : ℕ → X}
    (hUV : U ⊆ V) (hu : IsNhdsChain T U x y m u) : IsNhdsChain T V x y m u :=
  ⟨hu.1, hu.2.1, hu.2.2.1, fun i hi ↦ hUV (hu.2.2.2 i hi)⟩

/-- If `0 ∈ U`, the constant zero sequence of length `1` is a `U`-chain from `0` to `0`. -/
lemma isNhdsChain_zero (T : X →L[𝕜] X) {U : Set X} (h0 : (0 : X) ∈ U) :
    IsNhdsChain T U 0 0 1 (fun _ ↦ 0) :=
  ⟨le_rfl, rfl, rfl, fun _ _ ↦ by simpa only [map_zero, sub_zero] using h0⟩

/-- If `0 ∈ U`, the exact forward orbit `i ↦ (T ^ i) x` of length `m ≥ 1` is a `U`-chain from `x`
to `(T ^ m) x`. -/
lemma isNhdsChain_orbit (T : X →L[𝕜] X) {U : Set X} (h0 : (0 : X) ∈ U) (x : X) {m : ℕ}
    (hm : 1 ≤ m) : IsNhdsChain T U x ((T ^ m) x) m (fun i ↦ (T ^ i) x) := by
  refine ⟨hm, by simp, rfl, fun i _ ↦ ?_⟩
  dsimp only; rw [pow_succ', mul_apply_eq_comp, sub_self]; exact h0

/-- Concatenating a `U`-chain of length `m₁` from `x` to `y` with a `U`-chain of length `m₂` from
`y` to `z` produces a `U`-chain of length `m₁ + m₂` from `x` to `z`. -/
lemma IsNhdsChain.append {T : X →L[𝕜] X} {U : Set X} {x y z : X} {m₁ m₂ : ℕ} {u v : ℕ → X}
    (hu : IsNhdsChain T U x y m₁ u) (hv : IsNhdsChain T U y z m₂ v) :
    IsNhdsChain T U x z (m₁ + m₂) (fun i ↦ if i ≤ m₁ then u i else v (i - m₁)) := by
  rcases hu with ⟨hm₁, hu0, hum₁, hstep₁⟩
  rcases hv with ⟨hm₂, hv0, hvm₂, hstep₂⟩
  refine ⟨by omega, by simp [hu0], ?_, fun i hi ↦ ?_⟩
  · have hnotle : ¬ m₁ + m₂ ≤ m₁ := by omega
    simp [hnotle, hvm₂]
  · dsimp only
    by_cases hlt : i < m₁
    · have hle1 : i + 1 ≤ m₁ := by omega
      have hle0 : i ≤ m₁ := by omega
      simpa only [hle1, hle0, ↓reduceIte] using hstep₁ i hlt
    · have hnotle1 : ¬ i + 1 ≤ m₁ := by omega
      have hsub_succ : i + 1 - m₁ = i - m₁ + 1 := by omega
      have hwi : (if i ≤ m₁ then u i else v (i - m₁)) = v (i - m₁) := by
        by_cases heq : i = m₁
        · simp [heq, hum₁, hv0]
        · have hnotle0 : ¬ i ≤ m₁ := by omega
          simp [hnotle0]
      simpa only [hnotle1, ↓reduceIte, hsub_succ, hwi] using hstep₂ (i - m₁) (by omega)

/-- Right zero-padding: any `U`-chain from `x` to `0` of length `m` extends to length `M ≥ m` when
`0 ∈ U`. -/
lemma IsNhdsChain.padRightZero {T : X →L[𝕜] X} {U : Set X} {x : X} {m M : ℕ} {u : ℕ → X}
    (hu : IsNhdsChain T U x 0 m u) (h0 : (0 : X) ∈ U) (hmM : m ≤ M) :
    IsNhdsChain T U x 0 M (fun i ↦ if i ≤ m then u i else 0) := by
  rcases hu with ⟨hm, hu0, hum, hstep⟩
  refine ⟨by omega, by simp [hu0], ?_, fun i hi ↦ ?_⟩
  · by_cases hMm : M ≤ m
    · simp [show M = m by omega, hum]
    · simp [hMm]
  · dsimp only
    by_cases hlt : i < m
    · have hle1 : i + 1 ≤ m := by omega
      have hle0 : i ≤ m := by omega
      simpa only [hle1, hle0, ↓reduceIte] using hstep i hlt
    · have hnotle1 : ¬ i + 1 ≤ m := by omega
      have hwi : (if i ≤ m then u i else 0) = 0 := by
        by_cases heq : i = m
        · simp [heq, hum]
        · simp [show ¬ i ≤ m by omega]
      simpa only [hnotle1, ↓reduceIte, hwi, map_zero, sub_zero] using h0

/-- Left zero-padding: any `U`-chain from `0` to `y` of length `m` extends at the start to length
`M ≥ m` when `0 ∈ U`. -/
lemma IsNhdsChain.padLeftZero {T : X →L[𝕜] X} {U : Set X} {y : X} {m M : ℕ} {u : ℕ → X}
    (hu : IsNhdsChain T U 0 y m u) (h0 : (0 : X) ∈ U) (hmM : m ≤ M) :
    IsNhdsChain T U 0 y M (fun i ↦ if i ≤ M - m then 0 else u (i - (M - m))) := by
  rcases hu with ⟨hm, hu0, hum, hstep⟩
  refine ⟨by omega, by simp, ?_, fun i hi ↦ ?_⟩
  · simp [show ¬ M ≤ M - m by omega, show M - (M - m) = m by omega, hum]
  · dsimp only
    by_cases hlt : i < M - m
    · have hle1 : i + 1 ≤ M - m := by omega
      have hle0 : i ≤ M - m := by omega
      simpa only [hle1, hle0, ↓reduceIte, map_zero, sub_zero] using h0
    · have hnotle1 : ¬ i + 1 ≤ M - m := by omega
      have hsub_succ : i + 1 - (M - m) = i - (M - m) + 1 := by omega
      have hwi : (if i ≤ M - m then 0 else u (i - (M - m))) = u (i - (M - m)) := by
        by_cases heq : i = M - m
        · simp [heq, hu0]
        · simp [show ¬ i ≤ M - m by omega]
      simpa only [hnotle1, ↓reduceIte, hsub_succ, hwi] using hstep (i - (M - m)) (by omega)

/-- A vector `x` chain-reaches `y` under `T : X →L[𝕜] X` if for every neighborhood `U ∈ 𝓝 (0 : X)`
there exists a finite `U`-chain for `T` from `x` to `y`. -/
def ChainReaches (T : X →L[𝕜] X) (x y : X) : Prop :=
  ∀ U ∈ 𝓝 (0 : X), ∃ m : ℕ, ∃ u : ℕ → X, IsNhdsChain T U x y m u

/-- Definitional equality for `Dynamics.ChainReaches`. -/
lemma chainReaches_def (T : X →L[𝕜] X) (x y : X) :
    ChainReaches T x y = (∀ U ∈ 𝓝 (0 : X), ∃ m : ℕ, ∃ u : ℕ → X, IsNhdsChain T U x y m u) := by
  rfl

/-- Equivalence characterizing `Dynamics.ChainReaches`. -/
@[simp, grind =] lemma chainReaches_iff {T : X →L[𝕜] X} {x y : X} :
    ChainReaches T x y ↔ ∀ U ∈ 𝓝 (0 : X), ∃ m : ℕ, ∃ u : ℕ → X, IsNhdsChain T U x y m u := Iff.rfl

/-- A vector `x ∈ X` is topologically chain recurrent for `T : X →L[𝕜] X` if `x` chain-reaches
itself under `T`. -/
def IsTopChainRecurrentVector (T : X →L[𝕜] X) (x : X) : Prop := ChainReaches T x x

/-- Definitional equality for `Dynamics.IsTopChainRecurrentVector`. -/
lemma isTopChainRecurrentVector_def (T : X →L[𝕜] X) (x : X) :
    IsTopChainRecurrentVector T x = ChainReaches T x x := by rfl

/-- Equivalence characterizing `Dynamics.IsTopChainRecurrentVector`. -/
@[simp, grind =] lemma isTopChainRecurrentVector_iff {T : X →L[𝕜] X} {x : X} :
    IsTopChainRecurrentVector T x ↔
      ∀ U ∈ 𝓝 (0 : X), ∃ m : ℕ, ∃ u : ℕ → X, IsNhdsChain T U x x m u := Iff.rfl

/-- A continuous linear operator `T : X →L[𝕜] X` is topologically chain recurrent if every vector
in `X` is chain recurrent for `T`. -/
def IsTopChainRecurrent (T : X →L[𝕜] X) : Prop := ∀ x : X, IsTopChainRecurrentVector T x

/-- Definitional equality for `Dynamics.IsTopChainRecurrent`. -/
lemma isTopChainRecurrent_def (T : X →L[𝕜] X) :
    IsTopChainRecurrent T = ∀ x : X, IsTopChainRecurrentVector T x := by rfl

/-- Equivalence characterizing `Dynamics.IsTopChainRecurrent`. -/
@[simp, grind =] lemma isTopChainRecurrent_iff {T : X →L[𝕜] X} :
    IsTopChainRecurrent T ↔ ∀ x : X, IsTopChainRecurrentVector T x := Iff.rfl

/-- Chain reachability is transitive via chain concatenation. -/
lemma ChainReaches.trans {T : X →L[𝕜] X} {x y z : X}
    (hxy : ChainReaches T x y) (hyz : ChainReaches T y z) : ChainReaches T x z := fun U hU ↦ by
  obtain ⟨m₁, u, hu⟩ := hxy U hU; obtain ⟨m₂, v, hv⟩ := hyz U hU
  exact ⟨m₁ + m₂, _, hu.append hv⟩

/-- Zero always chain-reaches zero under any continuous linear operator `T`. -/
lemma chainReaches_zero_zero (T : X →L[𝕜] X) : ChainReaches T 0 0 := fun _ hU ↦
  ⟨1, fun _ ↦ 0, isNhdsChain_zero T (mem_of_mem_nhds hU)⟩

/-- Zero is always a chain recurrent vector for any continuous linear operator `T`. -/
lemma isTopChainRecurrentVector_zero (T : X →L[𝕜] X) : IsTopChainRecurrentVector T 0 :=
  chainReaches_zero_zero T

/-- Every vector `x` chain-reaches `(T ^ m) x` for any positive iterate `1 ≤ m`. -/
lemma chainReaches_pow (T : X →L[𝕜] X) (x : X) {m : ℕ} (hm : 1 ≤ m) :
    ChainReaches T x ((T ^ m) x) := fun _ hU ↦
  ⟨m, fun i ↦ (T ^ i) x, isNhdsChain_orbit T (mem_of_mem_nhds hU) x hm⟩
end NhdsChains

/-! ### Telescoping perturbation formula -/

section Telescoping
variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- Exact finite-horizon telescoping identity expressing `u m` as `(T ^ m) (u 0)` plus the
propagated one-step perturbations `u (i + 1) - T (u i)` indexed over `Finset.range m`. -/
theorem eq_pow_add_sum_range_perturbation (T : X →L[𝕜] X) (u : ℕ → X) (m : ℕ) :
    u m = (T ^ m) (u 0) + ∑ i ∈ Finset.range m, (T ^ (m - 1 - i)) (u (i + 1) - T (u i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_apply_eq_self]
    have hmap : T (u m) = (T ^ (m + 1)) (u 0) +
        ∑ i ∈ Finset.range m, (T ^ (m - i)) (u (i + 1) - T (u i)) := by
      conv_lhs => rw [ih]
      rw [map_add, map_sum, ← mul_apply_eq_comp, ← pow_succ']
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [← mul_apply_eq_comp, ← pow_succ', show m - 1 - i + 1 = m - i by omega]
    rw [← add_assoc, ← hmap, add_sub_cancel]

/-- Reindexed finite-horizon telescoping identity ordered by ascending operator powers `T ^ l` for
`l ∈ Finset.range m`. -/
theorem eq_pow_add_sum_range_pow_perturbation (T : X →L[𝕜] X) (u : ℕ → X) (m : ℕ) :
    u m = (T ^ m) (u 0) + ∑ l ∈ Finset.range m, (T ^ l) (u (m - l) - T (u (m - 1 - l))) := by
  rw [eq_pow_add_sum_range_perturbation T u m]; congr 1
  let f : ℕ → X := fun l ↦ (T ^ l) (u (m - l) - T (u (m - 1 - l)))
  have hcongr : ∑ i ∈ Finset.range m, (T ^ (m - 1 - i)) (u (i + 1) - T (u i)) =
      ∑ i ∈ Finset.range m, f (m - 1 - i) := Finset.sum_congr rfl fun i hi ↦ by
    rw [Finset.mem_range] at hi
    simp only [f, show m - (m - 1 - i) = i + 1 by omega, show m - 1 - (m - 1 - i) = i by omega]
  rw [hcongr, Finset.sum_range_reflect]

/-- One-based telescoping identity over `Finset.Icc 1 m` via `u l - T (u (l - 1))`. -/
theorem eq_pow_add_sum_Icc_perturbation (T : X →L[𝕜] X) (u : ℕ → X) (m : ℕ) :
    u m = (T ^ m) (u 0) + ∑ l ∈ Finset.Icc 1 m, (T ^ (m - l)) (u l - T (u (l - 1))) := by
  rw [eq_pow_add_sum_range_perturbation T u m]; congr 1
  refine Finset.sum_nbij (fun i ↦ i + 1)
    (fun i hi ↦ by rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ by dsimp only at h; omega) (fun l hl ↦ ?_) fun i _ ↦ ?_
  · rw [Finset.mem_coe, Finset.mem_Icc] at hl
    exact ⟨l - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
  · simp only [show m - 1 - i = m - (i + 1) by omega, Nat.add_sub_cancel]

/-- Perturbation representation for a `U`-chain: if `u` is a `U`-chain from `x` to `y` of length
`m`, then `y = (T ^ m) x + ∑ l ∈ Finset.Icc 1 m, (T ^ (m - l)) (g l)` with `g l ∈ U`. -/
theorem IsNhdsChain.exists_perturbation_Icc {T : X →L[𝕜] X} {U : Set X} {x y : X} {m : ℕ}
    {u : ℕ → X} (h : IsNhdsChain T U x y m u) :
    ∃ g : ℕ → X, y = (T ^ m) x + ∑ l ∈ Finset.Icc 1 m, (T ^ (m - l)) (g l) ∧
      ∀ l ∈ Finset.Icc 1 m, g l ∈ U := by
  obtain ⟨_, hu0, hum, hstep⟩ := isNhdsChain_iff_Icc.mp h
  refine ⟨fun l ↦ u l - T (u (l - 1)), ?_, hstep⟩
  rw [← hum, ← hu0]; exact eq_pow_add_sum_Icc_perturbation T u m
end Telescoping

/-! ### Intertwining, topological and isometric conjugacy, closedness, and inversion symmetry -/

section IntertwiningAndClosedness

section Intertwining
variable {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]

private lemma IsNhdsChain.map_of_intertwine {T : X →L[𝕜] X} {S : Y →L[𝕜] Y} (f : X →L[𝕜] Y)
    (hf : ∀ x, f (T x) = S (f x)) {U : Set Y} {x y : X} {m : ℕ} {u : ℕ → X}
    (hu : IsNhdsChain T (f ⁻¹' U) x y m u) : IsNhdsChain S U (f x) (f y) m (fun i ↦ f (u i)) := by
  rcases hu with ⟨hm, hu0, hum, hstep⟩
  refine ⟨hm, by simp [hu0], by simp [hum], fun i hi ↦ ?_⟩
  have hmem : f (u (i + 1) - T (u i)) ∈ U := hstep i hi
  simpa only [map_sub, hf] using hmem

/-- A continuous linear map `f : X →L[𝕜] Y` intertwining `T` and `S` (`f ∘ T = S ∘ f`) pushes
forward `Dynamics.ChainReaches`. -/
theorem ChainReaches.map_of_intertwine {T : X →L[𝕜] X} {S : Y →L[𝕜] Y} (f : X →L[𝕜] Y)
    (hf : ∀ x, f (T x) = S (f x)) {x y : X} (h : ChainReaches T x y) :
    ChainReaches S (f x) (f y) := fun U hU ↦ by
  obtain ⟨m, u, hu⟩ := h (f ⁻¹' U)
    (f.continuous.continuousAt.preimage_mem_nhds (by simpa using hU))
  exact ⟨m, fun i ↦ f (u i), hu.map_of_intertwine f hf⟩

/-- A continuous linear map `f : X →L[𝕜] Y` intertwining `T` and `S` pushes forward chain recurrent
vectors. -/
theorem IsTopChainRecurrentVector.map_of_intertwine {T : X →L[𝕜] X} {S : Y →L[𝕜] Y} (f : X →L[𝕜] Y)
    (hf : ∀ x, f (T x) = S (f x)) {x : X} (h : IsTopChainRecurrentVector T x) :
    IsTopChainRecurrentVector S (f x) :=
  ChainReaches.map_of_intertwine f hf h

/-- Chain reachability is preserved under topological linear conjugacy `e ∘ T = S ∘ e`. -/
theorem chainReaches_iff_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x, e (T x) = S (e x)) {x y : X} :
    ChainReaches T x y ↔ ChainReaches S (e x) (e y) := by
  have hsymm : ∀ z, e.symm (S z) = T (e.symm z) := fun z ↦ e.injective (by simp [hconj])
  refine ⟨ChainReaches.map_of_intertwine (e : X →L[𝕜] Y) hconj, fun h ↦ ?_⟩
  simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
    h.map_of_intertwine (e.symm : Y →L[𝕜] X) hsymm

/-- Chain recurrence of vectors is preserved under topological linear conjugacy `e ∘ T = S ∘ e`. -/
theorem isTopChainRecurrentVector_iff_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x, e (T x) = S (e x)) {x : X} :
    IsTopChainRecurrentVector T x ↔ IsTopChainRecurrentVector S (e x) :=
  chainReaches_iff_of_conjugate hconj

/-- Operator chain recurrence is preserved under topological linear conjugacy `e ∘ T = S ∘ e`. -/
theorem isTopChainRecurrent_iff_of_conjugate {e : X ≃L[𝕜] Y} {T : X →L[𝕜] X} {S : Y →L[𝕜] Y}
    (hconj : ∀ x, e (T x) = S (e x)) : IsTopChainRecurrent T ↔ IsTopChainRecurrent S :=
  ⟨fun h y ↦ by simpa only [e.apply_symm_apply] using
    (isTopChainRecurrentVector_iff_of_conjugate hconj).mp (h (e.symm y)),
    fun h x ↦ (isTopChainRecurrentVector_iff_of_conjugate hconj).mpr (h (e x))⟩

/-- Explicit conjugation `(e : X →L[𝕜] Y).comp (T.comp (e.symm : Y →L[𝕜] X))` preserves
`Dynamics.ChainReaches`. -/
theorem chainReaches_conj_iff (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) (x y : X) :
    ChainReaches ((e : X →L[𝕜] Y).comp (T.comp (e.symm : Y →L[𝕜] X))) (e x) (e y) ↔
      ChainReaches T x y :=
  (chainReaches_iff_of_conjugate (e := e) (fun z ↦ by simp)).symm

/-- Explicit conjugation `(e : X →L[𝕜] Y).comp (T.comp (e.symm : Y →L[𝕜] X))` preserves chain
recurrent vectors. -/
theorem isTopChainRecurrentVector_conj_iff (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) (x : X) :
    IsTopChainRecurrentVector ((e : X →L[𝕜] Y).comp (T.comp (e.symm : Y →L[𝕜] X))) (e x) ↔
      IsTopChainRecurrentVector T x :=
  chainReaches_conj_iff e T x x

/-- Explicit conjugation `(e : X →L[𝕜] Y).comp (T.comp (e.symm : Y →L[𝕜] X))` preserves operator
chain recurrence. -/
theorem isTopChainRecurrent_conj_iff (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    IsTopChainRecurrent ((e : X →L[𝕜] Y).comp (T.comp (e.symm : Y →L[𝕜] X))) ↔
      IsTopChainRecurrent T :=
  (isTopChainRecurrent_iff_of_conjugate (e := e) (fun z ↦ by simp)).symm
end Intertwining

section IsometricConjugacy
variable {𝕜 X Y : Type*} [Semiring 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
  [SeminormedAddCommGroup Y] [Module 𝕜 Y]

/-- Linear isometry equivalences preserve `Dynamics.ChainReaches`. -/
theorem chainReaches_iff_of_linearIsometryEquiv (e : X ≃ₗᵢ[𝕜] Y) {T : X →L[𝕜] X}
    {S : Y →L[𝕜] Y} (hconj : ∀ x, e (T x) = S (e x)) {x y : X} :
    ChainReaches T x y ↔ ChainReaches S (e x) (e y) :=
  chainReaches_iff_of_conjugate (e := e.toContinuousLinearEquiv) hconj

/-- Linear isometry equivalences preserve chain recurrent vectors. -/
theorem isTopChainRecurrentVector_iff_of_linearIsometryEquiv (e : X ≃ₗᵢ[𝕜] Y) {T : X →L[𝕜] X}
    {S : Y →L[𝕜] Y} (hconj : ∀ x, e (T x) = S (e x)) {x : X} :
    IsTopChainRecurrentVector T x ↔ IsTopChainRecurrentVector S (e x) :=
  isTopChainRecurrentVector_iff_of_conjugate (e := e.toContinuousLinearEquiv) hconj

/-- Linear isometry equivalences preserve operator chain recurrence. -/
theorem isTopChainRecurrent_iff_of_linearIsometryEquiv (e : X ≃ₗᵢ[𝕜] Y) {T : X →L[𝕜] X}
    {S : Y →L[𝕜] Y} (hconj : ∀ x, e (T x) = S (e x)) :
    IsTopChainRecurrent T ↔ IsTopChainRecurrent S :=
  isTopChainRecurrent_iff_of_conjugate (e := e.toContinuousLinearEquiv) hconj
end IsometricConjugacy

section EndomorphismBasic
variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- Applying `T` preserves `Dynamics.ChainReaches`. -/
theorem ChainReaches.map {T : X →L[𝕜] X} {x y : X} (h : ChainReaches T x y) :
    ChainReaches T (T x) (T y) := h.map_of_intertwine T fun _ ↦ rfl

/-- Forward `T`-invariance of chain recurrent vectors: if `x` is chain recurrent for `T`, then
`T x` is chain recurrent for `T`. -/
theorem IsTopChainRecurrentVector.map {T : X →L[𝕜] X} {x : X}
    (hx : IsTopChainRecurrentVector T x) : IsTopChainRecurrentVector T (T x) :=
  ChainReaches.map hx
end EndomorphismBasic

section SubmoduleRestrict
variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- Chain reachability for the restriction `T.restrict hY` to a `T`-invariant submodule `Y` lifts
to chain reachability for `T` on the ambient space `X`. -/
theorem ChainReaches.of_restrict {T : X →L[𝕜] X} {Y : Submodule 𝕜 X} {hY : ∀ y ∈ Y, T y ∈ Y}
    {x y : Y} (h : ChainReaches (T.restrict hY) x y) : ChainReaches T (x : X) (y : X) :=
  h.map_of_intertwine Y.subtypeL fun _ ↦ rfl

/-- Every chain recurrent vector of `T.restrict hY` on a `T`-invariant submodule `Y` is chain
recurrent for `T` on the ambient space `X`. -/
theorem IsTopChainRecurrentVector.of_restrict {T : X →L[𝕜] X} {Y : Submodule 𝕜 X}
    {hY : ∀ y ∈ Y, T y ∈ Y} {x : Y} (hx : IsTopChainRecurrentVector (T.restrict hY) x) :
    IsTopChainRecurrentVector T (x : X) :=
  ChainReaches.of_restrict hx
end SubmoduleRestrict

section InversionSymmetry
variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [ContinuousNeg X]

private lemma chainReaches_symm_of_chainReaches (e : X ≃L[𝕜] X) {x y : X}
    (h : ChainReaches (e : X →L[𝕜] X) x y) :
    ChainReaches (e.symm : X →L[𝕜] X) y x := fun U hU ↦ by
  let g : X → X := fun z ↦ -e.symm z
  have hg_cont : Continuous g := continuous_neg.comp e.symm.continuous
  obtain ⟨m, u, hm, hu0, hum, hstep⟩ :=
    h (g ⁻¹' U) (hg_cont.continuousAt.preimage_mem_nhds (by simpa [g] using hU))
  refine ⟨m, fun j ↦ u (m - j), hm, by simp [hum], by simp [hu0], fun j hj ↦ ?_⟩
  dsimp only
  rw [show m - (j + 1) = m - 1 - j by omega, show m - j = m - 1 - j + 1 by omega]
  have hmem : -e.symm (u (m - 1 - j + 1) - e (u (m - 1 - j))) ∈ U := hstep (m - 1 - j) (by omega)
  simp only [ContinuousLinearEquiv.coe_coe]
  rwa [show u (m - 1 - j) - e.symm (u (m - 1 - j + 1)) =
    -e.symm (u (m - 1 - j + 1) - e (u (m - 1 - j))) by
    rw [map_sub, ContinuousLinearEquiv.symm_apply_apply, neg_sub]]

/-- Under `e : X ≃L[𝕜] X`, `y` chain-reaches `x` for `e.symm` iff `x` chain-reaches `y` for `e`. -/
theorem chainReaches_symm_iff (e : X ≃L[𝕜] X) (x y : X) :
    ChainReaches (e.symm : X →L[𝕜] X) y x ↔ ChainReaches (e : X →L[𝕜] X) x y :=
  ⟨fun h ↦ by simpa only [ContinuousLinearEquiv.symm_symm] using
    chainReaches_symm_of_chainReaches e.symm h, chainReaches_symm_of_chainReaches e⟩

/-- Inversion symmetry of chain recurrent vectors for `e : X ≃L[𝕜] X`. -/
theorem isTopChainRecurrentVector_symm_iff (e : X ≃L[𝕜] X) (x : X) :
    IsTopChainRecurrentVector (e.symm : X →L[𝕜] X) x ↔
      IsTopChainRecurrentVector (e : X →L[𝕜] X) x :=
  chainReaches_symm_iff e x x

/-- Inversion symmetry of operator chain recurrence for `e : X ≃L[𝕜] X`. -/
theorem isTopChainRecurrent_symm_iff (e : X ≃L[𝕜] X) :
    IsTopChainRecurrent (e.symm : X →L[𝕜] X) ↔ IsTopChainRecurrent (e : X →L[𝕜] X) := by
  simp only [isTopChainRecurrent_iff, isTopChainRecurrentVector_symm_iff]

/-- If `x` is chain recurrent for `e : X ≃L[𝕜] X`, then `e.symm x` is also chain recurrent for
`e`. -/
theorem IsTopChainRecurrentVector.symm_map {e : X ≃L[𝕜] X} {x : X}
    (hx : IsTopChainRecurrentVector (e : X →L[𝕜] X) x) :
    IsTopChainRecurrentVector (e : X →L[𝕜] X) (e.symm x) :=
  (isTopChainRecurrentVector_symm_iff e (e.symm x)).mp
    (((isTopChainRecurrentVector_symm_iff e x).mpr hx).map)
end InversionSymmetry

section ClosedSet
variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [IsTopologicalAddGroup X]

private lemma exists_symm_add_nhds_zero {U : Set X} (hU : U ∈ 𝓝 (0 : X)) :
    ∃ V ∈ 𝓝 (0 : X), (0 : X) ∈ V ∧ (∀ v ∈ V, -v ∈ V) ∧ ∀ a ∈ V, ∀ b ∈ V, a + b ∈ U := by
  have hadd : Tendsto (fun p : X × X ↦ p.1 + p.2) (𝓝 ((0 : X), (0 : X))) (𝓝 (0 : X)) := by
    simpa only [add_zero] using continuous_add.tendsto ((0 : X), (0 : X))
  rw [nhds_prod_eq] at hadd
  obtain ⟨V₀, hV₀, hV₀U⟩ := Filter.mem_prod_self_iff.mp (hadd hU)
  let V : Set X := V₀ ∩ Neg.neg ⁻¹' V₀
  have hV : V ∈ 𝓝 (0 : X) :=
    Filter.inter_mem hV₀ (continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hV₀))
  refine ⟨V, hV, mem_of_mem_nhds hV, fun v hv ↦ ⟨hv.2, by simpa only [Set.mem_preimage,
    neg_neg] using hv.1⟩, fun a ha b hb ↦ @hV₀U (a, b) ⟨ha.1, hb.1⟩⟩

/-- On any topological additive group module, the set of chain recurrent vectors for `T` is
closed. -/
theorem isClosed_setOf_isTopChainRecurrentVector (T : X →L[𝕜] X) :
    IsClosed {x : X | IsTopChainRecurrentVector T x} := by
  rw [← closure_subset_iff_isClosed]; intro x hx U hU
  obtain ⟨V, hV, h0V, hVsymm, hVVU⟩ := exists_symm_add_nhds_zero hU
  have hW : V ∩ T ⁻¹' V ∈ 𝓝 (0 : X) :=
    Filter.inter_mem hV (T.continuous.continuousAt.preimage_mem_nhds (by simpa using hV))
  have hsub_nhds : (fun z : X ↦ z - x) ⁻¹' (V ∩ T ⁻¹' V) ∈ 𝓝 x :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨z, ⟨hzW, hzT⟩, hzCR⟩ := mem_closure_iff_nhds.mp hx _ hsub_nhds
  obtain ⟨m, u, hu⟩ := hzCR V hV
  let w : ℕ → X := fun i ↦ if i ≤ m then u i else u (i - m)
  have hu2 : IsNhdsChain T V z z (m + m) w := hu.append hu
  rcases hu2 with ⟨_, hu2_0, hu2_end, hstep2⟩
  have hm1 : 1 ≤ m := hu.1
  let m' : ℕ := m + m
  let v : ℕ → X := fun i ↦ if i = 0 ∨ i = m' then x else w i
  refine ⟨m', v, by omega, by simp [v], by simp [v], fun i hi ↦ ?_⟩
  by_cases hi0 : i = 0
  · subst hi0
    have h1_m' : (1 : ℕ) ≠ m' := by omega
    rw [Nat.zero_add, show v 1 = w 1 by simp [v, h1_m'], show v 0 = x by simp [v],
      show w 1 - T x = (w 1 - T z) + T (z - x) by rw [map_sub]; abel]
    exact hVVU _ (by simpa only [hu2_0] using hstep2 0 (by omega)) _ hzT
  · by_cases hi_last : i + 1 = m'
    · have hi_m' : i ≠ m' := by omega
      have hwm' : w m' = z := hu2_end
      rw [show v (i + 1) = x by simp [v, hi_last], show v i = w i by simp [v, hi0, hi_m'],
        show x - T (w i) = -(z - x) + (w m' - T (w i)) by rw [hwm']; abel]
      exact hVVU _ (hVsymm _ hzW) _ (by simpa only [hi_last] using hstep2 i hi)
    · have hi_m' : i ≠ m' := by omega
      rw [show v (i + 1) = w (i + 1) by simp [v, hi_last], show v i = w i by simp [v, hi0, hi_m']]
      simpa only [add_zero] using hVVU _ (hstep2 i hi) 0 h0V
end ClosedSet

section DensePromote
variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [IsTopologicalAddGroup X]

/-- If `T.restrict hY` is chain recurrent on a dense `T`-invariant submodule `Y`, then `T` is chain
recurrent on `X`. -/
theorem IsTopChainRecurrent.of_restrict_of_dense {T : X →L[𝕜] X} {Y : Submodule 𝕜 X}
    (hY : ∀ y ∈ Y, T y ∈ Y) (hdense : Dense (Y : Set X))
    (hTR : IsTopChainRecurrent (T.restrict hY)) : IsTopChainRecurrent T := fun x ↦
  closure_minimal (fun y hy ↦ IsTopChainRecurrentVector.of_restrict (hTR ⟨y, hy⟩))
    (isClosed_setOf_isTopChainRecurrentVector T) (hdense x)
end DensePromote

end IntertwiningAndClosedness

end Dynamics
