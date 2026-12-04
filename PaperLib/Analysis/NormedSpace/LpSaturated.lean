module

public import PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed
public import TauCeti.Analysis.Normed.Lp.Basis

import Mathlib.Analysis.Normed.Module.Bases
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Lp.Reflexive

/-!
# Block Sequences of Schauder Bases and $\ell^p$-Saturated Normed Spaces

This module develops block sequences of Schauder bases, $\ell^p$-saturated normed spaces,
small-perturbation criteria for $\ell^p$ basic sequences, and canonical positive and negative
saturation witnesses on sequence spaces under standard Lean axioms:

1. **Block sequences of Schauder bases** (`NormedSpace.IsBlockSeqOf`,
   `NormedSpace.IsNormalizedBlockSeqOf`): finite nonzero linear combinations supported on strictly
   increasing disjoint index intervals `Finset.Icc (m k) (n k)`, together with linear independence
   (`NormedSpace.IsBlockSeqOf.linearIndependent`) and block transitivity
   (`NormedSpace.IsBlockSeqOf.of_block`).
2. **$\ell^p$-saturated normed spaces** (`NormedSpace.IsLpSaturated`): every infinite-dimensional
   closed submodule `Y ≤ X` contains an infinite-dimensional closed submodule `Z ≤ Y` topologically
   linearly isomorphic to `ℓ^p(ℕ, 𝕜)`, invariant under continuous linear equivalences
   (`NormedSpace.isLpSaturated_congr`) and hereditary to closed submodules
   (`NormedSpace.IsLpSaturated.closedSubmodule`).
3. **Banach-space saturation and small-perturbation criteria**:
   `Submodule.nonempty_continuousLinearEquiv_lp_of_isQuasiEquivalentSeq`,
   `NormedSpace.isLpSaturated_of_forall_exists_seq_isQuasiEquivalentSeq_lp`, and the
   Bessaga--Pełczyński small-perturbation theorem against the canonical coordinate basis of `ℓ^p`
   (`NormedSpace.IsQuasiEquivalentSeq.of_tsum_norm_sub_lt_lp`).
4. **Canonical witnesses and sharpness**: every `ℓ^p(ℕ, 𝕜)` for `1 ≤ p < ∞` over `ℝ` or `ℂ` is
   `ℓ^p`-saturated (`lp.isLpSaturated`, proved via gliding-hump extraction of an almost-block
   sequence and small perturbation), whereas `ℓ^1(ℕ, ℝ)` is not `ℓ^2`-saturated
   (`lp.not_isLpSaturated_one_two`, proved via non-reflexivity and Schur's property of `ℓ^1`).

## Main declarations

- `NormedSpace.IsBlockSeqOf`, `NormedSpace.isBlockSeqOf_def`, `NormedSpace.isBlockSeqOf_iff`,
  `NormedSpace.IsBlockSeqOf.ne_zero`, `NormedSpace.IsBlockSeqOf.linearIndependent`,
  `NormedSpace.IsBlockSeqOf.of_block`
- `NormedSpace.IsNormalizedBlockSeqOf`, `NormedSpace.isNormalizedBlockSeqOf_def`,
  `NormedSpace.isNormalizedBlockSeqOf_iff`, `NormedSpace.IsNormalizedBlockSeqOf.isBlockSeqOf`,
  `NormedSpace.IsNormalizedBlockSeqOf.norm_eq_one`, `NormedSpace.IsNormalizedBlockSeqOf.of_block`
- `NormedSpace.IsLpSaturated`, `NormedSpace.isLpSaturated_def`, `NormedSpace.isLpSaturated_iff`,
  `NormedSpace.IsLpSaturated.of_continuousLinearEquiv`, `NormedSpace.isLpSaturated_congr`,
  `NormedSpace.IsLpSaturated.closedSubmodule`
- `Submodule.nonempty_continuousLinearEquiv_lp_of_isQuasiEquivalentSeq`,
  `NormedSpace.isLpSaturated_of_forall_exists_seq_isQuasiEquivalentSeq_lp`,
  `NormedSpace.IsQuasiEquivalentSeq.of_tsum_norm_sub_lt_lp`
- `lp.norm_sum_of_isNormalizedBlockSeqOf`, `lp.isQuasiEquivalentSeq_of_isNormalizedBlockSeqOf`,
  `lp.isLpSaturated`, `lp.not_isLpSaturated_one_two`

## Source correspondence

- F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Graduate Texts in Mathematics,
  vol. 233, Springer, 2006, Chapter 2.
-/

public section

noncomputable section

open Filter Finset Function Module Set Submodule Topology
open scoped BigOperators ENNReal NNReal lp

/-! ### Section 1: Block Sequences of Schauder Bases -/

namespace NormedSpace

section BlockSeq

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A sequence `u : ℕ → X` is a **block sequence** of a Schauder basis `b : SchauderBasis 𝕜 X`
if there exist block endpoints `m n : ℕ → ℕ` and scalar coefficients `c : ℕ → 𝕜` such that `m` is
strictly monotone, `m k ≤ n k < m (k + 1)` for every `k`, each `u k` equals the finite block sum
`∑ i ∈ Finset.Icc (m k) (n k), c i • b i`, and every `u k` is nonzero. -/
def IsBlockSeqOf (b : SchauderBasis 𝕜 X) (u : ℕ → X) : Prop :=
  ∃ (m n : ℕ → ℕ) (c : ℕ → 𝕜),
    StrictMono m ∧
    (∀ k, m k ≤ n k ∧ n k < m (k + 1)) ∧
    (∀ k, u k = ∑ i ∈ Finset.Icc (m k) (n k), c i • b i) ∧
    ∀ k, u k ≠ 0

/-- A sequence `u : ℕ → X` is a **normalized block sequence** of `b : SchauderBasis 𝕜 X` if it is a
block sequence of `b` and satisfies `‖u k‖ = 1` for every `k : ℕ`. -/
def IsNormalizedBlockSeqOf (b : SchauderBasis 𝕜 X) (u : ℕ → X) : Prop :=
  IsBlockSeqOf b u ∧ ∀ k, ‖u k‖ = 1

/-- Defining formula for `NormedSpace.IsBlockSeqOf`. -/
theorem isBlockSeqOf_def (b : SchauderBasis 𝕜 X) (u : ℕ → X) :
    IsBlockSeqOf b u =
      ∃ (m n : ℕ → ℕ) (c : ℕ → 𝕜),
        StrictMono m ∧
        (∀ k, m k ≤ n k ∧ n k < m (k + 1)) ∧
        (∀ k, u k = ∑ i ∈ Finset.Icc (m k) (n k), c i • b i) ∧
        ∀ k, u k ≠ 0 :=
  (rfl)

@[simp, grind =]
theorem isBlockSeqOf_iff {b : SchauderBasis 𝕜 X} {u : ℕ → X} :
    IsBlockSeqOf b u ↔
      ∃ (m n : ℕ → ℕ) (c : ℕ → 𝕜),
        StrictMono m ∧
        (∀ k, m k ≤ n k ∧ n k < m (k + 1)) ∧
        (∀ k, u k = ∑ i ∈ Finset.Icc (m k) (n k), c i • b i) ∧
        ∀ k, u k ≠ 0 :=
  Iff.rfl

/-- Defining formula for `NormedSpace.IsNormalizedBlockSeqOf`. -/
theorem isNormalizedBlockSeqOf_def (b : SchauderBasis 𝕜 X) (u : ℕ → X) :
    IsNormalizedBlockSeqOf b u = (IsBlockSeqOf b u ∧ ∀ k, ‖u k‖ = 1) :=
  (rfl)

@[simp, grind =]
theorem isNormalizedBlockSeqOf_iff {b : SchauderBasis 𝕜 X} {u : ℕ → X} :
    IsNormalizedBlockSeqOf b u ↔ IsBlockSeqOf b u ∧ ∀ k, ‖u k‖ = 1 :=
  Iff.rfl

/-- Every term of a block sequence is nonzero. -/
theorem IsBlockSeqOf.ne_zero {b : SchauderBasis 𝕜 X} {u : ℕ → X}
    (hu : IsBlockSeqOf b u) (k : ℕ) : u k ≠ 0 := by
  rcases hu with ⟨_, _, _, _, _, _, hu0⟩
  exact hu0 k

/-- Underlying block sequence of a normalized block sequence. -/
theorem IsNormalizedBlockSeqOf.isBlockSeqOf {b : SchauderBasis 𝕜 X} {u : ℕ → X}
    (hu : IsNormalizedBlockSeqOf b u) : IsBlockSeqOf b u :=
  hu.1

/-- Unit-norm property of a normalized block sequence. -/
theorem IsNormalizedBlockSeqOf.norm_eq_one {b : SchauderBasis 𝕜 X} {u : ℕ → X}
    (hu : IsNormalizedBlockSeqOf b u) (k : ℕ) : ‖u k‖ = 1 :=
  hu.2 k

private lemma block_lt_of_lt {m n : ℕ → ℕ} (hm : StrictMono m)
    (hmn : ∀ k, m k ≤ n k ∧ n k < m (k + 1)) {j₁ j₂ : ℕ} (h : j₁ < j₂) :
    n j₁ < m j₂ :=
  lt_of_lt_of_le (hmn j₁).2 (hm.monotone (Nat.succ_le_of_lt h))

private lemma block_disjoint {m n : ℕ → ℕ} (hm : StrictMono m)
    (hmn : ∀ k, m k ≤ n k ∧ n k < m (k + 1)) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (Finset.Icc (m j₁) (n j₁)) (Finset.Icc (m j₂) (n j₂)) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [Finset.mem_Icc] at hi₁ hi₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd (block_lt_of_lt hm hmn hlt) (not_lt.mpr (hi₂.1.trans hi₁.2))
  · exact absurd (block_lt_of_lt hm hmn hgt) (not_lt.mpr (hi₁.1.trans hi₂.2))

private lemma block_index_unique {m n : ℕ → ℕ} (hm : StrictMono m)
    (hmn : ∀ k, m k ≤ n k ∧ n k < m (k + 1)) {j₁ j₂ i : ℕ}
    (hi₁ : i ∈ Finset.Icc (m j₁) (n j₁)) (hi₂ : i ∈ Finset.Icc (m j₂) (n j₂)) :
    j₁ = j₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (block_disjoint hm hmn hne) hi₁ hi₂

/-- Every block sequence of a Schauder basis is linearly independent over `𝕜`. -/
theorem IsBlockSeqOf.linearIndependent {b : SchauderBasis 𝕜 X} {u : ℕ → X}
    (hu : IsBlockSeqOf b u) : LinearIndependent 𝕜 u := by
  rcases hu with ⟨m, n, c, hm, hmn, hu_eq, hu0⟩
  rw [linearIndependent_iff']
  intro s a hsum k hk
  by_contra hak
  have hex : ∃ i ∈ Finset.Icc (m k) (n k), c i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu0 k
    rw [hu_eq k]
    exact Finset.sum_eq_zero fun i hi ↦ by simp [hall i hi]
  rcases hex with ⟨i₀, hi₀, hci₀⟩
  have hcoord_uk : b.coord i₀ (u k) = c i₀ := by
    rw [hu_eq k]
    exact b.coord_sum c hi₀
  have hcoord_other : ∀ j ∈ s, j ≠ k → b.coord i₀ (u j) = 0 := by
    intro j _ hjk
    have hi₀_not : i₀ ∉ Finset.Icc (m j) (n j) :=
      Finset.disjoint_left.mp (block_disjoint hm hmn hjk.symm) hi₀
    rw [hu_eq j, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i₀ ≠ i := fun h ↦ hi₀_not (h ▸ hi)
    simp [b.ortho, hij]
  have h0 : b.coord i₀ (∑ j ∈ s, a j • u j) = 0 := by rw [hsum, map_zero]
  rw [map_sum, Finset.sum_eq_single k] at h0
  · rw [map_smul, hcoord_uk, smul_eq_mul, mul_eq_zero] at h0
    exact h0.elim hak hci₀
  · intro j hjs hjk
    rw [map_smul, hcoord_other j hjs hjk, smul_zero]
  · intro hks
    exact absurd hk hks

/-- **Transitivity of block sequences**: any sequence `v : ℕ → X` formed as nonzero disjoint
ordered finite block combinations of a block sequence `u` of `b` is itself a block sequence of
`b`. -/
theorem IsBlockSeqOf.of_block {b : SchauderBasis 𝕜 X} {u v : ℕ → X}
    (hu : IsBlockSeqOf b u) {p q : ℕ → ℕ} {d : ℕ → 𝕜}
    (hp : StrictMono p) (hpq : ∀ k, p k ≤ q k ∧ q k < p (k + 1))
    (hv : ∀ k, v k = ∑ j ∈ Finset.Icc (p k) (q k), d j • u j)
    (hv0 : ∀ k, v k ≠ 0) :
    IsBlockSeqOf b v := by
  classical
  rcases hu with ⟨m, n, c, hm, hmn, hu_eq, _⟩
  let m' : ℕ → ℕ := fun k ↦ m (p k)
  let n' : ℕ → ℕ := fun k ↦ n (q k)
  let c' : ℕ → 𝕜 := fun i ↦
    if h : ∃ j, i ∈ Finset.Icc (m j) (n j) then d (Classical.choose h) * c i else 0
  refine ⟨m', n', c', hm.comp hp, fun k ↦ ?_, fun k ↦ ?_, hv0⟩
  · exact ⟨(hm.monotone (hpq k).1).trans (hmn (q k)).1, block_lt_of_lt hm hmn (hpq k).2⟩
  · let S : Finset ℕ := (Finset.Icc (p k) (q k)).biUnion fun j ↦ Finset.Icc (m j) (n j)
    have hS_sub : S ⊆ Finset.Icc (m' k) (n' k) := by
      intro i hi
      rcases Finset.mem_biUnion.mp hi with ⟨j, hj, hij⟩
      rw [Finset.mem_Icc] at hj hij ⊢
      refine ⟨(hm.monotone hj.1).trans hij.1, hij.2.trans ?_⟩
      rcases eq_or_lt_of_le hj.2 with rfl | hlt
      · exact le_rfl
      · exact (block_lt_of_lt hm hmn hlt).le.trans (hmn (q k)).1
    have hS_zero : ∀ i ∈ Finset.Icc (m' k) (n' k), i ∉ S → c' i • b i = 0 := by
      intro i hi hiS
      have hno : ¬∃ j, i ∈ Finset.Icc (m j) (n j) := by
        rintro ⟨j, hij⟩
        apply hiS
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hij⟩
        · by_contra hlt
          have h1 := block_lt_of_lt hm hmn (not_le.mp hlt)
          exact absurd h1 (not_lt.mpr ((Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hij).2))
        · by_contra hgt
          have h1 := block_lt_of_lt hm hmn (not_le.mp hgt)
          exact absurd h1 (not_lt.mpr ((Finset.mem_Icc.mp hij).1.trans (Finset.mem_Icc.mp hi).2))
      dsimp only [c']
      split_ifs
      exact zero_smul 𝕜 (b i)
    have hdisj : (↑(Finset.Icc (p k) (q k)) : Set ℕ).PairwiseDisjoint
        (fun j ↦ Finset.Icc (m j) (n j)) :=
      fun _ _ _ _ hne ↦ block_disjoint hm hmn hne
    rw [hv k, ← Finset.sum_subset hS_sub hS_zero, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hu_eq j, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hij ↦ ?_
    have hex : ∃ j', i ∈ Finset.Icc (m j') (n j') := ⟨j, hij⟩
    have hchoose : Classical.choose hex = j :=
      block_index_unique hm hmn (Classical.choose_spec hex) hij
    simp only [c', hex, ↓reduceDIte, hchoose, mul_smul]

/-- Any unit-normalized sequence formed as disjoint ordered finite block combinations of a block
sequence `u` of `b` is a normalized block sequence of `b`. -/
theorem IsNormalizedBlockSeqOf.of_block {b : SchauderBasis 𝕜 X} {u v : ℕ → X}
    (hu : IsBlockSeqOf b u) {p q : ℕ → ℕ} {d : ℕ → 𝕜}
    (hp : StrictMono p) (hpq : ∀ k, p k ≤ q k ∧ q k < p (k + 1))
    (hv : ∀ k, v k = ∑ j ∈ Finset.Icc (p k) (q k), d j • u j)
    (hv_norm : ∀ k, ‖v k‖ = 1) :
    IsNormalizedBlockSeqOf b v :=
  ⟨hu.of_block hp hpq hv fun k hk0 ↦ by
    have h1 := hv_norm k; rw [hk0, norm_zero] at h1; exact zero_ne_one h1, hv_norm⟩

end BlockSeq

/-! ### Section 2: `ℓ^p`-Saturated Normed Spaces -/

section Defs

/-- A normed space `X` over `𝕜` is **`ℓ^p`-saturated** (`1 ≤ p ≤ ∞`) if every infinite-dimensional
closed submodule `Y` of `X` contains an infinite-dimensional closed submodule `Z ≤ Y` that is
topologically linearly isomorphic to `ℓ^p(ℕ, 𝕜)`. -/
def IsLpSaturated (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ Y : Submodule 𝕜 X, IsClosed (Y : Set X) → ¬FiniteDimensional 𝕜 Y →
    ∃ Z : Submodule 𝕜 X, Z ≤ Y ∧ IsClosed (Z : Set X) ∧ ¬FiniteDimensional 𝕜 Z ∧
      Nonempty (Z ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p)

end Defs

section Basic

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Defining formula for `NormedSpace.IsLpSaturated`. -/
theorem isLpSaturated_def :
    IsLpSaturated 𝕜 X p =
      ∀ Y : Submodule 𝕜 X, IsClosed (Y : Set X) → ¬FiniteDimensional 𝕜 Y →
        ∃ Z : Submodule 𝕜 X, Z ≤ Y ∧ IsClosed (Z : Set X) ∧ ¬FiniteDimensional 𝕜 Z ∧
          Nonempty (Z ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p) :=
  (rfl)

@[simp, grind =]
theorem isLpSaturated_iff :
    IsLpSaturated 𝕜 X p ↔
      ∀ Y : Submodule 𝕜 X, IsClosed (Y : Set X) → ¬FiniteDimensional 𝕜 Y →
        ∃ Z : Submodule 𝕜 X, Z ≤ Y ∧ IsClosed (Z : Set X) ∧ ¬FiniteDimensional 𝕜 Z ∧
          Nonempty (Z ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p) :=
  Iff.rfl

private def submoduleMapContinuousLinearEquiv (e : X ≃L[𝕜] Y) (U : Submodule 𝕜 X) :
    U ≃L[𝕜] U.map e.toLinearMap :=
  ContinuousLinearEquiv.equivOfInverse
    ((e.toContinuousLinearMap.comp U.subtypeL).codRestrict (U.map e.toLinearMap) fun u ↦
      ⟨u.1, u.2, rfl⟩)
    ((e.symm.toContinuousLinearMap.comp (U.map e.toLinearMap).subtypeL).codRestrict U
      fun ⟨_, ⟨u, hu, rfl⟩⟩ ↦ by simpa using hu)
    (fun u ↦ Subtype.ext (e.symm_apply_apply u.1))
    (fun ⟨_, ⟨u, _, rfl⟩⟩ ↦ Subtype.ext (e.apply_symm_apply (e u)))

/-- `ℓ^p`-saturation is preserved by continuous linear equivalences. -/
theorem IsLpSaturated.of_continuousLinearEquiv (hX : IsLpSaturated 𝕜 X p) (e : X ≃L[𝕜] Y) :
    IsLpSaturated 𝕜 Y p := by
  intro W hW_closed hW_inf
  let W₀ : Submodule 𝕜 X := W.comap e.toLinearMap
  let eW : W₀ ≃L[𝕜] W :=
    ContinuousLinearEquiv.equivOfInverse
      ((e.toContinuousLinearMap.comp W₀.subtypeL).codRestrict W fun w ↦ w.2)
      ((e.symm.toContinuousLinearMap.comp W.subtypeL).codRestrict W₀ fun w ↦ by
        change e (e.symm w.1) ∈ W; simp)
      (fun w ↦ Subtype.ext (e.symm_apply_apply w.1))
      (fun w ↦ Subtype.ext (e.apply_symm_apply w.1))
  have hW₀_inf : ¬FiniteDimensional 𝕜 W₀ := fun hfin ↦ by
    have : Module.Finite 𝕜 W₀ := hfin; exact hW_inf eW.toLinearEquiv.finiteDimensional
  obtain ⟨Z₀, hZ₀_le, hZ₀_closed, hZ₀_inf, ⟨f⟩⟩ :=
    hX W₀ (hW_closed.preimage e.continuous) hW₀_inf
  let Z : Submodule 𝕜 Y := Z₀.map e.toLinearMap
  have hZ_eq : (Z : Set Y) = e.symm ⁻¹' (Z₀ : Set X) := by
    ext y; change (∃ x ∈ Z₀, e x = y) ↔ e.symm y ∈ Z₀
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  let eZ : Z₀ ≃L[𝕜] Z := submoduleMapContinuousLinearEquiv e Z₀
  refine ⟨Z, ?_, hZ_eq ▸ hZ₀_closed.preimage e.symm.continuous,
    fun hfin ↦ ?_, ⟨eZ.symm.trans f⟩⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hZ₀_le hx
  · have : Module.Finite 𝕜 Z := hfin; exact hZ₀_inf eZ.symm.toLinearEquiv.finiteDimensional

/-- Continuous linear equivalences preserve `ℓ^p`-saturation in both directions. -/
theorem isLpSaturated_congr (e : X ≃L[𝕜] Y) : IsLpSaturated 𝕜 X p ↔ IsLpSaturated 𝕜 Y p :=
  ⟨fun h ↦ h.of_continuousLinearEquiv e, fun h ↦ h.of_continuousLinearEquiv e.symm⟩

/-- Every closed submodule of an `ℓ^p`-saturated normed space is `ℓ^p`-saturated. -/
theorem IsLpSaturated.closedSubmodule (hX : IsLpSaturated 𝕜 X p) (W : Submodule 𝕜 X)
    (hW : IsClosed (W : Set X)) : IsLpSaturated 𝕜 W p := by
  intro V hV_closed hV_inf
  let V₁ : Submodule 𝕜 X := V.map W.subtype
  have hV₁_eq : (V₁ : Set X) = Subtype.val '' (V : Set W) := rfl
  have hV₁_closed : IsClosed (V₁ : Set X) :=
    hV₁_eq ▸ hW.isClosedEmbedding_subtypeVal.isClosedMap (V : Set W) hV_closed
  have hV₁_sub_W : V₁ ≤ W := fun x hx ↦ by rcases hx with ⟨w, _, hw⟩; exact hw ▸ w.2
  let eV : V ≃L[𝕜] V₁ :=
    ContinuousLinearEquiv.equivOfInverse
      ((W.subtypeL.comp V.subtypeL).codRestrict V₁ fun v ↦ ⟨v.1, v.2, rfl⟩)
      ((V₁.subtypeL.codRestrict W fun x ↦ hV₁_sub_W x.2).codRestrict V fun x ↦ by
        rcases x.2 with ⟨w, hwV, hw⟩
        change ⟨x.1, hV₁_sub_W x.2⟩ ∈ V
        exact (Subtype.ext hw : w = ⟨x.1, hV₁_sub_W x.2⟩) ▸ hwV)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hV₁_inf : ¬FiniteDimensional 𝕜 V₁ := fun hfin ↦ by
    have : Module.Finite 𝕜 V₁ := hfin; exact hV_inf eV.symm.toLinearEquiv.finiteDimensional
  obtain ⟨Z₁, hZ₁_le, hZ₁_closed, hZ₁_inf, ⟨f⟩⟩ := hX V₁ hV₁_closed hV₁_inf
  let Z : Submodule 𝕜 W := Z₁.comap W.subtype
  have hZ₁_sub_W : Z₁ ≤ W := fun x hx ↦ hV₁_sub_W (hZ₁_le hx)
  let eZ : Z ≃L[𝕜] Z₁ :=
    ContinuousLinearEquiv.equivOfInverse
      ((W.subtypeL.comp Z.subtypeL).codRestrict Z₁ fun z ↦ z.2)
      ((Z₁.subtypeL.codRestrict W fun z ↦ hZ₁_sub_W z.2).codRestrict Z fun z ↦ z.2)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨Z, fun w hw ↦ ?_, hZ₁_closed.preimage continuous_subtype_val,
    fun hfin ↦ ?_, ⟨eZ.trans f⟩⟩
  · rcases hZ₁_le hw with ⟨w', hw', hww'⟩; exact Subtype.ext hww' ▸ hw'
  · have : Module.Finite 𝕜 Z := hfin; exact hZ₁_inf eZ.toLinearEquiv.finiteDimensional

end Basic

end NormedSpace

/-! ### Section 3: Banach-Space Saturation and Small-Perturbation Criteria -/

namespace Submodule

private lemma summable_coord_smul_of_dominated
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp_top : p ≠ ⊤} {u : ℕ → X} {C : ℝ}
    (hC : 0 < C)
    (hbound : ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ k ∈ s, a k • u k‖ ≤
        C * ‖∑ k ∈ s, a k • lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top k‖)
    (y : lp (fun _ : ℕ ↦ 𝕜) p) :
    Summable fun k ↦ (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top).coord k y • u k := by
  let b := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top
  refine summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_
  obtain ⟨A₀, hA₀⟩ :=
    summable_iff_vanishing_norm.mp (b.expansion y).summable (ε / C) (div_pos hε hC)
  refine ⟨A₀, fun B hB ↦ ?_⟩
  calc ‖∑ k ∈ B, b.coord k y • u k‖ ≤ C * ‖∑ k ∈ B, b.coord k y • b k‖ :=
        hbound B (fun k ↦ b.coord k y)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (hA₀ B hB) hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- In a Banach space `X` over `ℝ` or `ℂ`, if `u : ℕ → X` is quasi-equivalent to the canonical
unconditional basis of `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`), then the closed linear span
`Z := (Submodule.span 𝕜 (Set.range u)).topologicalClosure` is a closed infinite-dimensional
submodule of `X` topologically linearly isomorphic to `ℓ^p(ℕ, 𝕜)`. -/
theorem nonempty_continuousLinearEquiv_lp_of_isQuasiEquivalentSeq
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp_top : p ≠ ⊤} {u : ℕ → X}
    (hu : NormedSpace.IsQuasiEquivalentSeq 𝕜 u
      (⇑(lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top))) :
    let Z := (Submodule.span 𝕜 (Set.range u)).topologicalClosure
    IsClosed (Z : Set X) ∧ ¬FiniteDimensional 𝕜 Z ∧
      Nonempty (Z ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p) := by
  classical
  let b := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top
  rw [NormedSpace.isQuasiEquivalentSeq_iff, NormedSpace.isQuasiDominatedBy_iff,
    NormedSpace.isQuasiDominatedBy_iff] at hu
  rcases hu with ⟨⟨C₁, hC₁, hupp⟩, ⟨C₂, hC₂, hlow⟩⟩
  let T : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] X :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ ∑' k, b.coord k y • u k
        map_add' := fun y₁ y₂ ↦ by
          simp only [map_add, add_smul]
          exact (summable_coord_smul_of_dominated hC₁ hupp y₁).tsum_add
            (summable_coord_smul_of_dominated hC₁ hupp y₂)
        map_smul' := fun c y ↦ by
          simp only [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul]
          exact (summable_coord_smul_of_dominated hC₁ hupp y).tsum_const_smul c }
      C₁ fun y ↦ le_of_tendsto_of_tendsto
        (summable_coord_smul_of_dominated hC₁ hupp y).hasSum.norm
        ((b.expansion y).norm.const_mul C₁)
        (Filter.Eventually.of_forall fun s ↦ hupp s (fun k ↦ b.coord k y))
  have hT_basis : ∀ j : ℕ, T (b j) = u j := fun j ↦ by
    simp only [T, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [tsum_eq_single j]
    · simp [b.ortho]
    · intro k hkj; simp [b.ortho, hkj]
  have hT_low : ∀ y : lp (fun _ : ℕ ↦ 𝕜) p, ‖y‖ ≤ C₂ * ‖T y‖ := fun y ↦ by
    refine le_of_tendsto_of_tendsto (b.expansion y).norm
      (((T.continuous.tendsto y).comp (b.expansion y)).norm.const_mul C₂)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    have hTs : T (∑ k ∈ s, b.coord k y • b k) = ∑ k ∈ s, b.coord k y • u k := by
      simp only [map_sum, map_smul, hT_basis]
    dsimp only [Function.comp_apply]
    rw [hTs]; exact hlow s (fun k ↦ b.coord k y)
  have hanti : AntilipschitzWith (Real.toNNReal C₂) T := by
    refine AntilipschitzWith.of_le_mul_dist fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (hT_low (y₁ - y₂)).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C₂) (norm_nonneg _))
  have hclosed_range : IsClosed (Set.range T) := hanti.isClosed_range T.uniformContinuous
  let S₀ : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range u)
  let Z := S₀.topologicalClosure
  have hZ_closed : IsClosed (Z : Set X) := S₀.isClosed_topologicalClosure
  have hrange_eq : T.range = Z := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      refine hZ_closed.mem_of_tendsto ((T.continuous.tendsto y).comp (b.expansion y))
        (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only [Function.comp_apply]; rw [map_sum]
      refine Submodule.le_topologicalClosure _ (sum_mem fun k _ ↦ ?_)
      rw [map_smul, hT_basis]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · refine S₀.topologicalClosure_minimal (t := T.range) ?_ (T.coe_range.symm ▸ hclosed_range)
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact ⟨b k, hT_basis k⟩
  let eRange : T.range ≃L[𝕜] Z := hrange_eq ▸ ContinuousLinearEquiv.refl 𝕜 _
  let eZ : Z ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    eRange.symm.trans (T.equivRange hanti.injective hclosed_range).symm
  have hZ_inf : ¬FiniteDimensional 𝕜 Z := fun hfin ↦ by
    have : Module.Finite 𝕜 Z := hfin
    have : FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) := eZ.toLinearEquiv.finiteDimensional
    exact Module.Finite.not_linearIndependent_of_infinite _
      (lp.linearIndependent_single_one (𝕜 := 𝕜) (ι := ℕ) (p := p))
  exact ⟨hZ_closed, hZ_inf, ⟨eZ⟩⟩

end Submodule

namespace NormedSpace

section Criteria

/-- If every infinite-dimensional closed submodule `Y` of a Banach space `X` over `ℝ` or `ℂ`
contains a sequence quasi-equivalent to the canonical coordinate basis of `ℓ^p(ℕ, 𝕜)`
(`1 ≤ p < ∞`), then `X` is `ℓ^p`-saturated. -/
theorem isLpSaturated_of_forall_exists_seq_isQuasiEquivalentSeq_lp
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (h : ∀ Y : Submodule 𝕜 X, IsClosed (Y : Set X) → ¬FiniteDimensional 𝕜 Y →
      ∃ u : ℕ → Y, IsQuasiEquivalentSeq 𝕜 (fun k ↦ (u k : X))
        (⇑(lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top))) :
    IsLpSaturated 𝕜 X p := by
  intro Y hY_closed hY_inf
  obtain ⟨u, hu⟩ := h Y hY_closed hY_inf
  let uX : ℕ → X := fun k ↦ (u k : X)
  obtain ⟨hZ_closed, hZ_inf, hZ_equiv⟩ :=
    Submodule.nonempty_continuousLinearEquiv_lp_of_isQuasiEquivalentSeq hu
  have hspan_le : Submodule.span 𝕜 (Set.range uX) ≤ Y := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact (u k).2
  exact ⟨_, (Submodule.span 𝕜 (Set.range uX)).topologicalClosure_minimal hspan_le hY_closed,
    hZ_closed, hZ_inf, hZ_equiv⟩

/-- **Small-perturbation principle against the `ℓ^p` coordinate basis**: if `u : ℕ → X` is
quasi-equivalent to `lp.unconditionalBasis hp_top` with lower constant `c > 0` on finite linear
combinations, and `v : ℕ → X` satisfies `Summable (fun k ↦ ‖v k - u k‖)` with
`∑' k, ‖v k - u k‖ < c / 2`, then `v` is also quasi-equivalent to
`lp.unconditionalBasis hp_top`. -/
theorem IsQuasiEquivalentSeq.of_tsum_norm_sub_lt_lp
    {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp_top : p ≠ ⊤} {u v : ℕ → X}
    (hu : IsQuasiEquivalentSeq 𝕜 u (⇑(lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top)))
    {c : ℝ} (hc : 0 < c)
    (hlow : ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      c * ‖∑ k ∈ s, a k • lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top k‖ ≤
        ‖∑ k ∈ s, a k • u k‖)
    (hsum : Summable fun k ↦ ‖v k - u k‖)
    (hlt : (∑' k, ‖v k - u k‖) < c / 2) :
    IsQuasiEquivalentSeq 𝕜 v (⇑(lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top)) := by
  let b := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hdiff : ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ k ∈ s, a k • (v k - u k)‖ ≤ (c / 2) * ‖∑ k ∈ s, a k • b k‖ := by
    intro s a
    have hcoeff : ∀ k ∈ s, ‖a k‖ ≤ ‖∑ j ∈ s, a j • b j‖ := fun k hk ↦ by
      have heval : (∑ j ∈ s, a j • b j) k = a k := by
        rw [← lp.evalCLM_apply (𝕜 := 𝕜) k, ← lp.unconditionalBasis_coord hp_top]
        exact b.coord_sum a hk
      rw [← heval]
      exact lp.norm_apply_le_norm hp0 (∑ j ∈ s, a j • b j) k
    calc ‖∑ k ∈ s, a k • (v k - u k)‖
        ≤ ∑ k ∈ s, ‖a k • (v k - u k)‖ := norm_sum_le s _
      _ = ∑ k ∈ s, ‖a k‖ * ‖v k - u k‖ :=
          Finset.sum_congr rfl fun k _ ↦ norm_smul (a k) (v k - u k)
      _ ≤ ∑ k ∈ s, ‖∑ j ∈ s, a j • b j‖ * ‖v k - u k‖ :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_right (hcoeff k hk) (norm_nonneg _)
      _ = (∑ k ∈ s, ‖v k - u k‖) * ‖∑ j ∈ s, a j • b j‖ := by
          rw [← Finset.mul_sum, mul_comm]
      _ ≤ (∑' k, ‖v k - u k‖) * ‖∑ j ∈ s, a j • b j‖ :=
          mul_le_mul_of_nonneg_right (hsum.sum_le_tsum s fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
      _ ≤ (c / 2) * ‖∑ j ∈ s, a j • b j‖ :=
          mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
  rw [isQuasiEquivalentSeq_iff, isQuasiDominatedBy_iff, isQuasiDominatedBy_iff] at hu ⊢
  rcases hu.1 with ⟨C, hC, hupp⟩
  refine ⟨⟨C + c / 2, by linarith, fun s a ↦ ?_⟩,
    ⟨(c / 2)⁻¹, inv_pos.mpr (half_pos hc), fun s a ↦ ?_⟩⟩
  · have hsplit : ∑ k ∈ s, a k • v k =
        (∑ k ∈ s, a k • u k) + ∑ k ∈ s, a k • (v k - u k) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_add, add_sub_cancel]
    rw [hsplit]
    calc ‖(∑ k ∈ s, a k • u k) + ∑ k ∈ s, a k • (v k - u k)‖
        ≤ ‖∑ k ∈ s, a k • u k‖ + ‖∑ k ∈ s, a k • (v k - u k)‖ := norm_add_le _ _
      _ ≤ C * ‖∑ k ∈ s, a k • b k‖ + (c / 2) * ‖∑ k ∈ s, a k • b k‖ :=
          add_le_add (hupp s a) (hdiff s a)
      _ = (C + c / 2) * ‖∑ k ∈ s, a k • b k‖ := by ring
  · rw [← inv_mul_le_iff₀ (inv_pos.mpr (half_pos hc)), inv_inv]
    have hsplit : ∑ k ∈ s, a k • u k =
        (∑ k ∈ s, a k • v k) - ∑ k ∈ s, a k • (v k - u k) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_sub, sub_sub_cancel]
    have htri : ‖∑ k ∈ s, a k • u k‖ ≤
        ‖∑ k ∈ s, a k • v k‖ + ‖∑ k ∈ s, a k • (v k - u k)‖ := by
      rw [hsplit]
      exact norm_sub_le _ _
    linarith [hlow s a, hdiff s a]

end Criteria

end NormedSpace

/-! ### Section 4: Positive and Negative Saturation Witnesses on `ℓ^p` -/

namespace lp

private lemma block_disjoint_lp {m n : ℕ → ℕ} (hm : StrictMono m)
    (hmn : ∀ k, m k ≤ n k ∧ n k < m (k + 1)) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (Finset.Icc (m j₁) (n j₁)) (Finset.Icc (m j₂) (n j₂)) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [Finset.mem_Icc] at hi₁ hi₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := lt_of_lt_of_le (hmn j₁).2 (hm.monotone (Nat.succ_le_of_lt hlt))
    exact absurd h1 (not_lt.mpr (hi₂.1.trans hi₁.2))
  · have h1 := lt_of_lt_of_le (hmn j₂).2 (hm.monotone (Nat.succ_le_of_lt hgt))
    exact absurd h1 (not_lt.mpr (hi₁.1.trans hi₂.2))

section NormalizedBlocks

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Every normalized block sequence of the canonical coordinate basis of `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`)
is 1-isometrically equivalent to the canonical coordinate basis on all finite linear
combinations. -/
theorem norm_sum_of_isNormalizedBlockSeqOf {hp_top : p ≠ ⊤} {u : ℕ → lp (fun _ : ℕ ↦ 𝕜) p}
    (hu : NormedSpace.IsNormalizedBlockSeqOf
      (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top).toSchauderBasis u)
    (s : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ k ∈ s, a k • u k‖ =
      ‖∑ k ∈ s, a k • lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top k‖ := by
  classical
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  rcases hu with ⟨⟨m, n, c, hm, hmn, hu_eq, _⟩, hu_norm⟩
  let b := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top
  have huk_single : ∀ k, u k = ∑ i ∈ Finset.Icc (m k) (n k), lp.single p i (c i) := fun k ↦ by
    rw [hu_eq k]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [UnconditionalSchauderBasis.coe_toSchauderBasis, lp.unconditionalBasis_apply,
      ← lp.single_smul]
  have huk_rpow : ∀ k, ∑ i ∈ Finset.Icc (m k) (n k), ‖c i‖ ^ p.toReal = 1 := fun k ↦ by
    rw [← lp.norm_sum_single hp_pos, ← huk_single k, hu_norm k, Real.one_rpow]
  let A : Finset ℕ := s.biUnion fun k ↦ Finset.Icc (m k) (n k)
  let g : ℕ → 𝕜 := fun i ↦
    if h : ∃ k ∈ s, i ∈ Finset.Icc (m k) (n k) then a (Classical.choose h) * c i else 0
  have hg_on : ∀ k ∈ s, ∀ i ∈ Finset.Icc (m k) (n k), g i = a k * c i := fun k hk i hik ↦ by
    have hex : ∃ j ∈ s, i ∈ Finset.Icc (m j) (n j) := ⟨k, hk, hik⟩
    have hchoose : Classical.choose hex = k := by
      by_contra hne
      exact Finset.disjoint_left.mp (block_disjoint_lp hm hmn hne) (Classical.choose_spec hex).2 hik
    simp only [g, hex, ↓reduceDIte, hchoose]
  have hsum_u : ∑ k ∈ s, a k • u k = ∑ i ∈ A, lp.single p i (g i) := by
    rw [Finset.sum_biUnion fun _ _ _ _ hne ↦ block_disjoint_lp hm hmn hne]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [huk_single k, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hik ↦ by rw [hg_on k hk i hik, ← lp.single_smul, smul_eq_mul]
  have hsum_b : ∑ k ∈ s, a k • b k = ∑ k ∈ s, lp.single p k (a k) :=
    Finset.sum_congr rfl fun k _ ↦ by simp [b, lp.unconditionalBasis_apply, ← lp.single_smul]
  have hrpow_eq : ‖∑ k ∈ s, a k • u k‖ ^ p.toReal = ‖∑ k ∈ s, a k • b k‖ ^ p.toReal := by
    rw [hsum_u, hsum_b, lp.norm_sum_single hp_pos, lp.norm_sum_single hp_pos,
      Finset.sum_biUnion fun _ _ _ _ hne ↦ block_disjoint_lp hm hmn hne]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hinner : ∑ i ∈ Finset.Icc (m k) (n k), ‖g i‖ ^ p.toReal =
        ‖a k‖ ^ p.toReal * ∑ i ∈ Finset.Icc (m k) (n k), ‖c i‖ ^ p.toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hik ↦ ?_
      rw [hg_on k hk i hik, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    rw [hinner, huk_rpow k, mul_one]
  exact Real.rpow_left_injOn hp_pos.ne' (norm_nonneg _) (norm_nonneg _) hrpow_eq

/-- Every normalized block sequence of the canonical coordinate basis of `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`)
is quasi-equivalent to the canonical coordinate basis. -/
theorem isQuasiEquivalentSeq_of_isNormalizedBlockSeqOf {hp_top : p ≠ ⊤}
    {u : ℕ → lp (fun _ : ℕ ↦ 𝕜) p}
    (hu : NormedSpace.IsNormalizedBlockSeqOf
      (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top).toSchauderBasis u) :
    NormedSpace.IsQuasiEquivalentSeq 𝕜 u
      (⇑(lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top)) := by
  rw [NormedSpace.isQuasiEquivalentSeq_iff, NormedSpace.isQuasiDominatedBy_iff,
    NormedSpace.isQuasiDominatedBy_iff]
  exact ⟨⟨1, one_pos, fun s a ↦ by rw [one_mul, norm_sum_of_isNormalizedBlockSeqOf hu s a]⟩,
    ⟨1, one_pos, fun s a ↦ by rw [one_mul, norm_sum_of_isNormalizedBlockSeqOf hu s a]⟩⟩

end NormalizedBlocks

section GlidingHump

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma exists_norm_one_apply_eq_zero_lt
    {Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)} (hY_inf : ¬FiniteDimensional 𝕜 Y) (N : ℕ) :
    ∃ y : Y, ‖(y : lp (fun _ : ℕ ↦ 𝕜) p)‖ = 1 ∧
      ∀ i < N, (y : lp (fun _ : ℕ ↦ 𝕜) p) i = 0 := by
  let res : Y →ₗ[𝕜] Fin N → 𝕜 :=
    { toFun := fun y j ↦ (y : lp (fun _ : ℕ ↦ 𝕜) p) j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hnot_inj : ¬Function.Injective res := fun hinj ↦
    hY_inf (FiniteDimensional.of_injective res hinj)
  rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
  rcases hnot_inj with ⟨y₀, hy₀_res, hy₀_ne⟩
  have hy₀_pos : 0 < ‖(y₀ : lp (fun _ : ℕ ↦ 𝕜) p)‖ :=
    norm_pos_iff.mpr fun h ↦ hy₀_ne (Subtype.ext h)
  refine ⟨((‖(y₀ : lp (fun _ : ℕ ↦ 𝕜) p)‖ : 𝕜))⁻¹ • y₀, ?_, fun i hi ↦ ?_⟩
  · change ‖((‖(y₀ : lp (fun _ : ℕ ↦ 𝕜) p)‖ : 𝕜))⁻¹ • (y₀ : lp (fun _ : ℕ ↦ 𝕜) p)‖ = 1
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hy₀_pos, inv_mul_cancel₀ hy₀_pos.ne']
  · have h0 : (y₀ : lp (fun _ : ℕ ↦ 𝕜) p) i = 0 := congrFun hy₀_res ⟨i, hi⟩
    change ((‖(y₀ : lp (fun _ : ℕ ↦ 𝕜) p)‖ : 𝕜))⁻¹ * (y₀ : lp (fun _ : ℕ ↦ 𝕜) p) i = 0
    rw [h0, mul_zero]

private lemma exists_almost_block_step (hp_top : p ≠ ⊤)
    {Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)} (hY_inf : ¬FiniteDimensional 𝕜 Y)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) (hε_half : ε < 1 / 2) :
    ∃ (M : ℕ) (y : Y) (w : lp (fun _ : ℕ ↦ 𝕜) p),
      N ≤ M ∧
      w = ∑ i ∈ Finset.Icc N M,
        w i • (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top).toSchauderBasis i ∧
      ‖w‖ = 1 ∧
      ‖(y : lp (fun _ : ℕ ↦ 𝕜) p) - w‖ < 2 * ε := by
  obtain ⟨y, hy_norm, hy_zero⟩ := exists_norm_one_apply_eq_zero_lt hY_inf N
  let b := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top
  let x : lp (fun _ : ℕ ↦ 𝕜) p := y.1
  have htend : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range m, x i • b.toSchauderBasis i)
      atTop (𝓝 x) := by
    simpa only [b, UnconditionalSchauderBasis.coe_toSchauderBasis, lp.unconditionalBasis_coord,
      lp.evalCLM_apply] using (b.expansion x).tendsto_sum_nat
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htend ε hε
  let M : ℕ := max N M₀
  let w₀ : lp (fun _ : ℕ ↦ 𝕜) p := ∑ i ∈ Finset.range (M + 1), x i • b.toSchauderBasis i
  have hw₀_dist : ‖w₀ - x‖ < ε := by
    simpa [w₀, dist_eq_norm] using hM₀ (M + 1) ((le_max_right N M₀).trans (Nat.le_succ M))
  have hw₀_block : w₀ = ∑ i ∈ Finset.Icc N M, x i • b.toSchauderBasis i := by
    have hsub : Finset.Icc N M ⊆ Finset.range (M + 1) := fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
    refine (Finset.sum_subset hsub fun i hi_range hi_not ↦ ?_).symm
    have hi_lt : i < N := by
      by_contra hge
      exact hi_not (Finset.mem_Icc.mpr
        ⟨not_lt.mp hge, Nat.le_of_lt_succ (Finset.mem_range.mp hi_range)⟩)
    rw [hy_zero i hi_lt, zero_smul]
  have hw₀_pos : 0 < ‖w₀‖ := by
    have h1 : 1 - ‖w₀‖ ≤ ‖w₀ - x‖ := by
      rw [← hy_norm, norm_sub_rev]; exact norm_sub_norm_le x w₀
    linarith
  let w : lp (fun _ : ℕ ↦ 𝕜) p := ((‖w₀‖ : 𝕜))⁻¹ • w₀
  have hw_norm : ‖w‖ = 1 := by
    change ‖((‖w₀‖ : 𝕜))⁻¹ • w₀‖ = 1
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hw₀_pos, inv_mul_cancel₀ hw₀_pos.ne']
  have hw_block : w = ∑ i ∈ Finset.Icc N M, w i • b.toSchauderBasis i := by
    have hw_smul : w = ∑ i ∈ Finset.Icc N M, (((‖w₀‖ : 𝕜))⁻¹ * x i) • b.toSchauderBasis i := by
      change ((‖w₀‖ : 𝕜))⁻¹ • w₀ = _
      rw [hw₀_block, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
    refine hw_smul.trans (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hwi : w i = ((‖w₀‖ : 𝕜))⁻¹ * x i := by
      rw [← lp.evalCLM_apply (𝕜 := 𝕜) i w, ← lp.unconditionalBasis_coord hp_top,
        ← UnconditionalSchauderBasis.toSchauderBasis_coord, hw_smul]
      exact b.toSchauderBasis.coord_sum (fun j ↦ ((‖w₀‖ : 𝕜))⁻¹ * x j) hi
    rw [hwi]
  have hw₀_sub_w : ‖w₀ - w‖ < ε := by
    have hscalar : (‖w₀‖ : 𝕜) • w = w₀ := by
      change (‖w₀‖ : 𝕜) • (((‖w₀‖ : 𝕜))⁻¹ • w₀) = w₀
      have hne : (‖w₀‖ : 𝕜) ≠ 0 := by exact_mod_cast hw₀_pos.ne'
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    have hdiff_eq : w₀ - w = ((‖w₀‖ - 1 : ℝ) : 𝕜) • w := by
      have hcast : (((‖w₀‖ - 1 : ℝ) : 𝕜)) = (‖w₀‖ : 𝕜) - 1 := by push_cast; rfl
      rw [hcast, sub_smul, one_smul, hscalar]
    rw [hdiff_eq, norm_smul, RCLike.norm_ofReal, hw_norm, mul_one, ← hy_norm]
    exact (abs_norm_sub_norm_le w₀ x).trans_lt hw₀_dist
  refine ⟨M, y, w, le_max_left N M₀, hw_block, hw_norm, ?_⟩
  calc ‖x - w‖ ≤ ‖x - w₀‖ + ‖w₀ - w‖ := norm_sub_le_norm_sub_add_norm_sub x w₀ w
    _ = ‖w₀ - x‖ + ‖w₀ - w‖ := by rw [norm_sub_rev]
    _ < ε + ε := add_lt_add hw₀_dist hw₀_sub_w
    _ = 2 * ε := by ring

/-- **Bessaga--Pełczyński saturation theorem for `ℓ^p`**: for every `1 ≤ p < ∞` and `𝕜 ∈ {ℝ, ℂ}`,
the sequence space `ℓ^p(ℕ, 𝕜)` is `ℓ^p`-saturated. -/
theorem isLpSaturated (hp_top : p ≠ ⊤) :
    NormedSpace.IsLpSaturated 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) p := by
  classical
  refine NormedSpace.isLpSaturated_of_forall_exists_seq_isQuasiEquivalentSeq_lp hp_top
    fun Y _ hY_inf ↦ ?_
  let b := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top
  let ε : ℕ → ℝ := fun k ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hε_half : ∀ k, ε k < 1 / 2 := fun k ↦ by
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [ε]; linarith
  let step : ℕ → ℕ → ℕ × Y × lp (fun _ : ℕ ↦ 𝕜) p := fun k N ↦
    let h := exists_almost_block_step hp_top hY_inf N (hε_pos k) (hε_half k)
    (Classical.choose h, Classical.choose (Classical.choose_spec h),
      Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
  have hstep : ∀ k N,
      N ≤ (step k N).1 ∧
      (step k N).2.2 = ∑ i ∈ Finset.Icc N (step k N).1,
        (step k N).2.2 i • b.toSchauderBasis i ∧
      ‖(step k N).2.2‖ = 1 ∧
      ‖((step k N).2.1 : lp (fun _ : ℕ ↦ 𝕜) p) - (step k N).2.2‖ < 2 * ε k := fun k N ↦
    Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (exists_almost_block_step hp_top hY_inf N (hε_pos k) (hε_half k))))
  let m : ℕ → ℕ := Nat.rec 0 fun k mk ↦ (step k mk).1 + 1
  let n : ℕ → ℕ := fun k ↦ (step k (m k)).1
  let y : ℕ → Y := fun k ↦ (step k (m k)).2.1
  let u : ℕ → lp (fun _ : ℕ ↦ 𝕜) p := fun k ↦ (step k (m k)).2.2
  have hmn : ∀ k, m k ≤ n k ∧ n k < m (k + 1) := fun k ↦
    ⟨(hstep k (m k)).1, Nat.lt_succ_self (n k)⟩
  have hm_strict : StrictMono m :=
    strictMono_nat_of_lt_succ fun k ↦ lt_of_le_of_lt (hmn k).1 (hmn k).2
  let c : ℕ → 𝕜 := fun i ↦
    if h : ∃ k, i ∈ Finset.Icc (m k) (n k) then u (Classical.choose h) i else 0
  have hu_norm_block : NormedSpace.IsNormalizedBlockSeqOf b.toSchauderBasis u := by
    refine ⟨⟨m, n, c, hm_strict, hmn, fun k ↦ ?_, fun k hk0 ↦ ?_⟩, fun k ↦ (hstep k (m k)).2.2.1⟩
    · refine ((hstep k (m k)).2.1).trans (Finset.sum_congr rfl fun i hik ↦ ?_)
      have hex : ∃ j, i ∈ Finset.Icc (m j) (n j) := ⟨k, hik⟩
      have hchoose : Classical.choose hex = k := by
        by_contra hne
        exact Finset.disjoint_left.mp (block_disjoint_lp hm_strict hmn hne)
          (Classical.choose_spec hex) hik
      simp only [c, hex, ↓reduceDIte, hchoose]
      rfl
    · have h1 : ‖u k‖ = 1 := (hstep k (m k)).2.2.1
      rw [hk0, norm_zero] at h1
      exact zero_ne_one h1
  have hu_equiv : NormedSpace.IsQuasiEquivalentSeq 𝕜 u ⇑b :=
    isQuasiEquivalentSeq_of_isNormalizedBlockSeqOf hu_norm_block
  have hgeom : Summable fun k : ℕ ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k :=
    summable_geometric_two.mul_left (1 / 8)
  have hbound_k : ∀ k, ‖(y k : lp (fun _ : ℕ ↦ 𝕜) p) - u k‖ ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
    intro k; have hlt := (hstep k (m k)).2.2.2; dsimp [ε] at hlt; linarith
  have hsum : Summable fun k ↦ ‖(y k : lp (fun _ : ℕ ↦ 𝕜) p) - u k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_k hgeom
  have htsum_lt : (∑' k, ‖(y k : lp (fun _ : ℕ ↦ 𝕜) p) - u k‖) < (1 : ℝ) / 2 := by
    have hle := hsum.tsum_le_tsum hbound_k hgeom
    rw [tsum_mul_left, tsum_geometric_two] at hle; linarith
  refine ⟨y, hu_equiv.of_tsum_norm_sub_lt_lp one_pos (fun s a ↦ ?_) hsum htsum_lt⟩
  rw [one_mul, norm_sum_of_isNormalizedBlockSeqOf hu_norm_block s a]

end GlidingHump

section Sharpness

/-- **Negative witness**: `ℓ^1(ℕ, ℝ)` is not `ℓ^2`-saturated, because `ℓ^1(ℕ, ℝ)` is infinite-
dimensional (by non-reflexivity) and satisfies Schur's property, so no closed subspace of
`ℓ^1(ℕ, ℝ)` can be topologically isomorphic to `ℓ^2(ℕ, ℝ)`. -/
theorem not_isLpSaturated_one_two :
    ¬NormedSpace.IsLpSaturated ℝ (lp (fun _ : ℕ ↦ ℝ) 1) 2 := by
  intro hsat
  have hinf_lp1 : ¬FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := fun hfin ↦ by
    have : Module.Finite ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := hfin
    exact lp.not_surjective_inclusionInDoubleDual_one (ι := ℕ) (𝕜 := ℝ)
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hinf_top : ¬FiniteDimensional ℝ (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := fun hfin ↦ by
    have : Module.Finite ℝ (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := hfin
    exact hinf_lp1 Submodule.topEquiv.finiteDimensional
  obtain ⟨Z, _, _, _, ⟨e⟩⟩ := hsat ⊤ isClosed_univ hinf_top
  let j : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    Z.subtypeL.comp e.symm.toContinuousLinearMap
  let e₂ : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n 1
  have hweak_e₂ : ∀ f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
      Tendsto (fun n ↦ f (e₂ n)) atTop (𝓝 0) := by
    intro f
    have hsum_sq : Summable fun n : ℕ ↦ (f (e₂ n)) ^ 2 := by
      refine summable_of_sum_le (c := ‖f‖ ^ 2) (fun _ ↦ sq_nonneg _) fun s ↦ ?_
      let xs : lp (fun _ : ℕ ↦ ℝ) 2 := ∑ n ∈ s, lp.single 2 n (f (e₂ n))
      have hfxs : f xs = ∑ n ∈ s, (f (e₂ n)) ^ 2 := by
        simp only [xs, map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hsmul : lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (f (e₂ n)) = f (e₂ n) • e₂ n := by
          simp [e₂, ← lp.single_smul]
        rw [hsmul, map_smul, smul_eq_mul, sq]
      have hnorm_sq : ‖xs‖ ^ 2 = ∑ n ∈ s, (f (e₂ n)) ^ 2 := by
        simpa [xs] using lp.norm_sum_single_sq (fun n ↦ f (e₂ n)) s
      have hbound : |f xs| ≤ ‖f‖ * ‖xs‖ := by
        simpa [Real.norm_eq_abs] using f.le_opNorm xs
      have hsq_le : (f xs) ^ 2 ≤ (‖f‖ * ‖xs‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
      rw [mul_pow, hnorm_sq, hfxs] at hsq_le
      by_cases h0 : ∑ n ∈ s, (f (e₂ n)) ^ 2 = 0
      · rw [h0]; exact sq_nonneg ‖f‖
      · have hpos : 0 < ∑ n ∈ s, (f (e₂ n)) ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm h0)
        nlinarith
    have hzero_sq := hsum_sq.tendsto_atTop_zero
    have habs : Tendsto (fun n ↦ |f (e₂ n)|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hzero_sq
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  have hj_weak : Tendsto (fun n ↦ toWeakSpace ℝ _ (j (e₂ n)))
      atTop (𝓝 (toWeakSpace ℝ _ 0)) := by
    refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun g ↦ ?_
    simpa [map_zero] using hweak_e₂ (g.comp j)
  have hj_norm : Tendsto (fun n ↦ ‖j (e₂ n)‖) atTop (𝓝 0) := by
    simpa using (lp.tendsto_of_tendsto_toWeakSpace_one hj_weak).norm
  have hlower : ∀ n : ℕ, (1 : ℝ) ≤ ‖(e : Z →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)‖ * ‖j (e₂ n)‖ := fun n ↦ by
    have he2_norm : ‖e₂ n‖ = 1 := by simp [e₂]
    calc (1 : ℝ) = ‖e₂ n‖ := he2_norm.symm
      _ = ‖e (e.symm (e₂ n))‖ := by rw [e.apply_symm_apply]
      _ ≤ ‖(e : Z →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)‖ * ‖e.symm (e₂ n)‖ :=
          (e : Z →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).le_opNorm _
      _ = ‖(e : Z →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)‖ * ‖j (e₂ n)‖ := rfl
  have hlim_rhs : Tendsto (fun n ↦ ‖(e : Z →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)‖ * ‖j (e₂ n)‖)
      atTop (𝓝 0) := by
    simpa using hj_norm.const_mul _
  exact absurd (le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
    (Filter.Eventually.of_forall hlower)) (by norm_num)

end Sharpness

end lp

end
