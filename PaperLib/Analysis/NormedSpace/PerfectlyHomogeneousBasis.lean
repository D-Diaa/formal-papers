module

public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
public import PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Nat.Log
import TauCeti.Analysis.Normed.Lp.Basis
import TauCeti.Analysis.Normed.Module.BoundedCoefficients
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis

/-!
# Perfectly Homogeneous Schauder Bases and Zippin's Classification Theorem

This module formalizes perfectly homogeneous Schauder bases in Banach spaces and proves Zippin's
classification theorem under standard Lean axioms: every perfectly homogeneous Schauder basis of a
Banach space over `ℝ` or `ℂ` is quasi-equivalent to the canonical unit coordinate basis of
`C₀(ℕ, 𝕜)` or `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`), and both canonical bases are perfectly homogeneous.

## Main declarations

- `SchauderBasis.IsPerfectlyHomogeneous`, `SchauderBasis.isPerfectlyHomogeneous_def`,
  `SchauderBasis.isPerfectlyHomogeneous_iff`: Zippin's definition.
- `SchauderBasis.IsPerfectlyHomogeneous.exists_uniform_norm_sum_bounds`: uniform finite-sum norm
  bounds across all normalized block sequences via gliding-hump diagonalization.
- `SchauderBasis.fundamentalFunction`,
  `SchauderBasis.IsPerfectlyHomogeneous.exists_fundamentalFunction_mul_bounds`,
  `SchauderBasis.IsPerfectlyHomogeneous.exists_rpow_bounds_fundamentalFunction`: Fekete growth.
- `SchauderBasis.exists_isQuasiEquivalentSeq_lp_or_zeroAtInfty_of_isPerfectlyHomogeneous`,
  `lp.isPerfectlyHomogeneous_unconditionalBasis`,
  `ZeroAtInftyContinuousMap.isPerfectlyHomogeneous_unconditionalBasis`: classification & witnesses.

## References

- M. Zippin, *On perfectly homogeneous bases in Banach spaces*, Israel J. Math. 4 (1966), 265–272.
-/

public section

open Finset Filter Function Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

namespace SchauderBasis

private lemma block_right_lt_left {m n : ℕ → ℕ}
    (hmn : ∀ k, m k ≤ n k ∧ n k < m (k + 1)) {j k : ℕ} (hjk : j < k) : n j < m k := by
  induction k with
  | zero => omega
  | succ k ih =>
    exact (Nat.lt_succ_iff_lt_or_eq.mp hjk).elim
      (fun hlt ↦ (ih hlt).trans_le ((hmn k).1.trans (hmn k).2.le)) (fun h ↦ h ▸ (hmn j).2)

private lemma block_right_strictMono {m n : ℕ → ℕ} (hmn : ∀ k, m k ≤ n k ∧ n k < m (k + 1)) :
    StrictMono n := strictMono_nat_of_lt_succ fun k ↦ (hmn k).2.trans_le (hmn (k + 1)).1

private lemma pairwiseDisjoint_Icc_of_block {m n : ℕ → ℕ}
    (hmn : ∀ k, m k ≤ n k ∧ n k < m (k + 1)) (S : Set ℕ) :
    S.PairwiseDisjoint (fun k ↦ Finset.Icc (m k) (n k)) := fun _ _ _ _ hne ↦ by
  rw [Function.onFun, Finset.disjoint_left]; intro i hi1 hi2
  rcases Finset.mem_Icc.mp hi1, Finset.mem_Icc.mp hi2 with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
  exact (lt_or_gt_of_ne hne).elim
    (fun h ↦ not_le_of_gt (h1b.trans_lt ((block_right_lt_left hmn h).trans_le h2a)) le_rfl)
    (fun h ↦ not_le_of_gt (h2b.trans_lt ((block_right_lt_left hmn h).trans_le h1a)) le_rfl)

private lemma exists_block_sum_coeff {𝕜 Y : Type*} [Semiring 𝕜] [AddCommMonoid Y] [Module 𝕜 Y]
    {e u : ℕ → Y} {m n : ℕ → ℕ} {c : ℕ → 𝕜} (hmn : ∀ k, m k ≤ n k ∧ n k < m (k + 1))
    (hu : ∀ k, u k = ∑ i ∈ Finset.Icc (m k) (n k), c i • e i) (s : Finset ℕ) (a : ℕ → 𝕜) :
    ∃ g : ℕ → 𝕜, (∀ k ∈ s, ∀ i ∈ Finset.Icc (m k) (n k), g i = a k * c i) ∧
      ∑ k ∈ s, a k • u k = ∑ i ∈ s.biUnion (fun k ↦ Finset.Icc (m k) (n k)), g i • e i := by
  have hdisj := pairwiseDisjoint_Icc_of_block hmn Set.univ
  let g : ℕ → 𝕜 := fun i ↦
    if h : ∃ k ∈ s, i ∈ Finset.Icc (m k) (n k) then a h.choose * c i else 0
  have hg : ∀ k ∈ s, ∀ i ∈ Finset.Icc (m k) (n k), g i = a k * c i := fun k hk i hi ↦ by
    dsimp only [g]; split_ifs with h
    · rw [show h.choose = k by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj trivial trivial hne) h.choose_spec.2 hi]
    · exact absurd ⟨k, hk, hi⟩ h
  refine ⟨g, hg, ?_⟩; rw [Finset.sum_biUnion (hdisj.subset (Set.subset_univ _))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hu k, Finset.smul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hg k hk i hi, mul_smul]

private lemma isQuasiEquivalentSeq_of_norm_sum_eq {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [SeminormedAddCommGroup Y] [Module 𝕜 Y]
    {u : ℕ → X} {v : ℕ → Y}
    (h : ∀ (s : Finset ℕ) (a : ℕ → 𝕜), ‖∑ k ∈ s, a k • u k‖ = ‖∑ k ∈ s, a k • v k‖) :
    NormedSpace.IsQuasiEquivalentSeq 𝕜 u v := by
  rw [NormedSpace.isQuasiEquivalentSeq_iff, NormedSpace.isQuasiDominatedBy_iff,
    NormedSpace.isQuasiDominatedBy_iff]
  exact ⟨⟨1, one_pos, fun s a ↦ by rw [h s a, one_mul]⟩,
    ⟨1, one_pos, fun s a ↦ by rw [← h s a, one_mul]⟩⟩

section Basic

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A classical Schauder basis `b` of a normed space `X` over `𝕜` is **perfectly homogeneous** if
`b` is unit-normalized and every unit-normalized block sequence of `b` is quasi-equivalent to `b`.
-/
def IsPerfectlyHomogeneous (b : SchauderBasis 𝕜 X) : Prop :=
  b.IsNormalized ∧ ∀ u : ℕ → X,
    (∃ (m n : ℕ → ℕ) (c : ℕ → 𝕜), StrictMono m ∧ (∀ k, m k ≤ n k ∧ n k < m (k + 1)) ∧
      (∀ k, u k = ∑ i ∈ Finset.Icc (m k) (n k), c i • b i) ∧ (∀ k, ‖u k‖ = 1)) →
    NormedSpace.IsQuasiEquivalentSeq 𝕜 (⇑b) u

theorem isPerfectlyHomogeneous_def (b : SchauderBasis 𝕜 X) :
    b.IsPerfectlyHomogeneous = (b.IsNormalized ∧ ∀ u : ℕ → X,
      (∃ (m n : ℕ → ℕ) (c : ℕ → 𝕜), StrictMono m ∧ (∀ k, m k ≤ n k ∧ n k < m (k + 1)) ∧
        (∀ k, u k = ∑ i ∈ Finset.Icc (m k) (n k), c i • b i) ∧ (∀ k, ‖u k‖ = 1)) →
      NormedSpace.IsQuasiEquivalentSeq 𝕜 (⇑b) u) := by rfl

@[simp, grind =] theorem isPerfectlyHomogeneous_iff {b : SchauderBasis 𝕜 X} :
    b.IsPerfectlyHomogeneous ↔ b.IsNormalized ∧ ∀ u : ℕ → X,
      (∃ (m n : ℕ → ℕ) (c : ℕ → 𝕜), StrictMono m ∧ (∀ k, m k ≤ n k ∧ n k < m (k + 1)) ∧
        (∀ k, u k = ∑ i ∈ Finset.Icc (m k) (n k), c i • b i) ∧ (∀ k, ‖u k‖ = 1)) →
      NormedSpace.IsQuasiEquivalentSeq 𝕜 (⇑b) u := by rfl

/-- Every perfectly homogeneous Schauder basis is unit-normalized. -/
theorem IsPerfectlyHomogeneous.isNormalized {b : SchauderBasis 𝕜 X}
    (hb : b.IsPerfectlyHomogeneous) : b.IsNormalized := hb.1

private def IsNormalizedBlockSeq (b : SchauderBasis 𝕜 X) (u : ℕ → X) : Prop :=
  ∃ (m n : ℕ → ℕ) (c : ℕ → 𝕜), StrictMono m ∧ (∀ k, m k ≤ n k ∧ n k < m (k + 1)) ∧
    (∀ k, u k = ∑ i ∈ Finset.Icc (m k) (n k), c i • b i) ∧ (∀ k, ‖u k‖ = 1)

private lemma isNormalizedBlockSeq_comp_strictMono {b : SchauderBasis 𝕜 X} (hb : b.IsNormalized)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsNormalizedBlockSeq b (⇑b ∘ φ) :=
  ⟨φ, φ, fun _ ↦ 1, hφ, fun k ↦ ⟨le_rfl, hφ (Nat.lt_succ_self k)⟩,
    fun k ↦ by simp, fun k ↦ GeneralSchauderBasis.isNormalized_iff.mp hb (φ k)⟩

private lemma isNormalizedBlockSeq_smul {b : SchauderBasis 𝕜 X} (hb : b.IsNormalized)
    {ε : ℕ → 𝕜} (hε : ∀ k, ‖ε k‖ = 1) : IsNormalizedBlockSeq b (fun k ↦ ε k • b k) :=
  ⟨id, id, ε, strictMono_id, fun k ↦ ⟨le_rfl, Nat.lt_succ_self k⟩, fun k ↦ by simp,
    fun k ↦ by rw [norm_smul, hε k, GeneralSchauderBasis.isNormalized_iff.mp hb k, mul_one]⟩

/-- Every strictly increasing subsequence `b ∘ φ` of a perfectly homogeneous Schauder basis `b` is
quasi-equivalent to `b`. -/
theorem IsPerfectlyHomogeneous.isQuasiEquivalentSeq_comp_strictMono {b : SchauderBasis 𝕜 X}
    (hb : b.IsPerfectlyHomogeneous) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    NormedSpace.IsQuasiEquivalentSeq 𝕜 (⇑b) (⇑b ∘ φ) :=
  hb.2 (⇑b ∘ φ) (isNormalizedBlockSeq_comp_strictMono hb.1 hφ)

/-- Every unit-modulus scalar perturbation `k ↦ ε k • b k` (`‖ε k‖ = 1`) of a perfectly
homogeneous Schauder basis `b` is quasi-equivalent to `b`. -/
theorem IsPerfectlyHomogeneous.isQuasiEquivalentSeq_smul_of_norm_eq_one {b : SchauderBasis 𝕜 X}
    (hb : b.IsPerfectlyHomogeneous) {ε : ℕ → 𝕜} (hε : ∀ k, ‖ε k‖ = 1) :
    NormedSpace.IsQuasiEquivalentSeq 𝕜 (⇑b) (fun k ↦ ε k • b k) :=
  hb.2 _ (isNormalizedBlockSeq_smul hb.1 hε)

/-- The **fundamental function** `λ(m) = ‖∑ i ∈ Finset.range m, b i‖` of a Schauder basis `b`. -/
noncomputable def fundamentalFunction (b : SchauderBasis 𝕜 X) (m : ℕ) : ℝ :=
  ‖∑ i ∈ Finset.range m, b i‖

theorem fundamentalFunction_def (b : SchauderBasis 𝕜 X) :
    b.fundamentalFunction = fun m ↦ ‖∑ i ∈ Finset.range m, b i‖ := by rfl

@[simp, grind =] theorem fundamentalFunction_apply (b : SchauderBasis 𝕜 X) (m : ℕ) :
    b.fundamentalFunction m = ‖∑ i ∈ Finset.range m, b i‖ := by rfl

/-- The fundamental function of a Schauder basis vanishes at `0`. -/
theorem fundamentalFunction_zero (b : SchauderBasis 𝕜 X) : b.fundamentalFunction 0 = 0 := by
  simp

/-- For `m ≥ 1`, the fundamental function `λ(m)` of any Schauder basis is strictly positive. -/
theorem fundamentalFunction_pos (b : SchauderBasis 𝕜 X) {m : ℕ} (hm : 1 ≤ m) :
    0 < b.fundamentalFunction m := by
  rw [fundamentalFunction_apply, norm_pos_iff]; intro hzero
  have hc := congrArg (b.coord 0) hzero
  have hsum := GeneralSchauderBasis.coord_sum b (fun _ ↦ (1 : 𝕜)) (Finset.mem_range.mpr hm)
  simp only [one_smul, map_zero] at hsum hc; exact one_ne_zero (hsum.symm.trans hc)

private lemma isNormalizedBlockSeq_of_family {b : SchauderBasis 𝕜 X} {m n : ℕ → ℕ}
    (hm : StrictMono m) (hmn : ∀ k, m k ≤ n k ∧ n k < m (k + 1)) (cf : ℕ → ℕ → 𝕜) {u : ℕ → X}
    (hu : ∀ k, u k = ∑ i ∈ Finset.Icc (m k) (n k), cf k i • b i) (hn : ∀ k, ‖u k‖ = 1) :
    IsNormalizedBlockSeq b u := by classical
  have hdisj := pairwiseDisjoint_Icc_of_block hmn Set.univ
  let c : ℕ → 𝕜 := fun i ↦ if h : ∃ k, i ∈ Finset.Icc (m k) (n k) then cf h.choose i else 0
  refine ⟨m, n, c, hm, hmn, fun k ↦ (hu k).trans (Finset.sum_congr rfl fun i hi ↦ ?_), hn⟩
  dsimp only [c]; split_ifs with h
  · rw [show h.choose = k by
      by_contra hne; exact Finset.disjoint_left.mp (hdisj trivial trivial hne) h.choose_spec hi]
  · exact absurd ⟨k, hi⟩ h

private noncomputable def stageOf (f : ℕ → ℕ) (hf : StrictMono f) (k : ℕ) : ℕ :=
  Nat.find (⟨k, by have h := hf.id_le (k + 1); dsimp at h; omega⟩ : ∃ r, k < f (r + 1))

private lemma stageOf_spec {f : ℕ → ℕ} (hf0 : f 0 = 0) (hf : StrictMono f) (k : ℕ) :
    f (stageOf f hf k) ≤ k ∧ k < f (stageOf f hf k + 1) := by
  have hex : ∃ r, k < f (r + 1) := ⟨k, by have h := hf.id_le (k + 1); dsimp at h; omega⟩
  dsimp only [stageOf]; refine ⟨?_, Nat.find_spec hex⟩; rcases h : Nat.find hex with _ | r'
  · simp [hf0]
  · exact not_lt.mp (Nat.find_min hex (by omega : r' < Nat.find hex))

private lemma stageOf_eq_iff {f : ℕ → ℕ} (hf0 : f 0 = 0) (hf : StrictMono f) {k r : ℕ} :
    stageOf f hf k = r ↔ f r ≤ k ∧ k < f (r + 1) := by
  refine ⟨fun h ↦ h ▸ stageOf_spec hf0 hf k, fun ⟨h1, h2⟩ ↦ ?_⟩
  have ⟨s1, s2⟩ := stageOf_spec hf0 hf k
  rcases lt_trichotomy (stageOf f hf k) r with hlt | heq | hgt
  · exact absurd (s2.trans_le (hf.monotone (Nat.succ_le_of_lt hlt))) (not_lt_of_ge h1)
  · exact heq
  · exact absurd (h2.trans_le (hf.monotone (Nat.succ_le_of_lt hgt))) (not_lt_of_ge s1)

private lemma exists_strictMono_image_range_eq {U : Finset ℕ} (hU : U.Nonempty) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Finset.range U.card).image φ = U := by
  let e : Fin U.card ≃o U := U.orderIsoOfFin rfl
  let φ : ℕ → ℕ := fun j ↦
    if hj : j < U.card then (e ⟨j, hj⟩ : ℕ) else U.max' hU + 1 + (j - U.card)
  have hφ : StrictMono φ := fun i j hij ↦ by
    dsimp only [φ]; split_ifs with hi hj
    · exact Subtype.coe_lt_coe.mpr (e.strictMono hij)
    · have := Finset.le_max' U _ (e ⟨i, hi⟩).2; omega
    all_goals omega
  refine ⟨φ, hφ, Finset.ext fun x ↦ ?_⟩; simp only [Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨j, hj, hx⟩ ↦ by subst hx; dsimp only [φ]; split_ifs; exact (e ⟨j, hj⟩).2, fun hx ↦
    ⟨(e.symm ⟨x, hx⟩).1, (e.symm ⟨x, hx⟩).2, ?_⟩⟩
  dsimp only [φ]; split_ifs with h
  · exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  · exact absurd (e.symm ⟨x, hx⟩).2 h

private lemma proj_cut_sum_block (b : SchauderBasis 𝕜 X) {u : ℕ → X} {m n : ℕ → ℕ} {d : ℕ → 𝕜}
    (hmn : ∀ k, m k ≤ n k ∧ n k < m (k + 1))
    (hu : ∀ k, u k = ∑ i ∈ Finset.Icc (m k) (n k), d i • b i) (s : Finset ℕ) (a : ℕ → 𝕜) (P : ℕ) :
    b.proj (if P = 0 then 0 else n (P - 1) + 1) (∑ j ∈ s, a j • u j) =
      ∑ j ∈ s with j < P, a j • u j := by
  rcases Nat.eq_zero_or_pos P with rfl | hP; · simp [SchauderBasis.proj_zero]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP.ne', map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, hu j, map_sum]; split_ifs with hj
  · congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
      have hiL : i < n (P - 1) + 1 := (Finset.mem_Icc.mp hi).2.trans_lt
        (Nat.lt_succ_of_le ((block_right_strictMono hmn).monotone (by omega)))
      rw [map_smul, SchauderBasis.proj_apply_basis_mem,
        ite_eq_left_iff.mpr fun h ↦ absurd hiL h]
  · have hle : n (P - 1) + 1 ≤ m j := block_right_lt_left hmn (by omega : P - 1 < j)
    rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [map_smul, SchauderBasis.proj_apply_basis_mem, ite_eq_right_iff.mpr fun h ↦
        absurd h (not_lt_of_ge (hle.trans (Finset.mem_Icc.mp hi).1)), smul_zero], smul_zero]

private lemma norm_sum_le_of_tail_block_bound [CompleteSpace X] (b : SchauderBasis 𝕜 X)
    {v₁ v₂ : ℕ → X} (hv₁ : IsNormalizedBlockSeq b v₁) (hv₂ : IsNormalizedBlockSeq b v₂)
    {P : ℕ} {R : ℝ} (hR : 0 ≤ R) {s : Finset ℕ} {a : ℕ → 𝕜}
    (htail : ‖∑ j ∈ s.filter (P ≤ ·), a j • v₂ j‖ ≤ R * ‖∑ j ∈ s.filter (P ≤ ·), a j • v₁ j‖) :
    ‖∑ k ∈ s, a k • v₂ k‖ ≤
      (2 * (P : ℝ) * (b.nnNormProjBound : ℝ) + R * (1 + (b.nnNormProjBound : ℝ))) *
        ‖∑ k ∈ s, a k • v₁ k‖ := by
  let M : ℝ := (b.nnNormProjBound : ℝ); have hM0 : 0 ≤ M := NNReal.coe_nonneg _
  have hproj : ∀ (l : ℕ) (z : X), ‖b.proj l z‖ ≤ M * ‖z‖ :=
    fun l z ↦ (b.proj l).le_of_opNorm_le (b.norm_proj_le_nnNormProjBound l) z
  obtain ⟨_, n₁, _, _, hmn₁, hv₁_eq, hv₁_norm⟩ := hv₁; obtain ⟨_, _, _, _, _, _, hv₂_norm⟩ := hv₂
  let x : X := ∑ k ∈ s, a k • v₁ k
  let s₁ : Finset ℕ := s.filter (· < P); let s₂ : Finset ℕ := s.filter (P ≤ ·)
  let L : ℕ → ℕ := fun q ↦ if q = 0 then 0 else n₁ (q - 1) + 1
  have hcut : ∀ q, b.proj (L q) x = ∑ j ∈ s with j < q, a j • v₁ j :=
    proj_cut_sum_block b hmn₁ hv₁_eq s a
  have hsplit : ∀ w : ℕ → X,
      ∑ k ∈ s, a k • w k = (∑ k ∈ s₁, a k • w k) + ∑ k ∈ s₂, a k • w k := fun w ↦ by
    dsimp only [s₁, s₂]; rw [← Finset.sum_filter_add_sum_filter_not s (· < P)]; congr 2; ext; simp
  have hs₁_bound : ‖∑ k ∈ s₁, a k • v₂ k‖ ≤ 2 * (P : ℝ) * M * ‖x‖ := by
    have hcard : (s₁.card : ℝ) ≤ P := by
      exact_mod_cast (Finset.card_le_card (fun k hk ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)).trans_eq (Finset.card_range P)
    have hterm : ∀ k ∈ s₁, ‖a k • v₂ k‖ ≤ 2 * M * ‖x‖ := fun k hk ↦ by
      have hks : k ∈ s := (Finset.mem_filter.mp hk).1
      have hsub_f : s.filter (· < k) ⊆ s.filter (· < k + 1) := fun j hj ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
          Nat.lt_succ_of_lt (Finset.mem_filter.mp hj).2⟩
      have heq : b.proj (L (k + 1)) x - b.proj (L k) x = a k • v₁ k := by
        rw [hcut (k + 1), hcut k, ← Finset.sum_sdiff hsub_f, add_sub_cancel_right,
          show s.filter (· < k + 1) \ s.filter (· < k) = {k} by
            ext j; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton]
            refine ⟨fun ⟨⟨hjs, h1⟩, h2⟩ ↦ ?_, ?_⟩
            · have : ¬ j < k := fun h ↦ h2 ⟨hjs, h⟩; omega
            · rintro rfl; exact ⟨⟨hks, Nat.lt_succ_self j⟩, fun ⟨_, hlt⟩ ↦ Nat.lt_irrefl j hlt⟩,
          Finset.sum_singleton]
      rw [norm_smul, hv₂_norm k, mul_one, ← mul_one ‖a k‖, ← hv₁_norm k, ← norm_smul, ← heq]
      exact (norm_sub_le _ _).trans ((add_le_add (hproj _ x) (hproj _ x)).trans_eq (by ring))
    have hsum1 := (norm_sum_le s₁ fun k ↦ a k • v₂ k).trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum1
    exact hsum1.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring))
  have hs₂_x : ‖∑ k ∈ s₂, a k • v₁ k‖ ≤ (1 + M) * ‖x‖ := by
    rw [show ∑ k ∈ s₂, a k • v₁ k = x - b.proj (L P) x by
      rw [hcut P]; dsimp only [x]; rw [hsplit v₁, add_sub_cancel_left]]
    exact (norm_sub_le _ _).trans ((add_le_add le_rfl (hproj _ x)).trans_eq (by ring))
  rw [hsplit v₂]; exact (norm_add_le _ _).trans ((add_le_add hs₁_bound
    (htail.trans ((mul_le_mul_of_nonneg_left hs₂_x hR).trans_eq (mul_assoc _ _ _).symm))).trans_eq
    (by ring))

/-- In a Banach space, every perfectly homogeneous Schauder basis `b` admits uniform lower and
upper norm constants `c > 0` and `C > 0` across all normalized block sequences `u` of `b`. -/
theorem IsPerfectlyHomogeneous.exists_uniform_norm_sum_bounds [CompleteSpace X]
    {b : SchauderBasis 𝕜 X} (hb : b.IsPerfectlyHomogeneous) :
    ∃ c > 0, ∃ C > 0, ∀ u : ℕ → X,
      (∃ (m n : ℕ → ℕ) (d : ℕ → 𝕜), StrictMono m ∧ (∀ k, m k ≤ n k ∧ n k < m (k + 1)) ∧
        (∀ k, u k = ∑ i ∈ Finset.Icc (m k) (n k), d i • b i) ∧ (∀ k, ‖u k‖ = 1)) →
      ∀ (s : Finset ℕ) (a : ℕ → 𝕜), c * ‖∑ k ∈ s, a k • b k‖ ≤ ‖∑ k ∈ s, a k • u k‖ ∧
        ‖∑ k ∈ s, a k • u k‖ ≤ C * ‖∑ k ∈ s, a k • b k‖ := by
  let M : ℝ := (b.nnNormProjBound : ℝ); have hM0 : 0 ≤ M := NNReal.coe_nonneg _
  have hb_blk : IsNormalizedBlockSeq b (⇑b) := isNormalizedBlockSeq_comp_strictMono hb.1
    strictMono_id
  suffices hK : ∃ K > (0 : ℝ), ∀ u, IsNormalizedBlockSeq b u → ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ k ∈ s, a k • b k‖ ≤ K * ‖∑ k ∈ s, a k • u k‖ ∧
        ‖∑ k ∈ s, a k • u k‖ ≤ K * ‖∑ k ∈ s, a k • b k‖ by
    obtain ⟨K, hK_pos, hK⟩ := hK; exact ⟨K⁻¹, inv_pos.mpr hK_pos, K, hK_pos, fun u hu s a ↦
      ⟨(inv_mul_le_iff₀ hK_pos).mpr (hK u hu s a).1, (hK u hu s a).2⟩⟩
  by_contra hnoK; push Not at hnoK
  have htail : ∀ (P r : ℕ), ∃ u, IsNormalizedBlockSeq b u ∧ ∃ (s' : Finset ℕ) (a : ℕ → 𝕜),
      s'.Nonempty ∧ (∀ j ∈ s', P ≤ j) ∧ (((r : ℝ) + 1) * ‖∑ j ∈ s', a j • u j‖ <
        ‖∑ j ∈ s', a j • b j‖ ∨ ((r : ℝ) + 1) * ‖∑ j ∈ s', a j • b j‖ <
        ‖∑ j ∈ s', a j • u j‖) := fun P r ↦ by
    let K₀ : ℝ := 2 * (P : ℝ) * M + ((r : ℝ) + 1) * (1 + M) + 1
    obtain ⟨u, hu, s, a, hviol⟩ := hnoK K₀ (by positivity); let s' : Finset ℕ := s.filter (P ≤ ·)
    by_contra hgood; push Not at hgood
    have hboth : ‖∑ j ∈ s', a j • b j‖ ≤ ((r : ℝ) + 1) * ‖∑ j ∈ s', a j • u j‖ ∧
        ‖∑ j ∈ s', a j • u j‖ ≤ ((r : ℝ) + 1) * ‖∑ j ∈ s', a j • b j‖ :=
      s'.eq_empty_or_nonempty.elim (fun hemp ↦ by rw [hemp]; simp)
        (fun hne ↦ hgood u hu s' a hne fun j hj ↦ (Finset.mem_filter.mp hj).2)
    have h1 : ‖∑ k ∈ s, a k • b k‖ ≤ K₀ * ‖∑ k ∈ s, a k • u k‖ :=
      (norm_sum_le_of_tail_block_bound b hu hb_blk (by positivity) hboth.1).trans
        (by dsimp only [K₀, M]; nlinarith [norm_nonneg (∑ k ∈ s, a k • u k)])
    have h2 : ‖∑ k ∈ s, a k • u k‖ ≤ K₀ * ‖∑ k ∈ s, a k • b k‖ :=
      (norm_sum_le_of_tail_block_bound b hb_blk hu (by positivity) hboth.2).trans
        (by dsimp only [K₀, M]; nlinarith [norm_nonneg (∑ k ∈ s, a k • b k)])
    exact not_lt_of_ge h2 (hviol h1)
  let uF := fun P r ↦ (htail P r).choose; let huF := fun P r ↦ (htail P r).choose_spec.1
  let sF := fun P r ↦ (htail P r).choose_spec.2.choose
  let aF := fun P r ↦ (htail P r).choose_spec.2.choose_spec.choose
  have hF := fun P r ↦ (htail P r).choose_spec.2.choose_spec.choose_spec
  let mF := fun P r ↦ (huF P r).choose; let nF := fun P r ↦ (huF P r).choose_spec.choose
  let cF := fun P r ↦ (huF P r).choose_spec.choose_spec.choose
  have hspecF := fun P r ↦ (huF P r).choose_spec.choose_spec.choose_spec
  let QF : ℕ → ℕ → ℕ := fun P r ↦ (sF P r).max' (hF P r).1 + 1
  let KP : ℕ → ℕ × ℕ := fun r ↦
    Nat.rec (0, 0) (fun r kp ↦ (kp.1 + (QF kp.2 r - kp.2), nF kp.2 r (QF kp.2 r - 1) + 1)) r
  let K : ℕ → ℕ := fun r ↦ (KP r).1; let P : ℕ → ℕ := fun r ↦ (KP r).2
  let Q : ℕ → ℕ := fun r ↦ QF (P r) r
  have hK_succ : ∀ r, K (r + 1) = K r + (Q r - P r) := fun _ ↦ rfl
  have hP_succ : ∀ r, P (r + 1) = nF (P r) r (Q r - 1) + 1 := fun _ ↦ rfl
  have hPQ : ∀ r, P r < Q r := fun r ↦
    Nat.lt_succ_of_le ((hF (P r) r).2.1 _ (Finset.max'_mem (sF (P r) r) (hF (P r) r).1))
  have hQP_next : ∀ r, Q r ≤ P (r + 1) := fun r ↦ by
    have hle : Q r - 1 ≤ nF (P r) r (Q r - 1) :=
      le_trans ((hspecF (P r) r).1.id_le (Q r - 1)) ((hspecF (P r) r).2.1 (Q r - 1)).1
    have := hPQ r; rw [hP_succ]; omega
  have hK_mono : StrictMono K := strictMono_nat_of_lt_succ fun r ↦ by
    have := hPQ r; rw [hK_succ]; omega
  let rK : ℕ → ℕ := stageOf K hK_mono
  have hrK_spec : ∀ k, K (rK k) ≤ k ∧ k < K (rK k + 1) := stageOf_spec rfl hK_mono
  have hrK_eq : ∀ {k r}, rK k = r ↔ K r ≤ k ∧ k < K (r + 1) := stageOf_eq_iff rfl hK_mono
  let φ : ℕ → ℕ := fun k ↦ P (rK k) + (k - K (rK k))
  let Mw : ℕ → ℕ := fun k ↦ mF (P (rK k)) (rK k) (φ k)
  let Nw : ℕ → ℕ := fun k ↦ nF (P (rK k)) (rK k) (φ k)
  let w : ℕ → X := fun k ↦ uF (P (rK k)) (rK k) (φ k)
  have hφ_lt_Q : ∀ k, φ k < Q (rK k) := fun k ↦ by
    obtain ⟨hk1, hk2⟩ := hrK_spec k; have := hPQ (rK k); rw [hK_succ] at hk2
    change P (rK k) + (k - K (rK k)) < Q (rK k); omega
  have hstep : ∀ k, (rK (k + 1) = rK k ∧ φ (k + 1) = φ k + 1) ∨
      (rK (k + 1) = rK k + 1 ∧ φ (k + 1) = P (rK k + 1)) := fun k ↦ by
    obtain ⟨hk1, hk2⟩ := hrK_spec k
    by_cases hlt : k + 1 < K (rK k + 1)
    · have hr' : rK (k + 1) = rK k := hrK_eq.mpr ⟨hk1.trans (Nat.le_succ k), hlt⟩
      exact Or.inl ⟨hr', by dsimp only [φ]; rw [hr']; omega⟩
    · have heq : k + 1 = K (rK k + 1) := by omega
      have hr' : rK (k + 1) = rK k + 1 :=
        hrK_eq.mpr ⟨heq.symm.le, heq ▸ hK_mono (Nat.lt_succ_self (rK k + 1))⟩
      exact Or.inr ⟨hr', by dsimp only [φ]; rw [hr', heq, Nat.sub_self, add_zero]⟩
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ (hstep k).elim
    (fun ⟨_, hφs⟩ ↦ by omega)
    (fun ⟨_, hφs⟩ ↦ (hφ_lt_Q k).trans_le ((hQP_next _).trans_eq hφs.symm))
  have hMN : ∀ k, Mw k ≤ Nw k ∧ Nw k < Mw (k + 1) := fun k ↦ by
    refine ⟨((hspecF (P (rK k)) (rK k)).2.1 (φ k)).1, ?_⟩
    rcases hstep k with ⟨hr', hφs⟩ | ⟨hr', hφs⟩
    · dsimp only [Nw, Mw]; rw [hr', hφs]; exact ((hspecF (P (rK k)) (rK k)).2.1 (φ k)).2
    · have hNw_le : Nw k ≤ nF (P (rK k)) (rK k) (Q (rK k) - 1) :=
        (block_right_strictMono (hspecF (P (rK k)) (rK k)).2.1).monotone
          (Nat.le_sub_one_of_lt (hφ_lt_Q k))
      have hMw_ge : P (rK k + 1) ≤ Mw (k + 1) := by
        dsimp only [Mw]; rw [hr', hφs]; exact (hspecF (P (rK k + 1)) (rK k + 1)).1.id_le _
      rw [hP_succ] at hMw_ge; omega
  have hw_block : IsNormalizedBlockSeq b w := isNormalizedBlockSeq_of_family
    (strictMono_nat_of_lt_succ fun k ↦ (hMN k).1.trans_lt (hMN k).2) hMN
    (fun k i ↦ cF (P (rK k)) (rK k) i)
    (fun k ↦ (hspecF _ _).2.2.1 _) (fun k ↦ (hspecF _ _).2.2.2 _)
  have heqv := NormedSpace.isQuasiEquivalentSeq_iff.mp
    ((hb.isQuasiEquivalentSeq_comp_strictMono hφ_mono).symm.trans (hb.2 w hw_block))
  obtain ⟨C₁, _, hC₁⟩ := NormedSpace.isQuasiDominatedBy_iff.mp heqv.1
  obtain ⟨C₂, _, hC₂⟩ := NormedSpace.isQuasiDominatedBy_iff.mp heqv.2
  let r₀ : ℕ := Nat.floor (max C₁ C₂) + 1
  have hr₀ : ∀ z ≤ max C₁ C₂, z < (r₀ : ℝ) + 1 := fun z hz ↦ by
    dsimp only [r₀]; push_cast; linarith [Nat.lt_floor_add_one (max C₁ C₂)]
  let shift : ℕ → ℕ := fun j ↦ K r₀ + (j - P r₀)
  have hshift : ∀ j ∈ sF (P r₀) r₀, rK (shift j) = r₀ ∧ φ (shift j) = j := fun j hj ↦ by
    have hj1 : P r₀ ≤ j := (hF (P r₀) r₀).2.1 j hj
    have hj2 : j < Q r₀ := Nat.lt_succ_of_le (Finset.le_max' (sF (P r₀) r₀) j hj)
    have hrk : rK (shift j) = r₀ := hrK_eq.mpr ⟨Nat.le_add_right _ _, by
      rw [hK_succ r₀]; dsimp only [shift]; omega⟩
    exact ⟨hrk, by dsimp only [φ, shift]; rw [hrk]; omega⟩
  have hinj : Set.InjOn shift (sF (P r₀) r₀) := fun j₁ hj₁ j₂ hj₂ heq ↦
    ((hshift j₁ hj₁).2.symm.trans (congrArg φ heq)).trans (hshift j₂ hj₂).2
  let t₀ : Finset ℕ := (sF (P r₀) r₀).image shift; let a₀ : ℕ → 𝕜 := fun k ↦ aF (P r₀) r₀ (φ k)
  have hsum_w : ∑ k ∈ t₀, a₀ k • w k = ∑ j ∈ sF (P r₀) r₀, aF (P r₀) r₀ j • uF (P r₀) r₀ j := by
    dsimp only [t₀]; rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl fun j hj ↦ by
      obtain ⟨hrk, hφj⟩ := hshift j hj; dsimp only [a₀, w]; rw [hrk, hφj]
  have hsum_b : ∑ k ∈ t₀, a₀ k • b (φ k) = ∑ j ∈ sF (P r₀) r₀, aF (P r₀) r₀ j • b j := by
    dsimp only [t₀]; rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl fun j hj ↦ by
      dsimp only [a₀]; rw [(hshift j hj).2]
  have hd1 := hC₁ t₀ a₀; have hd2 := hC₂ t₀ a₀
  dsimp only [Function.comp_apply] at hd1 hd2; rw [hsum_w, hsum_b] at hd1 hd2
  rcases (hF (P r₀) r₀).2.2 with hlt1 | hlt2
  · nlinarith [hr₀ C₁ (le_max_left _ _),
      norm_nonneg (∑ j ∈ sF (P r₀) r₀, aF (P r₀) r₀ j • uF (P r₀) r₀ j)]
  · nlinarith [hr₀ C₂ (le_max_right _ _),
      norm_nonneg (∑ j ∈ sF (P r₀) r₀, aF (P r₀) r₀ j • b j)]

/-- Uniform unimodular sign bounds (`‖ε k‖ = 1`, including `ε k = ±1`) for a perfectly homogeneous
Schauder basis of a Banach space. -/
theorem IsPerfectlyHomogeneous.exists_uniform_smul_norm_sum_bounds [CompleteSpace X]
    {b : SchauderBasis 𝕜 X} (hb : b.IsPerfectlyHomogeneous) :
    ∃ c > 0, ∃ C > 0, ∀ ε : ℕ → 𝕜, (∀ k, ‖ε k‖ = 1) → ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      c * ‖∑ k ∈ s, a k • b k‖ ≤ ‖∑ k ∈ s, (ε k * a k) • b k‖ ∧
        ‖∑ k ∈ s, (ε k * a k) • b k‖ ≤ C * ‖∑ k ∈ s, a k • b k‖ := by
  obtain ⟨c, hc, C, hC, h⟩ := hb.exists_uniform_norm_sum_bounds
  refine ⟨c, hc, C, hC, fun ε hε s a ↦ ?_⟩
  rw [show (∑ k ∈ s, (ε k * a k) • b k) = ∑ k ∈ s, a k • (ε k • b k) from
    Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm, mul_smul]]
  exact h _ (isNormalizedBlockSeq_smul hb.1 hε) s a

/-- Uniform subsymmetry bounds across all strictly increasing subsequences `b ∘ φ` of a perfectly
homogeneous Schauder basis of a Banach space. -/
theorem IsPerfectlyHomogeneous.exists_uniform_strictMono_norm_sum_bounds [CompleteSpace X]
    {b : SchauderBasis 𝕜 X} (hb : b.IsPerfectlyHomogeneous) :
    ∃ c > 0, ∃ C > 0, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      c * ‖∑ k ∈ s, a k • b k‖ ≤ ‖∑ k ∈ s, a k • b (φ k)‖ ∧
        ‖∑ k ∈ s, a k • b (φ k)‖ ≤ C * ‖∑ k ∈ s, a k • b k‖ := by
  obtain ⟨c, hc, C, hC, h⟩ := hb.exists_uniform_norm_sum_bounds
  exact ⟨c, hc, C, hC,
    fun φ hφ s a ↦ h (⇑b ∘ φ) (isNormalizedBlockSeq_comp_strictMono hb.1 hφ) s a⟩

end Basic

private lemma norm_sum_ofReal_dom {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {b : SchauderBasis 𝕜 X} {K_sub : ℝ}
    (hsub : ∀ {t s : Finset ℕ}, t ⊆ s → ∀ a : ℕ → 𝕜,
      ‖∑ k ∈ t, a k • b k‖ ≤ K_sub * ‖∑ k ∈ s, a k • b k‖)
    {s : Finset ℕ} {w₁ w₂ : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hw₁ : ∀ k ∈ s, 0 ≤ w₁ k) (hw₂ : ∀ k ∈ s, 0 < w₂ k) (hle : ∀ k ∈ s, w₁ k ≤ t * w₂ k) :
    ‖∑ k ∈ s, (w₁ k : 𝕜) • b k‖ ≤ t * K_sub * ‖∑ k ∈ s, (w₂ k : 𝕜) • b k‖ := by
  have hcoef := TauCeti.norm_sum_ofReal_smul_le_of_nonneg (𝕜 := 𝕜)
    (fun v hv ↦ hsub hv (fun k ↦ (w₂ k : 𝕜))) ht (a := fun k ↦ w₁ k / w₂ k)
    (fun k hk ↦ div_nonneg (hw₁ k hk) (hw₂ k hk).le)
    (fun k hk ↦ (div_le_iff₀ (hw₂ k hk)).mpr (hle k hk))
  rwa [show (∑ k ∈ s, ((w₁ k / w₂ k : ℝ) : 𝕜) • (w₂ k : 𝕜) • b k) = ∑ k ∈ s, (w₁ k : 𝕜) • b k from
    Finset.sum_congr rfl fun k hk ↦ by
      rw [smul_smul, ← RCLike.ofReal_mul, div_mul_cancel₀ _ (hw₂ k hk).ne'], ← mul_assoc] at hcoef

private lemma norm_sum_smul_inv_ofReal {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {m₀ : ℝ} (hm₀ : 0 < m₀) (s : Finset ℕ) (a : ℕ → 𝕜) (v : ℕ → Y) :
    ‖∑ k ∈ s, a k • v k‖ = m₀ * ‖∑ k ∈ s, (((m₀⁻¹ : ℝ) : 𝕜) * a k) • v k‖ := by
  rw [show ∑ k ∈ s, a k • v k = (m₀ : 𝕜) • ∑ k ∈ s, (((m₀⁻¹ : ℝ) : 𝕜) * a k) • v k by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [smul_smul, ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hm₀.ne', RCLike.ofReal_one,
        one_mul], norm_smul, RCLike.norm_ofReal, abs_of_pos hm₀]

section Classification

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- Uniform subset-suppression unconditionality for a perfectly homogeneous Schauder basis of a
Banach space over `ℝ` or `ℂ`, obtained by averaging `1` and `±1` block signs. -/
theorem IsPerfectlyHomogeneous.exists_subset_norm_sum_le {b : SchauderBasis 𝕜 X}
    (hb : b.IsPerfectlyHomogeneous) :
    ∃ K ≥ (1 : ℝ), ∀ {t s : Finset ℕ}, t ⊆ s → ∀ a : ℕ → 𝕜,
      ‖∑ k ∈ t, a k • b k‖ ≤ K * ‖∑ k ∈ s, a k • b k‖ := by
  obtain ⟨_, _, C, _, h⟩ := hb.exists_uniform_norm_sum_bounds
  have h1C : 1 ≤ C := by
    simpa [GeneralSchauderBasis.isNormalized_iff.mp hb.1 0] using
      (h (⇑b) (isNormalizedBlockSeq_comp_strictMono hb.1 strictMono_id) {0} (fun _ ↦ 1)).2
  refine ⟨(1 + C) / 2, by linarith, fun {t s} hts a ↦ ?_⟩
  let ε : ℕ → 𝕜 := fun k ↦ if k ∈ t then 1 else -1
  have hε_le := (h (fun k ↦ ε k • b k) (isNormalizedBlockSeq_smul hb.1
    fun k ↦ by dsimp only [ε]; split_ifs <;> simp) s a).2
  have havg : (∑ k ∈ s, a k • b k) + (∑ k ∈ s, a k • (ε k • b k)) =
      (2 : 𝕜) • ∑ k ∈ t, a k • b k := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_congr rfl (fun k _ ↦ show
        a k • b k + a k • (ε k • b k) = if k ∈ t then (2 : 𝕜) • (a k • b k) else 0 by
      dsimp only [ε]; split_ifs
      · rw [one_smul, ← two_smul 𝕜]
      · rw [neg_one_smul, smul_neg, add_neg_cancel]),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hts]
  have hnorm2 : 2 * ‖∑ k ∈ t, a k • b k‖ ≤ (1 + C) * ‖∑ k ∈ s, a k • b k‖ := by
    rw [← RCLike.norm_ofNat (K := 𝕜), ← norm_smul, ← havg]
    exact (norm_add_le _ _).trans ((add_le_add le_rfl hε_le).trans_eq (by ring))
  linarith

omit [CompleteSpace X] in
private lemma contiguous_block_sum_bounds {b : SchauderBasis 𝕜 X} (hb : b.IsPerfectlyHomogeneous)
    {c C K_sub : ℝ} (hc : 0 < c) (hC : 0 < C) (hK_sub : 0 < K_sub)
    (hblock : ∀ u, IsNormalizedBlockSeq b u → ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      c * ‖∑ k ∈ s, a k • b k‖ ≤ ‖∑ k ∈ s, a k • u k‖ ∧
        ‖∑ k ∈ s, a k • u k‖ ≤ C * ‖∑ k ∈ s, a k • b k‖)
    (hsub : ∀ {t s : Finset ℕ}, t ⊆ s → ∀ a : ℕ → 𝕜,
      ‖∑ k ∈ t, a k • b k‖ ≤ K_sub * ‖∑ k ∈ s, a k • b k‖)
    {s : Finset ℕ} (hs : s.Nonempty) (N : ℕ → ℕ) (hN : ∀ k, 1 ≤ N k)
    (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hN_μ : ∀ k, β₁ * μ k ≤ b.fundamentalFunction (N k) ∧
      b.fundamentalFunction (N k) ≤ β₂ * μ k) :
    (c / (C ^ 2 * β₂ * K_sub)) * b.fundamentalFunction (∑ k ∈ s, N k) ≤
        ‖∑ k ∈ s, (μ k : 𝕜) • b k‖ ∧
      ‖∑ k ∈ s, (μ k : 𝕜) • b k‖ ≤
        (C * K_sub / (c ^ 2 * β₁)) * b.fundamentalFunction (∑ k ∈ s, N k) := by
  let M : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range k, N j
  let R : ℕ → ℕ := fun k ↦ M k + (N k - 1)
  have hMR : ∀ k, M k ≤ R k ∧ R k < M (k + 1) := fun k ↦
    ⟨Nat.le_add_right _ _, by dsimp only [R, M]; rw [Finset.sum_range_succ]; have := hN k; omega⟩
  let B : ℕ → X := fun k ↦ ∑ i ∈ Finset.Icc (M k) (R k), b i
  have hB_eq : ∀ k, B k = ∑ t ∈ Finset.range (N k), b (M k + t) := fun k ↦ (Finset.sum_bij
    (fun t _ ↦ M k + t) (fun t ht ↦ Finset.mem_Icc.mpr
      ⟨by omega, by have := Finset.mem_range.mp ht; have := hN k; dsimp only [R]; omega⟩)
    (fun _ _ _ _ heq ↦ by omega) (fun i hi ↦ ⟨i - M k, Finset.mem_range.mpr
      (by have := Finset.mem_Icc.mp hi; have := hN k; dsimp only [R] at *; omega),
      by have := Finset.mem_Icc.mp hi; omega⟩) (fun _ _ ↦ rfl)).symm
  have hB_bounds : ∀ k, c * β₁ * μ k ≤ ‖B k‖ ∧ ‖B k‖ ≤ C * β₂ * μ k := fun k ↦ by
    have hb_sh := hblock (⇑b ∘ fun t ↦ M k + t) (isNormalizedBlockSeq_comp_strictMono hb.1
      fun a₁ a₂ hlt ↦ Nat.add_lt_add_left hlt (M k)) (Finset.range (N k)) (fun _ ↦ 1)
    simp only [Function.comp_apply, one_smul, ← hB_eq k, ← fundamentalFunction_apply] at hb_sh
    exact ⟨by nlinarith [(hN_μ k).1], by nlinarith [(hN_μ k).2]⟩
  have hB_pos : ∀ k, 0 < ‖B k‖ :=
    fun k ↦ (mul_pos (mul_pos hc hβ₁) (hμ k)).trans_le (hB_bounds k).1
  let u : ℕ → X := fun k ↦ ((‖B k‖ : 𝕜)⁻¹) • B k
  have hu_block : IsNormalizedBlockSeq b u := isNormalizedBlockSeq_of_family
    (strictMono_nat_of_lt_succ fun k ↦ (hMR k).1.trans_lt (hMR k).2) hMR
    (fun k _ ↦ ((‖B k‖ : 𝕜)⁻¹)) (fun k ↦ by dsimp only [u, B]; rw [Finset.smul_sum])
    (fun k ↦ by dsimp only [u]; rw [norm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos (hB_pos k), inv_mul_cancel₀ (hB_pos k).ne'])
  let U : Finset ℕ := s.biUnion (fun k ↦ Finset.Icc (M k) (R k))
  have hdisj := pairwiseDisjoint_Icc_of_block hMR (s : Set ℕ)
  have hU_card : U.card = ∑ k ∈ s, N k := by
    dsimp only [U]; rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.card_Icc]; dsimp only [R]; have := hN k; omega
  have hU_pos : 0 < U.card := by
    rcases hs with ⟨k₀, hk₀⟩
    exact hU_card ▸ (hN k₀).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk₀)
  obtain ⟨φU, hφU_mono, hφU_img⟩ := exists_strictMono_image_range_eq (Finset.card_pos.mp hU_pos)
  have hsum_U : ∑ k ∈ s, (‖B k‖ : 𝕜) • u k = ∑ t ∈ Finset.range U.card, b (φU t) := by
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
      ((Finset.sum_biUnion (f := ⇑b) hdisj).symm.trans ?_)
    · dsimp only [u, B]
      rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (hB_pos k).ne'), one_smul]
    · conv_lhs => change ∑ x ∈ U, b x; rw [← hφU_img]
      exact Finset.sum_image fun _ _ _ _ h ↦ hφU_mono.injective h
  have hU_est := hblock (⇑b ∘ φU) (isNormalizedBlockSeq_comp_strictMono hb.1 hφU_mono)
    (Finset.range U.card) (fun _ ↦ 1)
  simp only [Function.comp_apply, one_smul, ← fundamentalFunction_apply] at hU_est
  rw [← hsum_U, hU_card] at hU_est
  have hu_est := hblock u hu_block s (fun k ↦ (‖B k‖ : 𝕜))
  have hcomp1 := norm_sum_ofReal_dom hsub (by positivity : 0 ≤ C * β₂)
    (fun k _ ↦ norm_nonneg _) (fun k _ ↦ hμ k) (fun k _ ↦ (hB_bounds k).2) (s := s)
  have hc2_mul : c * β₁ * ‖∑ k ∈ s, (μ k : 𝕜) • b k‖ ≤ K_sub * ‖∑ k ∈ s, (‖B k‖ : 𝕜) • b k‖ :=
    (le_inv_mul_iff₀ (mul_pos hc hβ₁)).mp ((norm_sum_ofReal_dom hsub
      (by positivity : 0 ≤ (c * β₁)⁻¹) (fun k _ ↦ (hμ k).le) (fun k _ ↦ hB_pos k)
      (fun k _ ↦ (le_inv_mul_iff₀ (mul_pos hc hβ₁)).mpr (hB_bounds k).1) (s := s)).trans_eq
      (mul_assoc _ _ _))
  refine ⟨(div_mul_eq_mul_div _ _ _).trans_le ((div_le_iff₀ (by positivity)).mpr
      ((hU_est.1.trans (hu_est.2.trans (mul_le_mul_of_nonneg_left hcomp1 hC.le))).trans_eq
        (by ring))), ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact ((show ‖∑ k ∈ s, (μ k : 𝕜) • b k‖ * (c ^ 2 * β₁) =
      c * (c * β₁ * ‖∑ k ∈ s, (μ k : 𝕜) • b k‖) by ring).trans_le
    ((mul_le_mul_of_nonneg_left hc2_mul hc.le).trans_eq (by ring))).trans
    ((mul_le_mul_of_nonneg_left (hu_est.1.trans hU_est.2) hK_sub.le).trans_eq (by ring))

/-- Quasi-monotonicity and quasi-multiplicativity of `λ(m) = ‖∑ i ∈ Finset.range m, b i‖` for a
perfectly homogeneous Schauder basis of a Banach space over `ℝ` or `ℂ`. -/
theorem IsPerfectlyHomogeneous.exists_fundamentalFunction_mul_bounds {b : SchauderBasis 𝕜 X}
    (hb : b.IsPerfectlyHomogeneous) :
    ∃ K : ℝ, 1 ≤ K ∧
      (∀ {m n : ℕ}, m ≤ n → b.fundamentalFunction m ≤ K * b.fundamentalFunction n) ∧
      (∀ m k : ℕ, K⁻¹ * b.fundamentalFunction m * b.fundamentalFunction k ≤
          b.fundamentalFunction (m * k) ∧
        b.fundamentalFunction (m * k) ≤
          K * b.fundamentalFunction m * b.fundamentalFunction k) := by
  obtain ⟨c, hc, C, hC, hblock⟩ := hb.exists_uniform_norm_sum_bounds
  obtain ⟨K_sub, hK_sub1, hsub⟩ := hb.exists_subset_norm_sum_le
  have hK_sub_pos : 0 < K_sub := zero_lt_one.trans_le hK_sub1
  let K : ℝ := max K_sub (max (C ^ 2 * K_sub / c) (C * K_sub / c ^ 2))
  refine ⟨K, hK_sub1.trans (le_max_left _ _), fun {m n} hmn ↦ ?_, fun m k ↦ ?_⟩
  · have hle := hsub (Finset.range_mono hmn) (fun _ ↦ (1 : 𝕜))
    simp only [one_smul, ← fundamentalFunction_apply] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
    rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
    have hlm_pos := b.fundamentalFunction_pos hm; have hlk_pos := b.fundamentalFunction_pos hk
    have hcb := contiguous_block_sum_bounds hb hc hC hK_sub_pos hblock hsub
      (Finset.nonempty_range_iff.mpr hk.ne') (fun _ ↦ m) (fun _ ↦ hm)
      (fun _ ↦ b.fundamentalFunction m) (fun _ ↦ hlm_pos) one_pos one_pos
      (fun _ ↦ ⟨(one_mul _).le, (one_mul _).ge⟩)
    rw [show ∑ _j ∈ Finset.range k, m = m * k by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm],
      show ‖∑ _j ∈ Finset.range k, (b.fundamentalFunction m : 𝕜) • b _j‖ =
        b.fundamentalFunction m * b.fundamentalFunction k by
        rw [← Finset.smul_sum, norm_smul, RCLike.norm_ofReal, abs_of_pos hlm_pos,
          ← fundamentalFunction_apply], mul_one, mul_one] at hcb
    refine ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) ((le_max_right _ _).trans (le_max_right _ _))) hlm_pos.le)
        hlk_pos.le).trans (by rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]; exact hcb.2), ?_⟩
    have h1 : b.fundamentalFunction (m * k) ≤
        (C ^ 2 * K_sub / c) * b.fundamentalFunction m * b.fundamentalFunction k := by
      have hcb1 := hcb.1; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hcb1
      rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hlm_pos.le) hlk_pos.le)

/-- Fekete power-law growth sandwich for `λ(m) = ‖∑ i ∈ Finset.range m, b i‖` of a perfectly
homogeneous Schauder basis of a Banach space over `ℝ` or `ℂ`. -/
theorem IsPerfectlyHomogeneous.exists_rpow_bounds_fundamentalFunction {b : SchauderBasis 𝕜 X}
    (hb : b.IsPerfectlyHomogeneous) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ ∃ c₁ > 0, ∃ c₂ > 0, ∀ m : ℕ, m ≥ 1 →
      c₁ * (m : ℝ) ^ α ≤ ‖∑ i ∈ Finset.range m, b i‖ ∧
        ‖∑ i ∈ Finset.range m, b i‖ ≤ c₂ * (m : ℝ) ^ α := by
  obtain ⟨K, hK1, hmono, hmul⟩ := hb.exists_fundamentalFunction_mul_bounds
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1; have hK_inv_pos : 0 < K⁻¹ := inv_pos.mpr hK_pos
  have hf1 : b.fundamentalFunction 1 = 1 := by
    simp [GeneralSchauderBasis.isNormalized_iff.mp hb.1 0]
  have hf_dyad_pos : ∀ r : ℕ, 0 < b.fundamentalFunction (2 ^ r) :=
    fun r ↦ b.fundamentalFunction_pos (Nat.one_le_pow r 2 (by norm_num))
  have hf_le_nat : ∀ m : ℕ, b.fundamentalFunction m ≤ m := fun m ↦ by
    rw [fundamentalFunction_apply]; refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun i _ ↦ GeneralSchauderBasis.isNormalized_iff.mp hb.1 i]; simp
  let u : ℕ → ℝ := fun r ↦ Real.log (K * b.fundamentalFunction (2 ^ r))
  let v : ℕ → ℝ := fun r ↦ -Real.log (K⁻¹ * b.fundamentalFunction (2 ^ r))
  have hu_sub : Subadditive u := fun r s ↦ by
    dsimp only [u]
    rw [← Real.log_mul (mul_pos hK_pos (hf_dyad_pos r)).ne' (mul_pos hK_pos (hf_dyad_pos s)).ne']
    exact Real.log_le_log (mul_pos hK_pos (hf_dyad_pos (r + s)))
      (by rw [pow_add]; nlinarith [(hmul (2 ^ r) (2 ^ s)).2])
  have hv_sub : Subadditive v := fun r s ↦ by
    dsimp only [v]
    have hpr := mul_pos hK_inv_pos (hf_dyad_pos r); have hps := mul_pos hK_inv_pos (hf_dyad_pos s)
    have hlog := Real.log_le_log (mul_pos hpr hps) (by
      rw [pow_add]; nlinarith [(hmul (2 ^ r) (2 ^ s)).1] :
        (K⁻¹ * b.fundamentalFunction (2 ^ r)) * (K⁻¹ * b.fundamentalFunction (2 ^ s)) ≤
          K⁻¹ * b.fundamentalFunction (2 ^ (r + s)))
    rw [Real.log_mul hpr.ne' hps.ne'] at hlog; linarith
  have hu_nonneg : ∀ r : ℕ, 0 ≤ u r := fun r ↦ Real.log_nonneg (by
    have hm := hmono (Nat.one_le_pow r 2 (by norm_num)); rwa [hf1] at hm)
  have hu_bdd : BddBelow (Set.range fun r : ℕ ↦ u r / r) :=
    ⟨0, by rintro _ ⟨r, rfl⟩; exact div_nonneg (hu_nonneg r) (Nat.cast_nonneg r)⟩
  have hv_div_ge : ∀ r : ℕ, -Real.log 2 ≤ v r / r := fun r ↦ by
    rcases Nat.eq_zero_or_pos r with rfl | hr; · simpa using Real.log_nonneg (by norm_num)
    dsimp only [v]; rw [le_div_iff₀ (Nat.cast_pos.mpr hr)]
    have hlog := Real.log_le_log (mul_pos hK_inv_pos (hf_dyad_pos r))
      ((mul_le_mul (inv_le_one_of_one_le₀ hK1) (hf_le_nat (2 ^ r))
        (hf_dyad_pos r).le zero_le_one).trans_eq (by simp : 1 * ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r))
    rw [Real.log_pow] at hlog; linarith
  have hv_bdd : BddBelow (Set.range fun r : ℕ ↦ v r / r) :=
    ⟨-Real.log 2, by rintro _ ⟨r, rfl⟩; exact hv_div_ge r⟩
  have hu_tend := hu_sub.tendsto_lim hu_bdd; have hv_tend := hv_sub.tendsto_lim hv_bdd
  have hlim_sum : hu_sub.lim + hv_sub.lim = 0 := by
    have heq : (fun r : ℕ ↦ u r / r + v r / r) =ᶠ[atTop]
        fun r : ℕ ↦ (2 * Real.log K) / (r : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with r _; rw [← add_div]; dsimp only [u, v]
      rw [Real.log_mul hK_pos.ne' (hf_dyad_pos r).ne',
        Real.log_mul hK_inv_pos.ne' (hf_dyad_pos r).ne', Real.log_inv]; ring
    exact tendsto_nhds_unique ((hu_tend.add hv_tend).congr' heq)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let α : ℝ := hu_sub.lim / Real.log 2
  have hα0 : 0 ≤ α := div_nonneg (ge_of_tendsto hu_tend (Filter.Eventually.of_forall fun r ↦
    div_nonneg (hu_nonneg r) (Nat.cast_nonneg r))) hlog2_pos.le
  have hα1 : α ≤ 1 := by
    have hv_lim := ge_of_tendsto hv_tend (Filter.Eventually.of_forall hv_div_ge)
    dsimp only [α]; rw [div_le_one hlog2_pos]; linarith
  have hdyad : ∀ r : ℕ, K⁻¹ * ((2 ^ r : ℕ) : ℝ) ^ α ≤ b.fundamentalFunction (2 ^ r) ∧
      b.fundamentalFunction (2 ^ r) ≤ K * ((2 ^ r : ℕ) : ℝ) ^ α := fun r ↦ by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [pow_zero, hf1]; simp [inv_le_one_of_one_le₀ hK1, hK1]
    · have hu_le := (le_div_iff₀ (Nat.cast_pos.mpr hr)).mp (hu_sub.lim_le_div hu_bdd hr.ne')
      have hv_le := (le_div_iff₀ (Nat.cast_pos.mpr hr)).mp (hv_sub.lim_le_div hv_bdd hr.ne')
      have hrα : hu_sub.lim * (r : ℝ) = Real.log (((2 ^ r : ℕ) : ℝ) ^ α) := by
        rw [show ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r by simp, Real.log_rpow (by positivity),
          Real.log_pow]; dsimp only [α]; field_simp [hlog2_pos.ne']
      have hp_pow : 0 < ((2 ^ r : ℕ) : ℝ) ^ α := by positivity
      have hsum_r : hu_sub.lim * (r : ℝ) + hv_sub.lim * (r : ℝ) = 0 := by
        rw [← add_mul, hlim_sum, zero_mul]
      have hexp_l := (Real.log_le_log_iff (mul_pos hK_inv_pos (hf_dyad_pos r)) hp_pow).mp
        (by dsimp only [v] at hv_le; linarith)
      have hexp_h := (Real.log_le_log_iff hp_pow (mul_pos hK_pos (hf_dyad_pos r))).mp
        (by dsimp only [u] at hu_le; linarith)
      exact ⟨(inv_mul_le_iff₀ hK_pos).mpr hexp_h, (inv_mul_le_iff₀ hK_pos).mp hexp_l⟩
  refine ⟨α, hα0, hα1, (2 * K ^ 2)⁻¹, by positivity, 2 * K ^ 2, by positivity, fun m hm ↦ ?_⟩
  rw [← fundamentalFunction_apply]; let r : ℕ := Nat.log 2 m
  have hm_low : 2 ^ r ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_high : m ≤ 2 ^ (r + 1) := (Nat.lt_pow_succ_log_self (by norm_num) m).le
  have hrpow_low := Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hm_low) hα0
  have hrpow_high := Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hm_high) hα0
  have hrpow_succ : ((2 ^ (r + 1) : ℕ) : ℝ) ^ α ≤ 2 * ((2 ^ r : ℕ) : ℝ) ^ α := by
    rw [show ((2 ^ (r + 1) : ℕ) : ℝ) = 2 * ((2 ^ r : ℕ) : ℝ) by push_cast [pow_succ']; rfl,
      Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hα1) (by positivity)
  refine ⟨?_, (hmono hm_high).trans ((mul_le_mul_of_nonneg_left ((hdyad (r + 1)).2.trans
    (mul_le_mul_of_nonneg_left (hrpow_succ.trans (mul_le_mul_of_nonneg_left hrpow_low
      zero_le_two)) hK_pos.le)) hK_pos.le).trans_eq (by ring))⟩
  have h1 := (inv_mul_le_iff₀ hK_pos).mp ((hdyad r).1.trans (hmono hm_low))
  have h2 := hrpow_high.trans hrpow_succ; rw [inv_mul_le_iff₀ (by positivity)]
  linarith [show K * (K * b.fundamentalFunction m) = K ^ 2 * b.fundamentalFunction m by ring]

private lemma isQuasiEquivalentSeq_lp_of_rpow {b : SchauderBasis 𝕜 X}
    (hb : b.IsPerfectlyHomogeneous) {α c₁ c₂ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hrpow : ∀ m : ℕ, m ≥ 1 →
      c₁ * (m : ℝ) ^ α ≤ ‖∑ i ∈ Finset.range m, b i‖ ∧
        ‖∑ i ∈ Finset.range m, b i‖ ≤ c₂ * (m : ℝ) ^ α) :
    ∃ (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤), have : Fact (1 ≤ p) := ⟨hp1⟩
      NormedSpace.IsQuasiEquivalentSeq 𝕜 (⇑b)
        (⇑(lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top)) := by classical
  obtain ⟨c, hc, C, hC, hblock⟩ := hb.exists_uniform_norm_sum_bounds
  obtain ⟨K_sub, hK_sub1, hsub⟩ := hb.exists_subset_norm_sum_le
  have hK_sub_pos : 0 < K_sub := zero_lt_one.trans_le hK_sub1
  let q : ℝ := α⁻¹; have hq1 : 1 ≤ q := (one_le_inv₀ hα0).mpr hα1
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1; have hq_inv : q⁻¹ = α := inv_inv α
  let p : ℝ≥0∞ := ENNReal.ofReal q; have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq1
  have hp_top : p ≠ ⊤ := ENNReal.ofReal_ne_top; refine ⟨p, hp1, hp_top, ?_⟩
  let _instFact : Fact (1 ≤ p) := ⟨hp1⟩; let ep := ⇑(lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top)
  have hnorm_ep : ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ k ∈ s, a k • ep k‖ = (∑ k ∈ s, ‖a k‖ ^ q) ^ α := fun s a ↦ by
    have hp_toReal : p.toReal = q := ENNReal.toReal_ofReal hq_pos.le
    have hpow := lp.norm_sum_single (hp_toReal ▸ hq_pos) a s
    rw [hp_toReal, ← show (∑ k ∈ s, a k • ep k) = ∑ k ∈ s, lp.single p k (a k) from
      Finset.sum_congr rfl fun k _ ↦ by simp [ep, lp.unconditionalBasis_apply, ← lp.single_smul]]
      at hpow
    rw [← hpow, ← Real.rpow_mul (norm_nonneg _), ← hq_inv, mul_inv_cancel₀ hq_pos.ne',
      Real.rpow_one]
  let A₁ : ℝ := c * c₁ / (C ^ 2 * c₂ * K_sub); let A₂ : ℝ := C * K_sub * c₂ / (c ^ 2 * c₁)
  have hint_bounds : ∀ {s : Finset ℕ}, s.Nonempty → ∀ N : ℕ → ℕ, (∀ k, 1 ≤ N k) →
      A₁ * (∑ k ∈ s, (N k : ℝ)) ^ α ≤ ‖∑ k ∈ s, (((N k : ℝ) ^ α : ℝ) : 𝕜) • b k‖ ∧
        ‖∑ k ∈ s, (((N k : ℝ) ^ α : ℝ) : 𝕜) • b k‖ ≤ A₂ * (∑ k ∈ s, (N k : ℝ)) ^ α := by
    intro s ⟨k₀, hk₀⟩ N hN
    have hcb := contiguous_block_sum_bounds hb hc hC hK_sub_pos hblock hsub ⟨k₀, hk₀⟩ N hN
      (fun k ↦ (N k : ℝ) ^ α) (fun k ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hN k)) α)
      hc₁ hc₂ fun k ↦ by simpa [fundamentalFunction_apply] using hrpow (N k) (hN k)
    have hrS := hrpow (∑ k ∈ s, N k)
      ((hN k₀).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk₀))
    rw [Nat.cast_sum, ← fundamentalFunction_apply] at hrS
    exact ⟨((show A₁ * (∑ k ∈ s, (N k : ℝ)) ^ α = (c / (C ^ 2 * c₂ * K_sub)) *
        (c₁ * (∑ k ∈ s, (N k : ℝ)) ^ α) by dsimp [A₁]; ring).trans_le
        (mul_le_mul_of_nonneg_left hrS.1 (by positivity))).trans hcb.1,
      hcb.2.trans ((mul_le_mul_of_nonneg_left hrS.2 (by positivity)).trans_eq
        (by dsimp [A₂]; ring))⟩
  let D₁ : ℝ := A₁ / (2 * K_sub); let D₂ : ℝ := 2 * K_sub * A₂
  have hD₁_pos : 0 < D₁ := by positivity
  have hreal1 : ∀ {s : Finset ℕ}, s.Nonempty → ∀ v : ℕ → ℝ, (∀ k ∈ s, 1 ≤ v k) →
      D₁ * (∑ k ∈ s, v k ^ q) ^ α ≤ ‖∑ k ∈ s, (v k : 𝕜) • b k‖ ∧
        ‖∑ k ∈ s, (v k : 𝕜) • b k‖ ≤ D₂ * (∑ k ∈ s, v k ^ q) ^ α := by
    intro s hs v hv; let y : ℕ → ℝ := fun k ↦ v k ^ q
    let N : ℕ → ℕ := fun k ↦ if k ∈ s then Nat.floor (y k) + 1 else 1
    have hN1 : ∀ k, 1 ≤ N k := fun k ↦ by dsimp only [N]; split_ifs <;> omega
    have hv0 : ∀ k ∈ s, 0 ≤ v k := fun k hk ↦ zero_le_one.trans (hv k hk)
    have hy_bd : ∀ k ∈ s, y k ≤ (N k : ℝ) ∧ (N k : ℝ) ≤ 2 * y k := fun k hk ↦ by
      have hy1 : 1 ≤ y k := Real.one_le_rpow (hv k hk) hq_pos.le
      dsimp only [N]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]; push_cast
      exact ⟨(Nat.lt_floor_add_one (y k)).le, by linarith [Nat.floor_le (zero_le_one.trans hy1)]⟩
    have h2α : (2 : ℝ) ^ α ≤ 2 := by simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hα1
    have hNα_bd : ∀ k ∈ s, v k ≤ (N k : ℝ) ^ α ∧ (N k : ℝ) ^ α ≤ 2 * v k := fun k hk ↦ by
      have hy0 : 0 ≤ y k := Real.rpow_nonneg (hv0 k hk) q
      have hy_eq : y k ^ α = v k := by
        dsimp only [y]; rw [← Real.rpow_mul (hv0 k hk), ← hq_inv, mul_inv_cancel₀ hq_pos.ne',
          Real.rpow_one]
      have hlow := Real.rpow_le_rpow hy0 (hy_bd k hk).1 hα0.le
      have hhigh := Real.rpow_le_rpow (Nat.cast_nonneg _) (hy_bd k hk).2 hα0.le
      rw [hy_eq] at hlow; rw [Real.mul_rpow (by positivity) hy0, hy_eq] at hhigh
      exact ⟨hlow, hhigh.trans (mul_le_mul_of_nonneg_right h2α (hv0 k hk))⟩
    have hsum_y0 : 0 ≤ ∑ k ∈ s, y k := Finset.sum_nonneg fun k hk ↦ Real.rpow_nonneg (hv0 k hk) q
    have hsumN_l := Real.rpow_le_rpow hsum_y0 (Finset.sum_le_sum fun k hk ↦ (hy_bd k hk).1) hα0.le
    have hsumN_h : (∑ k ∈ s, (N k : ℝ)) ^ α ≤ 2 * (∑ k ∈ s, y k) ^ α := by
      have hrp := Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _)
        ((Finset.sum_le_sum fun k hk ↦ (hy_bd k hk).2).trans_eq (Finset.mul_sum _ _ _).symm)
        hα0.le
      rw [Real.mul_rpow (by positivity) hsum_y0] at hrp
      exact hrp.trans (mul_le_mul_of_nonneg_right h2α (Real.rpow_nonneg hsum_y0 α))
    have hint := hint_bounds hs N hN1
    have hdom_up := norm_sum_ofReal_dom hsub zero_le_one hv0
      (fun k _ ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hN1 k)) α)
      (fun k hk ↦ by simpa using (hNα_bd k hk).1) (s := s)
    have hdom_low := norm_sum_ofReal_dom hsub (by norm_num : (0 : ℝ) ≤ 2)
      (fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) α)
      (fun k hk ↦ zero_lt_one.trans_le (hv k hk)) (fun k hk ↦ (hNα_bd k hk).2) (s := s)
    refine ⟨?_, ?_⟩
    · dsimp only [D₁]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact ((mul_le_mul_of_nonneg_left hsumN_l (by positivity)).trans
        (hint.1.trans hdom_low)).trans_eq (by ring)
    · dsimp only [D₂]; rw [one_mul] at hdom_up
      exact (hdom_up.trans (mul_le_mul_of_nonneg_left (hint.2.trans
        (mul_le_mul_of_nonneg_left hsumN_h (by positivity))) hK_sub_pos.le)).trans_eq (by ring)
  have hall : ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      c * D₁ * ‖∑ k ∈ s, a k • ep k‖ ≤ ‖∑ k ∈ s, a k • b k‖ ∧
        ‖∑ k ∈ s, a k • b k‖ ≤ C * D₂ * ‖∑ k ∈ s, a k • ep k‖ := fun s a ↦ by
    let s' : Finset ℕ := s.filter (fun k ↦ a k ≠ 0)
    have hs_ep : ∑ k ∈ s', a k • ep k = ∑ k ∈ s, a k • ep k := Finset.sum_subset
      (Finset.filter_subset _ _) fun k hks hk ↦ by simp [show a k = 0 by simpa [s', hks] using hk]
    have hs_b : ∑ k ∈ s', a k • b k = ∑ k ∈ s, a k • b k := Finset.sum_subset
      (Finset.filter_subset _ _) fun k hks hk ↦ by simp [show a k = 0 by simpa [s', hks] using hk]
    rw [← hs_ep, ← hs_b]; rcases s'.eq_empty_or_nonempty with hemp | hne; · rw [hemp]; simp
    let m₀ : ℝ := s'.inf' hne (fun k ↦ ‖a k‖); let a' : ℕ → 𝕜 := fun k ↦ ((m₀⁻¹ : ℝ) : 𝕜) * a k
    have hm₀_pos : 0 < m₀ :=
      (Finset.lt_inf'_iff hne).mpr fun k hk ↦ norm_pos_iff.mpr (Finset.mem_filter.mp hk).2
    have ha'1 : ∀ k ∈ s', 1 ≤ ‖a' k‖ := fun k hk ↦ by
      dsimp only [a']; rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hm₀_pos),
        le_inv_mul_iff₀ hm₀_pos, mul_one]; exact Finset.inf'_le (fun j ↦ ‖a j‖) hk
    let ε : ℕ → 𝕜 := fun k ↦ if a' k = 0 then 1 else a' k / (‖a' k‖ : 𝕜)
    have hε_norm : ∀ k, ‖ε k‖ = 1 := fun k ↦ by
      dsimp only [ε]; split_ifs with hk0; · simp
      rw [norm_div, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hk0),
        div_self (norm_ne_zero_iff.mpr hk0)]
    have hrot_bd := hblock (fun k ↦ ε k • b k) (isNormalizedBlockSeq_smul hb.1 hε_norm)
      s' (fun k ↦ (‖a' k‖ : 𝕜))
    have hrb := hreal1 hne (fun k ↦ ‖a' k‖) ha'1; rw [← hnorm_ep s' a'] at hrb
    have ha'_bd : c * D₁ * ‖∑ k ∈ s', a' k • ep k‖ ≤ ‖∑ k ∈ s', a' k • b k‖ ∧
        ‖∑ k ∈ s', a' k • b k‖ ≤ C * D₂ * ‖∑ k ∈ s', a' k • ep k‖ := by
      rw [show ∑ k ∈ s', a' k • b k = ∑ k ∈ s', (‖a' k‖ : 𝕜) • (ε k • b k) from
        Finset.sum_congr rfl fun k hk ↦ by
          have hk0 : a' k ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le (ha'1 k hk)).ne'
          dsimp only [ε]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0, smul_smul,
            mul_div_cancel₀ _ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk0))]]
      exact ⟨(mul_assoc c D₁ _).trans_le ((mul_le_mul_of_nonneg_left hrb.1 hc.le).trans
        hrot_bd.1), hrot_bd.2.trans ((mul_le_mul_of_nonneg_left hrb.2 hC.le).trans_eq
        (mul_assoc C D₂ _).symm)⟩
    rw [norm_sum_smul_inv_ofReal hm₀_pos s' a ep, norm_sum_smul_inv_ofReal hm₀_pos s' a (⇑b)]
    exact ⟨(by ring : c * D₁ * (m₀ * _) = m₀ * (c * D₁ * _)).trans_le
        (mul_le_mul_of_nonneg_left ha'_bd.1 hm₀_pos.le),
      (mul_le_mul_of_nonneg_left ha'_bd.2 hm₀_pos.le).trans_eq (by ring)⟩
  rw [NormedSpace.isQuasiEquivalentSeq_iff, NormedSpace.isQuasiDominatedBy_iff,
    NormedSpace.isQuasiDominatedBy_iff]
  exact ⟨⟨C * D₂, by positivity, fun s a ↦ (hall s a).2⟩, ⟨(c * D₁)⁻¹, by positivity,
    fun s a ↦ (le_inv_mul_iff₀ (mul_pos hc hD₁_pos)).mpr (hall s a).1⟩⟩

/-- **Zippin's Classification Theorem**: Every perfectly homogeneous Schauder basis `b` of a
Banach space `X` over `ℝ` or `ℂ` is quasi-equivalent either to the canonical unit coordinate basis
of `C₀(ℕ, 𝕜)` or to the canonical unit coordinate basis of `ℓ^p(ℕ, 𝕜)` for some `1 ≤ p < ∞`. -/
theorem exists_isQuasiEquivalentSeq_lp_or_zeroAtInfty_of_isPerfectlyHomogeneous
    (b : SchauderBasis 𝕜 X) (hb : b.IsPerfectlyHomogeneous) :
    NormedSpace.IsQuasiEquivalentSeq 𝕜 (⇑b)
      (⇑(ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜))) ∨
    ∃ (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤), have : Fact (1 ≤ p) := ⟨hp1⟩
      NormedSpace.IsQuasiEquivalentSeq 𝕜 (⇑b)
        (⇑(lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top)) := by
  obtain ⟨α, hα0, hα1, c₁, hc₁, c₂, hc₂, hrpow⟩ := hb.exists_rpow_bounds_fundamentalFunction
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · refine Or.inl ?_; obtain ⟨K_sub, hK_sub1, hsub⟩ := hb.exists_subset_norm_sum_le
    have hK_sub_pos : 0 < K_sub := zero_lt_one.trans_le hK_sub1
    let e₀ := ⇑(ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜))
    have hnorm_e₀ : ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
        ‖∑ k ∈ s, a k • e₀ k‖ = ((s.sup fun k ↦ ‖a k‖₊ : ℝ≥0) : ℝ) := fun s a ↦ by
      rw [show (∑ k ∈ s, a k • e₀ k) = ∑ k ∈ s, ZeroAtInftyContinuousMap.single k (a k) from
        Finset.sum_congr rfl fun k _ ↦ by simp [e₀, ZeroAtInftyContinuousMap.smul_single_one],
        ← coe_nnNorm, ZeroAtInftyContinuousMap.nnnorm_sum_single]
    rw [NormedSpace.isQuasiEquivalentSeq_iff, NormedSpace.isQuasiDominatedBy_iff,
      NormedSpace.isQuasiDominatedBy_iff]
    refine ⟨⟨4 * K_sub * c₂, by positivity, fun s a ↦ ?_⟩, ⟨K_sub, hK_sub_pos, fun s a ↦ ?_⟩⟩
    · rcases s.eq_empty_or_nonempty with rfl | _; · simp
      let N : ℕ := s.sup id + 1
      have hsN : s ⊆ Finset.range N := fun k hk ↦ Finset.mem_range.mpr
        (by have : k ≤ s.sup id := Finset.le_sup (f := id) hk; dsimp only [N]; omega)
      have hS : ∀ u ⊆ s, ‖∑ k ∈ u, b k‖ ≤ K_sub * c₂ := fun u hu ↦ by
        have h1 := hsub (hu.trans hsN) (fun _ ↦ (1 : 𝕜)); simp only [one_smul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (by simpa using (hrpow N (Nat.le_add_left 1 _)).2) hK_sub_pos.le)
      exact (TauCeti.norm_sum_smul_le_four_mul (𝕜 := 𝕜) hS (norm_nonneg _) fun k hk ↦ by
        rw [hnorm_e₀ s a, ← coe_nnNorm]
        exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖a j‖₊) hk)).trans_eq (by ring)
    · rw [hnorm_e₀ s a]; let R : ℝ := K_sub * ‖∑ k ∈ s, a k • b k‖
      have hR0 : 0 ≤ R := by positivity
      refine (NNReal.coe_le_coe.mpr (Finset.sup_le fun k hk ↦
        (Real.le_toNNReal_iff_coe_le hR0).mpr ?_)).trans_eq (Real.coe_toNNReal R hR0)
      have h1 := hsub (Finset.singleton_subset_iff.mpr hk) a
      rwa [Finset.sum_singleton, norm_smul, GeneralSchauderBasis.isNormalized_iff.mp hb.1 k,
        mul_one, ← coe_nnNorm] at h1
  · exact Or.inr (isQuasiEquivalentSeq_lp_of_rpow hb hα_pos hα1 hc₁ hc₂ hrpow)

end Classification
end SchauderBasis

namespace lp

/-- For `1 ≤ p < ∞`, the canonical unit coordinate basis of `ℓ^p(ℕ, 𝕜)` is perfectly homogeneous.
-/
theorem isPerfectlyHomogeneous_unconditionalBasis {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis.IsPerfectlyHomogeneous := by
  have hp₀ := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  let b := (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis
  have hb_eq : ∀ (c₀ : 𝕜) (i : ℕ), c₀ • b i = lp.single p i c₀ := fun c₀ i ↦ by
    dsimp only [b]; rw [UnconditionalSchauderBasis.coe_toSchauderBasis,
      lp.unconditionalBasis_apply, ← lp.single_smul, smul_eq_mul, mul_one]
  refine ⟨GeneralSchauderBasis.isNormalized_iff.mpr fun i ↦ by
    rw [UnconditionalSchauderBasis.coe_toSchauderBasis]
    exact GeneralSchauderBasis.isNormalized_iff.mp (lp.isNormalized_unconditionalBasis hp) i, ?_⟩
  rintro u ⟨m, n, c, _, hmn, hu_eq, hu_norm⟩
  have hdisj := SchauderBasis.pairwiseDisjoint_Icc_of_block hmn Set.univ
  have hblk_one : ∀ k, ∑ i ∈ Finset.Icc (m k) (n k), ‖c i‖ ^ p.toReal = 1 := fun k ↦ by
    have hpow := lp.norm_sum_single hp₀ c (Finset.Icc (m k) (n k))
    rw [← show u k = ∑ i ∈ Finset.Icc (m k) (n k), lp.single p i (c i) by
      rw [hu_eq k]; exact Finset.sum_congr rfl fun i _ ↦ hb_eq (c i) i,
      hu_norm k, Real.one_rpow] at hpow; exact hpow.symm
  refine SchauderBasis.isQuasiEquivalentSeq_of_norm_sum_eq fun s a ↦ ?_
  obtain ⟨g, hg, hsum_u⟩ := SchauderBasis.exists_block_sum_coeff hmn hu_eq s a
  let U : Finset ℕ := s.biUnion (fun k ↦ Finset.Icc (m k) (n k))
  have hpow_u := lp.norm_sum_single hp₀ g U; have hpow_b := lp.norm_sum_single hp₀ a s
  rw [← hsum_u.trans (Finset.sum_congr rfl fun i _ ↦ hb_eq (g i) i)] at hpow_u
  rw [← show ∑ k ∈ s, a k • b k = ∑ k ∈ s, lp.single p k (a k) from
    Finset.sum_congr rfl fun k _ ↦ hb_eq (a k) k] at hpow_b
  have hsum_rpow : ∑ i ∈ U, ‖g i‖ ^ p.toReal = ∑ k ∈ s, ‖a k‖ ^ p.toReal := by
    dsimp only [U]; rw [Finset.sum_biUnion (hdisj.subset (Set.subset_univ _))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [show ∑ i ∈ Finset.Icc (m k) (n k), ‖g i‖ ^ p.toReal =
        ‖a k‖ ^ p.toReal * ∑ i ∈ Finset.Icc (m k) (n k), ‖c i‖ ^ p.toReal by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [hg k hk i hi, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)],
      hblk_one k, mul_one]
  exact (by rw [← Real.rpow_one ‖∑ k ∈ s, a k • b k‖, ← mul_inv_cancel₀ hp₀.ne',
    Real.rpow_mul (norm_nonneg _), hpow_b, ← hsum_rpow, ← hpow_u, ← Real.rpow_mul (norm_nonneg _),
    mul_inv_cancel₀ hp₀.ne', Real.rpow_one])

end lp

namespace ZeroAtInftyContinuousMap

/-- The canonical unit coordinate basis of `C₀(ℕ, 𝕜)` is perfectly homogeneous. -/
theorem isPerfectlyHomogeneous_unconditionalBasis {𝕜 : Type*} [NontriviallyNormedField 𝕜] :
    (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ)
      (𝕜 := 𝕜)).toSchauderBasis.IsPerfectlyHomogeneous := by
  let b := (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis
  have hb_eq : ∀ (c₀ : 𝕜) (i : ℕ), c₀ • b i = single i c₀ := fun c₀ i ↦ by
    dsimp only [b]; rw [UnconditionalSchauderBasis.coe_toSchauderBasis]; simp [smul_single_one]
  refine ⟨GeneralSchauderBasis.isNormalized_iff.mpr fun i ↦ by
    rw [UnconditionalSchauderBasis.coe_toSchauderBasis]
    exact GeneralSchauderBasis.isNormalized_iff.mp isNormalized_unconditionalBasis i, ?_⟩
  rintro u ⟨m, n, c, _, hmn, hu_eq, hu_norm⟩
  have hblk_sup : ∀ k, (Finset.Icc (m k) (n k)).sup (fun i ↦ ‖c i‖₊) = 1 := fun k ↦ by
    have hnn : ‖u k‖₊ = 1 := NNReal.eq (by rw [coe_nnNorm, hu_norm k, NNReal.coe_one])
    rw [← hnn, hu_eq k, show (∑ i ∈ Finset.Icc (m k) (n k), c i • b i) =
      ∑ i ∈ Finset.Icc (m k) (n k), single i (c i) from
      Finset.sum_congr rfl fun i _ ↦ hb_eq (c i) i, nnnorm_sum_single]
  refine SchauderBasis.isQuasiEquivalentSeq_of_norm_sum_eq fun s a ↦ ?_
  obtain ⟨g, hg, hsum_u⟩ := SchauderBasis.exists_block_sum_coeff hmn hu_eq s a
  rw [← coe_nnNorm, ← coe_nnNorm, hsum_u.trans (Finset.sum_congr rfl fun i _ ↦ hb_eq (g i) i),
    show ∑ k ∈ s, a k • b k = ∑ k ∈ s, single k (a k) from
      Finset.sum_congr rfl fun k _ ↦ hb_eq (a k) k, nnnorm_sum_single, nnnorm_sum_single]
  congr 1; rw [Finset.sup_biUnion]
  refine (Finset.sup_congr rfl fun k hk ↦ le_antisymm (Finset.sup_le fun i hi ↦ ?_) ?_).symm
  · rw [hg k hk i hi, nnNorm_mul]
    have hci : ‖c i‖₊ ≤ 1 := (Finset.le_sup (f := fun j ↦ ‖c j‖₊) hi).trans_eq (hblk_sup k)
    exact (mul_le_mul_of_nonneg_left hci (zero_le : 0 ≤ ‖a k‖₊)).trans_eq (mul_one _)
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_Icc.mpr (hmn k).1)
      (fun i ↦ ‖c i‖₊)
    have hc1 : ‖c i₀‖₊ = 1 := hmax.symm.trans (hblk_sup k)
    rw [← mul_one ‖a k‖₊, ← hc1, ← nnNorm_mul, ← hg k hk i₀ hi₀]
    exact Finset.le_sup (f := fun i ↦ ‖g i‖₊) hi₀

end ZeroAtInftyContinuousMap
