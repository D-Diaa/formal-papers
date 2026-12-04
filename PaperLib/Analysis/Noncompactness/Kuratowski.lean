module

public import PaperLib.Analysis.Noncompactness.Basic
public import PaperLib.Dynamics.InfiniteDimensional.KuratowskiMeasure
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Bases

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Istrăţescu Separation Measure of Noncompactness, Ball Addition, and Minimal Sets

This module develops the Istrăţescu separation measure of noncompactness `β(Q)`
(`Metric.istratescuNoncompactness`), compares it with the Hausdorff measure `χ(Q)`
(`Metric.hausdorffNoncompactness`) and Kuratowski measure `α(Q)` (`Metric.kuratowskiMeasure`) via
`χ(Q) ≤ β(Q) ≤ α(Q) ≤ 2 χ(Q)`, proves the infinite-dimensional ball-addition identity
`χ(Q + t • closedBall 0 1) = χ(Q) + t`, and establishes the axiomatic theory of measures of
noncompactness and `φ`-minimal sets (`Metric.IsMinimalFor`, `Metric.IsMinimalizable`,
`Metric.IsStrictlyMinimalizable`, and Benavides's minimalizability theorems for `β` and `χ`).

## Main declarations

* `Metric.IsInfinitelySeparated`, `Metric.istratescuNoncompactness`: infinite `r`-separated
  sequences, Istrăţescu separation measure `β(Q)`, and its bounded-set calculus.
* `Metric.kuratowskiMeasure_le_of_hasDiamCover`,
  `Metric.exists_hasDiamCover_of_kuratowskiMeasure_lt`,
  `Metric.hausdorffNoncompactness_le_istratescuNoncompactness`,
  `Metric.istratescuNoncompactness_le_kuratowskiMeasure`,
  `Metric.kuratowskiMeasure_le_two_mul_hausdorff`,
  `Metric.hausdorffNoncompactness_add_closedBall`: diameter-cover interface, comparison chain
  `χ ≤ β ≤ α ≤ 2 χ`, and infinite-dimensional ball addition.
* `Metric.IsTopologicalMNC`, `Metric.IsUnionMaxMNC`, `Metric.IsMinimalFor`,
  `Metric.IsMinimalizable`, `Metric.IsStrictlyMinimalizable`,
  `Metric.exists_isMinimalFor_of_union_eq`, `Metric.exists_isMinimalFor_kuratowskiMeasure`,
  `Metric.isMinimalFor_istratescu_of_kuratowskiMeasure`,
  `Metric.isMinimalizable_istratescuNoncompactness`,
  `Metric.isStrictlyMinimalizable_hausdorffNoncompactness`: axiomatic MNCs and minimal sets.
-/

@[expose] public section

namespace Metric

open Set Bornology Filter TopologicalSpace
open scoped NNReal ENNReal Pointwise

private lemma isBounded_smul_set {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (c : 𝕜) {Q : Set E} (hQ : IsBounded Q) : IsBounded (c • Q) := by
  have hf : LipschitzWith ‖c‖₊ (fun x : E ↦ c • x) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
  simpa only [Set.image_smul] using hf.isBounded_image hQ

private lemma noncompactness_smul_of_le {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E] (φ : Set E → ℝ)
    (h0 : φ ∅ = 0) (h1 : ∀ x : E, φ {x} = 0)
    (hle : ∀ (a : 𝕜) {A : Set E}, a ≠ 0 → IsBounded A → φ (a • A) ≤ ‖a‖ * φ A)
    (c : 𝕜) {Q : Set E} (hQ : IsBounded Q) : φ (c • Q) = ‖c‖ * φ Q := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [norm_zero, zero_mul]
    rcases Q.eq_empty_or_nonempty with rfl | hne
    exacts [by simpa using h0, by rw [Set.zero_smul_set hne]; exact h1 0]
  · refine le_antisymm (hle c hc hQ) ?_
    have hinv := hle c⁻¹ (inv_ne_zero hc) (isBounded_smul_set c hQ)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv; have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    calc ‖c‖ * φ Q ≤ ‖c‖ * (‖c‖⁻¹ * φ (c • Q)) := mul_le_mul_of_nonneg_left hinv hc_pos.le
      _ = φ (c • Q) := by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

private lemma noncompactness_vadd_of_lipschitz {E : Type*} [SeminormedAddCommGroup E]
    (φ : Set E → ℝ)
    (hlip : ∀ (f : E → E) {A : Set E}, LipschitzWith 1 f → IsBounded A → φ (f '' A) ≤ φ A)
    (x : E) {Q : Set E} (hQ : IsBounded Q) : φ (x +ᵥ Q) = φ Q := by
  have h1 : LipschitzWith 1 (fun y : E ↦ x +ᵥ y) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [dist_eq_norm]
  have h2 : LipschitzWith 1 (fun y : E ↦ -x +ᵥ y) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [dist_eq_norm]
  refine le_antisymm ((Set.image_vadd (a := x) (t := Q)) ▸ hlip _ h1 hQ) ?_
  have hle := hlip _ h2 (h1.isBounded_image hQ)
  rwa [Set.image_vadd, Set.image_vadd, vadd_vadd, neg_add_cancel, zero_vadd] at hle

private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ n, g n ∈ S := by
  classical
  have : Infinite S := hS.to_subtype; let e := Nat.Subtype.orderIsoOfNat S
  exact ⟨fun n ↦ (e n : ℕ), fun _ _ hmn ↦ e.strictMono hmn, fun n ↦ (e n).2⟩

section KuratowskiCoverInterface

variable {X : Type*} [PseudoMetricSpace X]

/-- If `Q ⊆ X` admits a finite diameter-`r` covering (`r ≥ 0`), then `kuratowskiMeasure Q ≤ r`. -/
theorem kuratowskiMeasure_le_of_hasDiamCover {Q : Set X} {r : ℝ} {n : ℕ} (hr : 0 ≤ r)
    (h : HasDiamCover r Q n) : kuratowskiMeasure Q ≤ r := by
  let r' : ℝ≥0 := ⟨r, hr⟩
  have hle : eKuratowskiMeasure Q ≤ (r' : ℝ≥0∞) :=
    eKuratowskiMeasure_le_of_hasDiamCover (r := r') h
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top hle).trans_eq rfl

/-- If `Q ⊆ X` is bounded and `kuratowskiMeasure Q < ε`, then `Q` admits a finite diameter-`ε`
covering. -/
theorem exists_hasDiamCover_of_kuratowskiMeasure_lt {Q : Set X} (hQ : IsBounded Q) {ε : ℝ}
    (hlt : kuratowskiMeasure Q < ε) : ∃ n : ℕ, HasDiamCover ε Q n := by
  have hε0 : 0 < ε := (kuratowskiMeasure_nonneg Q).trans_lt hlt
  let r : ℝ≥0 := ⟨ε, hε0.le⟩
  have hr : (r : ℝ≥0∞) = ENNReal.ofReal ε := (ENNReal.ofReal_eq_coe_nnreal hε0.le).symm
  have helt : eKuratowskiMeasure Q < (r : ℝ≥0∞) := by
    rw [← ofReal_kuratowskiMeasure hQ, hr]
    exact (ENNReal.ofReal_lt_ofReal_iff hε0).mpr hlt
  rcases iInf_lt_iff.mp helt with ⟨s, hs⟩
  rcases iInf_lt_iff.mp hs with ⟨⟨n, hn⟩, hs_lt⟩
  exact ⟨n, hn.mono_scale (NNReal.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp hs_lt).le)⟩

end KuratowskiCoverInterface

section Istratescu

variable {X : Type*} [PseudoMetricSpace X]

/-- `IsInfinitelySeparated r M` holds when `M` contains an injective sequence with pairwise
distances at least `r`. -/
def IsInfinitelySeparated (r : ℝ) (M : Set X) : Prop :=
  ∃ x : ℕ → X, Function.Injective x ∧ (∀ n, x n ∈ M) ∧
    ∀ ⦃n m : ℕ⦄, n ≠ m → r ≤ dist (x n) (x m)

/-- Definitional unfolding of `Metric.IsInfinitelySeparated`. -/
lemma isInfinitelySeparated_def {r : ℝ} {M : Set X} :
    IsInfinitelySeparated r M ↔ ∃ x : ℕ → X, Function.Injective x ∧ (∀ n, x n ∈ M) ∧
      ∀ ⦃n m : ℕ⦄, n ≠ m → r ≤ dist (x n) (x m) := Iff.rfl

/-- Decreasing the separation threshold preserves `IsInfinitelySeparated`. -/
lemma IsInfinitelySeparated.mono_radius {r₁ r₂ : ℝ} {M : Set X}
    (h : IsInfinitelySeparated r₂ M) (hr : r₁ ≤ r₂) : IsInfinitelySeparated r₁ M :=
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, fun _ _ hnm ↦ hr.trans (h.choose_spec.2.2 hnm)⟩

/-- Passing to a superset preserves `IsInfinitelySeparated`. -/
lemma IsInfinitelySeparated.mono_set {r : ℝ} {M₁ M₂ : Set X}
    (h : IsInfinitelySeparated r M₁) (hM : M₁ ⊆ M₂) : IsInfinitelySeparated r M₂ :=
  ⟨h.choose, h.choose_spec.1, fun n ↦ hM (h.choose_spec.2.1 n), h.choose_spec.2.2⟩

private lemma isInfinitelySeparated_subseq_of_infinite {r : ℝ} {x : ℕ → X}
    (hx_inj : Function.Injective x) (hx_sep : ∀ ⦃n m : ℕ⦄, n ≠ m → r ≤ dist (x n) (x m))
    {S : Set ℕ} (hS : S.Infinite) {M : Set X} (hxM : ∀ n ∈ S, x n ∈ M) :
    IsInfinitelySeparated r M := by
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := exists_strictMono_mem_of_infinite hS
  exact ⟨x ∘ φ, hx_inj.comp hφ_mono.injective, fun k ↦ hxM _ (hφ_mem k),
    fun _ _ hkl ↦ hx_sep (hφ_mono.injective.ne hkl)⟩

/-- The Istrăţescu separation measure of noncompactness `β(Q)` of `Q` (`0` if unbounded). -/
noncomputable def istratescuNoncompactness (Q : Set X) : ℝ :=
  sSup (insert 0 {r : ℝ | 0 < r ∧ IsInfinitelySeparated r Q})

/-- Definitional unfolding of `Metric.istratescuNoncompactness`. -/
lemma istratescuNoncompactness_def (Q : Set X) :
    istratescuNoncompactness Q = sSup (insert 0 {r : ℝ | 0 < r ∧ IsInfinitelySeparated r Q}) := rfl

/-- The Istrăţescu measure of noncompactness is nonnegative. -/
theorem istratescuNoncompactness_nonneg (Q : Set X) : 0 ≤ istratescuNoncompactness Q :=
  Real.sSup_nonneg (by rintro r (rfl | ⟨hr, -⟩); exacts [le_rfl, hr.le])

private lemma bddAbove_setOf_isInfinitelySeparated {Q : Set X} (hQ : IsBounded Q) :
    BddAbove (insert 0 {r : ℝ | 0 < r ∧ IsInfinitelySeparated r Q}) :=
  ⟨diam Q, by rintro r (rfl | ⟨-, x, -, hx_mem, hx_sep⟩); exacts
    [diam_nonneg, (hx_sep zero_ne_one).trans (dist_le_diam_of_mem hQ (hx_mem 0) (hx_mem 1))]⟩

/-- If `Q` is bounded and infinitely `r`-separated, then `r ≤ β(Q)`. -/
theorem le_istratescuNoncompactness_of_isInfinitelySeparated {Q : Set X} (hQ : IsBounded Q)
    {r : ℝ} (h : IsInfinitelySeparated r Q) : r ≤ istratescuNoncompactness Q := by
  rcases le_or_gt r 0 with hr | hr
  exacts [hr.trans (istratescuNoncompactness_nonneg Q),
    le_csSup (bddAbove_setOf_isInfinitelySeparated hQ) (Or.inr ⟨hr, h⟩)]

/-- If `0 ≤ r < β(Q)`, then there exists `s > r` such that `Q` is infinitely `s`-separated. -/
theorem exists_isInfinitelySeparated_of_lt_istratescuNoncompactness {Q : Set X} {r : ℝ}
    (hr : 0 ≤ r) (hlt : r < istratescuNoncompactness Q) :
    ∃ s : ℝ, r < s ∧ IsInfinitelySeparated s Q := by
  let S : Set ℝ := insert 0 {s : ℝ | 0 < s ∧ IsInfinitelySeparated s Q}
  have hS_pos : 0 < sSup S := hr.trans_lt hlt
  have hS_bdd : BddAbove S := by
    by_contra hnb; rw [Real.sSup_of_not_bddAbove hnb] at hS_pos; exact lt_irrefl 0 hS_pos
  obtain ⟨s, hsS, hrs⟩ := (lt_csSup_iff hS_bdd ⟨0, mem_insert 0 _⟩).mp hlt
  rcases hsS with rfl | ⟨-, hs_sep⟩
  exacts [False.elim (lt_irrefl 0 (hr.trans_lt hrs)), ⟨s, hrs, hs_sep⟩]

/-- The empty set has Istrăţescu measure of noncompactness `0`. -/
@[simp, grind =]
theorem istratescuNoncompactness_empty : istratescuNoncompactness (∅ : Set X) = 0 := by
  have hempty : {r : ℝ | 0 < r ∧ IsInfinitelySeparated r (∅ : Set X)} = ∅ := by
    ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    rintro _ ⟨x, -, hx, -⟩; exact hx 0
  rw [istratescuNoncompactness_def, hempty, insert_empty_eq, csSup_singleton]

/-- Every singleton has Istrăţescu measure of noncompactness `0`. -/
@[simp, grind =]
theorem istratescuNoncompactness_singleton (x : X) :
    istratescuNoncompactness ({x} : Set X) = 0 := by
  have hempty : {r : ℝ | 0 < r ∧ IsInfinitelySeparated r ({x} : Set X)} = ∅ := by
    ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    rintro _ ⟨y, hy_inj, hy_mem, -⟩
    exact zero_ne_one (hy_inj ((mem_singleton_iff.mp (hy_mem 0)).trans
      (mem_singleton_iff.mp (hy_mem 1)).symm))
  rw [istratescuNoncompactness_def, hempty, insert_empty_eq, csSup_singleton]

private lemma exists_isInfinitelySeparated_of_not_hasFiniteEpsNet {ε : ℝ} (hε : 0 < ε)
    {Q : Set X} (hnet : ¬ HasFiniteEpsNet ε Q) : IsInfinitelySeparated ε Q := by
  classical
  let P (n : ℕ) (f : Fin n → X) : Prop :=
    (∀ i, f i ∈ Q) ∧ ∀ i j : Fin n, i < j → ε ≤ dist (f i) (f j)
  have hstep : ∀ n (f : Fin n → X), P n f → ∃ y : X, P (n + 1) (Fin.snoc f y) := by
    intro n f ⟨hf_mem, hf_sep⟩
    have hnot : ¬ IsEpsNet ε Q (range f) := fun h ↦ hnet ⟨range f, finite_range f, h⟩
    rw [isEpsNet_def] at hnot; push Not at hnot; obtain ⟨y, hyQ, hy_sep⟩ := hnot
    refine ⟨y, Fin.lastCases (by simpa using hyQ) (fun i ↦ by simpa using hf_mem i),
      Fin.lastCases (fun j hij ↦ absurd hij (Fin.not_lt.mpr (Fin.le_last j)))
        (fun i j hij ↦ Fin.lastCases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j hij)⟩
    · rw [Fin.snoc_castSucc, Fin.snoc_last, dist_comm]; exact hy_sep (f i) (mem_range_self i)
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hf_sep i j' (Fin.castSucc_lt_castSucc_iff.mp hij')
  let seq : (n : ℕ) → Subtype (P n) := Nat.rec ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    fun n s ↦ ⟨Fin.snoc s.1 (hstep n s.1 s.2).choose, (hstep n s.1 s.2).choose_spec⟩
  let x : ℕ → X := fun n ↦ (seq (n + 1)).1 (Fin.last n)
  have hval : ∀ n m (hm : m < n), (seq n).1 ⟨m, hm⟩ = x m := fun n ↦ by
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      intro m hm; rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hmn | rfl
      · have hcast : (⟨m, hm⟩ : Fin (n + 1)) = Fin.castSucc ⟨m, hmn⟩ := rfl
        have hsucc : (seq (n + 1)).1 =
            Fin.snoc (seq n).1 (hstep n (seq n).1 (seq n).2).choose := rfl
        rw [hcast, hsucc, Fin.snoc_castSucc]; exact ih m hmn
      · rfl
  have hx_ne : ∀ ⦃n m : ℕ⦄, n ≠ m → ε ≤ dist (x n) (x m) := by
    have hlt : ∀ m n : ℕ, m < n → ε ≤ dist (x m) (x n) := fun m n hmn ↦
      (hval (n + 1) m (Nat.lt_succ_of_lt hmn)) ▸
        (seq (n + 1)).2.2 ⟨m, Nat.lt_succ_of_lt hmn⟩ ⟨n, Nat.lt_succ_self n⟩ hmn
    intro n m hnm; rcases lt_trichotomy n m with h | rfl | h
    exacts [hlt n m h, False.elim (hnm rfl), by rw [dist_comm]; exact hlt m n h]
  refine ⟨x, fun n m heq ↦ ?_, fun n ↦ (seq (n + 1)).2.1 (Fin.last n), hx_ne⟩
  by_contra hne; have hle := hx_ne hne; rw [heq, dist_self] at hle; linarith

/-- Monotonicity of the Istrăţescu measure of noncompactness on bounded sets. -/
theorem istratescuNoncompactness_mono {Q₁ Q₂ : Set X} (hsub : Q₁ ⊆ Q₂) (hQ₂ : IsBounded Q₂) :
    istratescuNoncompactness Q₁ ≤ istratescuNoncompactness Q₂ := by
  refine csSup_le_csSup (bddAbove_setOf_isInfinitelySeparated hQ₂) ⟨0, mem_insert 0 _⟩ ?_
  rintro r (rfl | ⟨hr_pos, hr_sep⟩); exacts [mem_insert 0 _, Or.inr ⟨hr_pos, hr_sep.mono_set hsub⟩]

/-- Closure invariance of the Istrăţescu measure of noncompactness for bounded sets. -/
theorem istratescuNoncompactness_closure {Q : Set X} (hQ : IsBounded Q) :
    istratescuNoncompactness (closure Q) = istratescuNoncompactness Q := by
  classical
  refine le_antisymm ?_ (istratescuNoncompactness_mono subset_closure hQ.closure)
  refine le_of_not_gt fun hlt ↦ ?_; set r := istratescuNoncompactness Q
  obtain ⟨s, hrs, x, _, hx_mem, hx_sep⟩ :=
    exists_isInfinitelySeparated_of_lt_istratescuNoncompactness
      (istratescuNoncompactness_nonneg Q) hlt
  have hδ : 0 < (s - r) / 4 := by linarith
  let y : ℕ → X := fun n ↦ (Metric.mem_closure_iff.mp (hx_mem n) ((s - r) / 4) hδ).choose
  have hy_sep : ∀ ⦃n m : ℕ⦄, n ≠ m → (r + s) / 2 ≤ dist (y n) (y m) := fun n m hnm ↦ by
    have h2 := (Metric.mem_closure_iff.mp (hx_mem n) ((s - r) / 4) hδ).choose_spec.2
    have h3 := (Metric.mem_closure_iff.mp (hx_mem m) ((s - r) / 4) hδ).choose_spec.2
    rw [dist_comm] at h3; linarith [dist_triangle4 (x n) (y n) (y m) (x m), hx_sep hnm]
  have hs'_pos : 0 < (r + s) / 2 := by have := istratescuNoncompactness_nonneg Q; linarith
  linarith [le_istratescuNoncompactness_of_isInfinitelySeparated hQ ⟨y,
    fun n m heq ↦ by by_contra hnm; have := hy_sep hnm; rw [heq, dist_self] at this; linarith,
    fun n ↦ (Metric.mem_closure_iff.mp (hx_mem n) ((s - r) / 4) hδ).choose_spec.1, hy_sep⟩]

/-- Finite union property: `β(Q₁ ∪ Q₂) = max (β(Q₁)) (β(Q₂))` for bounded sets `Q₁, Q₂`. -/
theorem istratescuNoncompactness_union {Q₁ Q₂ : Set X} (hQ₁ : IsBounded Q₁) (hQ₂ : IsBounded Q₂) :
    istratescuNoncompactness (Q₁ ∪ Q₂) =
      max (istratescuNoncompactness Q₁) (istratescuNoncompactness Q₂) := by
  refine le_antisymm ?_ (max_le
    (istratescuNoncompactness_mono subset_union_left (hQ₁.union hQ₂))
    (istratescuNoncompactness_mono subset_union_right (hQ₁.union hQ₂)))
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨s, hms, x, hx_inj, hx_mem, hx_sep⟩ :=
    exists_isInfinitelySeparated_of_lt_istratescuNoncompactness
      ((istratescuNoncompactness_nonneg Q₁).trans (le_max_left _ _)) hlt
  have huniv : (univ : Set ℕ) ⊆ {n | x n ∈ Q₁} ∪ {n | x n ∈ Q₂} := fun n _ ↦ hx_mem n
  rcases Set.infinite_union.mp (infinite_univ.mono huniv) with hS | hS
  · have := le_istratescuNoncompactness_of_isInfinitelySeparated hQ₁
      (isInfinitelySeparated_subseq_of_infinite hx_inj hx_sep hS fun _ hn ↦ hn)
    linarith [le_max_left (istratescuNoncompactness Q₁) (istratescuNoncompactness Q₂)]
  · have := le_istratescuNoncompactness_of_isInfinitelySeparated hQ₂
      (isInfinitelySeparated_subseq_of_infinite hx_inj hx_sep hS fun _ hn ↦ hn)
    linarith [le_max_right (istratescuNoncompactness Q₁) (istratescuNoncompactness Q₂)]

/-- Lipschitz distortion bound: if `f : X → Y` is `K`-Lipschitz and `Q` is bounded, then
`β(f '' Q) ≤ K * β(Q)`. -/
theorem istratescuNoncompactness_image_le_of_lipschitz {Y : Type*} [PseudoMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) {Q : Set X} (hQ : IsBounded Q) :
    istratescuNoncompactness (f '' Q) ≤ (K : ℝ) * istratescuNoncompactness Q := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨s, hs_gt, y, hy_inj, hy_mem, hy_sep⟩ :=
    exists_isInfinitelySeparated_of_lt_istratescuNoncompactness
      (mul_nonneg K.coe_nonneg (istratescuNoncompactness_nonneg Q)) hlt
  rcases eq_zero_or_pos K with rfl | hK_pos
  · have hs_pos : 0 < s := by simpa using hs_gt
    obtain ⟨x₀, _, hx₀⟩ := hy_mem 0; obtain ⟨x₁, _, hx₁⟩ := hy_mem 1
    have h0 : dist (y 0) (y 1) ≤ 0 := by simpa [← hx₀, ← hx₁] using hf.dist_le_mul x₀ x₁
    linarith [hy_sep zero_ne_one]
  · have hK_real : (0 : ℝ) < K := NNReal.coe_pos.mpr hK_pos
    have hK_pos' : 0 < s / (K : ℝ) := div_pos (lt_of_le_of_lt
      (mul_nonneg hK_real.le (istratescuNoncompactness_nonneg Q)) hs_gt) hK_real
    let x : ℕ → X := fun n ↦ (hy_mem n).choose
    have hx_sep : ∀ ⦃n m : ℕ⦄, n ≠ m → s / (K : ℝ) ≤ dist (x n) (x m) := fun n m hnm ↦
      (div_le_iff₀' hK_real).mpr ((hy_sep hnm).trans (by
        simpa only [x, (hy_mem n).choose_spec.2, (hy_mem m).choose_spec.2] using
          hf.dist_le_mul (x n) (x m)))
    have hle := le_istratescuNoncompactness_of_isInfinitelySeparated hQ ⟨x, fun n m heq ↦ by
      by_contra hnm; have := hx_sep hnm; rw [heq, dist_self] at this; linarith,
      fun n ↦ (hy_mem n).choose_spec.1, hx_sep⟩
    have hmul : s ≤ (K : ℝ) * istratescuNoncompactness Q := by
      calc s = (K : ℝ) * (s / K) := (mul_div_cancel₀ s hK_real.ne').symm
        _ ≤ (K : ℝ) * istratescuNoncompactness Q := mul_le_mul_of_nonneg_left hle hK_real.le
    linarith

section IstratescuNormSMul

/-- Translation invariance of the Istrăţescu measure of noncompactness. -/
theorem istratescuNoncompactness_vadd {E : Type*} [SeminormedAddCommGroup E] (x : E)
    {Q : Set E} (hQ : IsBounded Q) :
    istratescuNoncompactness (x +ᵥ Q) = istratescuNoncompactness Q :=
  noncompactness_vadd_of_lipschitz istratescuNoncompactness
    (fun _ {_} hf hA ↦ by simpa using istratescuNoncompactness_image_le_of_lipschitz hf hA) x hQ

variable {𝕜 E : Type*} [NormedDivisionRing 𝕜] [SeminormedAddCommGroup E]
  [Module 𝕜 E] [NormSMulClass 𝕜 E]

/-- Positive homogeneity of `β(Q)` under scalar multiplication of bounded sets. -/
theorem istratescuNoncompactness_smul (c : 𝕜) {Q : Set E} (hQ : IsBounded Q) :
    istratescuNoncompactness (c • Q) = ‖c‖ * istratescuNoncompactness Q := by
  refine noncompactness_smul_of_le istratescuNoncompactness istratescuNoncompactness_empty
    istratescuNoncompactness_singleton (fun a A _ hA ↦ ?_) c hQ
  have hf : LipschitzWith ‖a‖₊ (fun x : E ↦ a • x) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
  simpa only [Set.image_smul, coe_nnNorm] using istratescuNoncompactness_image_le_of_lipschitz hf hA

end IstratescuNormSMul

end Istratescu

section ComparisonAndBallAddition

variable {X : Type*} [PseudoMetricSpace X]

/-- Comparison between Hausdorff and Istrăţescu measures: `χ(Q) ≤ β(Q)` for bounded `Q`. -/
theorem hausdorffNoncompactness_le_istratescuNoncompactness {Q : Set X} (hQ : IsBounded Q) :
    hausdorffNoncompactness Q ≤ istratescuNoncompactness Q := by
  refine le_of_not_gt fun hlt ↦ ?_
  set r := istratescuNoncompactness Q; set ε := (r + hausdorffNoncompactness Q) / 2
  have hε_pos : 0 < ε := by have := istratescuNoncompactness_nonneg Q; dsimp only [ε]; linarith
  have hnot : ¬ HasFiniteEpsNet ε Q := fun hnet ↦
    not_lt.mpr (hausdorffNoncompactness_le_of_hasFiniteEpsNet hε_pos hnet)
      (by dsimp only [ε]; linarith)
  have hle := le_istratescuNoncompactness_of_isInfinitelySeparated hQ
    (exists_isInfinitelySeparated_of_not_hasFiniteEpsNet hε_pos hnot)
  dsimp only [ε] at hle; linarith

/-- Comparison between Istrăţescu and Kuratowski measures: `β(Q) ≤ α(Q)` for bounded `Q`. -/
theorem istratescuNoncompactness_le_kuratowskiMeasure {Q : Set X} (hQ : IsBounded Q) :
    istratescuNoncompactness Q ≤ kuratowskiMeasure Q := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨s, hks, x, _, hx_mem, hx_sep⟩ :=
    exists_isInfinitelySeparated_of_lt_istratescuNoncompactness
      (kuratowskiMeasure_nonneg Q) hlt
  set r := (kuratowskiMeasure Q + s) / 2
  have hkr : kuratowskiMeasure Q < r := by dsimp [r]; linarith
  have hrs : r < s := by dsimp [r]; linarith
  obtain ⟨m, U, hU_cov, hU_diam⟩ := exists_hasDiamCover_of_kuratowskiMeasure_lt hQ hkr
  let g : ℕ → Fin m := fun n ↦ (mem_iUnion.mp (hU_cov (hx_mem n))).choose
  obtain ⟨n, k, hnk, hgnk⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hnU : x n ∈ U (g k) := hgnk ▸ (mem_iUnion.mp (hU_cov (hx_mem n))).choose_spec
  have hkU : x k ∈ U (g k) := (mem_iUnion.mp (hU_cov (hx_mem k))).choose_spec
  linarith [hx_sep hnk, dist_le_diam_of_mem (hU_diam (g k)).1 hnU hkU, (hU_diam (g k)).2]

/-- Comparison between Kuratowski and Hausdorff measures: `α(Q) ≤ 2 χ(Q)` for bounded `Q`. -/
theorem kuratowskiMeasure_le_two_mul_hausdorff {Q : Set X} (hQ : IsBounded Q) :
    kuratowskiMeasure Q ≤ 2 * hausdorffNoncompactness Q := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε := hausdorffNoncompactness Q + δ / 2
  have hε_pos : 0 < ε :=
    add_pos_of_nonneg_of_pos (hausdorffNoncompactness_nonneg Q) (half_pos hδ)
  obtain ⟨S, hS_fin, hS_net⟩ := hasFiniteEpsNet_of_hausdorffNoncompactness_lt hQ
    (lt_add_of_pos_right (hausdorffNoncompactness Q) (half_pos hδ))
  let e := hS_fin.toFinset.equivFin
  have hcov : HasDiamCover (2 * ε) Q hS_fin.toFinset.card := by
    refine hasDiamCover_iff.mpr ⟨fun i ↦ ball (e.symm i).1 ε, fun x hx ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨s, hsS, hxs⟩ := hS_net x hx
      exact mem_iUnion.mpr ⟨e ⟨s, hS_fin.mem_toFinset.mpr hsS⟩, by simpa using hxs⟩
    · exact ⟨isBounded_ball, (diam_ball hε_pos.le).trans_eq rfl⟩
  rw [show 2 * ε = 2 * hausdorffNoncompactness Q + δ by dsimp [ε]; ring] at hcov
  exact kuratowskiMeasure_le_of_hasDiamCover
    (add_nonneg (mul_nonneg zero_le_two (hausdorffNoncompactness_nonneg Q)) hδ.le) hcov

private lemma eq_zero_iff_totallyBounded_of_sandwich (φ : Set X → ℝ) {Q : Set X} (hQ : IsBounded Q)
    (hlo : hausdorffNoncompactness Q ≤ φ Q) (hhi : φ Q ≤ 2 * hausdorffNoncompactness Q) :
    φ Q = 0 ↔ TotallyBounded Q := by
  rw [← hausdorffNoncompactness_eq_zero_iff hQ]
  have := hausdorffNoncompactness_nonneg Q; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- A bounded set has Istrăţescu measure of noncompactness `0` iff it is totally bounded. -/
theorem istratescuNoncompactness_eq_zero_iff {Q : Set X} (hQ : IsBounded Q) :
    istratescuNoncompactness Q = 0 ↔ TotallyBounded Q :=
  eq_zero_iff_totallyBounded_of_sandwich istratescuNoncompactness hQ
    (hausdorffNoncompactness_le_istratescuNoncompactness hQ)
    ((istratescuNoncompactness_le_kuratowskiMeasure hQ).trans
      (kuratowskiMeasure_le_two_mul_hausdorff hQ))

/-- In a complete pseudometric space, bounded `Q` has `β(Q) = 0` iff `closure Q` is compact. -/
theorem istratescuNoncompactness_eq_zero_iff_isCompact_closure [CompleteSpace X] {Q : Set X}
    (hQ : IsBounded Q) : istratescuNoncompactness Q = 0 ↔ IsCompact (closure Q) := by
  rw [istratescuNoncompactness_eq_zero_iff hQ, ← hausdorffNoncompactness_eq_zero_iff hQ,
    hausdorffNoncompactness_eq_zero_iff_isCompact_closure hQ]

private lemma infDist_finiteSubmodule_lt_of_add_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Q S : Set E} (hS_fin : S.Finite) {t ε : ℝ} (ht : 0 < t) (htε : t < ε)
    (hnet : IsEpsNet ε (Q + t • closedBall (0 : E) 1) S) :
    ∀ q ∈ Q, ∃ p ∈ Submodule.span ℝ S, ‖q - p‖ < ε - t := by
  intro q hq; let F : Submodule ℝ E := Submodule.span ℝ S
  have hF_fd : FiniteDimensional ℝ F := .of_fg ⟨hS_fin.toFinset, by simp [F]⟩
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  let K : Set E := Subtype.val '' closedBall (0 : F) (2 * ‖q‖)
  have h0K : (0 : E) ∈ K := ⟨0, by simp⟩
  obtain ⟨p, ⟨⟨p, hpF⟩, -, rfl⟩, hpinf⟩ := ((isCompact_closedBall (0 : F) (2 * ‖q‖)).image
    continuous_subtype_val).exists_infDist_eq_dist ⟨0, h0K⟩ q
  have hp_best : ∀ z ∈ F, ‖q - p‖ ≤ ‖q - z‖ := fun z hzF ↦ by
    by_cases hz : ‖z‖ ≤ 2 * ‖q‖
    · rw [← dist_eq_norm, ← dist_eq_norm, ← hpinf]
      exact infDist_le_dist_of_mem ⟨⟨z, hzF⟩, mem_closedBall_zero_iff.mpr hz, rfl⟩
    · push Not at hz
      have : ‖q - p‖ ≤ ‖q‖ := by
        rw [← dist_eq_norm]; exact (hpinf ▸ infDist_le_dist_of_mem (x := q) h0K).trans (by simp)
      rw [norm_sub_rev q z]; linarith [norm_sub_norm_le z q]
  refine ⟨p, hpF, ?_⟩; set d := ‖q - p‖; rcases eq_or_ne d 0 with hd | hd
  · rw [hd]; linarith
  · have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
    let u : E := d⁻¹ • (q - p); have hu_mem : u ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos)]
      exact (inv_mul_cancel₀ hd_pos.ne').le
    obtain ⟨s, hsS, hqs⟩ := hnet (q + t • u) (add_mem_add hq (smul_mem_smul_set hu_mem))
    let c : ℝ := 1 + t * d⁻¹; have hc_pos : 0 < c := by positivity
    let z : E := p + c⁻¹ • (s - p)
    have hcz : c • (q - z) = (q + t • u) - s := by
      simp only [z, c, u]; rw [sub_add_eq_sub_sub, smul_sub, smul_smul,
        mul_inv_cancel₀ hc_pos.ne', one_smul, add_smul, one_smul, smul_smul]; abel
    have hle : d + t ≤ ‖(q + t • u) - s‖ := by
      calc d + t = c * d := by dsimp only [c]; field_simp [hd_pos.ne']
        _ ≤ c * ‖q - z‖ := mul_le_mul_of_nonneg_left
          (hp_best z (F.add_mem hpF (F.smul_mem _ (F.sub_mem (Submodule.subset_span hsS) hpF))))
          hc_pos.le
        _ = ‖c • (q - z)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
        _ = ‖(q + t • u) - s‖ := by rw [hcz]
    rw [dist_eq_norm] at hqs; linarith

/-- **Ball-addition identity** in infinite-dimensional real normed spaces: for every nonempty
bounded set `Q` and every `t ≥ 0`, `χ(Q + t • closedBall 0 1) = χ(Q) + t`. -/
theorem hausdorffNoncompactness_add_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hinf : ¬ FiniteDimensional ℝ E) {Q : Set E} (hQ_ne : Q.Nonempty)
    (hQ : IsBounded Q) {t : ℝ} (ht : 0 ≤ t) :
    hausdorffNoncompactness (Q + t • closedBall (0 : E) 1) = hausdorffNoncompactness Q + t := by
  have hB : IsBounded (t • closedBall (0 : E) 1) := isBounded_smul_set t isBounded_closedBall
  refine le_antisymm ?_ ?_
  · calc hausdorffNoncompactness (Q + t • closedBall (0 : E) 1)
        ≤ hausdorffNoncompactness Q + hausdorffNoncompactness (t • closedBall (0 : E) 1) :=
      hausdorffNoncompactness_add_le hQ hB
      _ = hausdorffNoncompactness Q + ‖t‖ * hausdorffNoncompactness (closedBall (0 : E) 1) := by
        rw [hausdorffNoncompactness_smul t isBounded_closedBall]
      _ ≤ hausdorffNoncompactness Q + t * 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg ht]; gcongr
        exact hausdorffNoncompactness_closedBall_le 0 zero_le_one
      _ = hausdorffNoncompactness Q + t := by rw [mul_one]
  · rcases ht.eq_or_lt with rfl | ht_pos
    · rw [Set.zero_smul_set ⟨0, mem_closedBall_self zero_le_one⟩, add_zero, add_zero]
    · refine le_of_not_gt fun hlt ↦ ?_
      set ε := (hausdorffNoncompactness (Q + t • closedBall (0 : E) 1) +
        (hausdorffNoncompactness Q + t)) / 2
      have hε_gt : hausdorffNoncompactness (Q + t • closedBall (0 : E) 1) < ε := by
        dsimp only [ε]; linarith
      obtain ⟨q₀, hq₀⟩ := hQ_ne
      have hball_sub : closedBall q₀ t ⊆ Q + t • closedBall (0 : E) 1 := fun y hy ↦ by
        refine ⟨q₀, hq₀, t • (t⁻¹ • (y - q₀)), smul_mem_smul_set ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
          exact (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hy)
            (inv_nonneg.mpr ht_pos.le)).trans (inv_mul_cancel₀ ht_pos.ne').le
        · rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]; dsimp; abel
      have ht_le : t ≤ hausdorffNoncompactness (Q + t • closedBall (0 : E) 1) := by
        have hmon := hausdorffNoncompactness_mono hball_sub (IsBounded.add hQ hB)
        rwa [hausdorffNoncompactness_closedBall_eq_of_not_finiteDimensional
          (𝕜 := ℝ) hinf q₀ ht_pos.le] at hmon
      obtain ⟨S, hS_fin, hS_net⟩ :=
        hasFiniteEpsNet_of_hausdorffNoncompactness_lt (IsBounded.add hQ hB) hε_gt
      have happrox :=
        infDist_finiteSubmodule_lt_of_add_closedBall hS_fin ht_pos (ht_le.trans_lt hε_gt) hS_net
      let F : Submodule ℝ E := Submodule.span ℝ S
      have hF_fd : FiniteDimensional ℝ F := .of_fg ⟨hS_fin.toFinset, by simp [F]⟩
      have : ProperSpace F := FiniteDimensional.proper ℝ F
      obtain ⟨R, hR⟩ := hQ.subset_closedBall (0 : E); let M : ℝ := max ((ε - t) + R) 0
      have hK₀_tb : TotallyBounded (Subtype.val '' closedBall (0 : F) M) :=
        ((isCompact_closedBall (0 : F) M).image continuous_subtype_val).totallyBounded
      have hQ_le : hausdorffNoncompactness Q ≤ ε - t := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨T, hT_fin, hT_net⟩ := totallyBounded_iff_hasFiniteEpsNet.mp hK₀_tb δ hδ
        refine hausdorffNoncompactness_le_of_hasFiniteEpsNet (by linarith)
          ⟨T, hT_fin, fun q hq ↦ ?_⟩
        obtain ⟨p, hpF, hqp⟩ := happrox q hq
        have hp_norm : ‖p‖ ≤ M := by
          have hqR : ‖q‖ ≤ R := mem_closedBall_zero_iff.mp (hR hq)
          have hpq : ‖p - q‖ < ε - t := by rwa [norm_sub_rev]
          calc ‖p‖ = ‖(p - q) + q‖ := by congr 1; abel
            _ ≤ ‖p - q‖ + ‖q‖ := norm_add_le _ _
            _ ≤ (ε - t) + R := add_le_add hpq.le hqR
            _ ≤ M := le_max_left _ _
        obtain ⟨w, hwT, hpw⟩ := hT_net p ⟨⟨p, hpF⟩, mem_closedBall_zero_iff.mpr hp_norm, rfl⟩
        exact ⟨w, hwT, (dist_triangle q p w).trans_lt (by rw [dist_eq_norm]; linarith)⟩
      dsimp only [ε] at hQ_le; linarith

end ComparisonAndBallAddition

section AxiomaticAndMinimal

/-- Axiomatic measure of noncompactness `φ : Set X → ℝ` on a topological bornology `X`:
nonnegative on bounded sets, vanishing on bounded sets iff their closure is compact, invariant
under closure, and subadditive with respect to binary unions (`φ(B₁ ∪ B₂) ≤ max (φ B₁) (φ B₂)`). -/
class IsTopologicalMNC {X : Type*} [TopologicalSpace X] [Bornology X]
    (φ : Set X → ℝ) : Prop where
  nonneg : ∀ B, IsBounded B → 0 ≤ φ B
  eq_zero_iff : ∀ B, IsBounded B → (φ B = 0 ↔ IsCompact (closure B))
  closure_eq : ∀ B, IsBounded B → φ (closure B) = φ B
  union_le : ∀ B₁ B₂, IsBounded B₁ → IsBounded B₂ → φ (B₁ ∪ B₂) ≤ max (φ B₁) (φ B₂)

/-- Measure of noncompactness satisfying `φ(B₁ ∪ B₂) = max (φ B₁) (φ B₂)` on bounded sets. -/
class IsUnionMaxMNC {X : Type*} [TopologicalSpace X] [Bornology X]
    (φ : Set X → ℝ) : Prop extends IsTopologicalMNC φ where
  union_eq : ∀ B₁ B₂, IsBounded B₁ → IsBounded B₂ → φ (B₁ ∪ B₂) = max (φ B₁) (φ B₂)

/-- Monotonicity of a union-max measure of noncompactness on bounded sets. -/
theorem IsUnionMaxMNC.mono {X : Type*} [TopologicalSpace X] [Bornology X] {φ : Set X → ℝ}
    [IsUnionMaxMNC φ] {B₁ B₂ : Set X} (hsub : B₁ ⊆ B₂) (hB₂ : IsBounded B₂) : φ B₁ ≤ φ B₂ := by
  have heq := IsUnionMaxMNC.union_eq (φ := φ) B₁ B₂ (IsBounded.subset hB₂ hsub) hB₂
  rw [union_eq_right.mpr hsub] at heq; exact heq ▸ le_max_left _ _

/-- Adding a finite set on the left leaves a union-max measure of noncompactness unchanged. -/
theorem IsUnionMaxMNC.union_finite_left {X : Type*} [TopologicalSpace X] [Bornology X] [R1Space X]
    {φ : Set X → ℝ} [IsUnionMaxMNC φ] {F B : Set X} (hF : F.Finite) (hB : IsBounded B) :
    φ (F ∪ B) = φ B := by
  rw [IsUnionMaxMNC.union_eq (φ := φ) F B hF.isBounded hB,
    (IsTopologicalMNC.eq_zero_iff (φ := φ) F hF.isBounded).mpr hF.isCompact.closure,
    max_eq_right (IsTopologicalMNC.nonneg (φ := φ) B hB)]

/-- Adding a finite set on the right leaves a union-max measure of noncompactness unchanged. -/
theorem IsUnionMaxMNC.union_finite_right {X : Type*} [TopologicalSpace X] [Bornology X] [R1Space X]
    {φ : Set X → ℝ} [IsUnionMaxMNC φ] {B F : Set X} (hB : IsBounded B) (hF : F.Finite) :
    φ (B ∪ F) = φ B := by
  rw [union_comm, IsUnionMaxMNC.union_finite_left (φ := φ) hF hB]

/-- `χ` on a complete pseudometric space is a union-max measure of noncompactness. -/
instance instIsUnionMaxMNCHausdorffNoncompactness {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] : IsUnionMaxMNC (hausdorffNoncompactness : Set X → ℝ) where
  nonneg B _ := hausdorffNoncompactness_nonneg B
  eq_zero_iff _ := hausdorffNoncompactness_eq_zero_iff_isCompact_closure
  closure_eq _ := hausdorffNoncompactness_closure
  union_le _ _ h₁ h₂ := (hausdorffNoncompactness_union h₁ h₂).le
  union_eq _ _ := hausdorffNoncompactness_union

/-- `α` (`Metric.kuratowskiMeasure`) on a complete pseudometric space is a union-max measure of
noncompactness. -/
instance instIsUnionMaxMNCKuratowskiMeasure {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] : IsUnionMaxMNC (kuratowskiMeasure : Set X → ℝ) where
  nonneg B _ := kuratowskiMeasure_nonneg B
  eq_zero_iff _ := kuratowskiMeasure_eq_zero_iff_isCompact_closure_of_isBounded
  closure_eq B _ := kuratowskiMeasure_closure B
  union_le _ _ h₁ h₂ := (kuratowskiMeasure_union h₁ h₂).le
  union_eq _ _ := kuratowskiMeasure_union

/-- `β` on a complete pseudometric space is a union-max measure of noncompactness. -/
instance instIsUnionMaxMNCIstratescuNoncompactness {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] : IsUnionMaxMNC (istratescuNoncompactness : Set X → ℝ) where
  nonneg B _ := istratescuNoncompactness_nonneg B
  eq_zero_iff _ := istratescuNoncompactness_eq_zero_iff_isCompact_closure
  closure_eq _ := istratescuNoncompactness_closure
  union_le _ _ h₁ h₂ := (istratescuNoncompactness_union h₁ h₂).le
  union_eq _ _ := istratescuNoncompactness_union

/-- An infinite bounded set `A` is `φ`-minimal if every infinite `B ⊆ A` has `φ B = φ A`. -/
def IsMinimalFor {X : Type*} [Bornology X] (φ : Set X → ℝ) (A : Set X) : Prop :=
  A.Infinite ∧ IsBounded A ∧ ∀ B ⊆ A, B.Infinite → φ B = φ A

/-- Definitional unfolding of `Metric.IsMinimalFor`. -/
lemma isMinimalFor_def {X : Type*} [Bornology X] {φ : Set X → ℝ} {A : Set X} :
    IsMinimalFor φ A ↔ A.Infinite ∧ IsBounded A ∧ ∀ B ⊆ A, B.Infinite → φ B = φ A :=
  Iff.rfl

/-- `φ` is minimalizable if every infinite bounded `A` has `φ`-minimal `B ⊆ A` with
`φ A - ε ≤ φ B`. -/
def IsMinimalizable {X : Type*} [Bornology X] (φ : Set X → ℝ) : Prop :=
  ∀ A : Set X, A.Infinite → IsBounded A → ∀ ε > 0, ∃ B ⊆ A, IsMinimalFor φ B ∧ φ A - ε ≤ φ B

/-- Definitional unfolding of `Metric.IsMinimalizable`. -/
lemma isMinimalizable_def {X : Type*} [Bornology X] {φ : Set X → ℝ} :
    IsMinimalizable φ ↔
      ∀ A : Set X, A.Infinite → IsBounded A → ∀ ε > 0,
        ∃ B ⊆ A, IsMinimalFor φ B ∧ φ A - ε ≤ φ B :=
  Iff.rfl

/-- `φ` is strictly minimalizable if every infinite bounded `A` has `φ`-minimal `B ⊆ A` with
`φ B = φ A`. -/
def IsStrictlyMinimalizable {X : Type*} [Bornology X] (φ : Set X → ℝ) : Prop :=
  ∀ A : Set X, A.Infinite → IsBounded A → ∃ B ⊆ A, IsMinimalFor φ B ∧ φ B = φ A

/-- Definitional unfolding of `Metric.IsStrictlyMinimalizable`. -/
lemma isStrictlyMinimalizable_def {X : Type*} [Bornology X] {φ : Set X → ℝ} :
    IsStrictlyMinimalizable φ ↔
      ∀ A : Set X, A.Infinite → IsBounded A → ∃ B ⊆ A, IsMinimalFor φ B ∧ φ B = φ A :=
  Iff.rfl

/-- Every strictly minimalizable functional is minimalizable. -/
theorem IsStrictlyMinimalizable.toIsMinimalizable {X : Type*} [Bornology X]
    {φ : Set X → ℝ} (h : IsStrictlyMinimalizable φ) : IsMinimalizable φ := fun A h1 h2 _ _ ↦
  let ⟨B, hBA, hmin, _⟩ := h A h1 h2; ⟨B, hBA, hmin, by linarith⟩

private lemma exists_infinite_monochromatic_pair (c : ℕ → ℕ → Bool) :
    ∃ (b : Bool) (f : ℕ → ℕ), StrictMono f ∧ ∀ i j : ℕ, i < j → c (f i) (f j) = b := by
  classical
  have hstep : ∀ S : Set ℕ, S.Infinite → Σ' (x : ℕ) (b : Bool) (T : Set ℕ),
      x ∈ S ∧ T ⊆ S ∧ T.Infinite ∧ (∀ y ∈ T, x < y) ∧ ∀ y ∈ T, c x y = b := fun S hS ↦ by
    have hex : ∃ x ∈ S, ∃ b : Bool, ∃ T ⊆ S,
        T.Infinite ∧ (∀ y ∈ T, x < y) ∧ ∀ y ∈ T, c x y = b := by
      obtain ⟨x, hxS⟩ := hS.nonempty; let S' : Set ℕ := {y ∈ S | x < y}
      have hS' : S'.Infinite := fun hfin ↦ hS ((hfin.union (finite_Iic x)).subset fun y hy ↦ by
        rcases lt_or_ge x y with hxy | hxy; exacts [Or.inl ⟨hy, hxy⟩, Or.inr hxy])
      rcases Set.infinite_union.mp (hS'.mono (fun y hy ↦ by
        cases h : c x y <;> simp [h, hy] :
          S' ⊆ {y ∈ S' | c x y = true} ∪ {y ∈ S' | c x y = false})) with hT | hT
      exacts [⟨x, hxS, true, _, (sep_subset _ _).trans (sep_subset _ _), hT,
        fun _ hy ↦ hy.1.2, fun _ hy ↦ hy.2⟩,
        ⟨x, hxS, false, _, (sep_subset _ _).trans (sep_subset _ _), hT,
        fun _ hy ↦ hy.1.2, fun _ hy ↦ hy.2⟩]
    let h1 := hex.choose_spec; let h2 := h1.2.choose_spec; let h3 := h2.choose_spec
    exact ⟨hex.choose, h1.2.choose, h2.choose, h1.1, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
  let State := {S : Set ℕ // S.Infinite}
  let orbit : ℕ → State := Nat.rec ⟨univ, infinite_univ⟩
    fun _ s ↦ let r := hstep s.1 s.2; ⟨r.2.2.1, r.2.2.2.2.2.1⟩
  let x : ℕ → ℕ := fun n ↦ (hstep (orbit n).1 (orbit n).2).1
  let b : ℕ → Bool := fun n ↦ (hstep (orbit n).1 (orbit n).2).2.1
  have horbit_lt : ∀ i j, i < j → (orbit j).1 ⊆ (orbit (i + 1)).1 := fun i j hij ↦ by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
      exacts [(hstep (orbit j).1 (orbit j).2).2.2.2.2.1.trans (ih h), Subset.rfl]
  obtain ⟨color, hI⟩ : ∃ color : Bool, {n | b n = color}.Infinite := by
    rcases Set.infinite_union.mp (infinite_univ.mono (fun n _ ↦ by
      cases h : b n <;> simp [h] :
        (univ : Set ℕ) ⊆ {n | b n = true} ∪ {n | b n = false})) with h1 | h2
    exacts [⟨true, h1⟩, ⟨false, h2⟩]
  obtain ⟨g, hg_mono, hg_mem⟩ := exists_strictMono_mem_of_infinite hI
  exact ⟨color, x ∘ g, (strictMono_nat_of_lt_succ fun n ↦
    (hstep (orbit n).1 (orbit n).2).2.2.2.2.2.2.1 (x (n + 1)) (horbit_lt n (n + 1) (lt_add_one n)
      (hstep (orbit (n + 1)).1 (orbit (n + 1)).2).2.2.2.1)).comp hg_mono,
    fun i j hij ↦ ((hstep (orbit (g i)).1 (orbit (g i)).2).2.2.2.2.2.2.2 (x (g j))
      (horbit_lt (g i) (g j) (hg_mono hij)
        (hstep (orbit (g j)).1 (orbit (g j)).2).2.2.2.1)).trans (hg_mem i)⟩

private lemma exists_isMinimalFor_aux {X : Type*} [Bornology X] (φ : Set X → ℝ)
    (h_nonneg : ∀ B, IsBounded B → 0 ≤ φ B) (h_singleton : ∀ x : X, φ {x} = 0)
    (h_union : ∀ B₁ B₂, IsBounded B₁ → IsBounded B₂ → φ (B₁ ∪ B₂) = max (φ B₁) (φ B₂))
    {A : Set X} (hA_inf : A.Infinite) (hA_bdd : IsBounded A) :
    ∃ B ⊆ A, IsMinimalFor φ B := by
  classical
  have h_mono : ∀ {B₁ B₂ : Set X}, B₁ ⊆ B₂ → IsBounded B₂ → φ B₁ ≤ φ B₂ := fun hsub hB₂ ↦ by
    have heq := h_union _ _ (IsBounded.subset hB₂ hsub) hB₂
    rw [union_eq_right.mpr hsub] at heq; exact heq ▸ le_max_left _ _
  have h_union_fin : ∀ {F B : Set X}, F.Finite → IsBounded B → φ (F ∪ B) = φ B := by
    intro F B hF hB; induction F, hF using Set.Finite.induction_on with
    | empty => simp
    | @insert x S _ hS ih =>
      rw [insert_union, ← singleton_union, h_union {x} (S ∪ B) isBounded_singleton
        (hS.isBounded.union hB), h_singleton x, ih, max_eq_right (h_nonneg B hB)]
  let μ : Set X → ℝ := fun S ↦ sInf (φ '' {C : Set X | C ⊆ S ∧ C.Infinite})
  have hμ_bdd : ∀ {S : Set X}, IsBounded S → BddBelow (φ '' {C : Set X | C ⊆ S ∧ C.Infinite}) :=
    fun hS ↦ ⟨0, by rintro _ ⟨D, ⟨hDS, _⟩, rfl⟩; exact h_nonneg D (IsBounded.subset hS hDS)⟩
  have hstep : ∀ (n : ℕ) (S : Set X), S ⊆ A → S.Infinite →
      ∃ C ⊆ S, ∃ x ∈ C, φ (C \ {x}) < μ S + 1 / ((n : ℝ) + 1) ∧ (C \ {x}).Infinite := by
    intro n S hSA hS_inf
    obtain ⟨_, ⟨C, ⟨hCS, hC_inf⟩, rfl⟩, hClt⟩ := (csInf_lt_iff
      (hμ_bdd (IsBounded.subset hA_bdd hSA)) ⟨φ S, S, ⟨Subset.rfl, hS_inf⟩, rfl⟩).mp
      (lt_add_of_pos_right (μ S) (Nat.one_div_pos_of_nat (n := n)))
    obtain ⟨x, hxC⟩ := hC_inf.nonempty
    have h1 := h_union_fin (F := {x}) (B := C \ {x}) (finite_singleton x)
      (IsBounded.subset hA_bdd (sdiff_subset.trans (hCS.trans hSA)))
    rw [singleton_union, insert_sdiff_singleton, insert_eq_of_mem hxC] at h1
    exact ⟨C, hCS, x, hxC, h1 ▸ hClt, hC_inf.sdiff (finite_singleton x)⟩
  let State := {S : Set X // S ⊆ A ∧ S.Infinite}
  let seq : ℕ → State := Nat.rec ⟨A, Subset.rfl, hA_inf⟩ fun n s ↦
    let h := hstep n s.1 s.2.1 s.2.2; let y := h.choose_spec.2.choose
    ⟨h.choose \ {y}, sdiff_subset.trans (h.choose_spec.1.trans s.2.1),
      h.choose_spec.2.choose_spec.2.2⟩
  let x : ℕ → X := fun n ↦ (hstep n (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec.2.choose
  have hstep_spec : ∀ n, (seq (n + 1)).1 ⊆ (seq n).1 ∧ x n ∈ (seq n).1 ∧
      φ (seq (n + 1)).1 < μ (seq n).1 + 1 / ((n : ℝ) + 1) := fun n ↦ by
    set h := hstep n (seq n).1 (seq n).2.1 (seq n).2.2
    exact ⟨sdiff_subset.trans h.choose_spec.1,
      h.choose_spec.1 h.choose_spec.2.choose_spec.1, h.choose_spec.2.choose_spec.2.1⟩
  have hseq_le : ∀ m n, m ≤ n → (seq n).1 ⊆ (seq m).1 := fun m n hmn ↦ by
    induction n with
    | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact Subset.rfl
    | succ n ih =>
      rcases Nat.le_succ_iff.mp hmn with h | rfl
      exacts [(hstep_spec n).1.trans (ih h), Subset.rfl]
  have hx_inj : Function.Injective x := fun m n hmn ↦ by
    by_contra hne; rcases lt_trichotomy m n with h | rfl | h
    · exact notMem_sdiff_of_mem (mem_singleton _) (hmn ▸ hseq_le (m + 1) n h (hstep_spec n).2.1)
    · exact hne rfl
    · exact notMem_sdiff_of_mem (mem_singleton _)
        (hmn.symm ▸ hseq_le (n + 1) m h (hstep_spec m).2.1)
  have hBA : range x ⊆ A := range_subset_iff.mpr fun n ↦ (seq n).2.1 (hstep_spec n).2.1
  have hB_bdd : IsBounded (range x) := IsBounded.subset hA_bdd hBA
  refine ⟨range x, hBA, infinite_range_of_injective hx_inj, hB_bdd, fun C hCB hC_inf ↦ ?_⟩
  refine le_antisymm (h_mono hCB hB_bdd) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let F : Set X := x '' Iic n; have hF_fin : F.Finite := (finite_Iic n).image x
  have hdiff_sub : range x \ F ⊆ (seq (n + 1)).1 := by
    rintro _ ⟨⟨k, rfl⟩, hkF⟩
    exact hseq_le (n + 1) k (not_lt.mp fun h ↦ hkF (mem_image_of_mem x (Nat.lt_succ_iff.mp h)))
      (hstep_spec k).2.1
  have h1 : φ (range x) ≤ φ (seq (n + 1)).1 := by
    have heq := h_union_fin (F := F) (B := range x \ F) hF_fin
      (IsBounded.subset hB_bdd sdiff_subset)
    rw [union_sdiff_cancel (image_subset_range x (Iic n))] at heq
    exact heq ▸ h_mono hdiff_sub (IsBounded.subset hA_bdd (seq (n + 1)).2.1)
  have h2 : μ (seq n).1 ≤ φ (C \ F) := csInf_le (hμ_bdd (IsBounded.subset hA_bdd (seq n).2.1))
    ⟨C \ F, ⟨(sdiff_subset_sdiff_left hCB).trans (hdiff_sub.trans (hstep_spec n).1),
      hC_inf.sdiff hF_fin⟩, rfl⟩
  have h3 : φ (C \ F) ≤ φ C := h_mono sdiff_subset (IsBounded.subset hB_bdd hCB)
  linarith [(hstep_spec n).2.2]

/-- **Diagonalization theorem for union-max measures of noncompactness**: for any functional `φ`
satisfying `IsUnionMaxMNC φ`, every infinite bounded set `A` contains a `φ`-minimal subset
`B ⊆ A`. -/
theorem exists_isMinimalFor_of_union_eq {X : Type*} [TopologicalSpace X] [Bornology X]
    [R1Space X] {φ : Set X → ℝ} [IsUnionMaxMNC φ] {A : Set X}
    (hA_inf : A.Infinite) (hA_bdd : IsBounded A) : ∃ B ⊆ A, IsMinimalFor φ B :=
  exists_isMinimalFor_aux φ IsTopologicalMNC.nonneg
    (fun x ↦ (IsTopologicalMNC.eq_zero_iff {x} isBounded_singleton).mpr
      isCompact_singleton.closure) IsUnionMaxMNC.union_eq hA_inf hA_bdd

/-- Every infinite bounded subset `A` of a pseudometric space contains an `α`-minimal subset
(`Metric.kuratowskiMeasure`), without requiring completeness. -/
theorem exists_isMinimalFor_kuratowskiMeasure {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA_inf : A.Infinite) (hA_bdd : IsBounded A) :
    ∃ B ⊆ A, IsMinimalFor kuratowskiMeasure B :=
  exists_isMinimalFor_aux kuratowskiMeasure (fun B _ ↦ kuratowskiMeasure_nonneg B)
    kuratowskiMeasure_singleton (fun _ _ hB₁ hB₂ ↦ kuratowskiMeasure_union hB₁ hB₂)
    hA_inf hA_bdd

private lemma istratescu_eq_kuratowskiMeasure_of_isMinimalFor {X : Type*} [PseudoMetricSpace X]
    {A : Set X} (hA_bdd : IsBounded A) (hA_min : IsMinimalFor kuratowskiMeasure A) :
    istratescuNoncompactness A = kuratowskiMeasure A := by
  classical
  refine le_antisymm (istratescuNoncompactness_le_kuratowskiMeasure hA_bdd) ?_
  rcases (kuratowskiMeasure_nonneg A).eq_or_lt with h0 | hpos
  · rw [← h0]; exact istratescuNoncompactness_nonneg A
  · refine le_of_not_gt fun hlt ↦ ?_
    set r := (istratescuNoncompactness A + kuratowskiMeasure A) / 2
    have hr_pos : 0 < r := by have := istratescuNoncompactness_nonneg A; dsimp only [r]; linarith
    have : Infinite A := hA_min.1.to_subtype
    let a : ℕ → X := fun n ↦ (Infinite.natEmbedding A n : X)
    obtain ⟨b, f, hf_mono, hcol⟩ :=
      exists_infinite_monochromatic_pair fun i j ↦ decide (dist (a i) (a j) < r)
    let x : ℕ → X := a ∘ f
    have hx_inj : Function.Injective x :=
      (Subtype.coe_injective.comp (Infinite.natEmbedding A).injective).comp hf_mono.injective
    have hx_mem : ∀ n, x n ∈ A := fun n ↦ (Infinite.natEmbedding A (f n)).2
    cases b
    · have hle := le_istratescuNoncompactness_of_isInfinitelySeparated hA_bdd ⟨x, hx_inj, hx_mem,
        fun n m hnm ↦ by
          rcases lt_trichotomy n m with h | rfl | h
          · exact not_lt.mp (decide_eq_false_iff_not.mp (hcol n m h))
          · exact False.elim (hnm rfl)
          · rw [dist_comm]; exact not_lt.mp (decide_eq_false_iff_not.mp (hcol m n h))⟩
      dsimp only [r] at hle; linarith
    · have hB_sub : range x ⊆ A := range_subset_iff.mpr hx_mem
      have hB_diam : diam (range x) ≤ r := diam_le_of_forall_dist_le hr_pos.le (by
        rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
        rcases lt_trichotomy n m with h | rfl | h
        exacts [(decide_eq_true_eq.mp (hcol n m h)).le, by simp [hr_pos.le],
          by rw [dist_comm]; exact (decide_eq_true_eq.mp (hcol m n h)).le])
      have hα_eq := hA_min.2.2 (range x) hB_sub (infinite_range_of_injective hx_inj)
      have hα_le := (kuratowskiMeasure_le_diam (range x)).trans hB_diam
      dsimp only [r] at hα_le; linarith

/-- **Benavides's Ramsey comparison theorem**: every bounded `α`-minimal set `A` is also
`β`-minimal and satisfies `β(A) = α(A)`. -/
theorem isMinimalFor_istratescu_of_kuratowskiMeasure {X : Type*} [PseudoMetricSpace X]
    {A : Set X} (hA_bdd : IsBounded A) (hA_min : IsMinimalFor kuratowskiMeasure A) :
    IsMinimalFor istratescuNoncompactness A ∧
      istratescuNoncompactness A = kuratowskiMeasure A := by
  have hmain := istratescu_eq_kuratowskiMeasure_of_isMinimalFor hA_bdd hA_min
  refine ⟨⟨hA_min.1, hA_bdd, fun B hBA hB_inf ↦ ?_⟩, hmain⟩
  have hB_min : IsMinimalFor kuratowskiMeasure B :=
    ⟨hB_inf, IsBounded.subset hA_bdd hBA, fun C hCB hC_inf ↦
      (hA_min.2.2 C (hCB.trans hBA) hC_inf).trans (hA_min.2.2 B hBA hB_inf).symm⟩
  rw [istratescu_eq_kuratowskiMeasure_of_isMinimalFor (IsBounded.subset hA_bdd hBA) hB_min,
    hA_min.2.2 B hBA hB_inf, hmain]

/-- **Benavides's minimalizability theorem for `β`**: on any pseudometric space, the Istrăţescu
measure of noncompactness is minimalizable. -/
theorem isMinimalizable_istratescuNoncompactness {X : Type*} [PseudoMetricSpace X] :
    IsMinimalizable (istratescuNoncompactness : Set X → ℝ) := by
  intro A hA_inf hA_bdd ε hε
  rcases le_or_gt (istratescuNoncompactness A) ε with hle | hgt
  · obtain ⟨B, hBA, hB_minK⟩ := exists_isMinimalFor_kuratowskiMeasure hA_inf hA_bdd
    have := istratescuNoncompactness_nonneg B
    exact ⟨B, hBA,
      (isMinimalFor_istratescu_of_kuratowskiMeasure (IsBounded.subset hA_bdd hBA) hB_minK).1,
      by linarith⟩
  · obtain ⟨s, hs_gt, x, hx_inj, hx_mem, hx_sep⟩ :=
      exists_isInfinitelySeparated_of_lt_istratescuNoncompactness
        (sub_nonneg.mpr hgt.le) (sub_lt_self _ hε)
    have hA'_sub : range x ⊆ A := range_subset_iff.mpr hx_mem
    obtain ⟨B, hBA', hB_minK⟩ := exists_isMinimalFor_kuratowskiMeasure
      (infinite_range_of_injective hx_inj) (IsBounded.subset hA_bdd hA'_sub)
    have hBA : B ⊆ A := hBA'.trans hA'_sub
    obtain ⟨hB_minB, -⟩ :=
      isMinimalFor_istratescu_of_kuratowskiMeasure (IsBounded.subset hA_bdd hBA) hB_minK
    have hI_inf : {n : ℕ | x n ∈ B}.Infinite := fun hfin ↦ hB_minB.1 ((hfin.image x).subset
      fun z hz ↦ by obtain ⟨n, rfl⟩ := hBA' hz; exact mem_image_of_mem x hz)
    exact ⟨B, hBA, hB_minB, hs_gt.le.trans (le_istratescuNoncompactness_of_isInfinitelySeparated
      (IsBounded.subset hA_bdd hBA)
      (isInfinitelySeparated_subseq_of_infinite hx_inj hx_sep hI_inf fun _ hn ↦ hn))⟩

/-- **Benavides's strict minimalizability theorem for `χ`**: on any separable pseudometric space,
the Hausdorff measure of noncompactness is strictly minimalizable. -/
theorem isStrictlyMinimalizable_hausdorffNoncompactness {X : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] : IsStrictlyMinimalizable (hausdorffNoncompactness : Set X → ℝ) := by
  classical
  intro A hA_inf hA_bdd
  rcases (hausdorffNoncompactness_nonneg A).eq_or_lt with h0 | hpos
  · exact ⟨A, Subset.rfl, ⟨hA_inf, hA_bdd, fun B hBA _ ↦ le_antisymm
      (hausdorffNoncompactness_mono hBA hA_bdd) (h0 ▸ hausdorffNoncompactness_nonneg B)⟩, rfl⟩
  · have : Nonempty X := ⟨hA_inf.nonempty.some⟩
    let D : ℕ → X := TopologicalSpace.denseSeq X
    have hD_dense : DenseRange D := TopologicalSpace.denseRange_denseSeq X
    have hchoose : ∀ k : ℕ, ∃ z ∈ A,
        ∀ i < k, hausdorffNoncompactness A - 1 / ((k : ℝ) + 1) ≤ dist z (D i) := fun k ↦ by
      rcases le_or_gt (hausdorffNoncompactness A - 1 / ((k : ℝ) + 1)) 0 with hle | hgt
      · obtain ⟨z, hz⟩ := hA_inf.nonempty; exact ⟨z, hz, fun i _ ↦ hle.trans dist_nonneg⟩
      · have hnot : ¬ IsEpsNet (hausdorffNoncompactness A - 1 / ((k : ℝ) + 1)) A
            (D '' {i : ℕ | i < k}) := fun hnet ↦
          not_lt.mpr (hausdorffNoncompactness_le_of_hasFiniteEpsNet hgt
            ⟨_, (finite_lt_nat k).image D, hnet⟩) (sub_lt_self _ Nat.one_div_pos_of_nat)
        rw [isEpsNet_def] at hnot; push Not at hnot; obtain ⟨z, hzA, hz_dist⟩ := hnot
        exact ⟨z, hzA, fun i hi ↦ hz_dist (D i) (mem_image_of_mem D hi)⟩
    let x : ℕ → X := fun k ↦ (hchoose k).choose
    have hB_sub : range x ⊆ A := range_subset_iff.mpr fun k ↦ (hchoose k).choose_spec.1
    have hB_bdd : IsBounded (range x) := IsBounded.subset hA_bdd hB_sub
    have hkey : ∀ C : Set X, (∃ z : X, {k : ℕ | x k = z}.Infinite ∧ z ∈ C) ∨ C.Infinite →
        C ⊆ range x → hausdorffNoncompactness A ≤ hausdorffNoncompactness C := by
      intro C hC hCB; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨T, hT_fin, hT_net⟩ := hasFiniteEpsNet_of_hausdorffNoncompactness_lt
        (IsBounded.subset hB_bdd hCB) (lt_add_of_pos_right _ (half_pos hε))
      have hT_dense : ∀ t : T, ∃ i : ℕ, dist (t : X) (D i) < ε / 4 := fun t ↦
        Metric.denseRange_iff.mp hD_dense (t : X) (ε / 4) (by positivity)
      have : Finite T := hT_fin.to_subtype
      let idx : T → ℕ := fun t ↦ (hT_dense t).choose
      obtain ⟨N, hN⟩ := (finite_range idx).bddAbove
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 4)
      have hk_exists : ∃ k : ℕ, x k ∈ C ∧ max N M + 1 ≤ k := by
        rcases hC with ⟨z, hz_inf, hzC⟩ | hC_inf
        · obtain ⟨k, hk_eq, hk_gt⟩ := hz_inf.exists_gt (max N M + 1)
          exact ⟨k, hk_eq ▸ hzC, hk_gt.le⟩
        · have hK_inf : {k : ℕ | x k ∈ C}.Infinite := fun hfin ↦ hC_inf ((hfin.image x).subset
            fun z hz ↦ by obtain ⟨k, rfl⟩ := hCB hz; exact mem_image_of_mem x hz)
          obtain ⟨k, hkC, hk_gt⟩ := hK_inf.exists_gt (max N M + 1); exact ⟨k, hkC, hk_gt.le⟩
      obtain ⟨k, hkC, hk_ge⟩ := hk_exists; obtain ⟨t, htT, hxt⟩ := hT_net (x k) hkC
      let t' : T := ⟨t, htT⟩
      have hit_lt : idx t' < k := by
        have h1 : idx t' ≤ N := hN (mem_range_self t'); have h2 : N ≤ max N M := le_max_left N M
        omega
      have hk_lt : 1 / ((k : ℝ) + 1) < ε / 4 := (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ ((le_max_right N M).trans
          (Nat.le_of_succ_le hk_ge)))).trans_lt hM
      have h1 := (hchoose k).choose_spec.2 (idx t') hit_lt; have h2 := (hT_dense t').choose_spec
      linarith [dist_triangle (x k) t (D (idx t'))]
    have hB_inf : (range x).Infinite := by
      by_contra hB_fin; rw [not_infinite] at hB_fin
      apply (infinite_univ : ¬ (univ : Set ℕ).Finite)
      refine (hB_fin.biUnion fun z _ ↦ ?_).subset fun k _ ↦
        (mem_iUnion₂.mpr ⟨x k, mem_range_self k, rfl⟩ : k ∈ ⋃ z ∈ range x, {j : ℕ | x j = z})
      by_contra hz_inf
      have hle := hkey {z} (Or.inl ⟨z, hz_inf, mem_singleton z⟩) (singleton_subset_iff.mpr ‹_›)
      rw [hausdorffNoncompactness_singleton] at hle; linarith
    have hB_eq : hausdorffNoncompactness (range x) = hausdorffNoncompactness A :=
      le_antisymm (hausdorffNoncompactness_mono hB_sub hA_bdd)
        (hkey (range x) (Or.inr hB_inf) Subset.rfl)
    exact ⟨range x, hB_sub, ⟨hB_inf, hB_bdd, fun C hCB hC_inf ↦ le_antisymm
      (hausdorffNoncompactness_mono hCB hB_bdd) (hB_eq ▸ hkey C (Or.inr hC_inf) hCB)⟩, hB_eq⟩

end AxiomaticAndMinimal

end Metric
