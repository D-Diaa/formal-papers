module

public import PaperLib.Analysis.ODE.TimeScale.DeltaDeriv
public import Mathlib.Data.Finset.Image

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Time Scale Models: Finite Discrete Scales, Compact Intervals, and Gapped Scales

Canonical models instantiating `_root_.TimeScale` (`PaperLib.Analysis.TimeScales.Basic`) and
computing exact jump operators, derived sets `kappaTop` / `kappaTop2`, and vector-valued
`Δ`-derivatives under standard Lean axioms:

1. **Finite discrete time scales** (`TimeScale.ofFinset`):
   finite nonempty subsets `S : Finset ℝ` enumerated by a `StrictMono` map `pts : Fin n → ℝ`,
   with exact `sInf` / `sSup`, `sigma` / `rho`, `kappaTop` / `kappaTop2`, first-order difference
   quotients (`hasVectorDeltaDerivAt_ofFinset`, `vectorDeltaDeriv_ofFinset_eq`), and second-order
   divided differences (`vectorDeltaDeriv2_ofFinset_eq`).
2. **Compact real intervals** (`TimeScale.icc`):
   closed intervals `[a, b]` (`a ≤ b`) as time scales with `σ(t) = ρ(t) = t`, `μ(t) = 0`,
   `kappaTop = kappaTop2 = [a, b]` when `a < b`, and equivalence of `HasVectorDeltaDerivAt` with
   `HasDerivWithinAt` on `[a, b]`.
3. **Two-interval gapped time scales** (`TimeScale.twoIntervals`):
   gapped unions `[α, δ₁] ∪ [δ₂, β]` (`α < δ₁ < δ₂ < β`) combining continuous Euclidean
   derivatives on `[α, δ₁) ∪ [δ₂, β]` with a right-scattered jump across `(δ₁, δ₂)` where
   `σ(δ₁) = δ₂`, `ρ(δ₂) = δ₁`, `μ(δ₁) = δ₂ - δ₁`, and
   `hasVectorDeltaDerivAt_twoIntervals_gap_iff`.

## Main declarations

* `TimeScale.ofFinset`, `TimeScale.isolated_ofFinset`, `TimeScale.continuousWithinAt_ofFinset`,
  `TimeScale.sigma_ofFinset_of_lt`, `TimeScale.sigma_ofFinset_last`,
  `TimeScale.rho_ofFinset_of_pos`, `TimeScale.rho_ofFinset_first`,
  `TimeScale.kappaTop_ofFinset_eq`, `TimeScale.kappaTop2_ofFinset_eq`,
  `TimeScale.hasVectorDeltaDerivAt_ofFinset`, `TimeScale.vectorDeltaDeriv_ofFinset_eq`,
  `TimeScale.vectorDeltaDeriv2_ofFinset_eq`.
* `TimeScale.icc`, `TimeScale.sigma_icc_of_mem`, `TimeScale.rho_icc_of_mem`,
  `TimeScale.mu_icc_of_mem`, `TimeScale.kappaTop_icc`, `TimeScale.kappaTop2_icc`,
  `TimeScale.hasVectorDeltaDerivAt_icc_iff`.
* `TimeScale.twoIntervals`, `TimeScale.sigma_twoIntervals_gap`, `TimeScale.mu_twoIntervals_gap`,
  `TimeScale.rho_twoIntervals_gap`, `TimeScale.hasVectorDeltaDerivAt_twoIntervals_Ico_iff`,
  `TimeScale.hasVectorDeltaDerivAt_twoIntervals_gap_iff`,
  `TimeScale.hasVectorDeltaDerivAt_twoIntervals_Icc_right_iff`.
-/

public section

namespace TimeScale

/-! ### 1. Finite Discrete Time Scales -/

section OfFinset

/-- Finite discrete time scale associated to any nonempty `S : Finset ℝ`. -/
def ofFinset (S : Finset ℝ) (hS : S.Nonempty) : TimeScale where
  carrier := (S : Set ℝ)
  nonempty' := S.coe_nonempty.mpr hS
  isClosed' := S.finite_toSet.isClosed

/-- Coercion of `ofFinset S hS` to `Set ℝ`. -/
@[simp, grind =]
theorem coe_ofFinset (S : Finset ℝ) (hS : S.Nonempty) :
    ((ofFinset S hS : TimeScale) : Set ℝ) = (S : Set ℝ) := by rfl

/-- Membership in `ofFinset S hS` reduces to `Finset` membership. -/
@[simp, grind =]
theorem mem_ofFinset {S : Finset ℝ} {hS : S.Nonempty} {t : ℝ} :
    t ∈ ofFinset S hS ↔ t ∈ S := by rfl

/-- Every point of `ofFinset S hS` is metric-isolated in `(S : Set ℝ)`. -/
theorem isolated_ofFinset (S : Finset ℝ) (t : ℝ) :
    ∃ r > 0, ∀ s ∈ S, |s - t| < r → s = t := by
  classical
  let S' : Finset ℝ := S.erase t
  by_cases hne : S'.Nonempty
  · let dists : Finset ℝ := S'.image (fun s ↦ |s - t|)
    have hdne : dists.Nonempty := hne.image _
    refine ⟨dists.min' hdne, ?_, fun s hsS hlt ↦ ?_⟩
    · rcases Finset.mem_image.mp (dists.min'_mem hdne) with ⟨s, hs', heq⟩
      rw [← heq]; exact abs_sub_pos.mpr (Finset.ne_of_mem_erase hs')
    · by_contra hst
      exact hlt.not_ge
        (dists.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hst, hsS⟩)))
  · exact ⟨1, one_pos, fun s hsS _ ↦ by_contra fun hst ↦ hne ⟨s, Finset.mem_erase.mpr ⟨hst, hsS⟩⟩⟩

/-- Unconditional continuity within `(S : Set ℝ)` on any finite time scale `ofFinset S hS`. -/
theorem continuousWithinAt_ofFinset {X : Type*} [TopologicalSpace X]
    (S : Finset ℝ) (f : ℝ → X) {t : ℝ} (ht : t ∈ S) :
    ContinuousWithinAt f (S : Set ℝ) t := (S.finite_toSet.continuousOn f) t ht

/-- Along a strictly increasing enumeration `pts : Fin n → ℝ` of `S` (`1 ≤ n`),
`sInf S = pts 0`. -/
theorem sInf_ofFinset_eq {S : Finset ℝ} {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → ℝ}
    (hmono : StrictMono pts) (hS : (S : Set ℝ) = Set.range pts) :
    sInf (S : Set ℝ) = pts ⟨0, hn⟩ := by
  rw [hS]; apply IsLeast.csInf_eq
  exact ⟨⟨⟨0, hn⟩, rfl⟩, fun _ ⟨i, heq⟩ ↦ heq ▸ hmono.monotone (Nat.zero_le i.1)⟩

/-- Along a strictly increasing enumeration `pts : Fin n → ℝ` of `S` (`1 ≤ n`),
`sSup S = pts ⟨n - 1, _⟩`. -/
theorem sSup_ofFinset_eq {S : Finset ℝ} {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → ℝ}
    (hmono : StrictMono pts) (hS : (S : Set ℝ) = Set.range pts) :
    sSup (S : Set ℝ) = pts ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  rw [hS]; apply IsGreatest.csSup_eq
  exact ⟨⟨⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, rfl⟩,
    fun _ ⟨i, heq⟩ ↦ heq ▸ hmono.monotone (Nat.le_sub_one_of_lt i.2)⟩

/-- Forward jump on `ofFinset S hne` at an interior/non-terminal index `i` (`i + 1 < n`). -/
theorem sigma_ofFinset_of_lt {S : Finset ℝ} {hne : S.Nonempty} {n : ℕ} {pts : Fin n → ℝ}
    (hmono : StrictMono pts) (hS : (S : Set ℝ) = Set.range pts) {i : Fin n}
    (hi : (i : ℕ) + 1 < n) :
    (ofFinset S hne).sigma (pts i) = pts ⟨(i : ℕ) + 1, hi⟩ := by
  let inext : Fin n := ⟨(i : ℕ) + 1, hi⟩
  have hinext_mem : pts inext ∈ ofFinset S hne := by
    rw [← SetLike.mem_coe, coe_ofFinset, hS]; exact ⟨inext, rfl⟩
  have hilt : pts i < pts inext := hmono (Nat.lt_succ_self i.1)
  apply le_antisymm (sigma_le_of_mem_of_lt hinext_mem hilt)
  have hne' : ∃ s ∈ ofFinset S hne, pts i < s := ⟨pts inext, hinext_mem, hilt⟩
  rw [sigma_eq_sInf_of_exists hne']
  refine le_csInf hne' fun s ⟨hsS, hgt⟩ ↦ ?_
  rw [← SetLike.mem_coe, coe_ofFinset, hS] at hsS; rcases hsS with ⟨j, rfl⟩
  exact hmono.monotone (Nat.succ_le_of_lt (hmono.lt_iff_lt.mp hgt))

/-- Forward jump on `ofFinset S hne` at the terminal index `n - 1`. -/
theorem sigma_ofFinset_last {S : Finset ℝ} {hne : S.Nonempty} {n : ℕ} (hn : 1 ≤ n)
    {pts : Fin n → ℝ} (hmono : StrictMono pts) (hS : (S : Set ℝ) = Set.range pts) :
    (ofFinset S hne).sigma (pts ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) =
      pts ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  apply sigma_eq_self_of_forall_le
  intro s hsS; rw [← SetLike.mem_coe, coe_ofFinset, hS] at hsS; rcases hsS with ⟨j, rfl⟩
  exact hmono.monotone (Nat.le_sub_one_of_lt j.2)

/-- `@[simp]` forward jump on `ofFinset (Finset.univ.image pts) hne` for `i + 1 < n`. -/
@[simp]
theorem sigma_ofFinset_image_of_lt {n : ℕ} {pts : Fin n → ℝ}
    {hne : (Finset.univ.image pts).Nonempty} (hmono : StrictMono pts) {i : Fin n}
    (hi : (i : ℕ) + 1 < n) :
    (ofFinset (Finset.univ.image pts) hne).sigma (pts i) = pts ⟨(i : ℕ) + 1, hi⟩ :=
  sigma_ofFinset_of_lt hmono (by simp) hi

/-- `@[simp]` forward jump on `ofFinset (Finset.univ.image pts) hne` at `n - 1`. -/
@[simp]
theorem sigma_ofFinset_image_last {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → ℝ}
    {hne : (Finset.univ.image pts).Nonempty} (hmono : StrictMono pts) :
    (ofFinset (Finset.univ.image pts) hne).sigma
        (pts ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) =
      pts ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
  sigma_ofFinset_last hn hmono (by simp)

/-- Backward jump on `ofFinset S hne` at a positive index `0 < i`. -/
theorem rho_ofFinset_of_pos {S : Finset ℝ} {hne : S.Nonempty} {n : ℕ} {pts : Fin n → ℝ}
    (hmono : StrictMono pts) (hS : (S : Set ℝ) = Set.range pts) {i : Fin n}
    (hi : 0 < (i : ℕ)) :
    (ofFinset S hne).rho (pts i) =
      pts ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
  let iprev : Fin n := ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
  have hiprev_mem : pts iprev ∈ ofFinset S hne := by
    rw [← SetLike.mem_coe, coe_ofFinset, hS]; exact ⟨iprev, rfl⟩
  have hilt : pts iprev < pts i := hmono (Nat.sub_lt hi zero_lt_one)
  apply le_antisymm _ (le_rho_of_mem_of_lt hiprev_mem hilt)
  have hne' : ∃ s ∈ ofFinset S hne, s < pts i := ⟨pts iprev, hiprev_mem, hilt⟩
  rw [rho_eq_sSup_of_exists hne']
  refine csSup_le hne' fun s ⟨hsS, hlt⟩ ↦ ?_
  rw [← SetLike.mem_coe, coe_ofFinset, hS] at hsS; rcases hsS with ⟨j, rfl⟩
  exact hmono.monotone (Nat.le_sub_one_of_lt (hmono.lt_iff_lt.mp hlt))

/-- Backward jump on `ofFinset S hne` at the initial index `0`. -/
theorem rho_ofFinset_first {S : Finset ℝ} {hne : S.Nonempty} {n : ℕ} (hn : 1 ≤ n)
    {pts : Fin n → ℝ} (hmono : StrictMono pts) (hS : (S : Set ℝ) = Set.range pts) :
    (ofFinset S hne).rho (pts ⟨0, hn⟩) = pts ⟨0, hn⟩ := by
  apply rho_eq_self_of_forall_le
  intro s hsS; rw [← SetLike.mem_coe, coe_ofFinset, hS] at hsS; rcases hsS with ⟨j, rfl⟩
  exact hmono.monotone (Nat.zero_le j.1)

/-- `@[simp]` backward jump on `ofFinset (Finset.univ.image pts) hne` for `0 < i`. -/
@[simp]
theorem rho_ofFinset_image_of_pos {n : ℕ} {pts : Fin n → ℝ}
    {hne : (Finset.univ.image pts).Nonempty} (hmono : StrictMono pts) {i : Fin n}
    (hi : 0 < (i : ℕ)) :
    (ofFinset (Finset.univ.image pts) hne).rho (pts i) =
      pts ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ :=
  rho_ofFinset_of_pos hmono (by simp) hi

/-- `@[simp]` backward jump on `ofFinset (Finset.univ.image pts) hne` at `0`. -/
@[simp]
theorem rho_ofFinset_image_zero {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → ℝ}
    {hne : (Finset.univ.image pts).Nonempty} (hmono : StrictMono pts) :
    (ofFinset (Finset.univ.image pts) hne).rho (pts ⟨0, hn⟩) = pts ⟨0, hn⟩ :=
  rho_ofFinset_first hn hmono (by simp)

/-- Derived set `kappaTop` of `ofFinset S hne` enumerated by `pts : Fin n → ℝ` (`1 ≤ n`):
consists of `pts '' {i : Fin n | i + 1 < n}` (empty when `n = 1`). -/
theorem kappaTop_ofFinset_eq {S : Finset ℝ} {hne : S.Nonempty} {n : ℕ} (hn : 1 ≤ n)
    {pts : Fin n → ℝ} (hmono : StrictMono pts) (hS : (S : Set ℝ) = Set.range pts) :
    (ofFinset S hne).kappaTop = pts '' {i : Fin n | (i : ℕ) + 1 < n} := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hmax : IsGreatest ((ofFinset S hne : TimeScale) : Set ℝ) (pts ilast) := by
    rw [coe_ofFinset, hS]
    refine ⟨⟨ilast, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hmono.monotone (Nat.le_sub_one_of_lt j.2)
  have hnld : ¬ (ofFinset S hne).IsLeftDense (pts ilast) := by
    rw [isLeftDense_iff_forall_exists]; push Not
    intro _
    obtain ⟨r, hr, Hiso⟩ := isolated_ofFinset S (pts ilast)
    refine ⟨r, hr, fun s hsS hgt ↦ ?_⟩
    by_contra! hlt
    have heq : s = pts ilast :=
      Hiso s (mem_ofFinset.mp hsS) (abs_lt.mpr ⟨by linarith, by linarith⟩)
    linarith
  rw [kappaTop_eq_sdiff_singleton_of_not_isLeftDense hmax hnld, coe_ofFinset, hS]
  ext x
  simp only [Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, rfl⟩, hne_last⟩
    refine ⟨i, ?_, rfl⟩
    have hi_ne : (i : ℕ) ≠ n - 1 := fun heq ↦ hne_last (congrArg pts (Fin.ext heq))
    omega
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, rfl⟩, fun heq ↦ ?_⟩
    have : (i : ℕ) = n - 1 := congrArg Fin.val (hmono.injective heq)
    omega

/-- Second derived set `kappaTop2` of `ofFinset S hne` enumerated by `pts : Fin n → ℝ` (`1 ≤ n`):
`pts '' {i : Fin n | i + 2 < n}`. -/
theorem kappaTop2_ofFinset_eq {S : Finset ℝ} {hne : S.Nonempty} {n : ℕ} (hn : 1 ≤ n)
    {pts : Fin n → ℝ} (hmono : StrictMono pts) (hS : (S : Set ℝ) = Set.range pts) :
    (ofFinset S hne).kappaTop2 = pts '' {i : Fin n | (i : ℕ) + 2 < n} := by
  have hK := kappaTop_ofFinset_eq (hne := hne) hn hmono hS
  by_cases hn2 : 2 ≤ n
  · let pts' : Fin (n - 1) → ℝ := fun j ↦ pts ⟨j.1, by omega⟩
    have hmono' : StrictMono pts' := fun _ _ hj ↦ hmono hj
    let S' : Finset ℝ := Finset.univ.image pts'
    have hne' : S'.Nonempty := ⟨pts' ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hK_range : (ofFinset S hne).kappaTop = Set.range pts' := by
      rw [hK]; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨i, hi, heq⟩
        exact ⟨⟨i.1, by omega⟩, heq⟩
      · rintro ⟨j, heq⟩
        refine ⟨⟨j.1, by omega⟩, ?_, heq⟩
        change j.1 + 1 < n
        omega
    have hK_nonempty : (ofFinset S hne).kappaTop.Nonempty := by
      rw [hK_range]; exact ⟨pts' ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩
    have hkappa_eq : (ofFinset S hne).kappa hK_nonempty = ofFinset S' hne' := by
      ext t; simp [S', hK_range]
    rw [kappaTop2_eq_kappa_kappaTop hK_nonempty, hkappa_eq,
      kappaTop_ofFinset_eq (by omega : 1 ≤ n - 1) hmono' (by simp [S'])]
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, pts']
    constructor
    · rintro ⟨j, hj, heq⟩
      refine ⟨⟨j.1, by omega⟩, ?_, heq⟩
      change j.1 + 2 < n
      change j.1 + 1 < n - 1 at hj
      omega
    · rintro ⟨i, hi, heq⟩
      refine ⟨⟨i.1, by omega⟩, ?_, heq⟩
      change i.1 + 1 < n - 1
      change i.1 + 2 < n at hi
      omega
  · have hn1 : n = 1 := by omega
    subst hn1
    have hK_empty : (ofFinset S hne).kappaTop = ∅ := by
      rw [hK]; ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and]
      intro i hi; omega
    have hnot : ¬ (ofFinset S hne).kappaTop.Nonempty := by simp [hK_empty]
    classical rw [kappaTop2_def]; split_ifs
    ext x; simp only [Set.mem_empty_iff_false, Set.mem_image, Set.mem_ofPred_eq, false_iff,
      not_exists, not_and]
    intro i hi; omega

/-- Unconditional `HasVectorDeltaDerivAt` formula on `ofFinset S hne` at `pts i` (`i + 1 < n`). -/
theorem hasVectorDeltaDerivAt_ofFinset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Finset ℝ} {hne : S.Nonempty} {n : ℕ} {pts : Fin n → ℝ}
    (hmono : StrictMono pts) (hS : (S : Set ℝ) = Set.range pts) (f : ℝ → E)
    {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    (ofFinset S hne).HasVectorDeltaDerivAt f
      ((pts ⟨(i : ℕ) + 1, hi⟩ - pts i)⁻¹ • (f (pts ⟨(i : ℕ) + 1, hi⟩) - f (pts i)))
      (pts i) := by
  have hi_mem : pts i ∈ ofFinset S hne := by
    rw [← SetLike.mem_coe, coe_ofFinset, hS]; exact ⟨i, rfl⟩
  have hfw := sigma_ofFinset_of_lt (hne := hne) hmono hS hi
  have hrs : (ofFinset S hne).IsRightScattered (pts i) := by
    rw [isRightScattered_iff, hfw]; exact ⟨hi_mem, hmono (Nat.lt_succ_self i.1)⟩
  have hiso : ∃ r > 0, ∀ s ∈ ofFinset S hne, |s - pts i| < r → s = pts i := by
    simpa [mem_ofFinset] using isolated_ofFinset S (pts i)
  have hd := hasVectorDeltaDerivAt_of_isolated hrs hiso f
  rwa [mu_def, hfw] at hd

/-- Exact `HasVectorDeltaDerivAt` characterization on `ofFinset S hne` at `pts i` (`i + 1 < n`). -/
theorem hasVectorDeltaDerivAt_ofFinset_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Finset ℝ} {hne : S.Nonempty} {n : ℕ} {pts : Fin n → ℝ}
    (hmono : StrictMono pts) (hS : (S : Set ℝ) = Set.range pts) {f : ℝ → E} {f' : E}
    {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    (ofFinset S hne).HasVectorDeltaDerivAt f f' (pts i) ↔
      f' = (pts ⟨(i : ℕ) + 1, hi⟩ - pts i)⁻¹ • (f (pts ⟨(i : ℕ) + 1, hi⟩) - f (pts i)) :=
  ⟨fun h ↦ h.unique (hasVectorDeltaDerivAt_ofFinset hmono hS f hi),
   fun h ↦ h ▸ hasVectorDeltaDerivAt_ofFinset hmono hS f hi⟩

/-- Exact `vectorDeltaDeriv` formula on `ofFinset S hne` at `pts i` (`i + 1 < n`). -/
theorem vectorDeltaDeriv_ofFinset_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Finset ℝ} {hne : S.Nonempty} {n : ℕ} {pts : Fin n → ℝ}
    (hmono : StrictMono pts) (hS : (S : Set ℝ) = Set.range pts) (f : ℝ → E)
    {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    (ofFinset S hne).vectorDeltaDeriv f (pts i) =
      (pts ⟨(i : ℕ) + 1, hi⟩ - pts i)⁻¹ • (f (pts ⟨(i : ℕ) + 1, hi⟩) - f (pts i)) :=
  (hasVectorDeltaDerivAt_ofFinset hmono hS f hi).vectorDeltaDeriv_eq

/-- `@[simp]` `vectorDeltaDeriv` formula on `ofFinset (Finset.univ.image pts) hne` at `pts i`. -/
@[simp]
theorem vectorDeltaDeriv_ofFinset_image_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {pts : Fin n → ℝ} {hne : (Finset.univ.image pts).Nonempty}
    (hmono : StrictMono pts) (f : ℝ → E) {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    (ofFinset (Finset.univ.image pts) hne).vectorDeltaDeriv f (pts i) =
      (pts ⟨(i : ℕ) + 1, hi⟩ - pts i)⁻¹ • (f (pts ⟨(i : ℕ) + 1, hi⟩) - f (pts i)) :=
  vectorDeltaDeriv_ofFinset_eq hmono (by simp) f hi

/-- Exact second `Δ`-derivative `vectorDeltaDeriv2` formula on `ofFinset S hne` at `pts i`
(`i + 2 < n`). -/
theorem vectorDeltaDeriv2_ofFinset_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Finset ℝ} {hne : S.Nonempty} {n : ℕ} {pts : Fin n → ℝ}
    (hmono : StrictMono pts) (hS : (S : Set ℝ) = Set.range pts) (f : ℝ → E)
    {i : Fin n} (hi : (i : ℕ) + 2 < n) :
    (ofFinset S hne).vectorDeltaDeriv2 f (pts i) =
      (pts ⟨(i : ℕ) + 1, by omega⟩ - pts i)⁻¹ •
        ((pts ⟨(i : ℕ) + 2, hi⟩ - pts ⟨(i : ℕ) + 1, by omega⟩)⁻¹ •
            (f (pts ⟨(i : ℕ) + 2, hi⟩) - f (pts ⟨(i : ℕ) + 1, by omega⟩)) -
          (pts ⟨(i : ℕ) + 1, by omega⟩ - pts i)⁻¹ •
            (f (pts ⟨(i : ℕ) + 1, by omega⟩) - f (pts i))) := by
  have hn : 1 ≤ n := by omega
  let pts' : Fin (n - 1) → ℝ := fun j ↦ pts ⟨j.1, by omega⟩
  have hmono' : StrictMono pts' := fun _ _ hj ↦ hmono hj
  let S' : Finset ℝ := Finset.univ.image pts'
  have hne' : S'.Nonempty := ⟨pts' ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hK := kappaTop_ofFinset_eq (hne := hne) hn hmono hS
  have hK_range : (ofFinset S hne).kappaTop = Set.range pts' := by
    rw [hK]; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨k, hk, heq⟩
      exact ⟨⟨k.1, by omega⟩, heq⟩
    · rintro ⟨j, heq⟩
      refine ⟨⟨j.1, by omega⟩, ?_, heq⟩
      change j.1 + 1 < n
      omega
  have hK_nonempty : (ofFinset S hne).kappaTop.Nonempty := by
    rw [hK_range]; exact ⟨pts' ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩
  have hkappa_eq : (ofFinset S hne).kappa hK_nonempty = ofFinset S' hne' := by
    ext t; simp [S', hK_range]
  rw [vectorDeltaDeriv2_eq_kappa_vectorDeltaDeriv hK_nonempty, hkappa_eq]
  have hpt_eq : pts i = pts' ⟨i.1, by omega⟩ := rfl
  have hi' : (⟨i.1, by omega⟩ : Fin (n - 1)).1 + 1 < n - 1 := by simp; omega
  rw [hpt_eq, vectorDeltaDeriv_ofFinset_eq hmono' (by simp [S'])
    ((ofFinset S hne).vectorDeltaDeriv f) hi']
  dsimp [pts']
  rw [vectorDeltaDeriv_ofFinset_eq hmono hS f (i := ⟨(i : ℕ) + 1, by omega⟩) hi,
    vectorDeltaDeriv_ofFinset_eq hmono hS f (i := i) (by omega)]

end OfFinset

/-! ### 2. Compact Intervals `[a, b]` -/

section Icc

/-- Compact real interval `[a, b]` (`a ≤ b`) as a time scale. -/
def icc (a b : ℝ) (hab : a ≤ b) : TimeScale where
  carrier := Set.Icc a b
  nonempty' := Set.nonempty_Icc.mpr hab
  isClosed' := _root_.isClosed_Icc

/-- Coercion of `icc a b hab` to `Set ℝ`. -/
@[simp, grind =]
theorem coe_icc (a b : ℝ) (hab : a ≤ b) :
    ((icc a b hab : TimeScale) : Set ℝ) = Set.Icc a b := by rfl

/-- Membership in `icc a b hab`. -/
@[simp, grind =]
theorem mem_icc {a b : ℝ} {hab : a ≤ b} {t : ℝ} :
    t ∈ icc a b hab ↔ t ∈ Set.Icc a b := by rfl

/-- Every point `t ∈ [a, b)` is right-dense in `icc a b hab`. -/
theorem isRightDense_icc {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : t ∈ Set.Ico a b) :
    (icc a b hab).IsRightDense t := by
  rw [isRightDense_iff_forall_exists]
  refine ⟨mem_icc.mpr ⟨ht.1, ht.2.le⟩, fun ε hε ↦ ?_⟩
  refine ⟨min b (t + ε / 2), ?_, ?_, ?_⟩
  · rw [mem_icc]; exact ⟨le_min hab (by linarith [ht.1]), min_le_left _ _⟩
  · exact lt_min ht.2 (by linarith)
  · exact (min_le_right _ _).trans_lt (by linarith)

/-- Every point `t ∈ (a, b]` is left-dense in `icc a b hab`. -/
theorem isLeftDense_icc {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : t ∈ Set.Ioc a b) :
    (icc a b hab).IsLeftDense t := by
  rw [isLeftDense_iff_forall_exists]
  refine ⟨mem_icc.mpr ⟨ht.1.le, ht.2⟩, fun ε hε ↦ ?_⟩
  refine ⟨max a (t - ε / 2), ?_, ?_, ?_⟩
  · rw [mem_icc]; exact ⟨le_max_left _ _, max_le hab (by linarith [ht.2])⟩
  · exact (by linarith : t - ε < t - ε / 2).trans_le (le_max_right _ _)
  · exact max_lt ht.1 (by linarith)

/-- On `icc a b hab`, `sigma t = t` for every `t ∈ [a, b]`. -/
@[simp]
theorem sigma_icc_of_mem {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (icc a b hab).sigma t = t := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · exact sigma_eq_self_of_forall_le fun _ hs ↦ hs.2
  · exact (isRightDense_icc hab ⟨ht.1, hlt⟩).sigma_eq

/-- On `icc a b hab`, `rho t = t` for every `t ∈ [a, b]`. -/
@[simp]
theorem rho_icc_of_mem {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (icc a b hab).rho t = t := by
  rcases ht.1.eq_or_lt with rfl | hgt
  · exact rho_eq_self_of_forall_le fun _ hs ↦ hs.1
  · exact (isLeftDense_icc hab ⟨hgt, ht.2⟩).rho_eq

/-- On `icc a b hab`, `mu t = 0` for every `t ∈ [a, b]`. -/
@[simp]
theorem mu_icc_of_mem {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (icc a b hab).mu t = 0 := by
  rw [mu_eq_zero_iff, sigma_icc_of_mem hab ht]

/-- For a nondegenerate interval `a < b`, `kappaTop` of `icc a b hab.le` is all of `[a, b]`. -/
@[simp]
theorem kappaTop_icc {a b : ℝ} (hab : a < b) :
    (icc a b hab.le).kappaTop = Set.Icc a b :=
  kappaTop_eq_self_of_isLeftDense_max ⟨⟨hab.le, le_rfl⟩, fun _ hs ↦ hs.2⟩
    (isLeftDense_icc hab.le ⟨hab, le_rfl⟩)

/-- For a nondegenerate interval `a < b`, `kappaTop2` of `icc a b hab.le` is all of `[a, b]`. -/
@[simp]
theorem kappaTop2_icc {a b : ℝ} (hab : a < b) :
    (icc a b hab.le).kappaTop2 = Set.Icc a b := by
  have hne : (icc a b hab.le).kappaTop.Nonempty := by
    rw [kappaTop_icc hab]; exact Set.nonempty_Icc.mpr hab.le
  have hkeq : (icc a b hab.le).kappa hne = icc a b hab.le := by
    ext t; simp [kappaTop_icc hab]
  rw [kappaTop2_eq_kappa_kappaTop hne, hkeq, kappaTop_icc hab]

/-- On `icc a b hab.le` (`a < b`), `HasVectorDeltaDerivAt` coincides with `HasDerivWithinAt` on
`Set.Icc a b`. -/
theorem hasVectorDeltaDerivAt_icc_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} {f' : E} {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (icc a b hab.le).HasVectorDeltaDerivAt f f' t ↔ HasDerivWithinAt f f' (Set.Icc a b) t := by
  have htK : t ∈ (icc a b hab.le).kappaTop := by rwa [kappaTop_icc hab]
  exact hasVectorDeltaDerivAt_iff_hasDerivWithinAt htK (sigma_icc_of_mem hab.le ht)

end Icc

/-! ### 3. Two-Interval Gapped Time Scales `[α, δ₁] ∪ [δ₂, β]` -/

section TwoIntervals

/-- Two-interval gapped time scale `[α, δ₁] ∪ [δ₂, β]` with `α < δ₁ < δ₂ < β`. -/
def twoIntervals (α δ₁ δ₂ β : ℝ) (h₁ : α < δ₁) (_hgap : δ₁ < δ₂) (_h₂ : δ₂ < β) :
    TimeScale where
  carrier := Set.Icc α δ₁ ∪ Set.Icc δ₂ β
  nonempty' := Set.Nonempty.inl (Set.nonempty_Icc.mpr h₁.le)
  isClosed' := _root_.isClosed_Icc.union _root_.isClosed_Icc

/-- Coercion of `twoIntervals` to `Set ℝ`. -/
@[simp, grind =]
theorem coe_twoIntervals (α δ₁ δ₂ β : ℝ) (h₁ : α < δ₁) (hgap : δ₁ < δ₂) (h₂ : δ₂ < β) :
    ((twoIntervals α δ₁ δ₂ β h₁ hgap h₂ : TimeScale) : Set ℝ) =
      Set.Icc α δ₁ ∪ Set.Icc δ₂ β := by rfl

/-- Membership in `twoIntervals`. -/
@[simp, grind =]
theorem mem_twoIntervals {α δ₁ δ₂ β : ℝ} {h₁ : α < δ₁} {hgap : δ₁ < δ₂} {h₂ : δ₂ < β} {t : ℝ} :
    t ∈ twoIntervals α δ₁ δ₂ β h₁ hgap h₂ ↔ t ∈ Set.Icc α δ₁ ∪ Set.Icc δ₂ β := by rfl

/-- Infimum of `[α, δ₁] ∪ [δ₂, β]` equals `α`. -/
theorem sInf_twoIntervals (α δ₁ δ₂ β : ℝ) (h₁ : α < δ₁) (hgap : δ₁ < δ₂) (h₂ : δ₂ < β) :
    sInf ((twoIntervals α δ₁ δ₂ β h₁ hgap h₂ : TimeScale) : Set ℝ) = α := by
  apply IsLeast.csInf_eq
  refine ⟨Or.inl ⟨le_rfl, h₁.le⟩, ?_⟩
  rintro s (hs | hs)
  · exact hs.1
  · linarith [hs.1]

/-- Supremum of `[α, δ₁] ∪ [δ₂, β]` equals `β`. -/
theorem sSup_twoIntervals (α δ₁ δ₂ β : ℝ) (h₁ : α < δ₁) (hgap : δ₁ < δ₂) (h₂ : δ₂ < β) :
    sSup ((twoIntervals α δ₁ δ₂ β h₁ hgap h₂ : TimeScale) : Set ℝ) = β := by
  apply IsGreatest.csSup_eq
  refine ⟨Or.inr ⟨h₂.le, le_rfl⟩, ?_⟩
  rintro s (hs | hs)
  · linarith [hs.2]
  · exact hs.2

/-- The upper endpoint `β` is left-dense in `twoIntervals`. -/
theorem isLeftDense_twoIntervals_right (α δ₁ δ₂ β : ℝ) (h₁ : α < δ₁) (hgap : δ₁ < δ₂)
    (h₂ : δ₂ < β) : (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).IsLeftDense β := by
  rw [isLeftDense_iff_forall_exists]
  refine ⟨Or.inr ⟨h₂.le, le_rfl⟩, fun ε hε ↦ ?_⟩
  refine ⟨max δ₂ (β - ε / 2), Or.inr ⟨le_max_left _ _, max_le h₂.le (by linarith)⟩,
    (by linarith : β - ε < β - ε / 2).trans_le (le_max_right _ _), max_lt h₂ (by linarith)⟩

/-- Backward jump at `β` in `twoIntervals` equals `β`. -/
@[simp]
theorem rho_twoIntervals_right (α δ₁ δ₂ β : ℝ) (h₁ : α < δ₁) (hgap : δ₁ < δ₂)
    (h₂ : δ₂ < β) : (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).rho β = β :=
  (isLeftDense_twoIntervals_right α δ₁ δ₂ β h₁ hgap h₂).rho_eq

/-- Derived set `kappaTop` of `twoIntervals` is `[α, δ₁] ∪ [δ₂, β]`. -/
@[simp]
theorem kappaTop_twoIntervals (α δ₁ δ₂ β : ℝ) (h₁ : α < δ₁) (hgap : δ₁ < δ₂) (h₂ : δ₂ < β) :
    (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).kappaTop = Set.Icc α δ₁ ∪ Set.Icc δ₂ β := by
  have hmax : IsGreatest ((twoIntervals α δ₁ δ₂ β h₁ hgap h₂ : TimeScale) : Set ℝ) β := by
    refine ⟨Or.inr ⟨h₂.le, le_rfl⟩, ?_⟩
    rintro s (hs | hs)
    · linarith [hs.2]
    · exact hs.2
  exact kappaTop_eq_self_of_isLeftDense_max hmax
    (isLeftDense_twoIntervals_right α δ₁ δ₂ β h₁ hgap h₂)

/-- Second derived set `kappaTop2` of `twoIntervals` is `[α, δ₁] ∪ [δ₂, β]`. -/
@[simp]
theorem kappaTop2_twoIntervals (α δ₁ δ₂ β : ℝ) (h₁ : α < δ₁) (hgap : δ₁ < δ₂) (h₂ : δ₂ < β) :
    (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).kappaTop2 = Set.Icc α δ₁ ∪ Set.Icc δ₂ β := by
  let 𝕋 := twoIntervals α δ₁ δ₂ β h₁ hgap h₂
  have hne : 𝕋.kappaTop.Nonempty := by
    rw [kappaTop_twoIntervals]; exact Set.Nonempty.inl (Set.nonempty_Icc.mpr h₁.le)
  have hkeq : 𝕋.kappa hne = 𝕋 := by ext t; simp [𝕋, kappaTop_twoIntervals]
  rw [kappaTop2_eq_kappa_kappaTop hne, hkeq, kappaTop_twoIntervals]

/-- Every point `t ∈ [α, δ₁)` is right-dense in `twoIntervals`. -/
theorem isRightDense_twoIntervals_Ico {α δ₁ δ₂ β : ℝ} (h₁ : α < δ₁) (hgap : δ₁ < δ₂)
    (h₂ : δ₂ < β) {t : ℝ} (ht : t ∈ Set.Ico α δ₁) :
    (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).IsRightDense t := by
  rw [isRightDense_iff_forall_exists]
  refine ⟨Or.inl ⟨ht.1, ht.2.le⟩, fun ε hε ↦ ?_⟩
  refine ⟨min δ₁ (t + ε / 2), Or.inl ⟨le_min h₁.le (by linarith [ht.1]), min_le_left _ _⟩,
    lt_min ht.2 (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩

/-- Forward jump on `[α, δ₁)` in `twoIntervals` equals `t`. -/
theorem sigma_twoIntervals_of_mem_Ico {α δ₁ δ₂ β : ℝ} (h₁ : α < δ₁) (hgap : δ₁ < δ₂)
    (h₂ : δ₂ < β) {t : ℝ} (ht : t ∈ Set.Ico α δ₁) :
    (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).sigma t = t :=
  (isRightDense_twoIntervals_Ico h₁ hgap h₂ ht).sigma_eq

/-- Graininess on `[α, δ₁)` in `twoIntervals` vanishes. -/
theorem mu_twoIntervals_of_mem_Ico {α δ₁ δ₂ β : ℝ} (h₁ : α < δ₁) (hgap : δ₁ < δ₂)
    (h₂ : δ₂ < β) {t : ℝ} (ht : t ∈ Set.Ico α δ₁) :
    (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).mu t = 0 := by
  rw [mu_eq_zero_iff, sigma_twoIntervals_of_mem_Ico h₁ hgap h₂ ht]

/-- `@[simp]` forward jump at `α` in `twoIntervals`. -/
@[simp]
theorem sigma_twoIntervals_left (α δ₁ δ₂ β : ℝ) (h₁ : α < δ₁) (hgap : δ₁ < δ₂)
    (h₂ : δ₂ < β) : (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).sigma α = α :=
  sigma_twoIntervals_of_mem_Ico h₁ hgap h₂ ⟨le_rfl, h₁⟩

/-- `@[simp]` graininess at `α` in `twoIntervals` is `0`. -/
@[simp]
theorem mu_twoIntervals_left (α δ₁ δ₂ β : ℝ) (h₁ : α < δ₁) (hgap : δ₁ < δ₂)
    (h₂ : δ₂ < β) : (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).mu α = 0 :=
  mu_twoIntervals_of_mem_Ico h₁ hgap h₂ ⟨le_rfl, h₁⟩

/-- `@[simp]` forward jump across the gap at `δ₁` in `twoIntervals`: `σ(δ₁) = δ₂`. -/
@[simp]
theorem sigma_twoIntervals_gap (α δ₁ δ₂ β : ℝ) (h₁ : α < δ₁) (hgap : δ₁ < δ₂)
    (h₂ : δ₂ < β) : (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).sigma δ₁ = δ₂ := by
  let 𝕋 := twoIntervals α δ₁ δ₂ β h₁ hgap h₂
  have hδ₂ : δ₂ ∈ 𝕋 := Or.inr ⟨le_rfl, h₂.le⟩
  apply le_antisymm (sigma_le_of_mem_of_lt hδ₂ hgap)
  have hne : ∃ s ∈ 𝕋, δ₁ < s := ⟨δ₂, hδ₂, hgap⟩
  rw [sigma_eq_sInf_of_exists hne]
  refine le_csInf hne ?_
  rintro s ⟨hs | hs, hgt⟩
  · linarith [hs.2]
  · exact hs.1

/-- `@[simp]` graininess at `δ₁` in `twoIntervals`: `μ(δ₁) = δ₂ - δ₁`. -/
@[simp]
theorem mu_twoIntervals_gap (α δ₁ δ₂ β : ℝ) (h₁ : α < δ₁) (hgap : δ₁ < δ₂)
    (h₂ : δ₂ < β) : (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).mu δ₁ = δ₂ - δ₁ := by
  rw [mu_def, sigma_twoIntervals_gap]

/-- `@[simp]` backward jump across the gap at `δ₂` in `twoIntervals`: `ρ(δ₂) = δ₁`. -/
@[simp]
theorem rho_twoIntervals_gap (α δ₁ δ₂ β : ℝ) (h₁ : α < δ₁) (hgap : δ₁ < δ₂)
    (h₂ : δ₂ < β) : (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).rho δ₂ = δ₁ := by
  let 𝕋 := twoIntervals α δ₁ δ₂ β h₁ hgap h₂
  have hrs : 𝕋.IsRightScattered δ₁ :=
    ⟨Or.inl ⟨h₁.le, le_rfl⟩, by rw [sigma_twoIntervals_gap]; exact hgap⟩
  have h := hrs.rho_sigma
  rwa [sigma_twoIntervals_gap] at h

/-- Forward jump on `[δ₂, β]` in `twoIntervals` equals `t`. -/
theorem sigma_twoIntervals_of_mem_Icc_right {α δ₁ δ₂ β : ℝ} (h₁ : α < δ₁) (hgap : δ₁ < δ₂)
    (h₂ : δ₂ < β) {t : ℝ} (ht : t ∈ Set.Icc δ₂ β) :
    (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).sigma t = t := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · refine sigma_eq_self_of_forall_le ?_
    rintro s (hs | hs)
    · linarith [hs.2]
    · exact hs.2
  · have hrd : (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).IsRightDense t := by
      rw [isRightDense_iff_forall_exists]
      refine ⟨Or.inr ht, fun ε hε ↦ ?_⟩
      refine ⟨min β (t + ε / 2), Or.inr ⟨le_min h₂.le (by linarith [ht.1]), min_le_left _ _⟩,
        lt_min hlt (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
    exact hrd.sigma_eq

/-- Graininess on `[δ₂, β]` in `twoIntervals` vanishes. -/
theorem mu_twoIntervals_of_mem_Icc_right {α δ₁ δ₂ β : ℝ} (h₁ : α < δ₁) (hgap : δ₁ < δ₂)
    (h₂ : δ₂ < β) {t : ℝ} (ht : t ∈ Set.Icc δ₂ β) :
    (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).mu t = 0 := by
  rw [mu_eq_zero_iff, sigma_twoIntervals_of_mem_Icc_right h₁ hgap h₂ ht]

private theorem twoIntervals_eventuallyEq_left {α δ₁ δ₂ β : ℝ} (hgap : δ₁ < δ₂)
    {t : ℝ} (ht : t ≤ δ₁) :
    (Set.Icc α δ₁ ∪ Set.Icc δ₂ β : Set ℝ) =ᶠ[nhds t] Set.Icc α δ₁ := by
  filter_upwards [Iio_mem_nhds (ht.trans_lt hgap)] with s hs
  simp only [Set.mem_union]
  exact ⟨fun h ↦ h.resolve_right fun h2 ↦ by linarith [h2.1, Set.mem_Iio.mp hs], Or.inl⟩

private theorem twoIntervals_eventuallyEq_right {α δ₁ δ₂ β : ℝ} (hgap : δ₁ < δ₂)
    {t : ℝ} (ht : δ₂ ≤ t) :
    (Set.Icc α δ₁ ∪ Set.Icc δ₂ β : Set ℝ) =ᶠ[nhds t] Set.Icc δ₂ β := by
  filter_upwards [Ioi_mem_nhds (hgap.trans_le ht)] with s hs
  simp only [Set.mem_union]
  exact ⟨fun h ↦ h.resolve_left fun h1 ↦ by linarith [h1.2, Set.mem_Ioi.mp hs], Or.inr⟩

/-- On `[α, δ₁)`, `HasVectorDeltaDerivAt` on `twoIntervals` reduces to `HasDerivWithinAt` on
`Set.Icc α δ₁`. -/
theorem hasVectorDeltaDerivAt_twoIntervals_Ico_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α δ₁ δ₂ β : ℝ} (h₁ : α < δ₁) (hgap : δ₁ < δ₂) (h₂ : δ₂ < β)
    {f : ℝ → E} {f' : E} {t : ℝ} (ht : t ∈ Set.Ico α δ₁) :
    (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).HasVectorDeltaDerivAt f f' t ↔
      HasDerivWithinAt f f' (Set.Icc α δ₁) t := by
  have htK : t ∈ (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).kappaTop := by
    rw [kappaTop_twoIntervals]; exact Or.inl ⟨ht.1, ht.2.le⟩
  rw [hasVectorDeltaDerivAt_iff_hasDerivWithinAt htK
      (sigma_twoIntervals_of_mem_Ico h₁ hgap h₂ ht),
    coe_twoIntervals, hasDerivWithinAt_congr_set (twoIntervals_eventuallyEq_left hgap ht.2.le)]

/-- At `δ₁`, `HasVectorDeltaDerivAt` on `twoIntervals` is equivalent to left-side continuity on
`[α, δ₁]` together with the discrete jump quotient `(δ₂ - δ₁)⁻¹ • (f δ₂ - f δ₁)`. -/
theorem hasVectorDeltaDerivAt_twoIntervals_gap_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α δ₁ δ₂ β : ℝ} (h₁ : α < δ₁) (hgap : δ₁ < δ₂) (h₂ : δ₂ < β)
    {f : ℝ → E} {f' : E} :
    (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).HasVectorDeltaDerivAt f f' δ₁ ↔
      ContinuousWithinAt f (Set.Icc α δ₁) δ₁ ∧ f' = (δ₂ - δ₁)⁻¹ • (f δ₂ - f δ₁) := by
  have hrs : (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).IsRightScattered δ₁ := by
    rw [isRightScattered_iff, sigma_twoIntervals_gap]
    exact ⟨Or.inl ⟨h₁.le, le_rfl⟩, hgap⟩
  rw [hasVectorDeltaDerivAt_iff_of_isRightScattered hrs, coe_twoIntervals,
    sigma_twoIntervals_gap, mu_twoIntervals_gap,
    continuousWithinAt_congr_set (twoIntervals_eventuallyEq_left hgap le_rfl)]

/-- On `[δ₂, β]`, `HasVectorDeltaDerivAt` on `twoIntervals` reduces to `HasDerivWithinAt` on
`Set.Icc δ₂ β`. -/
theorem hasVectorDeltaDerivAt_twoIntervals_Icc_right_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α δ₁ δ₂ β : ℝ} (h₁ : α < δ₁) (hgap : δ₁ < δ₂) (h₂ : δ₂ < β)
    {f : ℝ → E} {f' : E} {t : ℝ} (ht : t ∈ Set.Icc δ₂ β) :
    (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).HasVectorDeltaDerivAt f f' t ↔
      HasDerivWithinAt f f' (Set.Icc δ₂ β) t := by
  have htK : t ∈ (twoIntervals α δ₁ δ₂ β h₁ hgap h₂).kappaTop := by
    rw [kappaTop_twoIntervals]; exact Or.inr ht
  rw [hasVectorDeltaDerivAt_iff_hasDerivWithinAt htK
      (sigma_twoIntervals_of_mem_Icc_right h₁ hgap h₂ ht),
    coe_twoIntervals, hasDerivWithinAt_congr_set (twoIntervals_eventuallyEq_right hgap ht.1)]

end TwoIntervals

end TimeScale
