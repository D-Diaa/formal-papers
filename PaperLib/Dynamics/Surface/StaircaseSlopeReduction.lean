module

public import PaperLib.Dynamics.Surface.AffineVeechSymmetry
public import PaperLib.Dynamics.Surface.StaircaseGeodesicSlope
public import PaperLib.Dynamics.Surface.LambdaStaircaseGenerators
import all PaperLib.Dynamics.Surface.AffineVeechSymmetry
import all PaperLib.Dynamics.Surface.InfiniteStaircase

/-!
# Slope Reduction on Hooper's `λ`-Staircase

This file proves the Euclidean-algorithm slope reduction step on Hooper's `λ`-staircase
(`λ ≥ 2`): for any element `A` of the orientation-preserving affine derivative group
`oneFormPosAffineDerivSet (lambdaStaircaseSurface lam hlam).form`, there exists an element
`G ∈ hooperStaircaseAffineGroup lam hlam` such that `(G * A).val 1 0 = 0`, i.e. `G * A` is
upper-triangular.

The proof follows Hooper's cylinder-crossing descent (Hooper 2015, Section 3):
given a periodic flat geodesic `γ` of velocity `(a, c)` (`c > 0`) whose slope satisfies
`|a / c| ≤ λ / 2`, maximizing the cylinder index `n` among all horizontal-seam crossings
forces `|a / c| < r₊(λ)⁻¹` and shows that the highest-index segment meets no vertical seam,
while every other segment meets at most one vertical seam. Hence the vertical-seam crossing
count is strictly smaller than the horizontal-seam crossing count. Alternating horizontal
parabolic shears with the rotation `r₊(λ) J` (which swaps vertical and horizontal seams)
strictly decreases the horizontal-seam crossing count until the vertical velocity component
vanishes.

## Main Results

- `PaperLib.Dynamics.vCross_lt_hCross_of_slope_le`: a periodic flat geodesic with `c > 0`
  and `|a / c| ≤ λ / 2` has strictly fewer vertical-seam crossings than horizontal-seam
  crossings per period.
- `PaperLib.Dynamics.hooperShearPow`: integer powers of `hooperShearHomeo` fixing
  `staircaseHSeam` pointwise.
- `PaperLib.Dynamics.exists_hooper_mul_lower_left_zero`: every `A ∈ oneFormPosAffineDerivSet`
  can be left-multiplied by an element of `hooperStaircaseAffineGroup lam hlam` to make its
  `(1, 0)` entry vanish.

## References

- W. P. Hooper, *The invariant measures of some infinite interval exchange maps*,
  Geom. Topol. **19** (2015), no. 4, 1895–2038. DOI: `10.2140/gt.2015.19.1895`.
- P. Hubert, W. P. Hooper, and B. Weiss, *Dynamics on the infinite staircase*,
  Discrete Contin. Dyn. Syst. **33** (2013), no. 9, 4341–4347.
  DOI: `10.3934/dcds.2013.33.4341`.
-/

public section

namespace PaperLib.Dynamics

open scoped MatrixGroups
open Filter Topology Complex _root_.Dynamics

/-! ### 1. Periodic Shift Invariance of Crossing Counts -/

private lemma periodic_add_int_mul {α : Type*} {γ : ℝ → α} {T : ℝ}
    (hper : ∀ t, γ (t + T) = γ t) (m : ℤ) (r : ℝ) :
    γ (r + (m : ℝ) * T) = γ r := by
  induction m using Int.induction_on generalizing r with
  | zero => simp
  | succ n ih =>
    have hstep : r + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (r + ((n : ℤ) : ℝ) * T) + T := by
      push_cast; ring
    rw [hstep, hper, ih]
  | pred n ih =>
    have hstep := hper (r + (((-(n : ℤ) - 1 : ℤ) : ℝ) * T))
    have hrew : r + (((-(n : ℤ) - 1 : ℤ) : ℝ) * T) + T =
        r + ((-(n : ℤ) : ℤ) : ℝ) * T := by push_cast; ring
    rw [hrew, ih] at hstep
    exact hstep.symm

/-- Shifting a `T`-periodic curve preserves the cardinality of crossings in `[0, T)`. -/
theorem ncard_periodic_shift {α : Type*} {γ : ℝ → α} {T : ℝ} (hT : 0 < T)
    (hper : ∀ t, γ (t + T) = γ t) (P : Set α) (t₀ : ℝ) :
    {t ∈ Set.Ico 0 T | γ (t + t₀) ∈ P}.ncard = {t ∈ Set.Ico 0 T | γ t ∈ P}.ncard := by
  let A : Set ℝ := {t ∈ Set.Ico 0 T | γ (t + t₀) ∈ P}
  let B : Set ℝ := {t ∈ Set.Ico 0 T | γ t ∈ P}
  let φ : ℝ → ℝ := fun t ↦ Int.fract ((t + t₀) / T) * T
  let ψ : ℝ → ℝ := fun s ↦ Int.fract ((s - t₀) / T) * T
  have hφ_Ico : ∀ t : ℝ, φ t ∈ Set.Ico 0 T := fun t ↦
    ⟨mul_nonneg (Int.fract_nonneg _) hT.le,
      (mul_lt_iff_lt_one_left hT).mpr (Int.fract_lt_one _)⟩
  have hψ_Ico : ∀ s : ℝ, ψ s ∈ Set.Ico 0 T := fun s ↦
    ⟨mul_nonneg (Int.fract_nonneg _) hT.le,
      (mul_lt_iff_lt_one_left hT).mpr (Int.fract_lt_one _)⟩
  have hφ_γ : ∀ t : ℝ, γ (φ t) = γ (t + t₀) := fun t ↦ by
    have h1 := periodic_add_int_mul hper ⌊(t + t₀) / T⌋ (φ t)
    have hfl := Int.floor_add_fract ((t + t₀) / T)
    have hmul := congrArg (· * T) hfl
    rw [div_mul_cancel₀ _ hT.ne', add_mul] at hmul
    have hEq : φ t + (⌊(t + t₀) / T⌋ : ℝ) * T = t + t₀ := by dsimp only [φ]; linarith
    rw [hEq] at h1
    exact h1.symm
  have hψ_φ : ∀ t ∈ Set.Ico 0 T, ψ (φ t) = t := fun t ht ↦ by
    have hfl := Int.floor_add_fract ((t + t₀) / T)
    have h1 : (φ t - t₀) / T = t / T - (⌊(t + t₀) / T⌋ : ℝ) := by
      dsimp only [φ]
      rw [sub_div, mul_div_cancel_right₀ _ hT.ne']
      have hfr : Int.fract ((t + t₀) / T) = (t + t₀) / T - (⌊(t + t₀) / T⌋ : ℝ) := by
        linarith
      rw [hfr, add_div]; ring
    dsimp only [ψ]
    rw [h1, Int.fract_sub_intCast,
      Int.fract_eq_self.mpr ⟨div_nonneg ht.1 hT.le, (div_lt_one hT).mpr ht.2⟩,
      div_mul_cancel₀ _ hT.ne']
  have hφ_ψ : ∀ s ∈ Set.Ico 0 T, φ (ψ s) = s := fun s hs ↦ by
    have hfl := Int.floor_add_fract ((s - t₀) / T)
    have h1 : (ψ s + t₀) / T = s / T - (⌊(s - t₀) / T⌋ : ℝ) := by
      dsimp only [ψ]
      rw [add_div, mul_div_cancel_right₀ _ hT.ne']
      have hfr : Int.fract ((s - t₀) / T) = (s - t₀) / T - (⌊(s - t₀) / T⌋ : ℝ) := by
        linarith
      rw [hfr, sub_div]; ring
    dsimp only [φ]
    rw [h1, Int.fract_sub_intCast,
      Int.fract_eq_self.mpr ⟨div_nonneg hs.1 hT.le, (div_lt_one hT).mpr hs.2⟩,
      div_mul_cancel₀ _ hT.ne']
  have himg : φ '' A = B := by
    ext s; constructor
    · rintro ⟨t, ⟨_, hP⟩, rfl⟩
      exact ⟨hφ_Ico t, (hφ_γ t).symm ▸ hP⟩
    · rintro ⟨hs_Ico, hsP⟩
      refine ⟨ψ s, ⟨hψ_Ico s, ?_⟩, hφ_ψ s hs_Ico⟩
      rw [← hφ_γ (ψ s), hφ_ψ s hs_Ico]; exact hsP
  have hinj : Set.InjOn φ A := fun t₁ ht₁ t₂ ht₂ hEq ↦ by
    have := congrArg ψ hEq
    rwa [hψ_φ t₁ ht₁.1, hψ_φ t₂ ht₂.1] at this
  change A.ncard = B.ncard
  rw [← himg, hinj.ncard_image]

/-! ### 2. Crossing-Count Inequality for Bounded-Slope Geodesics -/

private def vCoord (lam : ℝ) (n : ℤ) (X : ℝ) : Prop :=
  ∃ k : ℤ, X = (k : ℝ) * lambdaStepWidth lam n ∨
    X = (k : ℝ) * lambdaStepWidth lam n + lambdaStaircaseRoot lam ^ (2 * n)

private lemma vCoord_min_gap {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {X₁ X₂ : ℝ}
    (h₁ : vCoord lam n X₁) (h₂ : vCoord lam n X₂)
    (hlt : |X₁ - X₂| < lambdaStaircaseRoot lam ^ (2 * n - 2)) :
    X₁ = X₂ := by
  have hr1 : 1 ≤ lambdaStaircaseRoot lam := one_le_lambdaStaircaseRoot hlam
  have hR_le_L : lambdaStaircaseRoot lam ^ (2 * n - 2) ≤ lambdaStaircaseRoot lam ^ (2 * n) :=
    zpow_le_zpow_right₀ hr1 (by omega)
  have hW_pos : 0 < lambdaStepWidth lam n := lambdaStepWidth_pos hlam n
  have hW_eq : lambdaStepWidth lam n =
      lambdaStaircaseRoot lam ^ (2 * n) + lambdaStaircaseRoot lam ^ (2 * n - 2) := rfl
  obtain ⟨k₁, hX₁⟩ := h₁
  obtain ⟨k₂, hX₂⟩ := h₂
  have hlt' : -(lambdaStaircaseRoot lam ^ (2 * n - 2)) < X₁ - X₂ ∧
      X₁ - X₂ < lambdaStaircaseRoot lam ^ (2 * n - 2) := abs_lt.mp hlt
  have hk_eq : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt_k | hgt_k
    · have hk_le : ((k₁ - k₂ : ℤ) : ℝ) ≤ -1 := by
        exact_mod_cast (show k₁ - k₂ ≤ -1 by omega)
      have hmul : ((k₁ - k₂ : ℤ) : ℝ) * lambdaStepWidth lam n ≤
          -lambdaStepWidth lam n := by nlinarith
      push_cast at hmul
      rcases hX₁ with rfl | rfl <;> rcases hX₂ with rfl | rfl <;> linarith
    · have hk_ge : (1 : ℝ) ≤ ((k₁ - k₂ : ℤ) : ℝ) := by
        exact_mod_cast (show 1 ≤ k₁ - k₂ by omega)
      have hmul : lambdaStepWidth lam n ≤
          ((k₁ - k₂ : ℤ) : ℝ) * lambdaStepWidth lam n := by nlinarith
      push_cast at hmul
      rcases hX₁ with rfl | rfl <;> rcases hX₂ with rfl | rfl <;> linarith
  subst hk_eq
  rcases hX₁ with rfl | rfl <;> rcases hX₂ with rfl | rfl <;> linarith

private lemma not_vCoord_of_Ioo_L_W {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {X : ℝ}
    (hX : X ∈ Set.Ioo (lambdaStaircaseRoot lam ^ (2 * n)) (lambdaStepWidth lam n)) :
    ¬ vCoord lam n X := by
  rintro ⟨k, h | h⟩
  · have hL : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
    have hW : 0 < lambdaStepWidth lam n := lambdaStepWidth_pos hlam n
    have hk0 : (0 : ℝ) < (k : ℝ) := by nlinarith [hX.1]
    have hk1 : (k : ℝ) < 1 := by nlinarith [hX.2]
    have hk0' : (0 : ℤ) < k := by exact_mod_cast hk0
    have hk1' : k < 1 := by exact_mod_cast hk1
    omega
  · have hW : 0 < lambdaStepWidth lam n := lambdaStepWidth_pos hlam n
    have hL : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
    have hk0 : (0 : ℝ) < (k : ℝ) := by nlinarith [hX.1]
    have hk1 : (k : ℝ) < 1 := by nlinarith [hX.2]
    have hk0' : (0 : ℤ) < k := by exact_mod_cast hk0
    have hk1' : k < 1 := by exact_mod_cast hk1
    omega

private lemma not_vCoord_of_Ioo_zero_L {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {X : ℝ}
    (hX : X ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * n))) :
    ¬ vCoord lam n X := by
  have hW : 0 < lambdaStepWidth lam n := lambdaStepWidth_pos hlam n
  have hR : 0 < lambdaStaircaseRoot lam ^ (2 * n - 2) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
  have hW_eq : lambdaStepWidth lam n =
      lambdaStaircaseRoot lam ^ (2 * n) + lambdaStaircaseRoot lam ^ (2 * n - 2) := rfl
  rintro ⟨k, h | h⟩
  · have hk0 : (0 : ℝ) < (k : ℝ) := by nlinarith [hX.1]
    have hk1 : (k : ℝ) < 1 := by nlinarith [hX.2]
    have hk0' : (0 : ℤ) < k := by exact_mod_cast hk0
    have hk1' : k < 1 := by exact_mod_cast hk1
    omega
  · have hk1 : (k : ℝ) < 0 := by nlinarith [hX.2]
    have hk0 : (-1 : ℝ) < (k : ℝ) := by nlinarith [hX.1]
    have hk1' : k < 0 := by exact_mod_cast hk1
    have hk0' : -1 < k := by exact_mod_cast hk0
    omega

private lemma ncard_biUnion_subsingleton_le {ι α : Type*} (s : Finset ι)
    (f : ι → Set α) (hf : ∀ i ∈ s, (f i).Subsingleton) :
    (⋃ i ∈ s, f i).Finite ∧ (⋃ i ∈ s, f i).ncard ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa_sub : (f a).Subsingleton := hf a (Finset.mem_insert_self a s)
    have hfa_fin : (f a).Finite := hfa_sub.finite
    have hfa_card : (f a).ncard ≤ 1 := by
      rcases Set.eq_empty_or_nonempty (f a) with hemp | ⟨x, hx⟩
      · simp [hemp]
      · have heq : f a = {x} := Set.Subset.antisymm (fun y hy ↦ hfa_sub hy hx)
          (Set.singleton_subset_iff.mpr hx)
        simp [heq]
    have ih' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hunion : (⋃ i ∈ insert a s, f i) = f a ∪ (⋃ i ∈ s, f i) := by
      ext x; simp
    rw [hunion, Finset.card_insert_of_notMem ha]
    refine ⟨hfa_fin.union ih'.1, ?_⟩
    exact (Set.ncard_union_le (f a) (⋃ i ∈ s, f i)).trans (by omega)

/-- Any `T`-periodic flat geodesic on `S_λ` of velocity `(a, c)` with `c > 0` and
`|a / c| ≤ λ / 2` crosses `staircaseVSeam` strictly fewer times than `staircaseHSeam`
in `[0, T)`. -/
theorem vCross_lt_hCross_of_slope_le {lam : ℝ} (hlam : 2 ≤ lam) {a c T : ℝ}
    (hc : 0 < c) (hT : 0 < T) {γ : ℝ → InfiniteStaircaseRegular}
    (hγ : IsFlatGeodesic hlam ![a, c] γ) (hper : ∀ t, γ (t + T) = γ t)
    (hslope : |a / c| ≤ lam / 2) :
    {t ∈ Set.Ico 0 T | γ t ∈ staircaseVSeam}.ncard <
      {t ∈ Set.Ico 0 T | γ t ∈ staircaseHSeam}.ncard := by
  obtain ⟨t₀, _, ht₀H⟩ := nonempty_hCross_Ico hlam hc hT hγ hper
  let γ' : ℝ → InfiniteStaircaseRegular := fun t ↦ γ (t + t₀)
  have hγ' : IsFlatGeodesic hlam ![a, c] γ' := isFlatGeodesic_shift hlam hγ t₀
  have hper' : ∀ t, γ' (t + T) = γ' t := fun t ↦ by
    dsimp only [γ']; rw [show t + T + t₀ = (t + t₀) + T by ring, hper]
  have hγ'0 : γ' 0 ∈ staircaseHSeam := by simpa [γ'] using ht₀H
  rw [← ncard_periodic_shift hT hper staircaseVSeam t₀,
    ← ncard_periodic_shift hT hper staircaseHSeam t₀]
  change {t ∈ Set.Ico 0 T | γ' t ∈ staircaseVSeam}.ncard <
    {t ∈ Set.Ico 0 T | γ' t ∈ staircaseHSeam}.ncard
  let S : Set ℝ := {t ∈ Set.Ico 0 T | γ' t ∈ staircaseHSeam}
  have hS_fin : S.Finite :=
    (finite_hCross_Icc hlam hc hγ').subset fun t ht ↦ ⟨⟨ht.1.1, ht.1.2.le⟩, ht.2⟩
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT⟩, hγ'0⟩
  let Sfs : Finset ℝ := hS_fin.toFinset
  let m : ℕ := Sfs.card
  have hm : 0 < m := Finset.card_pos.mpr ⟨0, hS_fin.mem_toFinset.mpr h0S⟩
  have hS_ncard : S.ncard = m := Set.ncard_eq_toFinset_card S hS_fin
  let ts : Fin m ↪o ℝ := Sfs.orderEmbOfFin rfl
  have hts_mem : ∀ j : Fin m, ts j ∈ S := fun j ↦
    hS_fin.mem_toFinset.mp (Sfs.orderEmbOfFin_mem rfl j)
  have hts_zero : ts ⟨0, hm⟩ = 0 := by
    have hge : 0 ≤ ts ⟨0, hm⟩ := (hts_mem ⟨0, hm⟩).1.1
    have h0_mem : (0 : ℝ) ∈ Set.range ts := by
      rw [Finset.range_orderEmbOfFin]; exact hS_fin.mem_toFinset.mpr h0S
    obtain ⟨j₀, hj₀⟩ := h0_mem
    have hle : ts ⟨0, hm⟩ ≤ ts j₀ := ts.monotone (show (⟨0, hm⟩ : Fin m) ≤ j₀ from Nat.zero_le _)
    linarith
  let tnext : Fin m → ℝ := fun j ↦ if h : j.1 + 1 < m then ts ⟨j.1 + 1, h⟩ else T
  let jnext : Fin m → Fin m := fun j ↦ if h : j.1 + 1 < m then ⟨j.1 + 1, h⟩ else ⟨0, hm⟩
  let jprev : Fin m → Fin m :=
    fun j ↦ if h : 0 < j.1 then ⟨j.1 - 1, by omega⟩ else ⟨m - 1, by omega⟩
  have hjnext_prev : ∀ j : Fin m, jnext (jprev j) = j := fun j ↦ by
    dsimp only [jnext, jprev]
    split_ifs with h1 h2 h3
    · apply Fin.ext; dsimp only; omega
    · simp only at h2; omega
    · simp only at h3; omega
    · apply Fin.ext; dsimp only; omega
  have hts_lt_next : ∀ j : Fin m, ts j < tnext j := fun j ↦ by
    dsimp only [tnext]
    split_ifs with h
    · exact ts.strictMono (show j < ⟨j.1 + 1, h⟩ by exact Nat.lt_succ_self j.1)
    · exact (hts_mem j).1.2
  have hno_hSeam : ∀ j : Fin m, ∀ r ∈ Set.Ioo (ts j) (tnext j), γ' r ∉ staircaseHSeam := by
    intro j r hr hmem
    have hr_lt_T : r < T := by
      have hle : tnext j ≤ T := by
        dsimp only [tnext]
        split_ifs with h
        · exact (hts_mem ⟨j.1 + 1, h⟩).1.2.le
        · exact le_rfl
      linarith [hr.2]
    have hr_S : r ∈ S := ⟨⟨le_trans (hts_mem j).1.1 hr.1.le, hr_lt_T⟩, hmem⟩
    have hr_rng : r ∈ Set.range ts := by
      rw [Finset.range_orderEmbOfFin]; exact hS_fin.mem_toFinset.mpr hr_S
    obtain ⟨k, hk⟩ := hr_rng
    have hjk : j < k := ts.strictMono.lt_iff_lt.mp (hk.symm ▸ hr.1)
    have hlt_m : j.1 + 1 < m := by omega
    have hle_k : (⟨j.1 + 1, hlt_m⟩ : Fin m) ≤ k := by
      change j.1 + 1 ≤ k.1; omega
    have hle_r : tnext j ≤ r := by
      dsimp only [tnext]; rw [dite_eq_left hlt_m, ← hk]; exact ts.monotone hle_k
    linarith [hr.2]
  have hloc : ∀ j : Fin m,
      ∃ (ε : ℝ) (nIn nOut : ℤ) (uIn uOut : ℝ),
        0 < ε ∧
        (∀ t ∈ Set.Ioo (ts j - ε) (ts j + ε), t ≠ ts j → γ' t ∉ staircaseHSeam) ∧
        ((nOut = nIn + 1 ∧ uIn ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * nIn)) ∧
            uOut ∈ Set.Ioo (lambdaStaircaseRoot lam ^ (2 * nOut)) (lambdaStepWidth lam nOut)) ∨
          (nOut = nIn - 1 ∧
            uIn ∈ Set.Ioo (lambdaStaircaseRoot lam ^ (2 * nIn)) (lambdaStepWidth lam nIn) ∧
            uOut ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * nOut)))) ∧
        (∀ t ∈ Set.Ioo (ts j - ε) (ts j),
          ∃ hY : lambdaStepHeight lam nIn + c * (t - ts j) ∈
              Set.Ioo 0 (lambdaStepHeight lam nIn),
            γ' t = cylPt hlam nIn (uIn + a * (t - ts j)) hY) ∧
        (∀ t ∈ Set.Ioo (ts j) (ts j + ε),
          ∃ hY : c * (t - ts j) ∈ Set.Ioo 0 (lambdaStepHeight lam nOut),
            γ' t = cylPt hlam nOut (uOut + a * (t - ts j)) hY) :=
    fun j ↦ hSeam_crossing_local hlam hc hγ' (hts_mem j).2
  choose ε nIn nOut uIn uOut hε _ hdir hleft hright using hloc
  have hseg_all : ∀ j : Fin m,
      nOut j = nIn (jnext j) ∧
      tnext j - ts j = lambdaStepHeight lam (nOut j) / c ∧
      (∃ k : ℤ, uIn (jnext j) - uOut j = (a / c) * lambdaStepHeight lam (nOut j) +
          (k : ℝ) * lambdaStepWidth lam (nOut j)) ∧
      (∀ r ∈ Set.Ioo (ts j) (tnext j),
        ∃ hY : c * (r - ts j) ∈ Set.Ioo 0 (lambdaStepHeight lam (nOut j)),
          γ' r = cylPt hlam (nOut j) (uOut j + a * (r - ts j)) hY) := fun j ↦ by
    refine segment_between_hCross hlam hc (hts_lt_next j) hγ' (hno_hSeam j)
      ⟨ε j, hε j, hright j⟩ ?_
    dsimp only [tnext, jnext]
    split_ifs with h
    · exact ⟨ε ⟨j.1 + 1, h⟩, hε ⟨j.1 + 1, h⟩, hleft ⟨j.1 + 1, h⟩⟩
    · refine ⟨ε ⟨0, hm⟩, hε ⟨0, hm⟩, fun r hr ↦ ?_⟩
      have hr0 : r - T ∈ Set.Ioo (ts ⟨0, hm⟩ - ε ⟨0, hm⟩) (ts ⟨0, hm⟩) := by
        rw [hts_zero]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      obtain ⟨hY, hEq⟩ := hleft ⟨0, hm⟩ (r - T) hr0
      have hY' : lambdaStepHeight lam (nIn ⟨0, hm⟩) + c * (r - T) ∈
          Set.Ioo 0 (lambdaStepHeight lam (nIn ⟨0, hm⟩)) := by
        rwa [hts_zero, sub_zero] at hY
      have hγ_eq : γ' r = γ' (r - T) := by
        have := hper' (r - T); rwa [sub_add_cancel] at this
      refine ⟨hY', ?_⟩
      rw [hγ_eq, hEq, cylPt_eq_iff]
      exact ⟨⟨0, by simp [hts_zero]⟩, by simp [hts_zero]⟩
  obtain ⟨jMax, _, hjMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) nOut
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
  have huOut_max : uOut jMax ∈
      Set.Ioo (lambdaStaircaseRoot lam ^ (2 * nOut jMax)) (lambdaStepWidth lam (nOut jMax)) := by
    have hle : nIn jMax ≤ nOut jMax := by
      have h1 := (hseg_all (jprev jMax)).1
      rw [hjnext_prev] at h1
      rw [← h1]
      exact hjMax (jprev jMax) (Finset.mem_univ _)
    rcases hdir jMax with ⟨_, _, hu⟩ | ⟨heq, _, _⟩
    · exact hu
    · omega
  have huIn_max : uIn (jnext jMax) ∈
      Set.Ioo (lambdaStaircaseRoot lam ^ (2 * nOut jMax)) (lambdaStepWidth lam (nOut jMax)) := by
    have hn_eq : nOut jMax = nIn (jnext jMax) := (hseg_all jMax).1
    have hle : nOut (jnext jMax) ≤ nIn (jnext jMax) :=
      hn_eq ▸ hjMax (jnext jMax) (Finset.mem_univ _)
    rcases hdir (jnext jMax) with ⟨heq, _, _⟩ | ⟨_, hu, _⟩
    · omega
    · rwa [← hn_eq] at hu
  let nM : ℤ := nOut jMax
  have hr_pos : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  have hr1 : 1 ≤ lambdaStaircaseRoot lam := one_le_lambdaStaircaseRoot hlam
  have hWM_pos : 0 < lambdaStepWidth lam nM := lambdaStepWidth_pos hlam nM
  have hHM_pos : 0 < lambdaStepHeight lam nM := lambdaStepHeight_pos hlam nM
  have hRM_le_LM : lambdaStaircaseRoot lam ^ (2 * nM - 2) ≤ lambdaStaircaseRoot lam ^ (2 * nM) :=
    zpow_le_zpow_right₀ hr1 (by omega)
  have hWM_eq : lambdaStepWidth lam nM =
      lambdaStaircaseRoot lam ^ (2 * nM) + lambdaStaircaseRoot lam ^ (2 * nM - 2) := rfl
  have hWM_lam : lambdaStepWidth lam nM = lam * lambdaStepHeight lam nM :=
    lambdaStepWidth_eq_mul_height hlam nM
  obtain ⟨kM, hkM⟩ := (hseg_all jMax).2.2.1
  have hkM_zero : kM = 0 := by
    have hdiff_lt : |uIn (jnext jMax) - uOut jMax| < lambdaStaircaseRoot lam ^ (2 * nM - 2) := by
      rw [abs_lt]; constructor <;> linarith [huOut_max.1, huOut_max.2, huIn_max.1, huIn_max.2]
    have hRM_le_half : lambdaStaircaseRoot lam ^ (2 * nM - 2) ≤ lambdaStepWidth lam nM / 2 := by
      linarith
    have hslope_mul : |(a / c) * lambdaStepHeight lam nM| ≤ lambdaStepWidth lam nM / 2 := by
      rw [abs_mul, abs_of_pos hHM_pos, hWM_lam]
      nlinarith [hslope]
    have hkw_eq : (kM : ℝ) * lambdaStepWidth lam nM =
        (uIn (jnext jMax) - uOut jMax) - (a / c) * lambdaStepHeight lam nM := by
      dsimp only [nM]; linarith
    have habs_kw : |(kM : ℝ)| * lambdaStepWidth lam nM < lambdaStepWidth lam nM := by
      calc |(kM : ℝ)| * lambdaStepWidth lam nM
          = |(kM : ℝ) * lambdaStepWidth lam nM| := by rw [abs_mul, abs_of_pos hWM_pos]
        _ = |(uIn (jnext jMax) - uOut jMax) - (a / c) * lambdaStepHeight lam nM| := by rw [hkw_eq]
        _ ≤ |uIn (jnext jMax) - uOut jMax| + |(a / c) * lambdaStepHeight lam nM| :=
          abs_sub _ _
        _ < lambdaStepWidth lam nM := by linarith
    have hk_abs : |(kM : ℝ)| < 1 := by nlinarith
    have hk_lt := abs_lt.mp hk_abs
    have h1 : (-1 : ℤ) < kM := by exact_mod_cast hk_lt.1
    have h2 : kM < 1 := by exact_mod_cast hk_lt.2
    omega
  have hΔM_eq : (a / c) * lambdaStepHeight lam nM = uIn (jnext jMax) - uOut jMax := by
    rw [hkM_zero] at hkM; simp only [Int.cast_zero, zero_mul, add_zero] at hkM
    exact hkM.symm
  have hslope_strict : |a / c| < (lambdaStaircaseRoot lam)⁻¹ := by
    have hdiff_lt : |uIn (jnext jMax) - uOut jMax| < lambdaStaircaseRoot lam ^ (2 * nM - 2) := by
      rw [abs_lt]; constructor <;> linarith [huOut_max.1, huOut_max.2, huIn_max.1, huIn_max.2]
    rw [← hΔM_eq, abs_mul, abs_of_pos hHM_pos] at hdiff_lt
    have hR_eq : lambdaStaircaseRoot lam ^ (2 * nM - 2) =
        (lambdaStaircaseRoot lam)⁻¹ * lambdaStepHeight lam nM := by
      rw [lambdaStepHeight_eq, ← zpow_neg_one, ← zpow_add₀ hr_pos.ne']
      congr 1; omega
    rw [hR_eq] at hdiff_lt
    exact lt_of_mul_lt_mul_right hdiff_lt hHM_pos.le
  let V : Set ℝ := {r ∈ Set.Ico 0 T | γ' r ∈ staircaseVSeam}
  let Vj : Fin m → Set ℝ := fun j ↦ {r ∈ Set.Ioo (ts j) (tnext j) | γ' r ∈ staircaseVSeam}
  have hVj_max_empty : Vj jMax = ∅ := by
    ext r; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hr_Ioo, hrV⟩
    obtain ⟨hY, hγr⟩ := (hseg_all jMax).2.2.2 r hr_Ioo
    have hvc : vCoord lam nM (uOut jMax + a * (r - ts jMax)) :=
      (cylPt_mem_vSeam_iff hlam nM _ hY).mp (hγr ▸ hrV)
    have hdtM : tnext jMax - ts jMax = lambdaStepHeight lam nM / c := (hseg_all jMax).2.1
    have hEnd : uOut jMax + a * (tnext jMax - ts jMax) = uIn (jnext jMax) := by
      rw [hdtM]; have : a * (lambdaStepHeight lam nM / c) = (a / c) * lambdaStepHeight lam nM := by
        ring
      rw [this, hΔM_eq]; ring
    have hX_Ioo : uOut jMax + a * (r - ts jMax) ∈
        Set.Ioo (lambdaStaircaseRoot lam ^ (2 * nM)) (lambdaStepWidth lam nM) := by
      have hpos : 0 < r - ts jMax := by linarith [hr_Ioo.1]
      have hlt : r - ts jMax < tnext jMax - ts jMax := by linarith [hr_Ioo.2]
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · exact ⟨by nlinarith [huIn_max.1], by nlinarith [huOut_max.2]⟩
      · simpa using huOut_max
      · exact ⟨by nlinarith [huOut_max.1], by nlinarith [huIn_max.2]⟩
    exact not_vCoord_of_Ioo_L_W hlam nM hX_Ioo hvc
  have hVj_sub : ∀ j : Fin m, (Vj j).Subsingleton := fun j r₁ hr₁ r₂ hr₂ ↦ by
    obtain ⟨hY₁, hγ₁⟩ := (hseg_all j).2.2.2 r₁ hr₁.1
    obtain ⟨hY₂, hγ₂⟩ := (hseg_all j).2.2.2 r₂ hr₂.1
    have hvc₁ : vCoord lam (nOut j) (uOut j + a * (r₁ - ts j)) :=
      (cylPt_mem_vSeam_iff hlam (nOut j) _ hY₁).mp (hγ₁ ▸ hr₁.2)
    have hvc₂ : vCoord lam (nOut j) (uOut j + a * (r₂ - ts j)) :=
      (cylPt_mem_vSeam_iff hlam (nOut j) _ hY₂).mp (hγ₂ ▸ hr₂.2)
    by_cases ha0 : a = 0
    · exfalso
      rw [ha0, zero_mul, add_zero] at hvc₁
      rcases hdir j with ⟨_, _, hu⟩ | ⟨_, _, hu⟩
      · exact not_vCoord_of_Ioo_L_W hlam (nOut j) hu hvc₁
      · exact not_vCoord_of_Ioo_zero_L hlam (nOut j) hu hvc₁
    · have hHj_pos : 0 < lambdaStepHeight lam (nOut j) := lambdaStepHeight_pos hlam (nOut j)
      have hdiff_lt : |r₁ - r₂| < tnext j - ts j := by
        rw [abs_lt]; constructor <;> linarith [hr₁.1.1, hr₁.1.2, hr₂.1.1, hr₂.1.2]
      have hX_gap : |(uOut j + a * (r₁ - ts j)) - (uOut j + a * (r₂ - ts j))| <
          lambdaStaircaseRoot lam ^ (2 * nOut j - 2) := by
        have hrew : (uOut j + a * (r₁ - ts j)) - (uOut j + a * (r₂ - ts j)) = a * (r₁ - r₂) := by
          ring
        rw [hrew, abs_mul]
        have h1 : |a| * |r₁ - r₂| < |a| * (tnext j - ts j) :=
          mul_lt_mul_of_pos_left hdiff_lt (abs_pos.mpr ha0)
        have h2 : |a| * (tnext j - ts j) = |a / c| * lambdaStepHeight lam (nOut j) := by
          rw [(hseg_all j).2.1, abs_div, abs_of_pos hc]; ring
        have h3 : |a / c| * lambdaStepHeight lam (nOut j) <
            (lambdaStaircaseRoot lam)⁻¹ * lambdaStepHeight lam (nOut j) :=
          mul_lt_mul_of_pos_right hslope_strict hHj_pos
        have h4 : (lambdaStaircaseRoot lam)⁻¹ * lambdaStepHeight lam (nOut j) =
            lambdaStaircaseRoot lam ^ (2 * nOut j - 2) := by
          rw [lambdaStepHeight_eq, ← zpow_neg_one, ← zpow_add₀ hr_pos.ne']
          congr 1; omega
        linarith
      have hX_eq := vCoord_min_gap hlam (nOut j) hvc₁ hvc₂ hX_gap
      exact mul_left_cancel₀ ha0 (by linarith)
  have hV_sub : V ⊆ ⋃ j ∈ Finset.univ.erase jMax, Vj j := by
    intro r ⟨hr_Ico, hrV⟩
    have hr_notS : r ∉ S := fun hrS ↦
      Set.disjoint_left.mp disjoint_staircaseHSeam_staircaseVSeam hrS.2 hrV
    have hr_pos : 0 < r := lt_of_le_of_ne hr_Ico.1 (fun h0 ↦ hr_notS (h0 ▸ h0S))
    let A : Finset (Fin m) := Finset.univ.filter fun j ↦ ts j < r
    have hA_ne : A.Nonempty := ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rwa [hts_zero]⟩⟩
    let j : Fin m := A.max' hA_ne
    have hj_lt : ts j < r := (Finset.mem_filter.mp (Finset.max'_mem A hA_ne)).2
    have hr_lt_next : r < tnext j := by
      dsimp only [tnext]
      split_ifs with h
      · have hnotA : (⟨j.1 + 1, h⟩ : Fin m) ∉ A := fun hmem ↦ by
          have hle := Finset.le_max' A ⟨j.1 + 1, h⟩ hmem
          change j.1 + 1 ≤ j.1 at hle; omega
        have hr_le : r ≤ ts ⟨j.1 + 1, h⟩ := by
          by_contra hgt; push Not at hgt
          exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        exact lt_of_le_of_ne hr_le fun hEq ↦ hr_notS (hEq ▸ hts_mem ⟨j.1 + 1, h⟩)
      · exact hr_Ico.2
    have hr_Vj : r ∈ Vj j := ⟨⟨hj_lt, hr_lt_next⟩, hrV⟩
    have hj_ne : j ≠ jMax := fun hEq ↦ by
      rw [hEq, hVj_max_empty] at hr_Vj; exact hr_Vj
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩, hr_Vj⟩
  have hU := ncard_biUnion_subsingleton_le (Finset.univ.erase jMax) Vj (fun j _ ↦ hVj_sub j)
  have hV_le : V.ncard ≤ (Finset.univ.erase jMax).card :=
    (Set.ncard_le_ncard hV_sub hU.1).trans hU.2
  have herase_card : (Finset.univ.erase jMax).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ jMax), Finset.card_fin]
  change V.ncard < S.ncard
  rw [hS_ncard]; omega

/-! ### 3. Integer Powers of the Horizontal Shear and Slope Reduction -/

private def natPowHomeo {α : Type*} [TopologicalSpace α] (f : α ≃ₜ α) : ℕ → (α ≃ₜ α)
  | 0 => Homeomorph.refl α
  | n + 1 => (natPowHomeo f n).trans f

/-- Integer powers of `hooperShearHomeo lam hlam`. -/
noncomputable def hooperShearPow (lam : ℝ) (hlam : 2 ≤ lam) :
    ℤ → (InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular)
  | Int.ofNat n => natPowHomeo (hooperShearHomeo lam hlam) n
  | Int.negSucc n => natPowHomeo (hooperShearHomeo lam hlam).symm (n + 1)

theorem hooperShearPow_fix_hSeam {lam : ℝ} (hlam : 2 ≤ lam) (k : ℤ)
    {q : InfiniteStaircaseRegular} (hq : q ∈ staircaseHSeam) :
    hooperShearPow lam hlam k q = q := by
  have hsymm_fix : ∀ r ∈ staircaseHSeam, (hooperShearHomeo lam hlam).symm r = r := fun r hr ↦ by
    have h1 := hooperShearHomeo_fix_hSeam hlam hr
    exact ((hooperShearHomeo lam hlam).symm_apply_eq.mpr h1.symm)
  have hnat : ∀ (f : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular),
      (∀ r ∈ staircaseHSeam, f r = r) → ∀ n : ℕ, natPowHomeo f n q = q := by
    intro f hf n
    induction n with
    | zero => rfl
    | succ n ih =>
      change f (natPowHomeo f n q) = q
      rw [ih, hf q hq]
  cases k with
  | ofNat n => exact hnat _ (fun r hr ↦ hooperShearHomeo_fix_hSeam hlam hr) n
  | negSucc n => exact hnat _ hsymm_fix (n + 1)

theorem isAffine_hooperShearPow {lam : ℝ} (hlam : 2 ≤ lam) (k : ℤ) :
    IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
      (transportRegularHomeo lam hlam (hooperShearPow lam hlam k))
      ((Matrix.SpecialLinearGroup.mapGL ℝ (parabolicHoriz lam)) ^ k) := by
  have htrans : ∀ (f g : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular),
      transportRegularHomeo lam hlam (f.trans g) =
        (transportRegularHomeo lam hlam f).trans (transportRegularHomeo lam hlam g) := by
    intro f g; ext x; rfl
  have hsymm_tr : ∀ (f : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular),
      transportRegularHomeo lam hlam f.symm = (transportRegularHomeo lam hlam f).symm := by
    intro f; ext x; rfl
  have hrefl : transportRegularHomeo lam hlam (Homeomorph.refl InfiniteStaircaseRegular) =
      Homeomorph.refl (lambdaStaircaseSurface lam hlam).Carrier := by
    ext x; rfl
  have hnat : ∀ (f : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular) (A : GL (Fin 2) ℝ),
      IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
        (transportRegularHomeo lam hlam f) A →
      ∀ n : ℕ, IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
        (transportRegularHomeo lam hlam (natPowHomeo f n)) (A ^ n) := by
    intro f A hf n
    induction n with
    | zero =>
      simpa only [natPowHomeo, hrefl, pow_zero] using
        isAffineOneFormHomeomorph_refl (lambdaStaircaseSurface lam hlam).form
    | succ n ih =>
      dsimp only [natPowHomeo]
      rw [htrans, pow_succ']
      exact isAffineOneFormHomeomorph_trans ih hf
  cases k with
  | ofNat n =>
    dsimp only [hooperShearPow]
    rw [show Int.ofNat n = (n : ℤ) from rfl, zpow_natCast]
    exact hnat _ _ (isAffine_hooperShearHomeo hlam) n
  | negSucc n =>
    dsimp only [hooperShearPow]
    rw [zpow_negSucc, ← inv_pow]
    have hinv : IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
        (transportRegularHomeo lam hlam (hooperShearHomeo lam hlam).symm)
        (Matrix.SpecialLinearGroup.mapGL ℝ (parabolicHoriz lam))⁻¹ := by
      rw [hsymm_tr]; exact isAffineOneFormHomeomorph_symm (isAffine_hooperShearHomeo hlam)
    exact hnat _ _ hinv (n + 1)

private lemma mapGL_parabolicHoriz_zpow_val (lam : ℝ) (k : ℤ) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ (parabolicHoriz lam)) ^ k).val =
      Matrix.of ![![1, (k : ℝ) * lam], ![0, 1]] := by
  have hph : ∀ m : ℤ, (parabolicHoriz lam) ^ m = parabolicHoriz ((m : ℝ) * lam) := by
    intro m
    induction m using Int.induction_on with
    | zero => simp [parabolicHoriz_zero]
    | succ n ih =>
      rw [zpow_add_one, ih, parabolicHoriz_mul]; congr 1; push_cast; ring
    | pred n ih =>
      rw [zpow_sub_one, ih]
      have hinv : (parabolicHoriz lam)⁻¹ = parabolicHoriz (-lam) := by
        apply inv_eq_of_mul_eq_one_right
        rw [parabolicHoriz_mul, add_neg_cancel, parabolicHoriz_zero]
      rw [hinv, parabolicHoriz_mul]; congr 1; push_cast; ring
  have hmap : (Matrix.SpecialLinearGroup.mapGL ℝ (parabolicHoriz lam)) ^ k =
      Matrix.SpecialLinearGroup.mapGL ℝ ((parabolicHoriz lam) ^ k) := (map_zpow _ _ _).symm
  rw [hmap, hph k]
  rfl

private lemma negOne_mapGL_val :
    (Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℝ))).val =
      Matrix.of ![![(-1 : ℝ), 0], ![0, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.mapGL]

/-- **Slope reduction**: for every `A` in `oneFormPosAffineDerivSet` of `S_λ`, there exists
`G ∈ hooperStaircaseAffineGroup lam hlam` such that `(G * A).val 1 0 = 0`. -/
theorem exists_hooper_mul_lower_left_zero {lam : ℝ} (hlam : 2 ≤ lam) {A : GL (Fin 2) ℝ}
    (hA : A ∈ oneFormPosAffineDerivSet (lambdaStaircaseSurface lam hlam).form) :
    ∃ G ∈ hooperStaircaseAffineGroup lam hlam, (G * A).val 1 0 = 0 := by
  have hH0 : 0 < lambdaStepHeight lam 0 := lambdaStepHeight_pos hlam 0
  have hW0 : 0 < lambdaStepWidth lam 0 := lambdaStepWidth_pos hlam 0
  have hY0 : lambdaStepHeight lam 0 / 2 ∈ Set.Ioo 0 (lambdaStepHeight lam 0) :=
    ⟨half_pos hH0, half_lt_self hH0⟩
  let γ₀ : ℝ → InfiniteStaircaseRegular := horizCoreGeodesic hlam 0 hY0
  have hγ₀_geo : IsFlatGeodesic hlam ![1, 0] γ₀ := horizCoreGeodesic_isFlatGeodesic hlam 0 hY0
  have hγ₀_per : ∀ t, γ₀ (t + lambdaStepWidth lam 0) = γ₀ t :=
    horizCoreGeodesic_periodic hlam 0 hY0
  have htrans : ∀ (f g : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular),
      transportRegularHomeo lam hlam (f.trans g) =
        (transportRegularHomeo lam hlam f).trans (transportRegularHomeo lam hlam g) := by
    intro f g; ext x; rfl
  have hstep : ∀ N : ℕ, ∀ (B : GL (Fin 2) ℝ)
      (f : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular),
      IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
        (transportRegularHomeo lam hlam f) B →
      {t ∈ Set.Ico 0 (lambdaStepWidth lam 0) | f (γ₀ t) ∈ staircaseHSeam}.ncard = N →
      ∃ G ∈ hooperStaircaseAffineGroup lam hlam, (G * B).val 1 0 = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro B f hf hN
      by_cases hc0 : B.val 1 0 = 0
      · exact ⟨1, (hooperStaircaseAffineGroup lam hlam).one_mem, by simpa using hc0⟩
      -- Ensure positive lower-left entry by multiplying by `-I₂` if needed.
      have hpos_step : ∃ (G₁ : GL (Fin 2) ℝ)
          (f₁ : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular),
          G₁ ∈ hooperStaircaseAffineGroup lam hlam ∧
          IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
            (transportRegularHomeo lam hlam f₁) (G₁ * B) ∧
          0 < (G₁ * B).val 1 0 ∧
          {t ∈ Set.Ico 0 (lambdaStepWidth lam 0) |
            f₁ (γ₀ t) ∈ staircaseHSeam}.ncard = N := by
        rcases lt_or_gt_of_ne hc0 with hlt | hgt
        · let neg1 : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℝ))
          refine ⟨neg1, f.trans hooperNegOneHomeo,
            Subgroup.subset_closure (by simp [neg1]), ?_, ?_, ?_⟩
          · rw [htrans]; exact isAffineOneFormHomeomorph_trans hf (isAffine_hooperNegOneHomeo hlam)
          · change (neg1.val * B.val) 1 0 > 0
            rw [negOne_mapGL_val, Matrix.mul_apply, Fin.sum_univ_two]
            simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
              zero_add, neg_mul, one_mul, gt_iff_lt, Left.neg_pos_iff]
            exact hlt
          · convert hN using 2; ext t
            simp only [Set.mem_ofPred_eq, Homeomorph.trans_apply, hooperNegOneHomeo_mem_hSeam_iff]
        · exact ⟨1, f, (hooperStaircaseAffineGroup lam hlam).one_mem, by simpa using hf,
            by simpa using hgt, hN⟩
      obtain ⟨G₁, f₁, hG₁_mem, hf₁, hc₁, hN₁⟩ := hpos_step
      let B₁ : GL (Fin 2) ℝ := G₁ * B
      let a₁ : ℝ := B₁.val 0 0
      let c₁ : ℝ := B₁.val 1 0
      let k : ℤ := -⌊a₁ / (lam * c₁) + 1 / 2⌋
      let S_k : GL (Fin 2) ℝ := (Matrix.SpecialLinearGroup.mapGL ℝ (parabolicHoriz lam)) ^ k
      let f₂ : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular :=
        f₁.trans (hooperShearPow lam hlam k)
      let B₂ : GL (Fin 2) ℝ := S_k * B₁
      have hSk_mem : S_k ∈ hooperStaircaseAffineGroup lam hlam :=
        (hooperStaircaseAffineGroup lam hlam).zpow_mem
          (mapGL_parabolicHoriz_mem_hooperStaircaseAffineGroup hlam) k
      have hf₂ : IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
          (transportRegularHomeo lam hlam f₂) B₂ := by
        rw [htrans]; exact isAffineOneFormHomeomorph_trans hf₁ (isAffine_hooperShearPow hlam k)
      have hB₂_00 : B₂.val 0 0 = a₁ + (k : ℝ) * lam * c₁ := by
        change (S_k.val * B₁.val) 0 0 = _
        rw [mapGL_parabolicHoriz_zpow_val, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, a₁, c₁]
      have hB₂_10 : B₂.val 1 0 = c₁ := by
        change (S_k.val * B₁.val) 1 0 = _
        rw [mapGL_parabolicHoriz_zpow_val, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul,
          zero_add, c₁]
      have hslope₂ : |B₂.val 0 0 / B₂.val 1 0| ≤ lam / 2 := by
        have hlam_pos : 0 < lam := by linarith
        have hfl_le : (⌊a₁ / (lam * c₁) + 1 / 2⌋ : ℝ) ≤ a₁ / (lam * c₁) + 1 / 2 :=
          Int.floor_le _
        have hfl_gt : a₁ / (lam * c₁) + 1 / 2 - 1 <
            (⌊a₁ / (lam * c₁) + 1 / 2⌋ : ℝ) := by
          linarith [Int.lt_floor_add_one (a₁ / (lam * c₁) + 1 / 2)]
        have hdiv : B₂.val 0 0 / B₂.val 1 0 =
            (a₁ / (lam * c₁) - (⌊a₁ / (lam * c₁) + 1 / 2⌋ : ℝ)) * lam := by
          rw [hB₂_00, hB₂_10]
          have hk_cast : (k : ℝ) = -(⌊a₁ / (lam * c₁) + 1 / 2⌋ : ℝ) := by
            dsimp only [k]; push_cast; rfl
          set fl : ℝ := (⌊a₁ / (lam * c₁) + 1 / 2⌋ : ℝ)
          rw [hk_cast]
          have hc₁_ne : c₁ ≠ 0 := hc₁.ne'
          field_simp [hc₁_ne, hlam_pos.ne']; ring
        rw [hdiv, abs_mul, abs_of_pos hlam_pos]
        have habs_le :
            |a₁ / (lam * c₁) - (⌊a₁ / (lam * c₁) + 1 / 2⌋ : ℝ)| ≤ 1 / 2 := by
          rw [abs_le]; constructor <;> linarith
        nlinarith
      have hf₂_hSeam : ∀ q : InfiniteStaircaseRegular,
          hooperShearPow lam hlam k q ∈ staircaseHSeam ↔ q ∈ staircaseHSeam := fun q ↦ by
        constructor
        · intro hmem
          have h1 := hooperShearPow_fix_hSeam hlam (-k) hmem
          have hinv : hooperShearPow lam hlam (-k) (hooperShearPow lam hlam k q) = q := by
            have hinv_aff : ∀ (m : ℤ) (r : InfiniteStaircaseRegular),
                hooperShearPow lam hlam (-m) (hooperShearPow lam hlam m r) = r := by
              intro m
              have hnat_inv : ∀ (g : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular)
                  (n : ℕ) (r : InfiniteStaircaseRegular),
                  natPowHomeo g.symm n (natPowHomeo g n r) = r := by
                intro g n
                induction n with
                | zero => intro r; rfl
                | succ n ih =>
                  intro r
                  have hcomm : ∀ (d : ℕ) (x : InfiniteStaircaseRegular),
                      natPowHomeo g.symm (d + 1) (g x) = natPowHomeo g.symm d x := by
                    intro d
                    induction d with
                    | zero => intro x; exact g.symm_apply_apply x
                    | succ d ihd =>
                      intro x
                      change g.symm (natPowHomeo g.symm (d + 1) (g x)) =
                        g.symm (natPowHomeo g.symm d x)
                      rw [ihd]
                  change natPowHomeo g.symm (n + 1) (g (natPowHomeo g n r)) = r
                  rw [hcomm n (natPowHomeo g n r), ih r]
              cases m with
              | ofNat n =>
                cases n with
                | zero => intro r; rfl
                | succ n => exact hnat_inv (hooperShearHomeo lam hlam) (n + 1)
              | negSucc n =>
                intro r
                have hneg : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl
                rw [hneg]
                change natPowHomeo (hooperShearHomeo lam hlam) (n + 1)
                  (natPowHomeo (hooperShearHomeo lam hlam).symm (n + 1) r) = r
                have hsymm_symm : (hooperShearHomeo lam hlam).symm.symm =
                    hooperShearHomeo lam hlam := rfl
                exact hsymm_symm ▸ hnat_inv (hooperShearHomeo lam hlam).symm (n + 1) r
            exact hinv_aff k q
          rw [hinv] at h1
          exact h1 ▸ hmem
        · intro hq; rwa [hooperShearPow_fix_hSeam hlam k hq]
      have hN₂ : {t ∈ Set.Ico 0 (lambdaStepWidth lam 0) |
          f₂ (γ₀ t) ∈ staircaseHSeam}.ncard = N := by
        rw [← hN₁]; congr 1; ext t
        simp only [Set.mem_ofPred_eq, f₂, Homeomorph.trans_apply, hf₂_hSeam]
      have hgeo₂ : IsFlatGeodesic hlam ![B₂.val 0 0, B₂.val 1 0] (f₂ ∘ γ₀) := by
        have h := isFlatGeodesic_comp_affine hlam hf₂ hγ₀_geo
        have hvec : B₂.val.mulVec ![1, 0] = ![B₂.val 0 0, B₂.val 1 0] := by
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rwa [hvec] at h
      have hper₂ : ∀ t,
          (f₂ ∘ γ₀) (t + lambdaStepWidth lam 0) = (f₂ ∘ γ₀) t := fun t ↦ by
        simp only [Function.comp_apply, hγ₀_per]
      have hv_lt : {t ∈ Set.Ico 0 (lambdaStepWidth lam 0) |
          (f₂ ∘ γ₀) t ∈ staircaseVSeam}.ncard < N := by
        rw [← hN₂]
        exact vCross_lt_hCross_of_slope_le hlam (hB₂_10.symm ▸ hc₁) hW0
          hgeo₂ hper₂ hslope₂
      let R : GL (Fin 2) ℝ := hooperStaircaseRotGL lam hlam
      let f₃ : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular :=
        f₂.trans hooperRotHomeo
      let B₃ : GL (Fin 2) ℝ := R * B₂
      have hf₃ : IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
          (transportRegularHomeo lam hlam f₃) B₃ := by
        rw [htrans]; exact isAffineOneFormHomeomorph_trans hf₂ (isAffine_hooperRotHomeo hlam)
      have hN₃_lt : {t ∈ Set.Ico 0 (lambdaStepWidth lam 0) |
          f₃ (γ₀ t) ∈ staircaseHSeam}.ncard < N := by
        convert hv_lt using 2; ext t
        simp only [Set.mem_ofPred_eq, Function.comp_apply, f₃, Homeomorph.trans_apply,
          hooperRotHomeo_mem_hSeam_iff]
      obtain ⟨G', hG'_mem, hG'_zero⟩ := ih _ hN₃_lt B₃ f₃ hf₃ rfl
      refine ⟨G' * R * S_k * G₁, ?_, ?_⟩
      · exact (hooperStaircaseAffineGroup lam hlam).mul_mem
          ((hooperStaircaseAffineGroup lam hlam).mul_mem
            ((hooperStaircaseAffineGroup lam hlam).mul_mem hG'_mem
              (Subgroup.subset_closure (by simp [R]))) hSk_mem) hG₁_mem
      · simpa [B₃, B₂, B₁, mul_assoc] using hG'_zero
  obtain ⟨_, f, hf⟩ := (mem_oneFormPosAffineDerivSet_iff _ _).mp hA
  let e := LambdaStaircaseCarrier.homeoRegular lam hlam
  let fReg : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular :=
    e.symm.trans (f.trans e)
  have hf_eq : transportRegularHomeo lam hlam fReg = f := by
    ext x
    change e.symm (e (f (e.symm (e x)))) = f x
    exact (e.symm_apply_apply _).trans (congrArg f (e.symm_apply_apply _))
  exact hstep _ A fReg (hf_eq.symm ▸ hf) rfl

end PaperLib.Dynamics
