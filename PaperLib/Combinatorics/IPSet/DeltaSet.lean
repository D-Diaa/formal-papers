module

public import PaperLib.Combinatorics.IPSet.Basic
public import PaperLib.Dynamics.LatticeDensity.BanachDensity
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Positive Difference Sets, `Δ_r` and `Δ_r*` Families, Return Times, and Banach Density Differences

This module develops positive difference sets $\Delta^+(S)$ in `ℕ+`, the families of $\Delta_r$-sets
and $\Delta_r^*$-sets, the inclusion hierarchy $\Delta_r^* \subseteq \mathrm{IP}_r^* \subseteq
\mathrm{IP}^*$, and the two canonical dynamical and combinatorial sources of $\mathrm{IP}_r^*$-sets
in `(ℤ, +)` (Furstenberg 1981):

1. **Positive difference sets, $\Delta_r$-sets, and $\Delta_r^*$-sets (`Finset`, `Set`)**:
   `Finset.posDiffSet`, `Set.IsDeltaSet`, `Set.IsDeltaStar`, the `Finset ℕ` characterization
   `Set.isDeltaStar_iff_forall_finset_nat`, the inclusion `Set.IsIPrSet.isDeltaSet` for $r \ge 2$,
   and the dual hierarchy `Set.IsDeltaStar.isIPrStar` and `Set.IsDeltaStar.isIPStar` for all
   `r : ℕ`.
2. **Ergodic return-times sets (`MeasureTheory`)**: `MeasureTheory.returnTimes`, preservation of
   $\mu$ by integer group iterates `MeasurePreserving.zpow_measurableEquiv`, negation symmetry
   `MeasureTheory.neg_mem_returnTimes_iff`, and quantitative $\mathrm{IP}_r^*$ / $\mathrm{IP}^*$
   recurrence `MeasureTheory.isIPrStar_returnTimes` and `MeasureTheory.isIPStar_returnTimes` at
   order `⌊1 / μ.real A⌋₊ + 1`.
3. **One-dimensional upper Banach density and self-difference sets (`Int`)**:
   `Int.upperBanachDensity` specialized from `Dynamics.upperBanachDensityZN`, unit-interval bounds
   and separation witnesses, and `Int.isIPrStar_sub_self_of_upperBanachDensity_pos`,
   `Int.isIPStar_sub_self_of_upperBanachDensity_pos`, and
   `Int.isDeltaStar_sub_self_of_upperBanachDensity_pos` (together with the `r + 1` corollary
   `Int.isDeltaStar_add_two_sub_self_of_upperBanachDensity_pos`).

## Main declarations

- `Finset.posDiffSet`, `Finset.mem_posDiffSet_iff_lt_sub`, `Finset.posDiffSet_empty`,
  `Finset.posDiffSet_singleton`, `Finset.posDiffSet_mono`.
- `Set.IsDeltaSet`, `Set.IsDeltaStar`, `Set.isDeltaStar_iff_forall_finset_nat`,
  `Set.IsIPrSet.isDeltaSet`, `Set.IsDeltaStar.isIPrStar`, `Set.IsDeltaStar.isIPStar`.
- `MeasureTheory.returnTimes`, `MeasureTheory.MeasurePreserving.zpow_measurableEquiv`,
  `MeasureTheory.neg_mem_returnTimes_iff`, `MeasureTheory.isIPrStar_returnTimes`,
  `MeasureTheory.isIPStar_returnTimes`.
- `Int.upperBanachDensity`, `Int.isIPrStar_sub_self_of_upperBanachDensity_pos`,
  `Int.isIPStar_sub_self_of_upperBanachDensity_pos`,
  `Int.isDeltaStar_sub_self_of_upperBanachDensity_pos`,
  `Int.isDeltaStar_add_two_sub_self_of_upperBanachDensity_pos`.
-/

@[expose] public section

open scoped Finset Pointwise ENNReal

/-! ### 1. Positive difference sets in `ℕ+` -/

namespace Finset

/-- The positive difference set `Δ⁺(S)` of a finite set `S : Finset ℕ+`, consisting of all
`d : ℕ+` such that `t + d = s` for some `s, t ∈ S`. -/
def posDiffSet (S : Finset ℕ+) : Set ℕ+ :=
  {d : ℕ+ | ∃ s ∈ S, ∃ t ∈ S, t + d = s}

/-- Definitional equality for `Finset.posDiffSet`. -/
theorem posDiffSet_def (S : Finset ℕ+) :
    S.posDiffSet = {d : ℕ+ | ∃ s ∈ S, ∃ t ∈ S, t + d = s} := rfl

/-- Membership characterization for `Finset.posDiffSet`. -/
@[simp, grind =] theorem mem_posDiffSet_iff {S : Finset ℕ+} {d : ℕ+} :
    d ∈ S.posDiffSet ↔ ∃ s ∈ S, ∃ t ∈ S, t + d = s := Iff.rfl

/-- `d ∈ S.posDiffSet` if and only if `(d : ℕ) = (s : ℕ) - (t : ℕ)` for some `t < s` in `S`. -/
theorem mem_posDiffSet_iff_lt_sub {S : Finset ℕ+} {d : ℕ+} :
    d ∈ S.posDiffSet ↔ ∃ s ∈ S, ∃ t ∈ S, t < s ∧ (s : ℕ) - (t : ℕ) = (d : ℕ) := by
  rw [mem_posDiffSet_iff]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨t + d, hs, t, ht, PNat.lt_add_right t d, Nat.add_sub_cancel_left (t : ℕ) (d : ℕ)⟩
  · rintro ⟨s, hs, t, ht, hts, hsub⟩
    refine ⟨s, hs, t, ht, PNat.coe_inj.mp ?_⟩
    rw [PNat.add_coe]
    have hlt : (t : ℕ) < (s : ℕ) := hts
    omega

/-- The positive difference set of `∅` is empty. -/
@[simp] theorem posDiffSet_empty : (∅ : Finset ℕ+).posDiffSet = ∅ := by
  ext d
  simp

/-- The positive difference set of any singleton `{a}` is empty. -/
@[simp] theorem posDiffSet_singleton (a : ℕ+) : ({a} : Finset ℕ+).posDiffSet = ∅ := by
  ext d
  simp only [mem_posDiffSet_iff, Finset.mem_singleton, exists_eq_left, Set.mem_empty_iff_false,
    iff_false]
  exact ne_of_gt (PNat.lt_add_right a d)

/-- Inclusion monotonicity for `Finset.posDiffSet`. -/
theorem posDiffSet_mono {S T : Finset ℕ+} (hST : S ⊆ T) : S.posDiffSet ⊆ T.posDiffSet := by
  rintro d ⟨s, hs, t, ht, htd⟩
  exact ⟨s, hST hs, t, hST ht, htd⟩

end Finset

/-! ### 2. `Δ_r`-sets, `Δ_r*`-sets, and the `Δ_r* ⊆ IP_r* ⊆ IP*` hierarchy -/

namespace Set

/-- A subset `A : Set ℕ+` is a *`Δ_r`-set* if it contains the positive difference set of some
`r`-element subset `S : Finset ℕ+`. -/
def IsDeltaSet (r : ℕ) (A : Set ℕ+) : Prop :=
  ∃ S : Finset ℕ+, S.card = r ∧ S.posDiffSet ⊆ A

/-- Definitional equality for `Set.IsDeltaSet`. -/
theorem isDeltaSet_def (r : ℕ) (A : Set ℕ+) :
    A.IsDeltaSet r = (∃ S : Finset ℕ+, S.card = r ∧ S.posDiffSet ⊆ A) := rfl

/-- Unfolding equivalence for `Set.IsDeltaSet`. -/
@[simp, grind =] theorem isDeltaSet_iff {r : ℕ} {A : Set ℕ+} :
    A.IsDeltaSet r ↔ ∃ S : Finset ℕ+, S.card = r ∧ S.posDiffSet ⊆ A := Iff.rfl

/-- Supersets of `Δ_r`-sets are `Δ_r`-sets. -/
theorem IsDeltaSet.mono {r : ℕ} {A B : Set ℕ+} (hA : A.IsDeltaSet r) (hAB : A ⊆ B) :
    B.IsDeltaSet r := by
  obtain ⟨S, hcard, hsub⟩ := hA
  exact ⟨S, hcard, hsub.trans hAB⟩

/-- Antitonicity in `r`: if `r₁ ≤ r₂`, every `Δ_{r₂}`-set is a `Δ_{r₁}`-set. -/
theorem IsDeltaSet.anti_r {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {A : Set ℕ+} (hA : A.IsDeltaSet r₂) :
    A.IsDeltaSet r₁ := by
  obtain ⟨S, hcard, hsub⟩ := hA
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hcard ▸ hle)
  exact ⟨T, hTcard, (Finset.posDiffSet_mono hTS).trans hsub⟩

/-- A subset `A : Set ℕ+` is a *`Δ_r*`-set* if it intersects `S.posDiffSet` for every
`S : Finset ℕ+` of cardinality `r`. -/
def IsDeltaStar (r : ℕ) (A : Set ℕ+) : Prop :=
  ∀ S : Finset ℕ+, S.card = r → (A ∩ S.posDiffSet).Nonempty

/-- Definitional equality for `Set.IsDeltaStar`. -/
theorem isDeltaStar_def (r : ℕ) (A : Set ℕ+) :
    A.IsDeltaStar r = (∀ S : Finset ℕ+, S.card = r → (A ∩ S.posDiffSet).Nonempty) := rfl

/-- Unfolding equivalence for `Set.IsDeltaStar`. -/
@[simp, grind =] theorem isDeltaStar_iff {r : ℕ} {A : Set ℕ+} :
    A.IsDeltaStar r ↔ ∀ S : Finset ℕ+, S.card = r → (A ∩ S.posDiffSet).Nonempty := Iff.rfl

/-- No subset of `ℕ+` is a `Δ_0*`-set. -/
theorem not_isDeltaStar_zero (A : Set ℕ+) : ¬ A.IsDeltaStar 0 := by
  intro h
  obtain ⟨d, _, hd⟩ := h ∅ Finset.card_empty
  rw [Finset.posDiffSet_empty] at hd
  exact Set.notMem_empty d hd

/-- No subset of `ℕ+` is a `Δ_1*`-set. -/
theorem not_isDeltaStar_one (A : Set ℕ+) : ¬ A.IsDeltaStar 1 := by
  intro h
  obtain ⟨d, _, hd⟩ := h {1} (Finset.card_singleton 1)
  rw [Finset.posDiffSet_singleton] at hd
  exact Set.notMem_empty d hd

/-- Supersets of `Δ_r*`-sets are `Δ_r*`-sets. -/
theorem IsDeltaStar.mono {r : ℕ} {A B : Set ℕ+} (hA : A.IsDeltaStar r) (hAB : A ⊆ B) :
    B.IsDeltaStar r :=
  fun S hS ↦ (hA S hS).mono (Set.inter_subset_inter_left _ hAB)

/-- Monotonicity in `r`: if `r₁ ≤ r₂`, every `Δ_{r₁}*`-set is a `Δ_{r₂}*`-set. -/
theorem IsDeltaStar.mono_r {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {A : Set ℕ+} (hA : A.IsDeltaStar r₁) :
    A.IsDeltaStar r₂ := by
  intro S hS
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hS ▸ hle)
  exact (hA T hTcard).mono (Set.inter_subset_inter_right A (Finset.posDiffSet_mono hTS))

/-- Characterization of `Set.IsDeltaStar r` via arbitrary `r`-element subsets of `ℕ`. -/
theorem isDeltaStar_iff_forall_finset_nat {r : ℕ} {A : Set ℕ+} :
    A.IsDeltaStar r ↔
      ∀ S : Finset ℕ, S.card = r → ∃ s ∈ S, ∃ t ∈ S, t < s ∧ ∃ d ∈ A, s - t = (d : ℕ) := by
  rw [isDeltaStar_iff]
  constructor
  · intro hA S hS
    let emb : ℕ ↪ ℕ+ := ⟨Nat.succPNat, Nat.succPNat_injective⟩
    obtain ⟨d, hdA, hdDiff⟩ := hA (S.map emb) (by simp [hS])
    rw [Finset.mem_posDiffSet_iff_lt_sub] at hdDiff
    obtain ⟨sp, hsp, tp, htp, hlt, hsub⟩ := hdDiff
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hsp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp htp
    have hts : t < s := Nat.succPNat_lt_succPNat.mp hlt
    refine ⟨s, hs, t, ht, hts, d, hdA, ?_⟩
    change (s + 1) - (t + 1) = (d : ℕ) at hsub
    omega
  · intro h S hS
    let emb : ℕ+ ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    obtain ⟨sn, hsn, tn, htn, hlt, d, hdA, hsub⟩ := h (S.map emb) (by simp [hS])
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hsn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp htn
    exact ⟨d, hdA, Finset.mem_posDiffSet_iff_lt_sub.mpr ⟨s, hs, t, ht, hlt, hsub⟩⟩

/-- For every `r ≥ 2`, every `IP_r`-set in `ℕ+` is a `Δ_r`-set. -/
theorem IsIPrSet.isDeltaSet {r : ℕ} (hr : 2 ≤ r) {A : Set ℕ+} (hA : A.IsIPrSet r) :
    A.IsDeltaSet r := by
  classical
  obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' + 2 := ⟨r - 2, by omega⟩
  rw [isIPrSet_iff] at hA
  obtain ⟨x, hx⟩ := hA
  let prefNat : Fin (r' + 2) → ℕ :=
    fun k ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin (r' + 2) ↦ i ≤ k), (x i : ℕ)
  have hpref_pos : ∀ k : Fin (r' + 2), 0 < prefNat k := fun k ↦ by
    have hk : k ∈ Finset.univ.filter (fun i : Fin (r' + 2) ↦ i ≤ k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
    exact lt_of_lt_of_le (x k).2
      (Finset.single_le_sum (f := fun i : Fin (r' + 2) ↦ (x i : ℕ)) (fun _ _ ↦ Nat.zero_le _) hk)
  let p : Fin (r' + 2) → ℕ+ := fun k ↦ ⟨prefNat k, hpref_pos k⟩
  have hp_strict : StrictMono p := by
    intro k₁ k₂ hk
    change prefNat k₁ < prefNat k₂
    let F₁ := Finset.univ.filter (fun i : Fin (r' + 2) ↦ i ≤ k₁)
    let H := Finset.univ.filter (fun i : Fin (r' + 2) ↦ k₁ < i ∧ i ≤ k₂)
    have hdisj : Disjoint F₁ H := by
      rw [Finset.disjoint_left]
      intro i hi₁ hiH
      simp only [F₁, H, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hiH
      exact not_lt_of_ge hi₁ hiH.1
    have hunion : F₁ ∪ H = Finset.univ.filter (fun i : Fin (r' + 2) ↦ i ≤ k₂) := by
      ext i
      simp only [F₁, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ le_trans h1 hk.le) And.right,
        fun h2 ↦ (le_or_gt i k₁).imp_right fun hgt ↦ ⟨hgt, h2⟩⟩
    have hk₂_mem : k₂ ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ k₂, hk, le_rfl⟩
    have hH_pos : 0 < ∑ i ∈ H, (x i : ℕ) :=
      lt_of_lt_of_le (x k₂).2
        (Finset.single_le_sum (f := fun i : Fin (r' + 2) ↦ (x i : ℕ))
          (fun _ _ ↦ Nat.zero_le _) hk₂_mem)
    change ∑ i ∈ F₁, (x i : ℕ) <
      ∑ i ∈ Finset.univ.filter (fun i : Fin (r' + 2) ↦ i ≤ k₂), (x i : ℕ)
    rw [← hunion, Finset.sum_union hdisj]
    omega
  let S : Finset ℕ+ := Finset.univ.image p
  refine ⟨S, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hp_strict.injective, Finset.card_fin]
  · intro d hd
    rw [Finset.mem_posDiffSet_iff_lt_sub] at hd
    obtain ⟨s, hs, t, ht, hlt, hsub⟩ := hd
    obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp ht
    have hk : k₁ < k₂ := hp_strict.lt_iff_lt.mp hlt
    let H : Finset (Fin (r' + 2)) :=
      Finset.univ.filter (fun i : Fin (r' + 2) ↦ k₁ < i ∧ i ≤ k₂)
    have hH_ne : H.Nonempty := ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ k₂, hk, le_rfl⟩⟩
    have hsplit : prefNat k₁ + ∑ i ∈ H, (x i : ℕ) = prefNat k₂ := by
      let F₁ := Finset.univ.filter (fun i : Fin (r' + 2) ↦ i ≤ k₁)
      have hdisj : Disjoint F₁ H := by
        rw [Finset.disjoint_left]
        intro i hi₁ hiH
        simp only [F₁, H, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hiH
        exact not_lt_of_ge hi₁ hiH.1
      have hunion : F₁ ∪ H = Finset.univ.filter (fun i : Fin (r' + 2) ↦ i ≤ k₂) := by
        ext i
        simp only [F₁, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ le_trans h1 hk.le) And.right,
          fun h2 ↦ (le_or_gt i k₁).imp_right fun hgt ↦ ⟨hgt, h2⟩⟩
      dsimp only [prefNat]
      rw [← hunion, Finset.sum_union hdisj]
    have hsum_d : ∑ i ∈ H, (x i : ℕ) = (d : ℕ) := by
      change prefNat k₂ - prefNat k₁ = (d : ℕ) at hsub
      omega
    exact hx d (Hindman.fsFin_pnat_iff_exists_finsetSum.mpr ⟨H, hH_ne, hsum_d⟩)

/-- For every `r : ℕ`, every `Δ_r*`-set in `ℕ+` is an `IP_r*`-set in `ℕ+`. -/
theorem IsDeltaStar.isIPrStar {r : ℕ} {A : Set ℕ+} (hA : A.IsDeltaStar r) : A.IsIPrStar r := by
  rcases r with _ | _ | r'
  · exact False.elim (not_isDeltaStar_zero A hA)
  · exact False.elim (not_isDeltaStar_one A hA)
  · rw [isIPrStar_iff]
    intro B hB
    obtain ⟨S, hcard, hsub⟩ := hB.isDeltaSet (by omega)
    exact (hA S hcard).mono (Set.inter_subset_inter_right A hsub)

/-- Every `Δ_r*`-set in `ℕ+` is an `IP*`-set in `ℕ+`. -/
theorem IsDeltaStar.isIPStar {r : ℕ} {A : Set ℕ+} (hA : A.IsDeltaStar r) : A.IsIPStar :=
  hA.isIPrStar.isIPStar

end Set

/-! ### 3. Ergodic return-times sets -/

namespace MeasureTheory

section ReturnTimes

variable {X : Type*} [MeasurableSpace X]

private def iterMeasurableEquiv (e : X ≃ᵐ X) : ℕ → (X ≃ᵐ X)
  | 0 => MeasurableEquiv.refl X
  | k + 1 => (iterMeasurableEquiv e k).trans e

private lemma coe_iterMeasurableEquiv (e : X ≃ᵐ X) (k : ℕ) :
    ((iterMeasurableEquiv e k : X ≃ᵐ X) : X → X) = ((e.toEquiv ^ k : Equiv.Perm X) : X → X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x
    change e (iterMeasurableEquiv e k x) = (e.toEquiv ^ (k + 1) : Equiv.Perm X) x
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
    rfl

private def zpowMeasurableEquiv (T : X ≃ᵐ X) : ℤ → (X ≃ᵐ X)
  | Int.ofNat k => iterMeasurableEquiv T k
  | Int.negSucc k => iterMeasurableEquiv T.symm (k + 1)

private lemma coe_zpowMeasurableEquiv (T : X ≃ᵐ X) (n : ℤ) :
    ((zpowMeasurableEquiv T n : X ≃ᵐ X) : X → X) = (T.toEquiv ^ n : Equiv.Perm X) := by
  cases n with
  | ofNat k => exact coe_iterMeasurableEquiv T k
  | negSucc k => exact coe_iterMeasurableEquiv T.symm (k + 1)

/-- The return-times set `{n : ℤ | μ (A ∩ (T.toEquiv ^ n) ⁻¹' A) ≠ 0}` of a set `A` under a
measurable equivalence `T : X ≃ᵐ X`. -/
def returnTimes (T : X ≃ᵐ X) (μ : Measure X) (A : Set X) : Set ℤ :=
  {n : ℤ | μ (A ∩ (T.toEquiv ^ n) ⁻¹' A) ≠ 0}

/-- Definitional equality for `MeasureTheory.returnTimes`. -/
theorem returnTimes_def (T : X ≃ᵐ X) (μ : Measure X) (A : Set X) :
    returnTimes T μ A = {n : ℤ | μ (A ∩ (T.toEquiv ^ n) ⁻¹' A) ≠ 0} := rfl

/-- Membership characterization for `MeasureTheory.returnTimes`. -/
@[simp, grind =] theorem mem_returnTimes_iff {T : X ≃ᵐ X} {μ : Measure X} {A : Set X} {n : ℤ} :
    n ∈ returnTimes T μ A ↔ μ (A ∩ (T.toEquiv ^ n) ⁻¹' A) ≠ 0 := Iff.rfl

/-- If `μ A ≠ 0`, then `0` belongs to `MeasureTheory.returnTimes T μ A`. -/
theorem zero_mem_returnTimes (T : X ≃ᵐ X) {μ : Measure X} {A : Set X} (hμA : μ A ≠ 0) :
    (0 : ℤ) ∈ returnTimes T μ A := by
  simpa [returnTimes_def] using hμA

/-- If `μ A ≠ 0`, then `MeasureTheory.returnTimes T μ A` is nonempty. -/
theorem nonempty_returnTimes (T : X ≃ᵐ X) {μ : Measure X} {A : Set X} (hμA : μ A ≠ 0) :
    (returnTimes T μ A).Nonempty :=
  ⟨0, zero_mem_returnTimes T hμA⟩

/-- Every integer group iterate `T.toEquiv ^ n` of a measure-preserving measurable equivalence
`T : X ≃ᵐ X` preserves `μ`. -/
theorem MeasurePreserving.zpow_measurableEquiv {μ : Measure X} {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) (n : ℤ) : MeasurePreserving (T.toEquiv ^ n) μ μ := by
  cases n with
  | ofNat k =>
    change MeasurePreserving ((T.toEquiv ^ k : Equiv.Perm X) : X → X) μ μ
    rw [Equiv.Perm.coe_pow]
    exact hT.iterate k
  | negSucc k =>
    change MeasurePreserving (((T.toEquiv⁻¹) ^ (k + 1) : Equiv.Perm X) : X → X) μ μ
    rw [Equiv.Perm.coe_pow]
    exact (hT.symm T).iterate (k + 1)

private lemma measure_preimage_zpow {μ : Measure X} {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) (n : ℤ) (S : Set X) :
    μ ((T.toEquiv ^ n) ⁻¹' S) = μ S := by
  have hmp : MeasurePreserving (zpowMeasurableEquiv T n) μ μ := by
    rw [coe_zpowMeasurableEquiv]
    exact hT.zpow_measurableEquiv n
  rw [← coe_zpowMeasurableEquiv]
  exact hmp.measure_preimage_equiv S

/-- Symmetry of `MeasureTheory.returnTimes` under negation when `T` preserves `μ`. -/
theorem neg_mem_returnTimes_iff {μ : Measure X} {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {A : Set X} {n : ℤ} :
    -n ∈ returnTimes T μ A ↔ n ∈ returnTimes T μ A := by
  simp only [mem_returnTimes_iff]
  have heq : μ (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A) = μ (A ∩ (T.toEquiv ^ n) ⁻¹' A) := by
    rw [← measure_preimage_zpow hT n (A ∩ (T.toEquiv ^ (-n)) ⁻¹' A), Set.preimage_inter]
    have hpre : (T.toEquiv ^ n) ⁻¹' ((T.toEquiv ^ (-n)) ⁻¹' A) = A := by
      ext x
      simp only [Set.mem_preimage, ← Equiv.Perm.mul_apply, zpow_neg, inv_mul_cancel,
        Equiv.Perm.one_apply]
    rw [hpre, Set.inter_comm]
  rw [heq]

/-- For a probability-preserving measurable equivalence `T` and measurable set `A` with
`μ A ≠ 0`, the return-times set `returnTimes T μ A` is an `IP_r*`-set in `(ℤ, +)` at order
`r = ⌊1 / μ.real A⌋₊ + 1`. -/
theorem isIPrStar_returnTimes {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    (returnTimes T μ A).IsIPrStar (⌊1 / μ.real A⌋₊ + 1) := by
  classical
  let r : ℕ := ⌊1 / μ.real A⌋₊ + 1
  have hα_pos : 0 < μ.real A := ENNReal.toReal_pos hμA (measure_ne_top μ A)
  have hr_gt : 1 < ((r + 1 : ℕ) : ℝ) * μ.real A := by
    have hfl : 1 / μ.real A < (r : ℝ) := by
      dsimp only [r]; push_cast; exact Nat.lt_floor_add_one (1 / μ.real A)
    have hmul : 1 < (r : ℝ) * μ.real A := (div_lt_iff₀ hα_pos).mp hfl
    have hle : (r : ℝ) * μ.real A ≤ ((r + 1 : ℕ) : ℝ) * μ.real A := by
      refine mul_le_mul_of_nonneg_right ?_ hα_pos.le
      exact_mod_cast Nat.le_succ r
    exact lt_of_lt_of_le hmul hle
  rw [Set.isIPrStar_iff]
  intro B hB
  rw [Set.isIPrSet_iff] at hB
  obtain ⟨x, hx⟩ := hB
  let p : Fin (r + 1) → ℤ :=
    fun j ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 < j.1), x i
  let F : Fin (r + 1) → Set X := fun j ↦ (T.toEquiv ^ (p j)) ⁻¹' A
  have hF_meas : ∀ j : Fin (r + 1), MeasurableSet (F j) := fun j ↦ by
    dsimp only [F]
    rw [← coe_zpowMeasurableEquiv]
    exact hA.preimage (zpowMeasurableEquiv T (p j)).measurable
  have hF_mu : ∀ j : Fin (r + 1), μ (F j) = μ A :=
    fun j ↦ measure_preimage_zpow hT (p j) A
  have hnot_disj : ¬ (↑(Finset.univ : Finset (Fin (r + 1))) : Set (Fin (r + 1))).Pairwise
      (Function.onFun (AEDisjoint μ) F) := by
    intro hpair
    have hle_univ : ∑ j ∈ (Finset.univ : Finset (Fin (r + 1))), μ (F j) ≤ μ Set.univ :=
      sum_measure_le_measure_univ (fun j _ ↦ (hF_meas j).nullMeasurableSet) hpair
    have hsum_top : ∀ j ∈ (Finset.univ : Finset (Fin (r + 1))), μ (F j) ≠ ⊤ :=
      fun j _ ↦ measure_ne_top μ (F j)
    have hreal_le :
        (∑ j ∈ (Finset.univ : Finset (Fin (r + 1))), μ (F j)).toReal ≤ (μ Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ Set.univ) hle_univ
    rw [ENNReal.toReal_sum hsum_top, measure_univ, ENNReal.toReal_one] at hreal_le
    have hsum_eq :
        (∑ j ∈ (Finset.univ : Finset (Fin (r + 1))), (μ (F j)).toReal) =
          ((r + 1 : ℕ) : ℝ) * μ.real A := by
      have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin (r + 1))), (μ (F j)).toReal = μ.real A :=
        fun j _ ↦ by rw [hF_mu j]; rfl
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum_eq] at hreal_le
    exact not_lt_of_ge hreal_le hr_gt
  rw [Set.Pairwise] at hnot_disj
  push Not at hnot_disj
  obtain ⟨j₁', _, j₂', _, hne, hnot_ae⟩ := hnot_disj
  have hex : ∃ j₁ j₂ : Fin (r + 1), j₁ < j₂ ∧ μ (F j₁ ∩ F j₂) ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨j₁', j₂', hlt, hnot_ae⟩
    · exact ⟨j₂', j₁', hlt, by rw [Set.inter_comm]; exact hnot_ae⟩
  obtain ⟨j₁, j₂, hj, hinter_ne⟩ := hex
  let H : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ j₁.1 ≤ i.1 ∧ i.1 < j₂.1
  have hH_ne : H.Nonempty := by
    have hj₁_lt : j₁.1 < r := lt_of_lt_of_le hj (Nat.lt_succ_iff.mp j₂.2)
    exact ⟨⟨j₁.1, hj₁_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hj⟩⟩
  have hp_diff : p j₂ - p j₁ = ∑ i ∈ H, x i := by
    let F₁ := Finset.univ.filter (fun i : Fin r ↦ i.1 < j₁.1)
    let F₂ := Finset.univ.filter (fun i : Fin r ↦ i.1 < j₂.1)
    have hdisj : Disjoint F₁ H := by
      rw [Finset.disjoint_left]
      intro i hi₁ hiH
      simp only [F₁, H, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hiH
      omega
    have hunion : F₁ ∪ H = F₂ := by
      ext i
      simp only [F₁, F₂, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have : j₁.1 < j₂.1 := hj
      omega
    change ∑ i ∈ F₂, x i - ∑ i ∈ F₁, x i = ∑ i ∈ H, x i
    rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  have hn_B : p j₂ - p j₁ ∈ B :=
    hx _ (Hindman.fsFin_iff_exists_finsetSum.mpr ⟨H, hH_ne, hp_diff.symm⟩)
  have hn_ret : p j₂ - p j₁ ∈ returnTimes T μ A := by
    rw [mem_returnTimes_iff, ← measure_preimage_zpow hT (p j₁)
      (A ∩ (T.toEquiv ^ (p j₂ - p j₁)) ⁻¹' A)]
    have hset : (T.toEquiv ^ (p j₁)) ⁻¹' (A ∩ (T.toEquiv ^ (p j₂ - p j₁)) ⁻¹' A) =
        F j₁ ∩ F j₂ := by
      ext y
      simp only [F, Set.mem_preimage, Set.mem_inter_iff, ← Equiv.Perm.mul_apply, ← zpow_add,
        sub_add_cancel]
    rw [hset]
    exact hinter_ne
  exact ⟨p j₂ - p j₁, hn_ret, hn_B⟩

/-- For a probability-preserving measurable equivalence `T` and measurable set `A` with
`μ A ≠ 0`, `returnTimes T μ A` is an `IP*`-set in `(ℤ, +)`. -/
theorem isIPStar_returnTimes {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    (returnTimes T μ A).IsIPStar :=
  (isIPrStar_returnTimes hT hA hμA).isIPStar

end ReturnTimes

end MeasureTheory

/-! ### 4. One-dimensional upper Banach density on `ℤ` and `(E - E)` -/

namespace Int

/-- One-dimensional upper Banach density $d^*(E) \in [0, 1]$ of a subset $E \subseteq \mathbb{Z}$,
defined as the `N = 1` specialization of `Dynamics.upperBanachDensityZN`. -/
noncomputable def upperBanachDensity (E : Set ℤ) : ℝ :=
  Dynamics.upperBanachDensityZN (Dynamics.piSet 1 E)

/-- Definitional equality for `Int.upperBanachDensity`. -/
theorem upperBanachDensity_def (E : Set ℤ) :
    Int.upperBanachDensity E = Dynamics.upperBanachDensityZN (Dynamics.piSet 1 E) := rfl

/-- `Int.upperBanachDensity E` is nonnegative for every `E : Set ℤ`. -/
theorem upperBanachDensity_nonneg (E : Set ℤ) : 0 ≤ Int.upperBanachDensity E :=
  Dynamics.upperBanachDensityZN_nonneg (Dynamics.piSet 1 E)

/-- `Int.upperBanachDensity E` is at most `1` for every `E : Set ℤ`. -/
theorem upperBanachDensity_le_one (E : Set ℤ) : Int.upperBanachDensity E ≤ 1 :=
  Dynamics.upperBanachDensityZN_le_one (Dynamics.piSet 1 E)

/-- Monotonicity of `Int.upperBanachDensity` under set inclusion. -/
theorem upperBanachDensity_mono {E₁ E₂ : Set ℤ} (h : E₁ ⊆ E₂) :
    Int.upperBanachDensity E₁ ≤ Int.upperBanachDensity E₂ :=
  Dynamics.upperBanachDensityZN_mono fun _ hx ↦
    Dynamics.mem_piSet_iff.mpr fun i ↦ h (Dynamics.mem_piSet_iff.mp hx i)

/-- The empty subset of `ℤ` has upper Banach density `0`. -/
@[simp] theorem upperBanachDensity_empty : Int.upperBanachDensity (∅ : Set ℤ) = 0 := by
  rw [upperBanachDensity_def]
  have hempty : Dynamics.piSet 1 (∅ : Set ℤ) = ∅ := by
    ext x
    simp only [Dynamics.mem_piSet_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨0, id⟩
  rw [hempty, Dynamics.upperBanachDensityZN_empty]

/-- The full integer lattice `Set.univ : Set ℤ` has upper Banach density `1`. -/
@[simp] theorem upperBanachDensity_univ : Int.upperBanachDensity (Set.univ : Set ℤ) = 1 := by
  rw [upperBanachDensity_def]
  have huniv : Dynamics.piSet 1 (Set.univ : Set ℤ) = Set.univ := by
    ext x
    simp [Dynamics.mem_piSet_iff]
  rw [huniv, Dynamics.upperBanachDensityZN_univ]

/-- Every subset of `ℤ` with positive upper Banach density is nonempty. -/
theorem nonempty_of_upperBanachDensity_pos {E : Set ℤ} (hE : 0 < Int.upperBanachDensity E) :
    E.Nonempty := by
  obtain ⟨x, hx⟩ := Dynamics.nonempty_of_upperBanachDensityZN_pos hE
  exact ⟨x 0, Dynamics.mem_piSet_iff.mp hx 0⟩

/-- The set of even integers `{z : ℤ | Even z}` has strictly positive upper Banach density. -/
theorem upperBanachDensity_even_pos : 0 < Int.upperBanachDensity {z : ℤ | Even z} := by
  rw [upperBanachDensity_def, ← Dynamics.evenCoordSet_def 1]
  exact Dynamics.upperBanachDensityZN_evenCoordSet_pos 1

private lemma neg_mem_sub_self {E : Set ℤ} {z : ℤ} (hz : z ∈ E - E) : -z ∈ E - E := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hz
  exact Set.mem_sub.mpr ⟨b, hb, a, ha, by abel⟩

private lemma exists_sub_mem_sub_self_of_upperBanachDensity_pos {E : Set ℤ}
    (hE : 0 < Int.upperBanachDensity E) {T : Finset ℤ}
    (hT : ⌊1 / Int.upperBanachDensity E⌋₊ + 1 ≤ T.card) :
    ∃ s ∈ T, ∃ t ∈ T, s ≠ t ∧ s - t ∈ E - E := by
  classical
  let d : ℝ := Int.upperBanachDensity E
  have hd_pos : 0 < d := hE
  have hT_pos : 0 < T.card := lt_of_lt_of_le (Nat.succ_pos _) hT
  have hT_real_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT_pos
  have hinv_lt : 1 / (T.card : ℝ) < d := by
    have hfl : 1 / d < ((⌊1 / d⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (1 / d)
    have hle : ((⌊1 / d⌋₊ + 1 : ℕ) : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hT
    have hlt : 1 / d < (T.card : ℝ) := lt_of_lt_of_le hfl hle
    have hmul : 1 < (T.card : ℝ) * d := (div_lt_iff₀ hd_pos).mp hlt
    exact (div_lt_iff₀ hT_real_pos).mpr (by rw [mul_comm]; exact hmul)
  have hsup := hinv_lt
  rw [show d = Dynamics.upperBanachDensityZN (Dynamics.piSet 1 E) from rfl,
    Dynamics.upperBanachDensityZN_def] at hsup
  obtain ⟨α, ⟨a, rfl⟩, hα_gt⟩ :=
    exists_lt_of_lt_csSup (Dynamics.nonempty_seqUpperDensity_range (Dynamics.piSet 1 E)) hsup
  let β : ℝ := (1 / (T.card : ℝ) + Dynamics.seqUpperDensity (Dynamics.piSet 1 E) a) / 2
  have hβ_lt : β < Dynamics.seqUpperDensity (Dynamics.piSet 1 E) a := by
    dsimp only [β]; linarith
  have hTβ_gt : 1 < (T.card : ℝ) * β := by
    have h1 : 1 < (T.card : ℝ) * Dynamics.seqUpperDensity (Dynamics.piSet 1 E) a := by
      have := (div_lt_iff₀ hT_real_pos).mp hα_gt
      linarith
    have h2 : (T.card : ℝ) * β = (1 + (T.card : ℝ) *
        Dynamics.seqUpperDensity (Dynamics.piSet 1 E) a) / 2 := by
      dsimp only [β]
      rw [mul_div_assoc', mul_add, mul_one_div_cancel hT_real_pos.ne']
    linarith
  let ε : ℝ := (T.card : ℝ) * β - 1
  have hε_pos : 0 < ε := sub_pos.mpr hTβ_gt
  let M : ℕ := T.sup Int.natAbs
  let N₀ : ℕ := ⌊2 * (M : ℝ) / ε⌋₊ + 1
  rw [Dynamics.seqUpperDensity_def] at hβ_lt
  have hfreq :=
    Filter.frequently_lt_of_lt_limsup (Dynamics.isCoboundedUnder_cubeDensity _ a) hβ_lt
  obtain ⟨n, hn_ge, hn_dens⟩ := Filter.frequently_atTop.mp hfreq N₀
  let c : ℤ := a n 0
  let An : Finset ℤ := (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter fun z ↦ z + c ∈ E
  have hcard_eq : ((Dynamics.cubeWindow 1 n).filter
      (fun x ↦ x + a n ∈ Dynamics.piSet 1 E)).card = An.card := by
    refine Finset.card_bij (fun x _ ↦ x 0) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Dynamics.mem_cubeWindow_iff, Dynamics.mem_piSet_iff] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hx.1 0), hx.2 0⟩
    · intro x₁ _ x₂ _ h0
      funext i; rw [Fin.eq_zero i]; exact h0
    · intro z hz
      rw [Finset.mem_filter, Finset.mem_Icc] at hz
      refine ⟨fun _ ↦ z, Finset.mem_filter.mpr ⟨Dynamics.mem_cubeWindow_iff.mpr fun _ ↦ hz.1,
        Dynamics.mem_piSet_iff.mpr fun i ↦ ?_⟩, rfl⟩
      rw [Pi.add_apply, Fin.eq_zero i]
      exact hz.2
  rw [Dynamics.cubeDensity_def, hcard_eq, Dynamics.card_cubeWindow, pow_one] at hn_dens
  have hwin_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have hAn_gt : β * ((2 * n + 1 : ℕ) : ℝ) < (An.card : ℝ) :=
    (lt_div_iff₀ hwin_pos).mp hn_dens
  have hN₀_gt : 2 * (M : ℝ) / ε < (N₀ : ℝ) := by
    dsimp only [N₀]; push_cast; exact Nat.lt_floor_add_one _
  have hn_eps : 2 * (M : ℝ) < ε * ((2 * n + 1 : ℕ) : ℝ) := by
    have hle_n : (N₀ : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ 2 * n + 1)
    have hlt_n : 2 * (M : ℝ) / ε < ((2 * n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hN₀_gt hle_n
    have hmul := (div_lt_iff₀ hε_pos).mp hlt_n
    linarith
  have hcard_big_real : ((2 * (n + M) + 1 : ℕ) : ℝ) < ((T.card * An.card : ℕ) : ℝ) := by
    have h1 : (T.card : ℝ) * (β * ((2 * n + 1 : ℕ) : ℝ)) < (T.card : ℝ) * (An.card : ℝ) :=
      mul_lt_mul_of_pos_left hAn_gt hT_real_pos
    have h2 : (T.card : ℝ) * (β * ((2 * n + 1 : ℕ) : ℝ)) =
        ((2 * n + 1 : ℕ) : ℝ) + ε * ((2 * n + 1 : ℕ) : ℝ) := by
      dsimp only [ε]; ring
    have h3 : ((2 * (n + M) + 1 : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) + 2 * (M : ℝ) := by
      push_cast; ring
    have h4 : ((T.card * An.card : ℕ) : ℝ) = (T.card : ℝ) * (An.card : ℝ) := by push_cast; rfl
    linarith
  have hcard_big : 2 * (n + M) + 1 < T.card * An.card := Nat.cast_lt.mp hcard_big_real
  let Wbig : Finset ℤ := Finset.Icc (-((n + M : ℕ) : ℤ)) ((n + M : ℕ) : ℤ)
  have hWbig_card : Wbig.card = 2 * (n + M) + 1 := by
    rw [Int.card_Icc]; omega
  let B : ℤ → Finset ℤ := fun t ↦ An.image (fun z ↦ z + t)
  have hB_sub : ∀ t ∈ T, B t ⊆ Wbig := by
    intro t ht y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hzIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
    have htM : t.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) ht
    rw [Finset.mem_Icc]
    omega
  have hB_card : ∀ t : ℤ, (B t).card = An.card :=
    fun t ↦ Finset.card_image_of_injective An (add_left_injective t)
  have hnot_disj : ¬ (T : Set ℤ).PairwiseDisjoint B := by
    intro hdisj
    have hbi_sub : T.biUnion B ⊆ Wbig := Finset.biUnion_subset.mpr hB_sub
    have hbi_le : (T.biUnion B).card ≤ Wbig.card := Finset.card_le_card hbi_sub
    rw [Finset.card_biUnion hdisj, hWbig_card] at hbi_le
    have hsum_eq : ∑ t ∈ T, (B t).card = T.card * An.card := by
      simp [hB_card]
    rw [hsum_eq] at hbi_le
    omega
  rw [Set.PairwiseDisjoint, Set.Pairwise] at hnot_disj
  push Not at hnot_disj
  obtain ⟨s, hsT, t, htT, hne, hndisj⟩ := hnot_disj
  change ¬ Disjoint (B s) (B t) at hndisj
  rw [Finset.not_disjoint_iff] at hndisj
  obtain ⟨y, hys, hyt⟩ := hndisj
  obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hys
  obtain ⟨z₂, hz₂, heq⟩ := Finset.mem_image.mp hyt
  have hz₁E : z₁ + c ∈ E := (Finset.mem_filter.mp hz₁).2
  have hz₂E : z₂ + c ∈ E := (Finset.mem_filter.mp hz₂).2
  refine ⟨s, hsT, t, htT, hne, Set.mem_sub.mpr ⟨z₂ + c, hz₂E, z₁ + c, hz₁E, ?_⟩⟩
  linarith

/-- If `E : Set ℤ` has positive upper Banach density, then `E - E` is an `IP_r*`-set in `(ℤ, +)`
for `r = ⌊1 / Int.upperBanachDensity E⌋₊ + 1`. -/
theorem isIPrStar_sub_self_of_upperBanachDensity_pos {E : Set ℤ}
    (hE : 0 < Int.upperBanachDensity E) :
    (E - E).IsIPrStar (⌊1 / Int.upperBanachDensity E⌋₊ + 1) := by
  classical
  let r : ℕ := ⌊1 / Int.upperBanachDensity E⌋₊ + 1
  rw [Set.isIPrStar_iff]
  intro B hB
  rw [Set.isIPrSet_iff] at hB
  obtain ⟨x, hx⟩ := hB
  let p : Fin (r + 1) → ℤ :=
    fun j ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 < j.1), x i
  have hp_mem_B : ∀ {j₁ j₂ : Fin (r + 1)}, j₁ < j₂ → p j₂ - p j₁ ∈ B := by
    intro j₁ j₂ hj
    let H : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ j₁.1 ≤ i.1 ∧ i.1 < j₂.1
    have hH_ne : H.Nonempty := by
      have hj₁_lt : j₁.1 < r := lt_of_lt_of_le hj (Nat.lt_succ_iff.mp j₂.2)
      exact ⟨⟨j₁.1, hj₁_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hj⟩⟩
    have hp_diff : ∑ i ∈ H, x i = p j₂ - p j₁ := by
      let F₁ := Finset.univ.filter (fun i : Fin r ↦ i.1 < j₁.1)
      let F₂ := Finset.univ.filter (fun i : Fin r ↦ i.1 < j₂.1)
      have hdisj : Disjoint F₁ H := by
        rw [Finset.disjoint_left]
        intro i hi₁ hiH
        simp only [F₁, H, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hiH
        omega
      have hunion : F₁ ∪ H = F₂ := by
        ext i
        simp only [F₁, F₂, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have : j₁.1 < j₂.1 := hj
        omega
      change ∑ i ∈ H, x i = ∑ i ∈ F₂, x i - ∑ i ∈ F₁, x i
      rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    exact hx _ (Hindman.fsFin_iff_exists_finsetSum.mpr ⟨H, hH_ne, hp_diff⟩)
  by_cases hinj : Function.Injective p
  · let T : Finset ℤ := Finset.univ.image p
    have hT_card : r ≤ T.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      exact Nat.le_succ r
    obtain ⟨s, hsT, t, htT, hne, hdiff⟩ :=
      exists_sub_mem_sub_self_of_upperBanachDensity_pos hE hT_card
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hsT
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp htT
    have hj_ne : j₁ ≠ j₂ := fun h ↦ hne (congrArg p h.symm)
    rcases lt_or_gt_of_ne hj_ne with hj | hj
    · exact ⟨p j₂ - p j₁, hdiff, hp_mem_B hj⟩
    · have hdiff' : p j₁ - p j₂ ∈ E - E := by
        simpa only [neg_sub] using neg_mem_sub_self hdiff
      exact ⟨p j₁ - p j₂, hdiff', hp_mem_B hj⟩
  · rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨j₁, j₂, hp_eq, hne⟩ := hinj
    obtain ⟨e, he⟩ := nonempty_of_upperBanachDensity_pos hE
    have h0E : (0 : ℤ) ∈ E - E := Set.mem_sub.mpr ⟨e, he, e, he, sub_self e⟩
    rcases lt_or_gt_of_ne hne with hj | hj
    · have h0B : (0 : ℤ) ∈ B := by
        simpa only [hp_eq, sub_self] using hp_mem_B hj
      exact ⟨0, h0E, h0B⟩
    · have h0B : (0 : ℤ) ∈ B := by
        simpa only [hp_eq, sub_self] using hp_mem_B hj
      exact ⟨0, h0E, h0B⟩

/-- If `E : Set ℤ` has positive upper Banach density, then `E - E` is an `IP*`-set in `(ℤ, +)`. -/
theorem isIPStar_sub_self_of_upperBanachDensity_pos {E : Set ℤ}
    (hE : 0 < Int.upperBanachDensity E) : (E - E).IsIPStar :=
  (isIPrStar_sub_self_of_upperBanachDensity_pos hE).isIPStar

/-- If `E : Set ℤ` has positive upper Banach density, then the positive difference projection
`{d : ℕ+ | (d : ℤ) ∈ E - E}` is a `Δ_r*`-set in `ℕ+` for
`r = ⌊1 / Int.upperBanachDensity E⌋₊ + 1`. -/
theorem isDeltaStar_sub_self_of_upperBanachDensity_pos {E : Set ℤ}
    (hE : 0 < Int.upperBanachDensity E) :
    ({d : ℕ+ | (d : ℤ) ∈ E - E}).IsDeltaStar (⌊1 / Int.upperBanachDensity E⌋₊ + 1) := by
  classical
  rw [Set.isDeltaStar_iff]
  intro S hS
  let emb : ℕ+ ↪ ℤ := ⟨fun n ↦ (n : ℤ), fun a b h ↦ PNat.coe_inj.mp (Int.ofNat.inj h)⟩
  let T : Finset ℤ := S.map emb
  have hT_card : ⌊1 / Int.upperBanachDensity E⌋₊ + 1 ≤ T.card := by
    simp [T, hS]
  obtain ⟨sz, hsz, tz, htz, hne, hdiff⟩ :=
    exists_sub_mem_sub_self_of_upperBanachDensity_pos hE hT_card
  obtain ⟨s', hsS, rfl⟩ := Finset.mem_map.mp hsz
  obtain ⟨t', htS, rfl⟩ := Finset.mem_map.mp htz
  have hst_ne : s' ≠ t' := fun h ↦ hne (congrArg emb h)
  have hex : ∃ s ∈ S, ∃ t ∈ S, t < s ∧ emb s - emb t ∈ E - E := by
    rcases lt_or_gt_of_ne hst_ne with hlt | hlt
    · refine ⟨t', htS, s', hsS, hlt, ?_⟩
      simpa only [neg_sub] using neg_mem_sub_self hdiff
    · exact ⟨s', hsS, t', htS, hlt, hdiff⟩
  obtain ⟨s, hs, t, ht, hlt, hdiff_pos⟩ := hex
  have hlt_nat : (t : ℕ) < (s : ℕ) := hlt
  let d : ℕ+ := ⟨(s : ℕ) - (t : ℕ), Nat.sub_pos_of_lt hlt_nat⟩
  have hd_diff : d ∈ S.posDiffSet :=
    Finset.mem_posDiffSet_iff_lt_sub.mpr ⟨s, hs, t, ht, hlt, rfl⟩
  have hd_E : (d : ℤ) ∈ E - E := by
    have hcoe : (d : ℤ) = emb s - emb t := by
      change (((s : ℕ) - (t : ℕ) : ℕ) : ℤ) = ((s : ℕ) : ℤ) - ((t : ℕ) : ℤ)
      omega
    rwa [hcoe]
  exact ⟨d, hd_E, hd_diff⟩

/-- Corollary of `isDeltaStar_sub_self_of_upperBanachDensity_pos` at order `r + 1`: for
`r = ⌊1 / Int.upperBanachDensity E⌋₊ + 1`, `{d : ℕ+ | (d : ℤ) ∈ E - E}` is a `Δ_{r + 1}*`-set
in `ℕ+`. -/
theorem isDeltaStar_add_two_sub_self_of_upperBanachDensity_pos {E : Set ℤ}
    (hE : 0 < Int.upperBanachDensity E) :
    ({d : ℕ+ | (d : ℤ) ∈ E - E}).IsDeltaStar ((⌊1 / Int.upperBanachDensity E⌋₊ + 1) + 1) :=
  (isDeltaStar_sub_self_of_upperBanachDensity_pos hE).mono_r (Nat.le_succ _)

end Int
