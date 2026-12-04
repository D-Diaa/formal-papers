module

public import PaperLib.Combinatorics.IntegerTiling.JointTiling.AmenableSaturation
public import PaperLib.Combinatorics.IntegerTiling.JointTiling.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Periodicity of One-Dimensional and Piecewise Codimension-One Periodic Joint Co-tiles

This module establishes two periodicity replacement theorems for joint co-tilings on $\mathbb{Z}^d$:

1. **Newman's one-dimensional periodicity theorem**: every joint co-tile of a nonempty family of
   finite tiles in $\mathbb{Z}^1$ is already fully periodic.
2. **Periodic replacement from piecewise codimension-one periodicity**: if a family of finite tiles
   $F_1, \dots, F_k \subset \mathbb{Z}^d$ admits a piecewise codimension-one periodic joint co-tile,
   then it admits a fully periodic joint co-tile.

## Main declarations

* `JointTiling.isFullyPeriodic_of_isJointCotile_dim_one`: Newman's pigeonhole periodicity theorem
  for nonempty finite tile families in dimension one.
* `JointTiling.exists_fullyPeriodic_isJointCotile_of_isPiecewiseCodimOnePeriodic`: full periodic
  replacement for piecewise codimension-one periodic joint co-tiles in every dimension
  $d \in \mathbb{N}$ and every number of tiles $k \in \mathbb{N}$.
* **Witnesses**: `JointTiling.isFullyPeriodic_dim_one_zero_two`,
  `JointTiling.exists_fullyPeriodic_of_piecewise_axisLine_variant`,
  `JointTiling.not_exists_jointCotile_dim_one_empty`,
  `JointTiling.not_isJointCotile_singleton_zero_vs_two`.
-/

open Filter Module
open scoped Pointwise

namespace JointTiling

@[expose] public section

/-! ### Section 1: Newman's One-Dimensional Periodicity Theorem -/

section DimOne

private lemma bool_eq_of_sum_erase_eq {S : Finset ℤ} {s₀ : ℤ} (hs₀ : s₀ ∈ S)
    {f g : ℤ → Bool} {n : ℤ}
    (hf : ∑ s ∈ S, (if f (n - s) then (1 : ℕ) else 0) = 1)
    (hg : ∑ s ∈ S, (if g (n - s) then (1 : ℕ) else 0) = 1)
    (hagree : ∀ s ∈ S.erase s₀, f (n - s) = g (n - s)) :
    f (n - s₀) = g (n - s₀) := by
  have hf' := hf
  have hg' := hg
  rw [← Finset.add_sum_erase S _ hs₀] at hf' hg'
  have hsum : ∑ s ∈ S.erase s₀, (if f (n - s) then (1 : ℕ) else 0) =
      ∑ s ∈ S.erase s₀, (if g (n - s) then (1 : ℕ) else 0) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [hagree s hs]
  rw [hsum] at hf'
  have hite : (if f (n - s₀) then (1 : ℕ) else 0) = if g (n - s₀) then 1 else 0 := by omega
  cases h1 : f (n - s₀) <;> cases h2 : g (n - s₀) <;> simp_all

/-- Newman's one-dimensional periodicity theorem: every joint co-tile of a nonempty finite family
of finite tiles in `ℤ^1` is fully periodic. -/
theorem isFullyPeriodic_of_isJointCotile_dim_one {k : ℕ} (hk : 1 ≤ k)
    (F : Fin k → Finset (Fin 1 → ℤ)) {A : Set (Fin 1 → ℤ)} (hA : IsJointCotile F A) :
    IsFullyPeriodic (Set.indicator A (fun _ ↦ (1 : ℝ))) := by
  classical
  let i₀ : Fin k := ⟨0, hk⟩
  have hF₀ : (F i₀).Nonempty := Finset.coe_nonempty.mp (hA i₀).nonempty_left
  let S₀ : Finset ℤ := (F i₀).image fun v ↦ v 0
  have hS₀ : S₀.Nonempty := hF₀.image _
  let m : ℤ := S₀.min' hS₀
  let M : ℤ := S₀.max' hS₀
  have hm_mem : m ∈ S₀ := Finset.min'_mem S₀ hS₀
  have hM_mem : M ∈ S₀ := Finset.max'_mem S₀ hS₀
  have hm_le_M : m ≤ M := Finset.min'_le S₀ M hM_mem
  let W : ℕ := (M - m).toNat
  have hW_cast : (W : ℤ) = M - m := Int.toNat_of_nonneg (sub_nonneg.mpr hm_le_M)
  let a : ℤ → Bool := fun n ↦ decide ((fun _ : Fin 1 ↦ n) ∈ A)
  have ha_sum : ∀ n : ℤ, ∑ s ∈ S₀, (if a (n - s) then (1 : ℕ) else 0) = 1 := fun n ↦ by
    have hcomp := (isComplement_iff_finConv_indicator_nat (F i₀) A).mp (hA i₀) (fun _ ↦ n)
    rw [finConv_apply] at hcomp
    have hinj : Set.InjOn (fun v : Fin 1 → ℤ ↦ v 0) (F i₀ : Set (Fin 1 → ℤ)) :=
      fun u _ v _ huv ↦ funext fun j ↦ by rw [Fin.eq_zero j]; exact huv
    have himg : ∑ s ∈ S₀, (if a (n - s) then (1 : ℕ) else 0) =
        ∑ f ∈ F i₀, (if a (n - f 0) then (1 : ℕ) else 0) :=
      Finset.sum_image hinj
    rw [himg]
    refine Eq.trans (Finset.sum_congr rfl fun f _ ↦ ?_) hcomp
    have hsub : (fun _ : Fin 1 ↦ n) - f = fun _ : Fin 1 ↦ n - f 0 := by
      ext j; rw [Fin.eq_zero j]; rfl
    rw [hsub, Set.indicator_apply]
    simp [a]
  by_cases hW0 : W = 0
  · have hmM : m = M := by omega
    have hS₀_sing : S₀ = {m} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hm_mem, fun s hs ↦ ?_⟩
      have h1 : m ≤ s := Finset.min'_le S₀ s hs
      have h2 : s ≤ M := Finset.le_max' S₀ s hs
      omega
    have ha_true : ∀ y : ℤ, a y = true := fun y ↦ by
      have h := ha_sum (y + m)
      rw [hS₀_sing, Finset.sum_singleton, add_sub_cancel_right] at h
      cases hy : a y <;> simp_all
    have hA_univ : ∀ x : Fin 1 → ℤ, x ∈ A := fun x ↦ by
      have hx : x = fun _ : Fin 1 ↦ x 0 := funext fun j ↦ by rw [Fin.eq_zero j]
      rw [hx]
      exact of_decide_eq_true (ha_true (x 0))
    rw [isFullyPeriodic_iff_exists_scalar_period]
    refine ⟨1, le_rfl, fun x z ↦ ?_⟩
    rw [Set.indicator_of_mem (hA_univ (x + ((1 : ℕ) : ℤ) • z)), Set.indicator_of_mem (hA_univ x)]
  · have hW1 : 1 ≤ W := Nat.pos_of_ne_zero hW0
    let win : ℕ → (Fin W → Bool) := fun k i ↦ a ((k : ℤ) + (i.1 : ℤ))
    obtain ⟨k₁, k₂, hne, hwin⟩ := Finite.exists_ne_map_eq_of_infinite win
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this k₂ k₁ hne.symm hwin.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    let p : ℕ := k₂ - k₁
    have hp1 : 1 ≤ p := Nat.sub_pos_of_lt hlt
    let y₀ : ℤ := k₁
    let g : ℤ → Bool := fun y ↦ a (y + (p : ℤ))
    have hg_sum : ∀ n : ℤ, ∑ s ∈ S₀, (if g (n - s) then (1 : ℕ) else 0) = 1 := fun n ↦ by
      have h := ha_sum (n + (p : ℤ))
      refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ ?_) h
      simp only [g, sub_add_eq_add_sub]
    have hwin_eq : ∀ t : ℕ, t < W → a (y₀ + (t : ℤ)) = g (y₀ + (t : ℤ)) := fun t ht ↦ by
      have h := congrFun hwin ⟨t, ht⟩
      dsimp only [win] at h
      have hp_eq : y₀ + (t : ℤ) + (p : ℤ) = (k₂ : ℤ) + (t : ℤ) := by
        dsimp only [y₀, p]
        omega
      simpa [g, y₀, hp_eq] using h
    have hfwd : ∀ t : ℕ, a (y₀ + (t : ℤ)) = g (y₀ + (t : ℤ)) := fun t ↦ by
      induction t using Nat.strong_induction_on with | ind t ih =>
      by_cases htW : t < W
      · exact hwin_eq t htW
      · have htW_le : W ≤ t := not_lt.mp htW
        have hstep := bool_eq_of_sum_erase_eq hm_mem (ha_sum (y₀ + (t : ℤ) + m))
          (hg_sum (y₀ + (t : ℤ) + m)) fun s hs ↦ by
          have hs_mem : s ∈ S₀ := Finset.mem_of_mem_erase hs
          have hs_ne : s ≠ m := (Finset.mem_erase.mp hs).1
          have hs_ge : m < s := lt_of_le_of_ne (Finset.min'_le S₀ s hs_mem) hs_ne.symm
          have hs_le : s ≤ M := Finset.le_max' S₀ s hs_mem
          let j : ℕ := (s - m).toNat
          have hj1 : 1 ≤ j := by omega
          have hjW : j ≤ W := by omega
          have hj_cast : (j : ℤ) = s - m := Int.toNat_of_nonneg (by omega)
          have harg : y₀ + (t : ℤ) + m - s = y₀ + ((t - j : ℕ) : ℤ) := by omega
          rw [harg]
          exact ih (t - j) (by omega)
        simpa [add_sub_cancel_right] using hstep
    have hbwd : ∀ t : ℕ, 1 ≤ t →
        a (y₀ + (W : ℤ) - (t : ℤ)) = g (y₀ + (W : ℤ) - (t : ℤ)) := fun t ht ↦ by
      induction t using Nat.strong_induction_on with | ind t ih =>
      by_cases htW : t ≤ W
      · have hsub : W - t < W := by omega
        have harg : y₀ + (W : ℤ) - (t : ℤ) = y₀ + ((W - t : ℕ) : ℤ) := by omega
        rw [harg]
        exact hwin_eq (W - t) hsub
      · have hWt : W < t := not_le.mp htW
        have hstep := bool_eq_of_sum_erase_eq hM_mem (ha_sum (y₀ + (W : ℤ) - (t : ℤ) + M))
          (hg_sum (y₀ + (W : ℤ) - (t : ℤ) + M)) fun s hs ↦ by
          have hs_mem : s ∈ S₀ := Finset.mem_of_mem_erase hs
          have hs_ne : s ≠ M := (Finset.mem_erase.mp hs).1
          have hs_ge : m ≤ s := Finset.min'_le S₀ s hs_mem
          have hs_lt : s < M := lt_of_le_of_ne (Finset.le_max' S₀ s hs_mem) hs_ne
          let j : ℕ := (M - s).toNat
          have hj1 : 1 ≤ j := by omega
          have hjW : j ≤ W := by omega
          have hj_cast : (j : ℤ) = M - s := Int.toNat_of_nonneg (by omega)
          have harg : y₀ + (W : ℤ) - (t : ℤ) + M - s = y₀ + (W : ℤ) - ((t - j : ℕ) : ℤ) := by
            omega
          rw [harg]
          exact ih (t - j) (by omega) (by omega)
        simpa [add_sub_cancel_right] using hstep
    have ha_per : ∀ y : ℤ, a (y + (p : ℤ)) = a y := fun y ↦ by
      by_cases hy : y₀ ≤ y
      · let t : ℕ := (y - y₀).toNat
        have ht : y = y₀ + (t : ℤ) := by omega
        rw [ht]
        exact (hfwd t).symm
      · let t : ℕ := (y₀ + (W : ℤ) - y).toNat
        have ht1 : 1 ≤ t := by omega
        have ht : y = y₀ + (W : ℤ) - (t : ℤ) := by omega
        rw [ht]
        exact (hbwd t ht1).symm
    have ha_mul : ∀ y c : ℤ, a (y + c * (p : ℤ)) = a y := fun y c ↦ by
      induction c using Int.induction_on with
      | zero => simp
      | succ i ih => rw [add_mul, one_mul, ← add_assoc, ha_per, ih]
      | pred i ih => rw [← ih, ← ha_per (y + (-(i : ℤ) - 1) * (p : ℤ))]; congr 1; ring
    rw [isFullyPeriodic_iff_exists_scalar_period]
    refine ⟨p, hp1, fun x z ↦ ?_⟩
    have hx : x = fun _ : Fin 1 ↦ x 0 := funext fun j ↦ by rw [Fin.eq_zero j]
    have hxz : x + (p : ℤ) • z = fun _ : Fin 1 ↦ x 0 + z 0 * (p : ℤ) := by
      ext j; rw [Fin.eq_zero j]; simp [mul_comm]
    have hmem : x + (p : ℤ) • z ∈ A ↔ x ∈ A := by
      have h1 : x + (p : ℤ) • z ∈ A ↔ a (x 0 + z 0 * (p : ℤ)) = true := by
        rw [hxz]; simp [a]
      have h2 : x ∈ A ↔ a (x 0) = true := by
        conv_lhs => rw [hx]
        simp [a]
      rw [h1, h2, ha_mul]
    rw [Set.indicator_apply, Set.indicator_apply]
    exact if_congr hmem rfl rfl

end DimOne

/-! ### Section 2: Periodic Replacement from Piecewise Codimension-One Periodicity -/

section PiecewiseReplacement

private lemma mem_iff_of_indicator_eq {α : Type*} {S : Set α} {x y : α}
    (h : Set.indicator S (fun _ ↦ (1 : ℝ)) x = Set.indicator S (fun _ ↦ (1 : ℝ)) y) :
    x ∈ S ↔ y ∈ S := by
  classical
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy] at h ⊢

private lemma piecewise_codimOne_distinct_hyperplanes {d : ℕ} (hd : 2 ≤ d)
    {A : Set (Fin d → ℤ)} (hper : IsPiecewiseCodimOnePeriodic A) :
    ∃ (r q₀ : ℕ) (ℓ : Fin r → (Fin d → ℤ) →ₗ[ℤ] ℤ) (P : Fin r → Set (Fin d → ℤ)),
      1 ≤ q₀ ∧
      (∀ j, Function.Surjective (ℓ j)) ∧
      Pairwise (fun i j ↦ LinearMap.ker (ℓ i) ≠ LinearMap.ker (ℓ j)) ∧
      Pairwise (Function.onFun Disjoint P) ∧
      A = ⋃ j, P j ∧
      ∀ j x, ∀ v ∈ LinearMap.ker (ℓ j), x + (q₀ : ℤ) • v ∈ P j ↔ x ∈ P j := by
  classical
  obtain ⟨m, P₀, hP₀_disj, hP₀_per, hA_eq⟩ := hper
  have hd1 : 1 ≤ d := by omega
  choose L hL_rank hL_per using fun i ↦ (isJPeriodic_iff (d - 1) _).mp (hP₀_per i)
  choose ℓ₀ hℓ₀_surj hℓ₀_ker using fun i ↦
    exists_surjective_linearForm_ker_eq_saturation hd1 (hL_rank i)
  choose qi hqi1 hqi_mem using fun i ↦ exists_nsmul_mem_of_mem_saturation (L i)
  let q₀ : ℕ := ∏ i : Fin m, qi i
  have hq₀1 : 1 ≤ q₀ := Nat.succ_le_of_lt (Finset.prod_pos fun i _ ↦ hqi1 i)
  let S_ker : Finset (Submodule ℤ (Fin d → ℤ)) :=
    Finset.image (fun i ↦ LinearMap.ker (ℓ₀ i)) Finset.univ
  let e : Fin S_ker.card ≃ S_ker := (Finset.equivFin S_ker).symm
  let r : ℕ := S_ker.card
  let chooseIdx (j : Fin r) : Fin m := Classical.choose (Finset.mem_image.mp (e j).2)
  have hchooseIdx (j : Fin r) : LinearMap.ker (ℓ₀ (chooseIdx j)) = (e j).1 :=
    (Classical.choose_spec (Finset.mem_image.mp (e j).2)).2
  let ℓ : Fin r → (Fin d → ℤ) →ₗ[ℤ] ℤ := fun j ↦ ℓ₀ (chooseIdx j)
  let P : Fin r → Set (Fin d → ℤ) := fun j ↦
    ⋃ i ∈ Finset.univ.filter (fun i ↦ LinearMap.ker (ℓ₀ i) = LinearMap.ker (ℓ j)), P₀ i
  refine ⟨r, q₀, ℓ, P, hq₀1, fun j ↦ hℓ₀_surj (chooseIdx j), ?_, ?_, ?_, ?_⟩
  · intro j₁ j₂ hj hEq
    apply hj
    apply e.injective
    apply Subtype.ext
    rw [← hchooseIdx j₁, ← hchooseIdx j₂]
    exact hEq
  · intro j₁ j₂ hj
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [P, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    obtain ⟨i₁, hi₁, hxi₁⟩ := hx₁
    obtain ⟨i₂, hi₂, hxi₂⟩ := hx₂
    have hi_ne : i₁ ≠ i₂ := by
      rintro rfl
      apply hj
      apply e.injective
      apply Subtype.ext
      rw [← hchooseIdx j₁, ← hchooseIdx j₂]
      exact hi₁.symm.trans hi₂
    exact Set.disjoint_left.mp (hP₀_disj hi_ne) hxi₁ hxi₂
  · rw [hA_eq]
    ext x
    simp only [P, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hxi⟩
      have hmem : LinearMap.ker (ℓ₀ i) ∈ S_ker :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i)
      refine ⟨e.symm ⟨LinearMap.ker (ℓ₀ i), hmem⟩, i, ?_, hxi⟩
      dsimp only [ℓ]
      rw [hchooseIdx, Equiv.apply_symm_apply]
    · rintro ⟨j, i, _, hxi⟩
      exact ⟨i, hxi⟩
  · intro j x v hv
    simp only [P, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine exists_congr fun i ↦ exists_congr fun hi ↦ ?_
    have hsat : v ∈ Submodule.saturation (L i) := by rw [← hℓ₀_ker i, hi]; exact hv
    have hqi_dvd : qi i ∣ q₀ := Finset.dvd_prod_of_mem qi (Finset.mem_univ i)
    obtain ⟨t, ht⟩ := hqi_dvd
    have hmem_Li : (q₀ : ℤ) • v ∈ L i := by
      have ht_mem : (t : ℤ) • v ∈ Submodule.saturation (L i) :=
        (Submodule.saturation (L i)).smul_mem (t : ℤ) hsat
      have hmul : (q₀ : ℤ) • v = (qi i : ℤ) • ((t : ℤ) • v) := by
        rw [ht, Nat.cast_mul, mul_smul]
      rw [hmul]
      exact hqi_mem i _ ht_mem
    exact mem_iff_of_indicator_eq (hL_per i x ((q₀ : ℤ) • v) hmem_Li)

private def jtReps (d Q : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (Q : ℤ)

private def jtRem {d : ℕ} (Q : ℕ) (hQ : 1 ≤ Q) (x : Fin d → ℤ) :
    {c : Fin d → ℤ // c ∈ jtReps d Q} :=
  ⟨fun a ↦ x a % (Q : ℤ), by
    rw [jtReps, Fintype.mem_piFinset]
    intro a
    rw [Finset.mem_Ico]
    have hQ_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
    exact ⟨Int.emod_nonneg (x a) hQ_pos.ne', Int.emod_lt_of_pos (x a) hQ_pos⟩⟩

private def jtQuot {d : ℕ} (Q : ℕ) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun a ↦ x a / (Q : ℤ)

private lemma eq_jtRem_add_smul_jtQuot {d Q : ℕ} (hQ : 1 ≤ Q) (x : Fin d → ℤ) :
    x = (jtRem Q hQ x).1 + (Q : ℤ) • jtQuot Q x := by
  ext a
  simp only [jtRem, jtQuot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [Int.emod_add_mul_ediv (x a) (Q : ℤ)]

private lemma jtRem_add_smul {d Q : ℕ} (hQ : 1 ≤ Q)
    (c : {c : Fin d → ℤ // c ∈ jtReps d Q}) (y : Fin d → ℤ) :
    jtRem Q hQ (c.1 + (Q : ℤ) • y) = c := by
  apply Subtype.ext
  ext a
  have hc := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp c.2) a)
  simp only [jtRem, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hc.1 hc.2]

private lemma jtQuot_add_smul {d Q : ℕ} (hQ : 1 ≤ Q)
    (c : {c : Fin d → ℤ // c ∈ jtReps d Q}) (y : Fin d → ℤ) :
    jtQuot Q (c.1 + (Q : ℤ) • y) = y := by
  ext a
  have hc := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp c.2) a)
  have hQ_ne : (Q : ℤ) ≠ 0 := by omega
  simp only [jtQuot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Int.add_mul_ediv_left _ _ hQ_ne, Int.ediv_eq_zero_of_lt hc.1 hc.2, zero_add]

private lemma wrap_sub_dvd (a₀ : ℤ) {P : ℕ} (n : ℤ) :
    (P : ℤ) ∣ (a₀ + (n - a₀) % (P : ℤ)) - n :=
  ⟨-((n - a₀) / (P : ℤ)), by linarith [Int.emod_add_mul_ediv (n - a₀) (P : ℤ)]⟩

private lemma wrap_add_mul (a₀ : ℤ) (P : ℕ) (n m : ℤ) :
    a₀ + (n + (P : ℤ) * m - a₀) % (P : ℤ) = a₀ + (n - a₀) % (P : ℤ) := by
  congr 1
  rw [show n + (P : ℤ) * m - a₀ = (n - a₀) + (P : ℤ) * m by ring, Int.add_mul_emod_self_left]

private lemma phi_wrap_add {φ : ℤ → Bool} {a₀ : ℤ} {W P : ℕ} (hWP : W < P)
    (hwin : ∀ t : ℤ, -(W : ℤ) ≤ t → t ≤ (W : ℤ) → φ (a₀ + t) = φ (a₀ + (P : ℤ) + t))
    (n δ : ℤ) (hδ1 : -(W : ℤ) ≤ δ) (hδ2 : δ ≤ (W : ℤ)) :
    φ (a₀ + (n + δ - a₀) % (P : ℤ)) = φ (a₀ + (n - a₀) % (P : ℤ) + δ) := by
  have hP_pos : (0 : ℤ) < (P : ℤ) := by omega
  let r : ℤ := (n - a₀) % (P : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg (n - a₀) hP_pos.ne'
  have hrP : r < (P : ℤ) := Int.emod_lt_of_pos (n - a₀) hP_pos
  have hrem_eq : (n + δ - a₀) % (P : ℤ) = (r + δ) % (P : ℤ) := by
    have hsplit : n + δ - a₀ = (r + δ) + (P : ℤ) * ((n - a₀) / (P : ℤ)) := by
      dsimp only [r]
      linarith [Int.emod_add_mul_ediv (n - a₀) (P : ℤ)]
    rw [hsplit, Int.add_mul_emod_self_left]
  rw [hrem_eq]
  by_cases hlt0 : r + δ < 0
  · have he : (r + δ) % (P : ℤ) = r + δ + (P : ℤ) := by
      rw [← Int.add_emod_right (r + δ) (P : ℤ), Int.emod_eq_of_lt (by omega) (by omega)]
    rw [he, show a₀ + (r + δ + (P : ℤ)) = a₀ + (P : ℤ) + (r + δ) by ring,
      show a₀ + (n - a₀) % (P : ℤ) + δ = a₀ + (r + δ) by dsimp only [r]; ring]
    exact (hwin (r + δ) (by omega) (by omega)).symm
  · by_cases hltP : r + δ < (P : ℤ)
    · rw [Int.emod_eq_of_lt (by omega) hltP]
      dsimp only [r]
      rw [add_assoc]
    · have he : (r + δ) % (P : ℤ) = r + δ - (P : ℤ) := by
        conv_lhs =>
          rw [show r + δ = (r + δ - (P : ℤ)) + (P : ℤ) by ring, Int.add_emod_right,
            Int.emod_eq_of_lt (by omega) (by omega)]
      rw [he, show a₀ + (n - a₀) % (P : ℤ) + δ = a₀ + (P : ℤ) + (r + δ - (P : ℤ)) by
        dsimp only [r]; ring]
      exact hwin (r + δ - (P : ℤ)) (by omega) (by omega)

private lemma eliminate_hyperplanes
    {d k r Q : ℕ} (hQ : 1 ≤ Q)
    (F : Fin k → Finset (Fin d → ℤ))
    (ℓ : Fin r → (Fin d → ℤ) →ₗ[ℤ] ℤ)
    (hℓ_surj : ∀ j, Function.Surjective (ℓ j))
    (hℓ_pw : Pairwise (fun i j ↦ LinearMap.ker (ℓ i) ≠ LinearMap.ker (ℓ j)))
    (S : Finset (Fin r)) :
    ∀ (b : {c : Fin d → ℤ // c ∈ jtReps d Q} → (Fin d → ℤ) → Bool)
      (kind : {c : Fin d → ℤ // c ∈ jtReps d Q} → Option (Fin r)),
      (∀ (i : Fin k) (r₀ : {c : Fin d → ℤ // c ∈ jtReps d Q}) (y : Fin d → ℤ),
        ∑ f ∈ F i,
          (if b (jtRem Q hQ (r₀.1 - f)) (y + jtQuot Q (r₀.1 - f)) then (1 : ℕ) else 0) = 1) →
      (∀ c, match kind c with
        | none => ∃ q : ℕ, 1 ≤ q ∧ ∀ y z, b c (y + (q : ℤ) • z) = b c y
        | some j => j ∈ S ∧ ∀ y, ∀ v ∈ LinearMap.ker (ℓ j), b c (y + v) = b c y) →
      ∃ b' : {c : Fin d → ℤ // c ∈ jtReps d Q} → (Fin d → ℤ) → Bool,
        (∀ (i : Fin k) (r₀ : {c : Fin d → ℤ // c ∈ jtReps d Q}) (y : Fin d → ℤ),
          ∑ f ∈ F i,
            (if b' (jtRem Q hQ (r₀.1 - f)) (y + jtQuot Q (r₀.1 - f)) then (1 : ℕ) else 0) = 1) ∧
        (∀ c, ∃ q : ℕ, 1 ≤ q ∧ ∀ y z, b' c (y + (q : ℤ) • z) = b' c y) := by
  classical
  induction S using Finset.induction with
  | empty =>
    intro b kind htile hkind
    refine ⟨b, htile, fun c ↦ ?_⟩
    have hc := hkind c
    cases hk : kind c with
    | none => rw [hk] at hc; exact hc
    | some j => rw [hk] at hc; exact absurd hc.1 (Finset.notMem_empty j)
  | @insert j_star S' hj_star ih =>
    intro b kind htile hkind
    let R_type := {c : Fin d → ℤ // c ∈ jtReps d Q}
    let s : R_type → (Fin d → ℤ) → R_type := fun r₀ f ↦ jtRem Q hQ (r₀.1 - f)
    let h : R_type → (Fin d → ℤ) → (Fin d → ℤ) := fun r₀ f ↦ jtQuot Q (r₀.1 - f)
    let R_star : Finset R_type := Finset.univ.filter fun c ↦ kind c = some j_star
    by_cases hR : R_star.Nonempty
    · have hnone_spec : ∀ c : R_type, ∃ q : ℕ, 1 ≤ q ∧
          (kind c = none → ∀ y z, b c (y + (q : ℤ) • z) = b c y) := fun c ↦ by
        cases hk : kind c with
        | none =>
          have hc := hkind c
          rw [hk] at hc
          obtain ⟨q, hq1, hq⟩ := hc
          exact ⟨q, hq1, fun _ ↦ hq⟩
        | some j => exact ⟨1, le_rfl, fun hcon ↦ by cases hcon⟩
      choose q_none hq_none1 hq_none using hnone_spec
      have hj_spec : ∀ j : Fin r, ∃ Mj : ℕ, 1 ≤ Mj ∧
          (j ∈ S' → ∀ y : Fin d → ℤ,
            (Mj : ℤ) • y ∈ (LinearMap.ker (ℓ j_star)).toAddSubgroup ⊔
              (LinearMap.ker (ℓ j)).toAddSubgroup) := fun j ↦ by
        by_cases hjS : j ∈ S'
        · have hne_j : j_star ≠ j := fun heq ↦ hj_star (heq ▸ hjS)
          obtain ⟨Mj, hMj1, hMj⟩ := exists_nsmul_mem_ker_sup_ker
            (linearForm_ne_zero_of_surjective (hℓ_surj j_star))
            (linearForm_ne_zero_of_surjective (hℓ_surj j))
            (hℓ_pw hne_j)
          exact ⟨Mj, hMj1, fun _ ↦ hMj⟩
        · exact ⟨1, le_rfl, fun hcon ↦ absurd hcon hjS⟩
      choose Mj hMj1 hMj_mem using hj_spec
      let M : ℕ := (∏ c : R_type, q_none c) * (∏ j ∈ S', Mj j)
      have hM1 : 1 ≤ M := Nat.mul_pos (Finset.prod_pos fun c _ ↦ hq_none1 c)
        (Finset.prod_pos fun j _ ↦ hMj1 j)
      have hM_none : ∀ c : R_type, kind c = none →
          ∀ y z, b c (y + (M : ℤ) • z) = b c y := fun c hc y z ↦ by
        have hdvd : q_none c ∣ M :=
          dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem q_none (Finset.mem_univ c)) _
        obtain ⟨t, ht⟩ := hdvd
        have hmul : (M : ℤ) • z = (q_none c : ℤ) • ((t : ℤ) • z) := by
          rw [ht, Nat.cast_mul, mul_smul]
        rw [hmul]
        exact hq_none c hc y ((t : ℤ) • z)
      have hM_S' : ∀ j ∈ S', ∀ y : Fin d → ℤ,
          (M : ℤ) • y ∈ (LinearMap.ker (ℓ j_star)).toAddSubgroup ⊔
            (LinearMap.ker (ℓ j)).toAddSubgroup := fun j hj y ↦ by
        have hdvd : Mj j ∣ M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem Mj hj) _
        obtain ⟨t, ht⟩ := hdvd
        have hmul : (M : ℤ) • y = (Mj j : ℤ) • ((t : ℤ) • y) := by
          rw [ht, Nat.cast_mul, mul_smul]
        rw [hmul]
        exact hMj_mem j hj ((t : ℤ) • y)
      let S_fn : Fin k → R_type → (Fin d → ℤ) → ℕ := fun i r₀ y ↦
        ∑ f ∈ (F i).filter (fun f ↦ s r₀ f ∈ R_star),
          if b (s r₀ f) (y + h r₀ f) then 1 else 0
      let g_fn : Fin k → R_type → (Fin d → ℤ) → ℕ := fun i r₀ y ↦
        ∑ f ∈ (F i).filter (fun f ↦ s r₀ f ∉ R_star),
          if b (s r₀ f) (y + h r₀ f) then 1 else 0
      have hSg_sum : ∀ i r₀ y, S_fn i r₀ y + g_fn i r₀ y = 1 := fun i r₀ y ↦ by
        dsimp only [S_fn, g_fn]
        rw [Finset.sum_filter_add_sum_filter_not]
        exact htile i r₀ y
      have hS_ker : ∀ i r₀ y, ∀ v ∈ LinearMap.ker (ℓ j_star),
          S_fn i r₀ (y + v) = S_fn i r₀ y := fun i r₀ y v hv ↦ by
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        have hkind_f : kind (s r₀ f) = some j_star :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hf).2).2
        have hper_f := hkind (s r₀ f)
        rw [hkind_f] at hper_f
        rw [add_right_comm, hper_f.2 (y + h r₀ f) v hv]
      have hg_ker : ∀ i r₀ y, ∀ v ∈ LinearMap.ker (ℓ j_star),
          g_fn i r₀ (y + v) = g_fn i r₀ y := fun i r₀ y v hv ↦ by
        have h1 := hSg_sum i r₀ (y + v)
        have h2 := hSg_sum i r₀ y
        have h3 := hS_ker i r₀ y v hv
        omega
      have hg_M_one : ∀ i r₀ y z, g_fn i r₀ y = 1 → g_fn i r₀ (y + (M : ℤ) • z) = 1 :=
        fun i r₀ y z hgy ↦ by
        have hne0 : g_fn i r₀ y ≠ 0 := by omega
        obtain ⟨f₀, hf₀, hbf₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
        have hf₀_F : f₀ ∈ F i := (Finset.mem_filter.mp hf₀).1
        have hf₀_not : s r₀ f₀ ∉ R_star := (Finset.mem_filter.mp hf₀).2
        have htrue : b (s r₀ f₀) (y + h r₀ f₀) = true := by
          cases hb : b (s r₀ f₀) (y + h r₀ f₀) <;> simp_all
        have hkind_not : kind (s r₀ f₀) ≠ some j_star := fun heq ↦
          hf₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        have hg_le : g_fn i r₀ (y + (M : ℤ) • z) ≤ 1 := by
          have := hSg_sum i r₀ (y + (M : ℤ) • z); omega
        have hge : 1 ≤ g_fn i r₀ (y + (M : ℤ) • z) := by
          cases hk0 : kind (s r₀ f₀) with
          | none =>
            have hnext : b (s r₀ f₀) (y + (M : ℤ) • z + h r₀ f₀) = true := by
              rw [add_right_comm, hM_none _ hk0, htrue]
            have hle := Finset.single_le_sum
              (f := fun f ↦ if b (s r₀ f) (y + (M : ℤ) • z + h r₀ f) then (1 : ℕ) else 0)
              (fun _ _ ↦ Nat.zero_le _) hf₀
            rw [ite_eq_left_iff.mpr fun hcon ↦ absurd hnext hcon] at hle
            exact hle
          | some j =>
            have hc := hkind (s r₀ f₀)
            rw [hk0] at hc
            have hj_ne : j ≠ j_star := fun heq ↦ hkind_not (by rw [hk0, heq])
            have hjS' : j ∈ S' := (Finset.mem_insert.mp hc.1).resolve_left hj_ne
            obtain ⟨v, hv, u, hu, hvu⟩ := AddSubgroup.mem_sup.mp (hM_S' j hjS' z)
            have hv' : v ∈ LinearMap.ker (ℓ j_star) := hv
            have hu' : u ∈ LinearMap.ker (ℓ j) := hu
            have hbu : b (s r₀ f₀) (y + u + h r₀ f₀) = true := by
              rw [add_right_comm, hc.2 (y + h r₀ f₀) u hu', htrue]
            have hgu_ge : 1 ≤ g_fn i r₀ (y + u) := by
              have hle := Finset.single_le_sum
                (f := fun f ↦ if b (s r₀ f) (y + u + h r₀ f) then (1 : ℕ) else 0)
                (fun _ _ ↦ Nat.zero_le _) hf₀
              rw [ite_eq_left_iff.mpr fun hcon ↦ absurd hbu hcon] at hle
              exact hle
            have hgu_le : g_fn i r₀ (y + u) ≤ 1 := by have := hSg_sum i r₀ (y + u); omega
            have hgu : g_fn i r₀ (y + u) = 1 := by omega
            have hsplit : y + (M : ℤ) • z = (y + u) + v := by rw [← hvu]; abel
            rw [hsplit, hg_ker i r₀ (y + u) v hv', hgu]
        omega
      have hS_M : ∀ i r₀ y z, S_fn i r₀ (y + (M : ℤ) • z) = S_fn i r₀ y := fun i r₀ y z ↦ by
        have h1 : g_fn i r₀ (y + (M : ℤ) • z) = g_fn i r₀ y := by
          have hle1 : g_fn i r₀ y ≤ 1 := by have := hSg_sum i r₀ y; omega
          have hle2 : g_fn i r₀ (y + (M : ℤ) • z) ≤ 1 := by
            have := hSg_sum i r₀ (y + (M : ℤ) • z); omega
          by_cases hy1 : g_fn i r₀ y = 1
          · rw [hy1, hg_M_one i r₀ y z hy1]
          · by_cases hy2 : g_fn i r₀ (y + (M : ℤ) • z) = 1
            · have hback := hg_M_one i r₀ (y + (M : ℤ) • z) (-z) hy2
              have hcancel : y + (M : ℤ) • z + (M : ℤ) • (-z) = y := by
                rw [smul_neg, add_neg_cancel_right]
              rw [hcancel] at hback
              exact absurd hback hy1
            · omega
        have hs1 := hSg_sum i r₀ (y + (M : ℤ) • z)
        have hs2 := hSg_sum i r₀ y
        omega
      obtain ⟨e_star, he_star⟩ := hℓ_surj j_star 1
      let φ : R_type → ℤ → Bool := fun c n ↦ b c (n • e_star)
      have hb_factor : ∀ c ∈ R_star, ∀ y : Fin d → ℤ, b c y = φ c (ℓ j_star y) :=
        fun c hc y ↦ by
        have hker_y : y - (ℓ j_star y) • e_star ∈ LinearMap.ker (ℓ j_star) := by
          rw [LinearMap.mem_ker, map_sub, map_smul, he_star, smul_eq_mul, mul_one, sub_self]
        have hkind_c : kind c = some j_star := (Finset.mem_filter.mp hc).2
        have hc_per := hkind c
        rw [hkind_c] at hc_per
        have h := hc_per.2 ((ℓ j_star y) • e_star) (y - (ℓ j_star y) • e_star) hker_y
        rw [add_sub_cancel] at h
        exact h
      let σ : Fin k → R_type → ℤ → ℕ := fun i r₀ n ↦ S_fn i r₀ (n • e_star)
      have hσ_factor : ∀ i r₀ y, S_fn i r₀ y = σ i r₀ (ℓ j_star y) := fun i r₀ y ↦ by
        have hker_y : y - (ℓ j_star y) • e_star ∈ LinearMap.ker (ℓ j_star) := by
          rw [LinearMap.mem_ker, map_sub, map_smul, he_star, smul_eq_mul, mul_one, sub_self]
        have h := hS_ker i r₀ ((ℓ j_star y) • e_star) (y - (ℓ j_star y) • e_star) hker_y
        rw [add_sub_cancel] at h
        exact h
      have hσ_eq : ∀ i r₀ n,
          σ i r₀ n = ∑ f ∈ (F i).filter (fun f ↦ s r₀ f ∈ R_star),
            if φ (s r₀ f) (n + ℓ j_star (h r₀ f)) then 1 else 0 := fun i r₀ n ↦ by
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        have hmem := (Finset.mem_filter.mp hf).2
        rw [hb_factor (s r₀ f) hmem (n • e_star + h r₀ f), map_add, map_zsmul, he_star,
          smul_eq_mul, mul_one]
      have hσ_per : ∀ (i : Fin k) (r₀ : R_type) (n t : ℤ),
          σ i r₀ (n + (M : ℤ) * t) = σ i r₀ n := fun i r₀ n t ↦ by
        dsimp only [σ]
        rw [add_smul, mul_smul]
        exact hS_M i r₀ (n • e_star) (t • e_star)
      let W : ℕ :=
        Finset.univ.sup fun p : Fin k × R_type ↦ (F p.1).sup fun f ↦ (ℓ j_star (h p.2 f)).natAbs
      have hW_bound : ∀ i r₀, ∀ f ∈ F i,
          -(W : ℤ) ≤ ℓ j_star (h r₀ f) ∧ ℓ j_star (h r₀ f) ≤ (W : ℤ) := fun i r₀ f hf ↦ by
        have h1 : (ℓ j_star (h r₀ f)).natAbs ≤
            (F i).sup fun g ↦ (ℓ j_star (h r₀ g)).natAbs :=
          Finset.le_sup (f := fun g ↦ (ℓ j_star (h r₀ g)).natAbs) hf
        have h2 : ((F i).sup fun g ↦ (ℓ j_star (h r₀ g)).natAbs) ≤ W :=
          Finset.le_sup (f := fun p : Fin k × R_type ↦
            (F p.1).sup fun g ↦ (ℓ j_star (h p.2 g)).natAbs) (Finset.mem_univ (i, r₀))
        have h3 : (ℓ j_star (h r₀ f)).natAbs ≤ W := h1.trans h2
        omega
      let M' : ℕ := M * (W + 1)
      let win : ℕ → (R_type → Fin (2 * W + 1) → Bool) := fun m c t ↦
        φ c ((m : ℤ) * (M' : ℤ) + (t.1 : ℤ) - (W : ℤ))
      obtain ⟨k₁, k₂, hne, hwin⟩ := Finite.exists_ne_map_eq_of_infinite win
      wlog hlt : k₁ < k₂ generalizing k₁ k₂
      · exact this k₂ k₁ hne.symm hwin.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
      let P : ℕ := (k₂ - k₁) * M'
      have hWP : W < P := by
        have h1 : 1 ≤ k₂ - k₁ := Nat.sub_pos_of_lt hlt
        have h2 : W + 1 ≤ M' := Nat.le_mul_of_pos_left (W + 1) hM1
        have h3 : W + 1 ≤ P := Nat.le_mul_of_pos_left M' h1 |>.trans' h2
        omega
      have hP1 : 1 ≤ P := by omega
      have hMP : (M : ℤ) ∣ (P : ℤ) := by
        refine ⟨((k₂ - k₁) * (W + 1) : ℕ), ?_⟩
        dsimp only [P, M']
        push_cast; ring
      let a₀ : ℤ := (k₁ : ℤ) * (M' : ℤ)
      have hwin_t : ∀ (c : R_type) (t : ℤ), -(W : ℤ) ≤ t → t ≤ (W : ℤ) →
          φ c (a₀ + t) = φ c (a₀ + (P : ℤ) + t) := fun c t ht1 ht2 ↦ by
        let idx : ℕ := (t + (W : ℤ)).toNat
        have hidx_lt : idx < 2 * W + 1 := by omega
        have hidx_cast : (idx : ℤ) = t + (W : ℤ) := Int.toNat_of_nonneg (by omega)
        have h := congrFun (congrFun hwin c) ⟨idx, hidx_lt⟩
        dsimp only [win] at h
        have hleft : (k₁ : ℤ) * (M' : ℤ) + (idx : ℤ) - (W : ℤ) = a₀ + t := by
          dsimp only [a₀]; omega
        have hright : (k₂ : ℤ) * (M' : ℤ) + (idx : ℤ) - (W : ℤ) = a₀ + (P : ℤ) + t := by
          have hk₂ : (k₂ : ℤ) = (k₁ : ℤ) + ((k₂ - k₁ : ℕ) : ℤ) := by omega
          dsimp only [a₀, P]
          rw [hk₂]
          push_cast
          linarith
        rw [hleft, hright] at h
        exact h
      let wrap : ℤ → ℤ := fun n ↦ a₀ + (n - a₀) % (P : ℤ)
      let b_new : R_type → (Fin d → ℤ) → Bool := fun c y ↦
        if c ∈ R_star then φ c (wrap (ℓ j_star y)) else b c y
      let kind_new : R_type → Option (Fin r) := fun c ↦
        if c ∈ R_star then none else kind c
      have htile_new : ∀ i r₀ y,
          ∑ f ∈ F i,
            (if b_new (s r₀ f) (y + h r₀ f) then (1 : ℕ) else 0) = 1 := fun i r₀ y ↦ by
        rw [← Finset.sum_filter_add_sum_filter_not (F i) (fun f ↦ s r₀ f ∈ R_star)]
        have hg_eq : ∑ f ∈ (F i).filter (fun f ↦ s r₀ f ∉ R_star),
            (if b_new (s r₀ f) (y + h r₀ f) then (1 : ℕ) else 0) = g_fn i r₀ y :=
          Finset.sum_congr rfl fun f hf ↦ by
            have hnot := (Finset.mem_filter.mp hf).2
            simp [b_new, hnot]
        have hS_eq : ∑ f ∈ (F i).filter (fun f ↦ s r₀ f ∈ R_star),
            (if b_new (s r₀ f) (y + h r₀ f) then (1 : ℕ) else 0) = S_fn i r₀ y := by
          have h1 : ∑ f ∈ (F i).filter (fun f ↦ s r₀ f ∈ R_star),
              (if b_new (s r₀ f) (y + h r₀ f) then (1 : ℕ) else 0) =
              σ i r₀ (wrap (ℓ j_star y)) := by
            rw [hσ_eq]
            refine Finset.sum_congr rfl fun f hf ↦ ?_
            have hmem := (Finset.mem_filter.mp hf).2
            have hfF : f ∈ F i := (Finset.mem_filter.mp hf).1
            have hbd := hW_bound i r₀ f hfF
            simp only [b_new, hmem, ↓reduceIte, map_add]
            rw [phi_wrap_add hWP (hwin_t (s r₀ f)) (ℓ j_star y) (ℓ j_star (h r₀ f)) hbd.1 hbd.2]
          rw [h1]
          obtain ⟨q_div, hq_div⟩ := dvd_trans hMP (wrap_sub_dvd a₀ (ℓ j_star y))
          have hwrap_eq : wrap (ℓ j_star y) = ℓ j_star y + (M : ℤ) * q_div := by linarith
          rw [hwrap_eq, hσ_per, ← hσ_factor]
        rw [hS_eq, hg_eq]
        exact hSg_sum i r₀ y
      have hkind_new : ∀ c : R_type, match kind_new c with
          | none => ∃ q : ℕ, 1 ≤ q ∧ ∀ y z, b_new c (y + (q : ℤ) • z) = b_new c y
          | some j => j ∈ S' ∧ ∀ y, ∀ v ∈ LinearMap.ker (ℓ j), b_new c (y + v) = b_new c y := by
        intro c
        by_cases hc : c ∈ R_star
        · simp only [kind_new, hc, ↓reduceIte]
          refine ⟨P, hP1, fun y z ↦ ?_⟩
          simp only [b_new, hc, ↓reduceIte, map_add, map_zsmul, smul_eq_mul]
          dsimp only [wrap]
          rw [wrap_add_mul]
        · simp only [kind_new, hc, ↓reduceIte]
          have hbc_eq : ∀ y, b_new c y = b c y := fun y ↦ by simp [b_new, hc]
          have hkc := hkind c
          cases hk : kind c with
          | none =>
            rw [hk] at hkc
            obtain ⟨q, hq1, hq⟩ := hkc
            exact ⟨q, hq1, fun y z ↦ by simp only [hbc_eq]; exact hq y z⟩
          | some j =>
            rw [hk] at hkc
            have hj_ne : j ≠ j_star := fun heq ↦
              hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk, heq]⟩)
            have hjS' : j ∈ S' := (Finset.mem_insert.mp hkc.1).resolve_left hj_ne
            exact ⟨hjS', fun y v hv ↦ by simp only [hbc_eq]; exact hkc.2 y v hv⟩
      exact ih b_new kind_new htile_new hkind_new
    · let kind_new : R_type → Option (Fin r) := fun c ↦
        if c ∈ R_star then none else kind c
      refine ih b kind_new htile fun c ↦ ?_
      have hc_not : c ∉ R_star := fun hc ↦ hR ⟨c, hc⟩
      simp only [kind_new, hc_not, ↓reduceIte]
      have hkc := hkind c
      cases hk : kind c with
      | none => rw [hk] at hkc; exact hkc
      | some j =>
        rw [hk] at hkc
        have hj_ne : j ≠ j_star := fun heq ↦
          hc_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk, heq]⟩)
        exact ⟨(Finset.mem_insert.mp hkc.1).resolve_left hj_ne, hkc.2⟩

/-- Main periodic replacement theorem: if a finite family of finite tiles
`F : Fin k → Finset (Fin d → ℤ)` admits a piecewise codimension-one periodic joint co-tile,
then it admits a fully periodic joint co-tile. -/
theorem exists_fullyPeriodic_isJointCotile_of_isPiecewiseCodimOnePeriodic {d k : ℕ}
    (F : Fin k → Finset (Fin d → ℤ)) {A : Set (Fin d → ℤ)}
    (hA : IsJointCotile F A) (hper : IsPiecewiseCodimOnePeriodic A) :
    ∃ A' : Set (Fin d → ℤ),
      IsJointCotile F A' ∧ IsFullyPeriodic (Set.indicator A' (fun _ ↦ (1 : ℝ))) := by
  classical
  by_cases hk : k = 0
  · subst hk
    refine ⟨Set.univ, fun i ↦ Fin.elim0 i, ?_⟩
    rw [isFullyPeriodic_iff_exists_scalar_period]
    exact ⟨1, le_rfl, fun _ _ ↦ rfl⟩
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
    · have hd_eq : d = 0 := by omega
      subst hd_eq
      refine ⟨A, hA, ?_⟩
      rw [isFullyPeriodic_iff_exists_scalar_period]
      exact ⟨1, le_rfl, fun x y ↦ by rw [Subsingleton.elim (x + ((1 : ℕ) : ℤ) • y) x]⟩
    · exact ⟨A, hA, isFullyPeriodic_of_isJointCotile_dim_one hk1 F hA⟩
    · obtain ⟨r, q₀, ℓ, P, hq₀1, hℓ_surj, hℓ_pw, hP_disj, hA_eq, hP_per⟩ :=
        piecewise_codimOne_distinct_hyperplanes hd2 hper
      have hQ_pair : ∀ p : Fin r × Fin r, ∃ Qp : ℕ, 1 ≤ Qp ∧
          (p.1 ≠ p.2 → ∀ y : Fin d → ℤ,
            (Qp : ℤ) • y ∈ (LinearMap.ker (ℓ p.1)).toAddSubgroup ⊔
              (LinearMap.ker (ℓ p.2)).toAddSubgroup) := fun p ↦ by
        by_cases hne : p.1 ≠ p.2
        · obtain ⟨Qp, hQp1, hQp⟩ := exists_nsmul_mem_ker_sup_ker
            (linearForm_ne_zero_of_surjective (hℓ_surj p.1))
            (linearForm_ne_zero_of_surjective (hℓ_surj p.2))
            (hℓ_pw hne)
          exact ⟨Qp, hQp1, fun _ ↦ hQp⟩
        · exact ⟨1, le_rfl, fun hcon ↦ absurd hcon hne⟩
      choose Qp hQp1 hQp_mem using hQ_pair
      let Q : ℕ := q₀ * ∏ p : Fin r × Fin r, Qp p
      have hQ1 : 1 ≤ Q := Nat.mul_pos hq₀1 (Finset.prod_pos fun p _ ↦ hQp1 p)
      have hq₀_dvd_Q : q₀ ∣ Q := ⟨∏ p : Fin r × Fin r, Qp p, rfl⟩
      have hQ_sup : ∀ i j : Fin r, i ≠ j → ∀ y : Fin d → ℤ,
          ∃ h₁ ∈ LinearMap.ker (ℓ i), ∃ h₂ ∈ LinearMap.ker (ℓ j),
            (Q : ℤ) • y = (q₀ : ℤ) • h₁ + (q₀ : ℤ) • h₂ := fun i j hij y ↦ by
        have hdvd : Qp (i, j) ∣ ∏ p : Fin r × Fin r, Qp p :=
          Finset.dvd_prod_of_mem Qp (Finset.mem_univ (i, j))
        obtain ⟨t, ht⟩ := hdvd
        obtain ⟨h₁, hh₁, h₂, hh₂, hEq⟩ := AddSubgroup.mem_sup.mp (hQp_mem (i, j) hij ((t : ℤ) • y))
        refine ⟨h₁, hh₁, h₂, hh₂, ?_⟩
        have hmul : (Q : ℤ) • y = (q₀ : ℤ) • ((Qp (i, j) : ℤ) • ((t : ℤ) • y)) := by
          dsimp only [Q]
          rw [ht]
          push_cast
          rw [mul_smul, mul_smul]
        rw [hmul, ← hEq, smul_add]
      let R_type := {c : Fin d → ℤ // c ∈ jtReps d Q}
      have hcoset_excl : ∀ (c : R_type) (i j : Fin r), i ≠ j →
          ∀ y₁ y₂ : Fin d → ℤ,
            c.1 + (Q : ℤ) • y₁ ∈ P i → c.1 + (Q : ℤ) • y₂ ∈ P j → False :=
        fun c i j hij y₁ y₂ hy₁ hy₂ ↦ by
        obtain ⟨h₁, hh₁, h₂, hh₂, hEq⟩ := hQ_sup i j hij (y₂ - y₁)
        let z : Fin d → ℤ := (c.1 + (Q : ℤ) • y₁) + (q₀ : ℤ) • h₁
        have hz₁ : z ∈ P i := (hP_per i (c.1 + (Q : ℤ) • y₁) h₁ hh₁).mpr hy₁
        have hz_eq : z = (c.1 + (Q : ℤ) • y₂) + (q₀ : ℤ) • (-h₂) := by
          dsimp only [z]
          have hdiff : (c.1 + (Q : ℤ) • y₂) - (c.1 + (Q : ℤ) • y₁) = (Q : ℤ) • (y₂ - y₁) := by
            rw [smul_sub]; abel
          have hsplit : (c.1 + (Q : ℤ) • y₂) = (c.1 + (Q : ℤ) • y₁) + (Q : ℤ) • (y₂ - y₁) := by
            rw [← hdiff]; abel
          rw [hsplit, hEq, smul_neg]
          abel
        have hz₂ : z ∈ P j := by
          rw [hz_eq]
          exact (hP_per j (c.1 + (Q : ℤ) • y₂) (-h₂) ((LinearMap.ker (ℓ j)).neg_mem hh₂)).mpr hy₂
        exact Set.disjoint_left.mp (hP_disj hij) hz₁ hz₂
      let b₀ : R_type → (Fin d → ℤ) → Bool := fun c y ↦ decide (c.1 + (Q : ℤ) • y ∈ A)
      have hkind_ex : ∀ c : R_type, ∃ kc : Option (Fin r), match kc with
          | none => ∃ q : ℕ, 1 ≤ q ∧ ∀ y z, b₀ c (y + (q : ℤ) • z) = b₀ c y
          | some j => j ∈ (Finset.univ : Finset (Fin r)) ∧
              ∀ y, ∀ v ∈ LinearMap.ker (ℓ j), b₀ c (y + v) = b₀ c y := fun c ↦ by
        by_cases hmeet : ∃ y₀ : Fin d → ℤ, c.1 + (Q : ℤ) • y₀ ∈ A
        · obtain ⟨y₀, hy₀⟩ := hmeet
          rw [hA_eq, Set.mem_iUnion] at hy₀
          obtain ⟨j, hj⟩ := hy₀
          refine ⟨some j, Finset.mem_univ j, fun y v hv ↦ ?_⟩
          have hiff : ∀ z : Fin d → ℤ, c.1 + (Q : ℤ) • z ∈ A ↔ c.1 + (Q : ℤ) • z ∈ P j :=
            fun z ↦ by
              rw [hA_eq, Set.mem_iUnion]
              refine ⟨?_, fun hz ↦ ⟨j, hz⟩⟩
              rintro ⟨i, hi⟩
              by_cases hij : i = j
              · rwa [← hij]
              · exact absurd hi (fun hci ↦ hcoset_excl c i j hij z y₀ hci hj)
          have hper_j : b₀ c (y + v) = b₀ c y := by
            dsimp only [b₀]
            rw [decide_eq_decide, hiff (y + v), hiff y]
            obtain ⟨t, ht⟩ := hq₀_dvd_Q
            have hQv : (Q : ℤ) • v = (q₀ : ℤ) • ((t : ℤ) • v) := by
              rw [ht, Nat.cast_mul, mul_smul]
            have hadd : c.1 + (Q : ℤ) • (y + v) =
                (c.1 + (Q : ℤ) • y) + (q₀ : ℤ) • ((t : ℤ) • v) := by
              rw [smul_add, hQv, ← add_assoc]
            rw [hadd]
            exact hP_per j (c.1 + (Q : ℤ) • y) ((t : ℤ) • v) ((LinearMap.ker (ℓ j)).smul_mem _ hv)
          exact hper_j
        · refine ⟨none, 1, le_rfl, fun y z ↦ ?_⟩
          have hf1 : c.1 + (Q : ℤ) • (y + ((1 : ℕ) : ℤ) • z) ∉ A := fun hmem ↦ hmeet ⟨_, hmem⟩
          have hf2 : c.1 + (Q : ℤ) • y ∉ A := fun hmem ↦ hmeet ⟨_, hmem⟩
          dsimp only [b₀]
          rw [decide_eq_false hf1, decide_eq_false hf2]
      choose kind₀ hkind₀ using hkind_ex
      have htile₀ : ∀ (i : Fin k) (r₀ : R_type) (y : Fin d → ℤ),
          ∑ f ∈ F i,
            (if b₀ (jtRem Q hQ1 (r₀.1 - f)) (y + jtQuot Q (r₀.1 - f)) then (1 : ℕ) else 0) =
            1 := fun i r₀ y ↦ by
        have hcomp := (isComplement_iff_finConv_indicator_nat (F i) A).mp (hA i)
          (r₀.1 + (Q : ℤ) • y)
        rw [finConv_apply] at hcomp
        refine Eq.trans (Finset.sum_congr rfl fun f _ ↦ ?_) hcomp
        have hsub : (r₀.1 + (Q : ℤ) • y) - f =
            (jtRem Q hQ1 (r₀.1 - f)).1 + (Q : ℤ) • (y + jtQuot Q (r₀.1 - f)) := by
          have hs := eq_jtRem_add_smul_jtQuot hQ1 (r₀.1 - f)
          rw [smul_add]
          calc r₀.1 + (Q : ℤ) • y - f = (r₀.1 - f) + (Q : ℤ) • y := by abel
            _ = ((jtRem Q hQ1 (r₀.1 - f)).1 + (Q : ℤ) • jtQuot Q (r₀.1 - f)) + (Q : ℤ) • y := by
                rw [← hs]
            _ = (jtRem Q hQ1 (r₀.1 - f)).1 + ((Q : ℤ) • y + (Q : ℤ) • jtQuot Q (r₀.1 - f)) := by
                abel
        rw [hsub, Set.indicator_apply]
        dsimp only [b₀]
        simp
      obtain ⟨b', htile', hper'⟩ :=
        eliminate_hyperplanes hQ1 F ℓ hℓ_surj hℓ_pw Finset.univ b₀ kind₀ htile₀ hkind₀
      choose qc hqc1 hqc using hper'
      let P_all : ℕ := ∏ c : R_type, qc c
      have hP_all1 : 1 ≤ P_all := Nat.succ_le_of_lt (Finset.prod_pos fun c _ ↦ hqc1 c)
      let A' : Set (Fin d → ℤ) := {x | b' (jtRem Q hQ1 x) (jtQuot Q x) = true}
      refine ⟨A', ?_, ?_⟩
      · rw [isJointCotile_iff]
        intro i
        rw [isComplement_iff_finConv_indicator_nat]
        intro x
        rw [finConv_apply]
        let r₀ : R_type := jtRem Q hQ1 x
        let y : Fin d → ℤ := jtQuot Q x
        have hx : x = r₀.1 + (Q : ℤ) • y := eq_jtRem_add_smul_jtQuot hQ1 x
        have hsum := htile' i r₀ y
        refine Eq.trans (Finset.sum_congr rfl fun f _ ↦ ?_) hsum
        have hsub : x - f = (jtRem Q hQ1 (r₀.1 - f)).1 + (Q : ℤ) • (y + jtQuot Q (r₀.1 - f)) := by
          have hs := eq_jtRem_add_smul_jtQuot hQ1 (r₀.1 - f)
          rw [hx, smul_add]
          calc r₀.1 + (Q : ℤ) • y - f = (r₀.1 - f) + (Q : ℤ) • y := by abel
            _ = ((jtRem Q hQ1 (r₀.1 - f)).1 + (Q : ℤ) • jtQuot Q (r₀.1 - f)) + (Q : ℤ) • y := by
                rw [← hs]
            _ = (jtRem Q hQ1 (r₀.1 - f)).1 + ((Q : ℤ) • y + (Q : ℤ) • jtQuot Q (r₀.1 - f)) := by
                abel
        rw [Set.indicator_apply]
        have hmem :
            x - f ∈ A' ↔ b' (jtRem Q hQ1 (r₀.1 - f)) (y + jtQuot Q (r₀.1 - f)) = true := by
          dsimp only [A']
          rw [Set.mem_ofPred_eq, hsub, jtRem_add_smul hQ1, jtQuot_add_smul hQ1]
        exact if_congr hmem rfl rfl
      · rw [isFullyPeriodic_iff_exists_scalar_period]
        refine ⟨Q * P_all, Nat.mul_pos hQ1 hP_all1, fun x z ↦ ?_⟩
        have hshift : x + ((Q * P_all : ℕ) : ℤ) • z =
            (jtRem Q hQ1 x).1 + (Q : ℤ) • (jtQuot Q x + (P_all : ℤ) • z) := by
          have hx := eq_jtRem_add_smul_jtQuot hQ1 x
          conv_lhs => rw [hx]
          push_cast
          rw [smul_add, mul_smul, add_assoc]
        have hmem : x + ((Q * P_all : ℕ) : ℤ) • z ∈ A' ↔ x ∈ A' := by
          dsimp only [A']
          rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hshift, jtRem_add_smul hQ1,
            jtQuot_add_smul hQ1]
          obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem qc (Finset.mem_univ (jtRem Q hQ1 x))
          have hmul : (P_all : ℤ) • z = (qc (jtRem Q hQ1 x) : ℤ) • ((t : ℤ) • z) := by
            dsimp only [P_all]
            rw [ht, Nat.cast_mul, mul_smul]
          rw [hmul, hqc]
        rw [Set.indicator_apply, Set.indicator_apply]
        exact if_congr hmem rfl rfl

end PiecewiseReplacement

/-! ### Section 3: Witnesses -/

section Witnesses

/-- Positive 1D witness: the tile `{0, 2} ⊂ ℤ^1` with co-tile `{ x | x 0 % 4 = 0 ∨ x 0 % 4 = 1 }`
yields full periodicity via `isFullyPeriodic_of_isJointCotile_dim_one`. -/
theorem isFullyPeriodic_dim_one_zero_two :
    let A : Set (Fin 1 → ℤ) := {x | x 0 % 4 = 0 ∨ x 0 % 4 = 1}
    IsFullyPeriodic (Set.indicator A (fun _ ↦ (1 : ℝ))) := by
  intro A
  let F : Fin 1 → Finset (Fin 1 → ℤ) := fun _ ↦ {0, fun _ ↦ 2}
  refine isFullyPeriodic_of_isJointCotile_dim_one (k := 1) le_rfl F (fun i ↦ ?_)
  rw [Fin.eq_zero i, isComplement_iff_existsUnique_sub_mem]
  intro x
  have hmod : x 0 % 4 = 0 ∨ x 0 % 4 = 1 ∨ x 0 % 4 = 2 ∨ x 0 % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · refine ⟨0, ⟨by simp [F], by simp only [A, Set.mem_ofPred_eq, sub_zero]; omega⟩, ?_⟩
    rintro f ⟨hf, hxf⟩
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · rfl
    · simp only [A, Set.mem_ofPred_eq, Pi.sub_apply] at hxf; omega
  · refine ⟨0, ⟨by simp [F], by simp only [A, Set.mem_ofPred_eq, sub_zero]; omega⟩, ?_⟩
    rintro f ⟨hf, hxf⟩
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · rfl
    · simp only [A, Set.mem_ofPred_eq, Pi.sub_apply] at hxf; omega
  · refine ⟨fun _ ↦ 2, ⟨by simp [F], by simp [A]; omega⟩, ?_⟩
    rintro f ⟨hf, hxf⟩
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · simp only [A, Set.mem_ofPred_eq, sub_zero] at hxf; omega
    · rfl
  · refine ⟨fun _ ↦ 2, ⟨by simp [F], by simp [A]; omega⟩, ?_⟩
    rintro f ⟨hf, hxf⟩
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · simp only [A, Set.mem_ofPred_eq, sub_zero] at hxf; omega
    · rfl

private lemma finrank_span_singleton_ne_zero {d : ℕ} {v : Fin d → ℤ} (hv : v ≠ 0) :
    Module.finrank ℤ (Submodule.span ℤ {v}) = 1 := by
  have hli : LinearIndependent ℤ (fun _ : Unit ↦ v) :=
    linearIndependent_unique_iff.mpr (by simp [hv])
  have hr : Set.range (fun _ : Unit ↦ v) = {v} := Set.range_const
  have h := finrank_span_eq_card hli
  rwa [hr, Fintype.card_unit] at h

private lemma hasPeriodSubgroup_indicator_span_vec {d : ℕ} (S : Set (Fin d → ℤ))
    (v : Fin d → ℤ) (hS : ∀ x (c : ℤ), x + c • v ∈ S ↔ x ∈ S) :
    HasPeriodSubgroup (Set.indicator S (fun _ ↦ (1 : ℝ)))
      (Submodule.span ℤ {v}).toAddSubgroup := by
  intro x h hh
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hh
  classical
  rw [Set.indicator_apply, Set.indicator_apply]
  exact if_congr (hS x c) rfl rfl

private def axisPred (a b : ℤ) : Prop :=
  (a % 2 = 0 ∧ 0 ≤ b ∧ b % 4 = 0) ∨
  (a % 2 = 1 ∧ b < 0 ∧ b % 4 = 0) ∨
  (a % 2 = 0 ∧ 0 ≤ a ∧ b % 4 = 1) ∨
  (a % 2 = 0 ∧ a < 0 ∧ b % 4 = 3)

private lemma axisPred_iff (a b : ℤ) :
    axisPred a b ↔
      (a % 2 = 0 ∧ 0 ≤ b ∧ b % 4 = 0) ∨
      (a % 2 = 1 ∧ b < 0 ∧ b % 4 = 0) ∨
      (a % 2 = 0 ∧ 0 ≤ a ∧ b % 4 = 1) ∨
      (a % 2 = 0 ∧ a < 0 ∧ b % 4 = 3) :=
  Iff.rfl

private lemma axisPred_tile_unique (a b : ℤ) :
    ∃! p : Bool × Bool,
      axisPred (a - if p.1 then 1 else 0) (b - if p.2 then 2 else 0) := by
  have hm2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hm4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases hm2 with ha | ha <;> rcases hm4 with hb | hb | hb | hb
  · by_cases hbn : 0 ≤ b
    · refine ⟨(false, false), by simp [axisPred_iff, ha, hbn, hb], ?_⟩
      rintro ⟨i, j⟩ hp; cases i <;> cases j <;>
        first | rfl |
          (simp only [axisPred_iff, ↓reduceIte, Bool.false_eq_true] at hp; omega)
    · refine ⟨(true, false), by simp [axisPred_iff]; omega, ?_⟩
      rintro ⟨i, j⟩ hp; cases i <;> cases j <;>
        first | rfl |
          (simp only [axisPred_iff, ↓reduceIte, Bool.false_eq_true] at hp; omega)
  · by_cases han : 0 ≤ a
    · refine ⟨(false, false), by simp [axisPred_iff, ha, han, hb], ?_⟩
      rintro ⟨i, j⟩ hp; cases i <;> cases j <;>
        first | rfl |
          (simp only [axisPred_iff, ↓reduceIte, Bool.false_eq_true] at hp; omega)
    · refine ⟨(false, true), by simp [axisPred_iff]; omega, ?_⟩
      rintro ⟨i, j⟩ hp; cases i <;> cases j <;>
        first | rfl |
          (simp only [axisPred_iff, ↓reduceIte, Bool.false_eq_true] at hp; omega)
  · by_cases hbn : 0 ≤ b - 2
    · refine ⟨(false, true), by simp [axisPred_iff]; omega, ?_⟩
      rintro ⟨i, j⟩ hp; cases i <;> cases j <;>
        first | rfl |
          (simp only [axisPred_iff, ↓reduceIte, Bool.false_eq_true] at hp; omega)
    · refine ⟨(true, true), by simp [axisPred_iff]; omega, ?_⟩
      rintro ⟨i, j⟩ hp; cases i <;> cases j <;>
        first | rfl |
          (simp only [axisPred_iff, ↓reduceIte, Bool.false_eq_true] at hp; omega)
  · by_cases han : 0 ≤ a
    · refine ⟨(false, true), by simp [axisPred_iff]; omega, ?_⟩
      rintro ⟨i, j⟩ hp; cases i <;> cases j <;>
        first | rfl |
          (simp only [axisPred_iff, ↓reduceIte, Bool.false_eq_true] at hp; omega)
    · refine ⟨(false, false), by simp [axisPred_iff]; omega, ?_⟩
      rintro ⟨i, j⟩ hp; cases i <;> cases j <;>
        first | rfl |
          (simp only [axisPred_iff, ↓reduceIte, Bool.false_eq_true] at hp; omega)
  · by_cases hbn : 0 ≤ b
    · refine ⟨(true, false), by simp [axisPred_iff]; omega, ?_⟩
      rintro ⟨i, j⟩ hp; cases i <;> cases j <;>
        first | rfl |
          (simp only [axisPred_iff, ↓reduceIte, Bool.false_eq_true] at hp; omega)
    · refine ⟨(false, false), by simp [axisPred_iff, ha, hb]; omega, ?_⟩
      rintro ⟨i, j⟩ hp; cases i <;> cases j <;>
        first | rfl |
          (simp only [axisPred_iff, ↓reduceIte, Bool.false_eq_true] at hp; omega)
  · by_cases han : 0 ≤ a - 1
    · refine ⟨(true, false), by simp [axisPred_iff]; omega, ?_⟩
      rintro ⟨i, j⟩ hp; cases i <;> cases j <;>
        first | rfl |
          (simp only [axisPred_iff, ↓reduceIte, Bool.false_eq_true] at hp; omega)
    · refine ⟨(true, true), by simp [axisPred_iff]; omega, ?_⟩
      rintro ⟨i, j⟩ hp; cases i <;> cases j <;>
        first | rfl |
          (simp only [axisPred_iff, ↓reduceIte, Bool.false_eq_true] at hp; omega)
  · by_cases hbn : 0 ≤ b - 2
    · refine ⟨(true, true), by simp [axisPred_iff]; omega, ?_⟩
      rintro ⟨i, j⟩ hp; cases i <;> cases j <;>
        first | rfl |
          (simp only [axisPred_iff, ↓reduceIte, Bool.false_eq_true] at hp; omega)
    · refine ⟨(false, true), by simp [axisPred_iff]; omega, ?_⟩
      rintro ⟨i, j⟩ hp; cases i <;> cases j <;>
        first | rfl |
          (simp only [axisPred_iff, ↓reduceIte, Bool.false_eq_true] at hp; omega)
  · by_cases han : 0 ≤ a - 1
    · refine ⟨(true, true), by simp [axisPred_iff]; omega, ?_⟩
      rintro ⟨i, j⟩ hp; cases i <;> cases j <;>
        first | rfl |
          (simp only [axisPred_iff, ↓reduceIte, Bool.false_eq_true] at hp; omega)
    · refine ⟨(true, false), by simp [axisPred_iff]; omega, ?_⟩
      rintro ⟨i, j⟩ hp; cases i <;> cases j <;>
        first | rfl |
          (simp only [axisPred_iff, ↓reduceIte, Bool.false_eq_true] at hp; omega)

/-- Positive 2D piecewise witness: the tile `F = {(0, 0), (1, 0), (0, 2), (1, 2)}` in `ℤ^2`
admits a piecewise codimension-one periodic joint co-tile `A` built from horizontal and vertical
strips that is not globally codimension-one periodic, and
`exists_fullyPeriodic_isJointCotile_of_isPiecewiseCodimOnePeriodic` produces a fully periodic joint
co-tile `A'` for `F`. -/
theorem exists_fullyPeriodic_of_piecewise_axisLine_variant :
    let F : Fin 1 → Finset (Fin 2 → ℤ) :=
      fun _ ↦ {0, Pi.single 0 1, Pi.single 1 2, Pi.single 0 1 + Pi.single 1 2}
    let A : Set (Fin 2 → ℤ) :=
      {x | (x 0 % 2 = 0 ∧ 0 ≤ x 1 ∧ x 1 % 4 = 0) ∨
           (x 0 % 2 = 1 ∧ x 1 < 0 ∧ x 1 % 4 = 0) ∨
           (x 0 % 2 = 0 ∧ 0 ≤ x 0 ∧ x 1 % 4 = 1) ∨
           (x 0 % 2 = 0 ∧ x 0 < 0 ∧ x 1 % 4 = 3)}
    IsJointCotile F A ∧
      IsPiecewiseCodimOnePeriodic A ∧
      ¬ IsCodimOnePeriodic (Set.indicator A (fun _ ↦ (1 : ℝ))) ∧
      ∃ A' : Set (Fin 2 → ℤ),
        IsJointCotile F A' ∧ IsFullyPeriodic (Set.indicator A' (fun _ ↦ (1 : ℝ))) := by
  intro F A
  have hA_iff : ∀ x : Fin 2 → ℤ, x ∈ A ↔ axisPred (x 0) (x 1) := fun _ ↦ Iff.rfl
  let g : Bool × Bool → Fin 2 → ℤ
    | (false, false) => 0
    | (true, false) => Pi.single 0 1
    | (false, true) => Pi.single 1 2
    | (true, true) => Pi.single 0 1 + Pi.single 1 2
  have hg_mem : ∀ p : Bool × Bool, g p ∈ F 0 := fun p ↦ by
    rcases p with ⟨i, j⟩
    cases i <;> cases j <;> simp [g, F]
  have hmem_g : ∀ f ∈ F 0, ∃ p : Bool × Bool, g p = f := fun f hf ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨(false, false), rfl⟩
    · exact ⟨(true, false), rfl⟩
    · exact ⟨(false, true), rfl⟩
    · exact ⟨(true, true), rfl⟩
  have hg_sub : ∀ (x : Fin 2 → ℤ) (p : Bool × Bool),
      (x - g p) 0 = x 0 - (if p.1 then 1 else 0) ∧
        (x - g p) 1 = x 1 - (if p.2 then 2 else 0) := fun x ⟨i, j⟩ ↦ by
    cases i <;> cases j <;> simp [g]
  have htile : IsJointCotile F A := fun i ↦ by
    rw [Fin.eq_zero i, isComplement_iff_existsUnique_sub_mem]
    intro x
    obtain ⟨p, hp, huniq⟩ := axisPred_tile_unique (x 0) (x 1)
    refine ⟨g p, ⟨hg_mem p, ?_⟩, ?_⟩
    · rw [hA_iff, (hg_sub x p).1, (hg_sub x p).2]; exact hp
    · rintro f ⟨hf, hxf⟩
      obtain ⟨q, rfl⟩ := hmem_g f hf
      rw [hA_iff, (hg_sub x q).1, (hg_sub x q).2] at hxf
      exact congrArg g (huniq q hxf)
  have hpw : IsPiecewiseCodimOnePeriodic A := by
    let P : Fin 4 → Set (Fin 2 → ℤ)
      | 0 => {x | x 0 % 2 = 0 ∧ 0 ≤ x 1 ∧ x 1 % 4 = 0}
      | 1 => {x | x 0 % 2 = 1 ∧ x 1 < 0 ∧ x 1 % 4 = 0}
      | 2 => {x | x 0 % 2 = 0 ∧ 0 ≤ x 0 ∧ x 1 % 4 = 1}
      | 3 => {x | x 0 % 2 = 0 ∧ x 0 < 0 ∧ x 1 % 4 = 3}
    refine ⟨4, P, ?_, ?_, ?_⟩
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (simp only [P, Set.mem_ofPred_eq] at hxi hxj; omega)
    · intro i
      fin_cases i
      · refine ⟨Submodule.span ℤ {![(2 : ℤ), 0]}, ?_, ?_⟩
        · exact finrank_span_singleton_ne_zero (fun h0 ↦ by simpa using congrFun h0 0)
        · exact hasPeriodSubgroup_indicator_span_vec _ _ fun x c ↦ by
            simp only [P, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            omega
      · refine ⟨Submodule.span ℤ {![(2 : ℤ), 0]}, ?_, ?_⟩
        · exact finrank_span_singleton_ne_zero (fun h0 ↦ by simpa using congrFun h0 0)
        · exact hasPeriodSubgroup_indicator_span_vec _ _ fun x c ↦ by
            simp only [P, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            omega
      · refine ⟨Submodule.span ℤ {![(0 : ℤ), 4]}, ?_, ?_⟩
        · exact finrank_span_singleton_ne_zero (fun h0 ↦ by simpa using congrFun h0 1)
        · exact hasPeriodSubgroup_indicator_span_vec _ _ fun x c ↦ by
            simp only [P, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            omega
      · refine ⟨Submodule.span ℤ {![(0 : ℤ), 4]}, ?_, ?_⟩
        · exact finrank_span_singleton_ne_zero (fun h0 ↦ by simpa using congrFun h0 1)
        · exact hasPeriodSubgroup_indicator_span_vec _ _ fun x c ↦ by
            simp only [P, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            omega
    · ext x
      simp only [A, P, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro (h | h | h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr (Or.inl hi))
        · exact Or.inr (Or.inr (Or.inr hi))
  have hnot_codim1 : ¬ IsCodimOnePeriodic (Set.indicator A (fun _ ↦ (1 : ℝ))) := by
    rintro ⟨L, hrank, hper⟩
    have hLne : L ≠ ⊥ := by
      rintro rfl
      simp at hrank
    rw [Submodule.ne_bot_iff] at hLne
    obtain ⟨v, hvL, hv_ne⟩ := hLne
    have hshift : ∀ (c : ℤ) (x : Fin 2 → ℤ), x + c • v ∈ A ↔ x ∈ A := fun c x ↦
      mem_iff_of_indicator_eq (hper x (c • v) (L.smul_mem c hvL))
    have h00_mem : (0 : Fin 2 → ℤ) ∈ A := by
      simp [A]
    let e₁ : Fin 2 → ℤ := fun j ↦ if j = 0 then 0 else 1
    have h01_mem : e₁ ∈ A := by
      simp [A, e₁]
    by_cases hv1 : v 1 = 0
    · have hv0' : v 0 ≠ 0 := fun h0 ↦ hv_ne (by ext j; fin_cases j <;> assumption)
      have hp1 : (e₁ + (1 : ℤ) • v) ∈ A := (hshift 1 e₁).mpr h01_mem
      have hm1 : (e₁ + (-1 : ℤ) • v) ∈ A := (hshift (-1) e₁).mpr h01_mem
      simp only [A, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
        neg_mul, e₁, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
        zero_add, hv1, mul_zero, add_zero] at hp1 hm1
      omega
    · have hc_mem : ∀ c : ℤ, (c • v) ∈ A := fun c ↦ by
        simpa using (hshift c 0).mpr h00_mem
      have hneg : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ s * v 1 < 0 := by
        rcases lt_or_gt_of_ne hv1 with hlt | hgt
        · exact ⟨1, Or.inl rfl, by omega⟩
        · exact ⟨-1, Or.inr rfl, by omega⟩
      obtain ⟨s, hs, hsv1⟩ := hneg
      have h1 := hc_mem s
      have h2 := hc_mem (2 * s)
      rcases hs with rfl | rfl <;>
        simp only [A, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, one_mul, mul_one,
          mul_neg] at h1 h2 <;>
        omega
  exact ⟨htile, hpw, hnot_codim1,
    exists_fullyPeriodic_isJointCotile_of_isPiecewiseCodimOnePeriodic F htile hpw⟩

/-- Negative witness: an empty tile in `ℤ^1` admits no joint co-tile. -/
theorem not_exists_jointCotile_dim_one_empty :
    ¬ ∃ A : Set (Fin 1 → ℤ), IsJointCotile (fun _ : Fin 1 ↦ (∅ : Finset (Fin 1 → ℤ))) A := by
  rintro ⟨A, hA⟩
  have hne := (hA 0).nonempty_left
  simp at hne

/-- Negative witness: `{ x : Fin 1 → ℤ | Even (x 0) }` is not a co-tile of `{0, fun _ ↦ 2}`. -/
theorem not_isJointCotile_singleton_zero_vs_two :
    ¬ IsJointCotile (fun _ : Fin 1 ↦ ({0, fun _ : Fin 1 ↦ 2} : Finset (Fin 1 → ℤ)))
      {x : Fin 1 → ℤ | Even (x 0)} := by
  intro hA
  have h0 := (isComplement_iff_finConv_indicator_nat _ _).mp (hA 0) 0
  simp only [finConv_apply] at h0
  have hne : (0 : Fin 1 → ℤ) ≠ (fun _ : Fin 1 ↦ 2) := fun h ↦ by
    have := congrFun h 0
    norm_num at this
  rw [Finset.sum_pair hne] at h0
  simp at h0

end Witnesses

end

end JointTiling
