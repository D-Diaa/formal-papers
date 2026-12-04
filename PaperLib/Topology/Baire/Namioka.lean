module

public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Ultrafilter

/-!
# Namioka's Joint Continuity Theorem

This module establishes Namioka's joint continuity theorem for separately continuous real-valued
functions on products $A \times X$ where $A$ is locally compact Hausdorff and $X$ is a compact
topological space, together with concrete positive and sharpness witnesses under standard Lean
axioms.

## Main declarations

- `Topology.jointContinuityPoints`, `Topology.isGδ_jointContinuityPoints`,
  `Topology.dense_jointContinuityPoints_of_separatelyContinuous`: the set of joint continuity
  points of a separately continuous map $A \times X \to \mathbb{R}$ contains a dense $G_\delta$
  product subset $D \times X$.
- `Topology.exists_continuousAt_of_separatelyContinuous`,
  `Topology.exists_dense_continuousAt_of_separatelyContinuous`: Namioka's joint continuity
  point existence theorem (and density on open sets).
- `Topology.namiokaCounterexample`: sharpness witness $2xy/(x^2 + y^2)$ showing Namioka's
  theorem fails when $X$ is not compact.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology

namespace Topology

section NamiokaHelpers

private lemma exists_regular_nhds {Z : Type*} [TopologicalSpace Z] [RegularSpace Z]
    {U : Set Z} (hU : IsOpen U) {z : Z} (hz : z ∈ U) :
    ∃ W : Set Z, IsOpen W ∧ z ∈ W ∧ closure W ⊆ U := by
  obtain ⟨F, hFnhds, hFc, hFU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hz)
  exact ⟨interior F, isOpen_interior, mem_interior_iff_mem_nhds.mpr hFnhds,
    (closure_minimal interior_subset hFc).trans hFU⟩

private lemma exists_rect_bdd {K Y : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
    (f : K × Y → ℝ) (hfK : ∀ y : Y, Continuous fun a : K ↦ f (a, y))
    (hfY : ∀ a : K, Continuous fun y : Y ↦ f (a, y)) :
    ∃ (U : Set K) (V : Set Y) (B : ℝ),
      IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧ 0 < B ∧
      ∀ a ∈ U, ∀ y ∈ V, |f (a, y)| ≤ B := by
  by_contra hno
  push Not at hno
  let State := {p : (K × Y) × (Set K × Set Y) //
    p.1.1 ∈ p.2.1 ∧ IsOpen p.2.1 ∧
    p.1.2 ∈ p.2.2 ∧ IsOpen p.2.2}
  have hstep0 : ∃ _ : State, True := by
    obtain ⟨a₀, _, y₀, _, _⟩ :=
      hno univ univ 1 isOpen_univ univ_nonempty isOpen_univ univ_nonempty zero_lt_one
    exact ⟨⟨((a₀, y₀), (univ, univ)), mem_univ _, isOpen_univ, mem_univ _, isOpen_univ⟩, trivial⟩
  have hstep : ∀ (n : ℕ) (s : State),
      ∃ s' : State,
        closure s'.1.2.1 ⊆ s.1.2.1 ∧
        closure s'.1.2.2 ⊆ s.1.2.2 ∧
        ((n + 1 : ℕ) : ℝ) ≤ |f s'.1.1| ∧
        (∀ a ∈ s'.1.2.1, |f (a, s'.1.1.2) - f s'.1.1| < (1 / 2 : ℝ) ^ (n + 1)) := by
    intro n s
    obtain ⟨a', ha'U, y', hy'V, hf'⟩ :=
      hno s.1.2.1 s.1.2.2 ((n + 1 : ℕ) : ℝ) s.2.2.1 ⟨s.1.1.1, s.2.1⟩
        s.2.2.2.2 ⟨s.1.1.2, s.2.2.2.1⟩ (by positivity)
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    let OA : Set K := s.1.2.1 ∩
      {a : K | |f (a, y') - f (a', y')| < (1 / 2 : ℝ) ^ (n + 1)}
    have hOA_open : IsOpen OA := s.2.2.1.inter
      (isOpen_lt ((hfK y').sub continuous_const).abs continuous_const)
    obtain ⟨U', hU', ha'U', hU'cl⟩ := exists_regular_nhds hOA_open ⟨ha'U, by simp⟩
    obtain ⟨V', hV', hy'V', hV'cl⟩ := exists_regular_nhds s.2.2.2.2 hy'V
    refine ⟨⟨((a', y'), (U', V')), ha'U', hU', hy'V', hV'⟩,
      hU'cl.trans inter_subset_left, hV'cl, hf'.le, fun a ha ↦ (hU'cl (subset_closure ha)).2⟩
  choose s₀ _ using hstep0
  choose step hstepU hstepV hstepF hstepA using hstep
  let seq : ℕ → State := Nat.rec s₀ step
  have hU_le : ∀ {i j : ℕ}, i ≤ j → (seq j).1.2.1 ⊆ (seq i).1.2.1 := by
    intro i j hij
    induction hij with
    | refl => exact Subset.rfl
    | step _ ih => exact (subset_closure.trans (hstepU _ _)).trans ih
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨a_star, _, ha_lim⟩ := isCompact_univ.ultrafilter_le_nhds
    (𝒰.map fun n ↦ (seq n).1.1.1)
    (Filter.le_principal_iff.mpr (Eventually.of_forall fun x : K ↦ mem_univ x))
  have ha_star_mem : ∀ N : ℕ, a_star ∈ closure (seq N).1.2.1 := by
    intro N
    refine isClosed_closure.mem_of_tendsto ha_lim ?_
    filter_upwards [h𝒰_le (eventually_ge_atTop N)] with n hn
    exact subset_closure (hU_le hn (seq n).2.1)
  have ha_diag : ∀ n : ℕ,
      |f (a_star, (seq (n + 1)).1.1.2) - f ((seq (n + 1)).1.1)| ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have hle_set : closure (seq (n + 1)).1.2.1 ⊆
        {a : K | |f (a, (seq (n + 1)).1.1.2) - f ((seq (n + 1)).1.1)| ≤ (1 / 2 : ℝ) ^ (n + 1)} :=
      closure_minimal (fun a ha ↦ (hstepA n (seq n) a ha).le)
        (isClosed_le ((hfK _).sub continuous_const).abs continuous_const)
    exact hle_set (ha_star_mem (n + 1))
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (hfY a_star).continuousOn
  obtain ⟨M', hM'⟩ := isCompact_univ.bddBelow_image (hfY a_star).continuousOn
  let B : ℝ := max |M| |M'| + 2
  have hB_abs : ∀ y : Y, |f (a_star, y)| ≤ max |M| |M'| := by
    intro y
    rw [abs_le]
    have h1 := hM' (mem_image_of_mem _ (mem_univ y))
    have h2 := hM (mem_image_of_mem _ (mem_univ y))
    refine ⟨?_, ?_⟩
    · have := neg_abs_le M'; have := le_max_right |M| |M'|; linarith
    · have := le_abs_self M; have := le_max_left |M| |M'|; linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt B
  have hev_ge : ∀ᶠ n in (𝒰 : Filter ℕ), (N₀ : ℝ) ≤ |f (a_star, (seq (n + 1)).1.1.2)| := by
    filter_upwards [h𝒰_le (eventually_ge_atTop N₀)] with n hn
    have hFn : ((n + 1 : ℕ) : ℝ) ≤ |f ((seq (n + 1)).1.1)| := hstepF n (seq n)
    have hpow1 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have htri : |f ((seq (n + 1)).1.1)| ≤
        |f (a_star, (seq (n + 1)).1.1.2) - f ((seq (n + 1)).1.1)| +
          |f (a_star, (seq (n + 1)).1.1.2)| := by
      simpa [abs_sub_comm] using
        abs_sub_le (f ((seq (n + 1)).1.1)) (f (a_star, (seq (n + 1)).1.1.2)) 0
    have hNle : (N₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - 1 := by
      have : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      push_cast; linarith
    linarith [ha_diag n]
  obtain ⟨n, hn⟩ := hev_ge.exists
  have hleB := hB_abs (seq (n + 1)).1.1.2
  linarith

private lemma exists_rect_osc_le_of_bounded {K Y : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
    (f : K × Y → ℝ) (hfK : ∀ y : Y, Continuous fun a : K ↦ f (a, y))
    (hfY : ∀ a : K, Continuous fun y : Y ↦ f (a, y))
    (hfb : ∀ p : K × Y, |f p| ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ (U : Set K) (V : Set Y), IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧
      ∀ a ∈ U, ∀ y ∈ V, ∀ b ∈ U, ∀ z ∈ V, |f (a, y) - f (b, z)| < η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / η)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    have : (0 : ℝ) < 4 / η := by positivity
    linarith
  have h4N : 4 / (N : ℝ) < η := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    have := (div_lt_iff₀ hη).mp hN
    linarith
  let O : Fin N → Set ℝ := fun i ↦
    Ioo (-1 + (i : ℝ) * (2 / (N : ℝ)) - 1 / (N : ℝ))
        (-1 + ((i : ℝ) + 1) * (2 / (N : ℝ)) + 1 / (N : ℝ))
  have hO_diam : ∀ i : Fin N, ∀ u ∈ O i, ∀ v ∈ O i, |u - v| < η := by
    intro i u hu v hv
    rw [abs_lt]
    simp only [O, mem_Ioo] at hu hv
    have hwidth : (-1 + ((i : ℝ) + 1) * (2 / (N : ℝ)) + 1 / (N : ℝ)) -
        (-1 + (i : ℝ) * (2 / (N : ℝ)) - 1 / (N : ℝ)) = 4 / (N : ℝ) := by ring
    constructor <;> linarith
  have hO_cover : ∀ t : ℝ, |t| ≤ 1 → ∃ i : Fin N, t ∈ O i := by
    intro t ht
    rw [abs_le] at ht
    have hstep : 0 < 2 / (N : ℝ) := by positivity
    let m := min (N - 1) ⌊(t + 1) / (2 / (N : ℝ))⌋₊
    refine ⟨⟨m, Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hNpos Nat.one_pos)⟩, ?_⟩
    simp only [O, mem_Ioo]
    have hfl_nonneg : 0 ≤ (t + 1) / (2 / (N : ℝ)) := div_nonneg (by linarith) hstep.le
    by_cases hcase : ⌊(t + 1) / (2 / (N : ℝ))⌋₊ ≤ N - 1
    · dsimp only [m]
      rw [min_eq_right hcase]
      have hlo' : (⌊(t + 1) / (2 / (N : ℝ))⌋₊ : ℝ) * (2 / (N : ℝ)) ≤ t + 1 :=
        (le_div_iff₀ hstep).mp (Nat.floor_le hfl_nonneg)
      have hhi' : t + 1 < ((⌊(t + 1) / (2 / (N : ℝ))⌋₊ : ℝ) + 1) * (2 / (N : ℝ)) :=
        (div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one _)
      have h1N : (0 : ℝ) < 1 / (N : ℝ) := by positivity
      constructor <;> linarith
    · push Not at hcase
      dsimp only [m]
      rw [min_eq_left hcase.le]
      have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_of_lt hNpos), Nat.cast_one]
      have hle : (N : ℝ) ≤ (⌊(t + 1) / (2 / (N : ℝ))⌋₊ : ℝ) := by
        exact_mod_cast (by omega : N ≤ ⌊(t + 1) / (2 / (N : ℝ))⌋₊)
      have hNle : (N : ℝ) * (2 / (N : ℝ)) ≤ t + 1 :=
        (le_div_iff₀ hstep).mp (hle.trans (Nat.floor_le hfl_nonneg))
      have hNmul : (N : ℝ) * (2 / (N : ℝ)) = 2 := mul_div_cancel₀ 2 (Nat.cast_ne_zero.mpr hNpos.ne')
      have h1N : (0 : ℝ) < 1 / (N : ℝ) := by positivity
      rw [hNm1]
      constructor
      · have : ((N : ℝ) - 1) * (2 / (N : ℝ)) = 2 - 2 / (N : ℝ) := by
          field_simp [Nat.cast_ne_zero.mpr hNpos.ne']
        linarith
      · have : ((N : ℝ) - 1 + 1) * (2 / (N : ℝ)) = 2 := by simpa using hNmul
        linarith
  let HasCover : ℕ → Prop := fun k ↦
    1 ≤ k ∧ ∃ (I : Fin k → Fin N) (U : Set K) (V : Set Y),
      IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧
      ∀ a ∈ U, ∀ y ∈ V, ∃ r : Fin k, f (a, y) ∈ O (I r)
  have hex : ∃ k, HasCover k :=
    ⟨N, hNpos, id, univ, univ, isOpen_univ, univ_nonempty, isOpen_univ, univ_nonempty,
      fun a _ y _ ↦ hO_cover (f (a, y)) (hfb (a, y))⟩
  classical
  let k := Nat.find hex
  obtain ⟨hk1, I, U₀, V₀, hU₀, hU₀ne, hV₀, hV₀ne, hcov⟩ := Nat.find_spec hex
  by_cases hk_eq : k = 1
  · refine ⟨U₀, V₀, hU₀, hU₀ne, hV₀, hV₀ne, fun a ha y hy b hb z hz ↦ ?_⟩
    obtain ⟨r₁, hr₁⟩ := hcov a ha y hy
    obtain ⟨r₂, hr₂⟩ := hcov b hb z hz
    have hr_eq : r₁ = r₂ := Fin.ext (by omega)
    subst hr_eq
    exact hO_diam (I r₁) (f (a, y)) hr₁ (f (b, z)) hr₂
  · exfalso
    have hk2 : 2 ≤ k := by omega
    let F : Fin k → Set ℝ := fun r ↦ (⋃ (j : Fin k) (_ : j ≠ r), O (I j))ᶜ
    have hF_closed : ∀ r : Fin k, IsClosed (F r) := fun r ↦
      isClosed_compl_iff.mpr (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo)
    have hF_disj : ∀ r₀ r₁ : Fin k, r₀ ≠ r₁ → ∀ t : ℝ,
        (∃ j : Fin k, t ∈ O (I j)) → t ∈ F r₀ → t ∈ F r₁ → False := by
      intro r₀ r₁ hne t ⟨j, hj⟩ ht₀ ht₁
      simp only [F, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and] at ht₀ ht₁
      have hjr₀ : j = r₀ := by
        by_contra hjne
        exact ht₀ j hjne hj
      subst hjr₀
      exact ht₁ j hne hj
    have hex_pt : ∀ (U : Set K) (V : Set Y), IsOpen U → U.Nonempty → U ⊆ U₀ →
        IsOpen V → V.Nonempty → V ⊆ V₀ → ∀ r : Fin k,
        ∃ a ∈ U, ∃ y ∈ V, f (a, y) ∈ F r := by
      intro U V hU hUne hUU₀ hV hVne hVV₀ r
      by_contra hno
      push Not at hno
      refine Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, ?_⟩
      have hk_succ : k - 1 + 1 = k := by omega
      let r' : Fin (k - 1 + 1) := r.cast hk_succ.symm
      let e : Fin (k - 1) ↪ Fin k :=
        (Fin.succAboveEmb r').trans (Fin.castOrderIso hk_succ).toEmbedding
      refine ⟨fun j ↦ I (e j), U, V, hU, hUne, hV, hVne, fun a ha y hy ↦ ?_⟩
      have hnot : f (a, y) ∉ F r := hno a ha y hy
      simp only [F, mem_compl_iff, not_not, mem_iUnion, exists_prop] at hnot
      obtain ⟨j, hjne, hjmem⟩ := hnot
      have hjne' : j.cast hk_succ.symm ≠ r' := by
        intro h
        have hval : j.1 = r.1 := by simpa [r'] using congrArg Fin.val h
        exact hjne (Fin.ext hval)
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjne'
      have hei : e i = j := by
        ext
        simpa [e] using congrArg Fin.val hi
      refine ⟨i, ?_⟩
      dsimp only
      rw [hei]
      exact hjmem
    let State := {p : (K × Y) × (Set K × Set Y) //
      p.1.1 ∈ p.2.1 ∧ IsOpen p.2.1 ∧ closure p.2.1 ⊆ U₀ ∧
      p.1.2 ∈ p.2.2 ∧ IsOpen p.2.2 ∧ closure p.2.2 ⊆ V₀}
    have hstep0 : ∃ s : State, f s.1.1 ∈ F ⟨0 % k, Nat.mod_lt 0 (by omega)⟩ := by
      obtain ⟨a₀, ha₀U, y₀, hy₀V, hf₀⟩ :=
        hex_pt U₀ V₀ hU₀ hU₀ne Subset.rfl hV₀ hV₀ne Subset.rfl ⟨0 % k, Nat.mod_lt 0 (by omega)⟩
      obtain ⟨U, hU, ha₀, hUcl⟩ := exists_regular_nhds hU₀ ha₀U
      obtain ⟨V, hV, hy₀, hVcl⟩ := exists_regular_nhds hV₀ hy₀V
      exact ⟨⟨((a₀, y₀), (U, V)), ha₀, hU, hUcl, hy₀, hV, hVcl⟩, hf₀⟩
    have hstep : ∀ (n : ℕ) (s : State),
        ∃ s' : State,
          closure s'.1.2.1 ⊆ s.1.2.1 ∧
          closure s'.1.2.2 ⊆ s.1.2.2 ∧
          f s'.1.1 ∈ F ⟨(n + 1) % k, Nat.mod_lt (n + 1) (by omega)⟩ ∧
          (∀ a ∈ s'.1.2.1, |f (a, s'.1.1.2) - f s'.1.1| < (1 / 2 : ℝ) ^ (n + 1)) ∧
          (∀ y ∈ s'.1.2.2, |f (s'.1.1.1, y) - f s'.1.1| < (1 / 2 : ℝ) ^ (n + 1)) := by
      intro n s
      have hUn_sub : s.1.2.1 ⊆ U₀ := subset_closure.trans s.2.2.2.1
      have hVn_sub : s.1.2.2 ⊆ V₀ := subset_closure.trans s.2.2.2.2.2.2
      obtain ⟨a', ha'U, y', hy'V, hf'⟩ :=
        hex_pt s.1.2.1 s.1.2.2 s.2.2.1 ⟨s.1.1.1, s.2.1⟩ hUn_sub
          s.2.2.2.2.2.1 ⟨s.1.1.2, s.2.2.2.2.1⟩ hVn_sub
          ⟨(n + 1) % k, Nat.mod_lt (n + 1) (by omega)⟩
      have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
      let OA : Set K := s.1.2.1 ∩ {a : K | |f (a, y') - f (a', y')| < (1 / 2 : ℝ) ^ (n + 1)}
      have hOA_open : IsOpen OA := s.2.2.1.inter
        (isOpen_lt ((hfK y').sub continuous_const).abs continuous_const)
      obtain ⟨U', hU', ha'U', hU'cl⟩ := exists_regular_nhds hOA_open ⟨ha'U, by simp⟩
      let OV : Set Y := s.1.2.2 ∩ {y : Y | |f (a', y) - f (a', y')| < (1 / 2 : ℝ) ^ (n + 1)}
      have hOV_open : IsOpen OV := s.2.2.2.2.2.1.inter
        (isOpen_lt ((hfY a').sub continuous_const).abs continuous_const)
      obtain ⟨V', hV', hy'V', hV'cl⟩ := exists_regular_nhds hOV_open ⟨hy'V, by simp⟩
      refine ⟨⟨((a', y'), (U', V')), ha'U', hU', (hU'cl.trans inter_subset_left).trans hUn_sub,
        hy'V', hV', (hV'cl.trans inter_subset_left).trans hVn_sub⟩,
        hU'cl.trans inter_subset_left, hV'cl.trans inter_subset_left, hf',
        fun a ha ↦ (hU'cl (subset_closure ha)).2, fun y hy ↦ (hV'cl (subset_closure hy)).2⟩
    choose s₀ hs₀ using hstep0
    choose step hstepU hstepV hstepF hstepA hstepY using hstep
    let seq : ℕ → State := Nat.rec s₀ step
    have hU_le : ∀ {i j : ℕ}, i ≤ j → (seq j).1.2.1 ⊆ (seq i).1.2.1 := by
      intro i j hij
      induction hij with
      | refl => exact Subset.rfl
      | step _ ih => exact (subset_closure.trans (hstepU _ _)).trans ih
    have hV_le : ∀ {i j : ℕ}, i ≤ j → (seq j).1.2.2 ⊆ (seq i).1.2.2 := by
      intro i j hij
      induction hij with
      | refl => exact Subset.rfl
      | step _ ih => exact (subset_closure.trans (hstepV _ _)).trans ih
    have hF_mem : ∀ n : ℕ, f (seq n).1.1 ∈ F ⟨n % k, Nat.mod_lt n (by omega)⟩ := by
      intro n
      cases n with
      | zero => exact hs₀
      | succ m => exact hstepF m (seq m)
    have hinf_mod : ∃ r₁ : Fin k, {n : ℕ | n % k = r₁.1}.Infinite := by
      by_contra hfin
      push Not at hfin
      have huniv_fin : (univ : Set ℕ).Finite := by
        have huniv_eq : (univ : Set ℕ) = ⋃ r : Fin k, {n : ℕ | n % k = r.1} := by
          ext n
          simp only [mem_univ, mem_ofPred_eq, mem_iUnion, true_iff]
          exact ⟨⟨n % k, Nat.mod_lt n (by omega)⟩, rfl⟩
        rw [huniv_eq]
        exact finite_iUnion fun r ↦ hfin r
      exact infinite_univ huniv_fin
    obtain ⟨r₁, hr₁_inf⟩ := hinf_mod
    have hne_bot : (atTop ⊓ 𝓟 {n : ℕ | n % k = r₁.1}).NeBot := by
      rw [inf_principal_neBot_iff]
      intro U hU
      obtain ⟨N, hN⟩ := mem_atTop_sets.mp hU
      obtain ⟨n, hnr, hNn⟩ := hr₁_inf.exists_gt N
      exact ⟨n, hN n hNn.le, hnr⟩
    let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {n : ℕ | n % k = r₁.1})
    have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop ⊓ 𝓟 {n : ℕ | n % k = r₁.1} := Ultrafilter.of_le _
    have h𝒰_top : (𝒰 : Filter ℕ) ≤ atTop := h𝒰_le.trans inf_le_left
    have h𝒰_mod : ∀ᶠ n in (𝒰 : Filter ℕ), n % k = r₁.1 :=
      (h𝒰_le.trans inf_le_right) (mem_principal_self _)
    obtain ⟨a_star, _, ha_lim⟩ := (isCompact_univ : IsCompact (univ : Set K)).ultrafilter_le_nhds
      (𝒰.map fun n ↦ (seq n).1.1.1)
      (Filter.le_principal_iff.mpr (Eventually.of_forall fun a : K ↦ mem_univ a))
    obtain ⟨y_star, _, hy_lim⟩ := (isCompact_univ : IsCompact (univ : Set Y)).ultrafilter_le_nhds
      (𝒰.map fun n ↦ (seq (n + 1)).1.1.2)
      (Filter.le_principal_iff.mpr (Eventually.of_forall fun y : Y ↦ mem_univ y))
    have ha_star_mem : ∀ N : ℕ, a_star ∈ closure (seq N).1.2.1 := by
      intro N
      refine isClosed_closure.mem_of_tendsto ha_lim ?_
      filter_upwards [h𝒰_top (eventually_ge_atTop N)] with n hn
      exact subset_closure (hU_le hn (seq n).2.1)
    have hy_star_mem : ∀ N : ℕ, y_star ∈ closure (seq N).1.2.2 := by
      intro N
      refine isClosed_closure.mem_of_tendsto hy_lim ?_
      filter_upwards [h𝒰_top (eventually_ge_atTop N)] with n hn
      exact subset_closure (hV_le (hn.trans (Nat.le_succ n)) (seq (n + 1)).2.2.2.2.1)
    have ha_diag : ∀ n : ℕ,
        |f (a_star, (seq (n + 1)).1.1.2) - f ((seq (n + 1)).1.1)| ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      intro n
      have hle_set : closure (seq (n + 1)).1.2.1 ⊆
          {a : K | |f (a, (seq (n + 1)).1.1.2) - f ((seq (n + 1)).1.1)| ≤ (1 / 2 : ℝ) ^ (n + 1)} :=
        closure_minimal (fun a ha ↦ (hstepA n (seq n) a ha).le)
          (isClosed_le ((hfK _).sub continuous_const).abs continuous_const)
      exact hle_set (ha_star_mem (n + 1))
    have hy_diag : ∀ n : ℕ,
        |f ((seq n).1.1.1, y_star) - f ((seq n).1.1)| ≤ 2 * (1 / 2 : ℝ) ^ n := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [pow_zero, mul_one]
        have h1 := hfb ((seq 0).1.1.1, y_star)
        have h2 := hfb ((seq 0).1.1)
        calc |f ((seq 0).1.1.1, y_star) - f ((seq 0).1.1)|
            ≤ |f ((seq 0).1.1.1, y_star)| + |f ((seq 0).1.1)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add h1 h2
          _ = 2 := by norm_num
      · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        have hle_set : closure (seq (p + 1)).1.2.2 ⊆
            {y : Y | |f ((seq (p + 1)).1.1.1, y) - f ((seq (p + 1)).1.1)| ≤
              (1 / 2 : ℝ) ^ (p + 1)} :=
          closure_minimal (fun y hy ↦ (hstepY p (seq p) y hy).le)
            (isClosed_le ((hfY _).sub continuous_const).abs continuous_const)
        have hle1 : |f ((seq (p + 1)).1.1.1, y_star) - f ((seq (p + 1)).1.1)| ≤
            (1 / 2 : ℝ) ^ (p + 1) := hle_set (hy_star_mem (p + 1))
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (p + 1) := by positivity
        rw [Nat.succ_eq_add_one]
        nlinarith
    have hpow_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 𝒰 (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mono_left h𝒰_top
    have hpow_succ_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 𝒰 (𝓝 0) := by
      simpa [pow_succ'] using hpow_lim.const_mul (1 / 2 : ℝ)
    have hpow_two_lim : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n) 𝒰 (𝓝 0) := by
      simpa using hpow_lim.const_mul (2 : ℝ)
    have hlim_r₀ : Tendsto (fun n : ℕ ↦ f ((seq (n + 1)).1.1)) 𝒰 (𝓝 (f (a_star, y_star))) := by
      have h1 : Tendsto (fun n : ℕ ↦ f (a_star, (seq (n + 1)).1.1.2)) 𝒰 (𝓝 (f (a_star, y_star))) :=
        (hfY a_star).continuousAt.tendsto.comp hy_lim
      rw [Metric.tendsto_nhds] at h1 ⊢
      intro δ hδ
      have hδ2 : 0 < δ / 2 := half_pos hδ
      filter_upwards [h1 (δ / 2) hδ2,
        Metric.tendsto_nhds.mp hpow_succ_lim (δ / 2) hδ2] with n hn1 hn2
      rw [Real.dist_eq] at hn1 hn2 ⊢
      have hpos : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
      rw [abs_of_nonneg (by linarith)] at hn2
      have htri : |f ((seq (n + 1)).1.1) - f (a_star, y_star)| ≤
          |f (a_star, (seq (n + 1)).1.1.2) - f ((seq (n + 1)).1.1)| +
            |f (a_star, (seq (n + 1)).1.1.2) - f (a_star, y_star)| := by
        have := abs_sub_le (f ((seq (n + 1)).1.1)) (f (a_star, (seq (n + 1)).1.1.2))
          (f (a_star, y_star))
        linarith [abs_sub_comm (f ((seq (n + 1)).1.1)) (f (a_star, (seq (n + 1)).1.1.2))]
      linarith [ha_diag n]
    have hlim_r₁ : Tendsto (fun n : ℕ ↦ f ((seq n).1.1)) 𝒰 (𝓝 (f (a_star, y_star))) := by
      have h1 : Tendsto (fun n : ℕ ↦ f ((seq n).1.1.1, y_star)) 𝒰 (𝓝 (f (a_star, y_star))) :=
        (hfK y_star).continuousAt.tendsto.comp ha_lim
      rw [Metric.tendsto_nhds] at h1 ⊢
      intro δ hδ
      have hδ2 : 0 < δ / 2 := half_pos hδ
      filter_upwards [h1 (δ / 2) hδ2,
        Metric.tendsto_nhds.mp hpow_two_lim (δ / 2) hδ2] with n hn1 hn2
      rw [Real.dist_eq] at hn1 hn2 ⊢
      have hpos : 0 ≤ 2 * (1 / 2 : ℝ) ^ n := by positivity
      rw [abs_of_nonneg (by linarith)] at hn2
      have htri : |f ((seq n).1.1) - f (a_star, y_star)| ≤
          |f ((seq n).1.1.1, y_star) - f ((seq n).1.1)| +
            |f ((seq n).1.1.1, y_star) - f (a_star, y_star)| := by
        have := abs_sub_le (f ((seq n).1.1)) (f ((seq n).1.1.1, y_star)) (f (a_star, y_star))
        linarith [abs_sub_comm (f ((seq n).1.1)) (f ((seq n).1.1.1, y_star))]
      linarith [hy_diag n]
    let r₀ : Fin k := ⟨(r₁.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hr₀_ne : r₀ ≠ r₁ := by
      intro h
      have hmod : (r₁.1 + 1) % k = r₁.1 := congrArg Fin.val h
      have hlt1 : 1 < k := by omega
      have h1mod : 1 % k = 1 := Nat.mod_eq_of_lt hlt1
      have : (r₁.1 + 1) % k = (r₁.1 % k + 1 % k) % k := Nat.add_mod r₁.1 1 k
      rw [Nat.mod_eq_of_lt r₁.2, h1mod] at this
      have hcases : r₁.1 + 1 < k ∨ r₁.1 + 1 = k := by omega
      rcases hcases with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
      · rw [heq, Nat.mod_self] at hmod; omega
    have hmem_r₀ : f (a_star, y_star) ∈ F r₀ := by
      refine (hF_closed r₀).mem_of_tendsto hlim_r₀ ?_
      filter_upwards [h𝒰_mod] with n hn
      have hmod : ⟨(n + 1) % k, Nat.mod_lt _ (by omega)⟩ = r₀ := by
        ext
        simp only [r₀]
        rw [Nat.add_mod, hn, Nat.mod_eq_of_lt (by omega : 1 < k)]
      simpa [hmod] using hF_mem (n + 1)
    have hmem_r₁ : f (a_star, y_star) ∈ F r₁ := by
      refine (hF_closed r₁).mem_of_tendsto hlim_r₁ ?_
      filter_upwards [h𝒰_mod] with n hn
      have hmod : ⟨n % k, Nat.mod_lt _ (by omega)⟩ = r₁ := Fin.ext hn
      simpa [hmod] using hF_mem n
    have ha_U₀ : a_star ∈ U₀ := (seq 0).2.2.2.1 (ha_star_mem 0)
    have hy_V₀ : y_star ∈ V₀ := (seq 0).2.2.2.2.2.2 (hy_star_mem 0)
    exact hF_disj r₀ r₁ hr₀_ne (f (a_star, y_star)) (hcov a_star ha_U₀ y_star hy_V₀) hmem_r₀ hmem_r₁

private lemma exists_rect_osc_le {K Y : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
    (f : K × Y → ℝ) (hfK : ∀ y : Y, Continuous fun a : K ↦ f (a, y))
    (hfY : ∀ a : K, Continuous fun y : Y ↦ f (a, y))
    {η : ℝ} (hη : 0 < η) :
    ∃ (U : Set K) (V : Set Y), IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧
      ∀ a ∈ U, ∀ y ∈ V, ∀ b ∈ U, ∀ z ∈ V, |f (a, y) - f (b, z)| < η := by
  obtain ⟨U₁, V₁, B, hU₁, ⟨a₁, ha₁⟩, hV₁, ⟨y₁, hy₁⟩, hB, hbound⟩ := exists_rect_bdd f hfK hfY
  obtain ⟨U₂, hU₂, ha₁U₂, hU₂cl⟩ := exists_regular_nhds hU₁ ha₁
  obtain ⟨V₂, hV₂, hy₁V₂, hV₂cl⟩ := exists_regular_nhds hV₁ hy₁
  let K' := closure U₂
  let Y' := closure V₂
  have hK'_comp : CompactSpace K' := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hY'_comp : CompactSpace Y' := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hK'_ne : Nonempty K' := ⟨⟨a₁, subset_closure ha₁U₂⟩⟩
  have hY'_ne : Nonempty Y' := ⟨⟨y₁, subset_closure hy₁V₂⟩⟩
  let g' : K' × Y' → ℝ := fun p ↦ f (p.1.1, p.2.1) / B
  have hg'K : ∀ y : Y', Continuous fun a : K' ↦ g' (a, y) := fun y ↦
    ((hfK y.1).comp continuous_subtype_val).div_const B
  have hg'Y : ∀ a : K', Continuous fun y : Y' ↦ g' (a, y) := fun a ↦
    ((hfY a.1).comp continuous_subtype_val).div_const B
  have hg'b : ∀ p : K' × Y', |g' p| ≤ 1 := by
    intro p
    simp only [g', abs_div, abs_of_pos hB]
    exact (div_le_one hB).mpr (hbound p.1.1 (hU₂cl p.1.2) p.2.1 (hV₂cl p.2.2))
  obtain ⟨U₃, V₃, hU₃, ⟨a₃, ha₃⟩, hV₃, ⟨y₃, hy₃⟩, hosc⟩ :=
    exists_rect_osc_le_of_bounded g' hg'K hg'Y hg'b (div_pos hη hB)
  obtain ⟨O_K, hO_K, hU₃_eq⟩ := isOpen_induced_iff.mp hU₃
  obtain ⟨O_Y, hO_Y, hV₃_eq⟩ := isOpen_induced_iff.mp hV₃
  let U : Set K := O_K ∩ U₂
  let V : Set Y := O_Y ∩ V₂
  have ha₃_O : a₃.1 ∈ O_K := by
    have : a₃ ∈ ((↑) : K' → K) ⁻¹' O_K := hU₃_eq ▸ ha₃
    exact this
  have hy₃_O : y₃.1 ∈ O_Y := by
    have : y₃ ∈ ((↑) : Y' → Y) ⁻¹' O_Y := hV₃_eq ▸ hy₃
    exact this
  have hUne : U.Nonempty := mem_closure_iff.mp a₃.2 O_K hO_K ha₃_O
  have hVne : V.Nonempty := mem_closure_iff.mp y₃.2 O_Y hO_Y hy₃_O
  refine ⟨U, V, hO_K.inter hU₂, hUne, hO_Y.inter hV₂, hVne, fun a ha y hy b hb z hz ↦ ?_⟩
  have haK' : (⟨a, subset_closure ha.2⟩ : K') ∈ U₃ := hU₃_eq ▸ ha.1
  have hyY' : (⟨y, subset_closure hy.2⟩ : Y') ∈ V₃ := hV₃_eq ▸ hy.1
  have hbK' : (⟨b, subset_closure hb.2⟩ : K') ∈ U₃ := hU₃_eq ▸ hb.1
  have hzY' : (⟨z, subset_closure hz.2⟩ : Y') ∈ V₃ := hV₃_eq ▸ hz.1
  have h1 := hosc _ haK' _ hyY' _ hbK' _ hzY'
  simp only [g', ← sub_div, abs_div, abs_of_pos hB] at h1
  have h2 := (div_lt_iff₀ hB).mp h1
  rwa [div_mul_cancel₀ _ hB.ne'] at h2

private lemma exists_open_nhds_x_osc_lt {K X : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (f : K × X → ℝ) (hfK : ∀ x : X, Continuous fun a : K ↦ f (a, x))
    (hfX : ∀ a : K, Continuous fun x : X ↦ f (a, x))
    (x : X) {η : ℝ} (hη : 0 < η) :
    ∃ (W : Set K) (V : Set X), IsOpen W ∧ W.Nonempty ∧ IsOpen V ∧ x ∈ V ∧
      ∀ a ∈ W, ∀ y ∈ V, ∀ b ∈ W, ∀ z ∈ V, |f (a, y) - f (b, z)| < η := by
  by_contra hno
  push Not at hno
  have hbad : ∀ (U : Set K) (V : Set X) (q : ℝ),
      IsOpen U → U.Nonempty → IsOpen V → x ∈ V →
      ∃ a ∈ U, ∃ y ∈ V, η / 4 ≤ |f (a, y) - q| := by
    intro U V q hU hUne hV hxV
    by_contra hall
    push Not at hall
    obtain ⟨a, ha, y, hy, b, hb, z, hz, hge⟩ := hno U V hU hUne hV hxV
    have h1 := hall a ha y hy
    have h2 := hall b hb z hz
    have htri : |f (a, y) - f (b, z)| ≤ |f (a, y) - q| + |f (b, z) - q| := by
      simpa [abs_sub_comm] using abs_sub_le (f (a, y)) q (f (b, z))
    linarith
  let a₀ : K := Classical.arbitrary K
  let q₀ : ℝ := f (a₀, x)
  have hO₀_open : IsOpen {a : K | |f (a, x) - q₀| < η / 16} :=
    isOpen_lt ((hfK x).sub continuous_const).abs continuous_const
  have hO₀_mem : a₀ ∈ {a : K | |f (a, x) - q₀| < η / 16} := by
    simp only [mem_ofPred_eq, q₀, sub_self, abs_zero]
    positivity
  obtain ⟨W', hW', ha₀W', hW'cl⟩ := exists_regular_nhds hO₀_open hO₀_mem
  let State := {p : (K × X) × (Set K × Set X) //
    p.1.1 ∈ p.2.1 ∧ IsOpen p.2.1 ∧ closure p.2.1 ⊆ W' ∧
    x ∈ p.2.2 ∧ IsOpen p.2.2}
  have hstep0 : ∃ s : State, ∀ a ∈ s.1.2.1, η / 8 < |f (a, s.1.1.2) - q₀| := by
    obtain ⟨a₁, ha₁W', y₁, _, hf₁⟩ :=
      hbad W' univ q₀ hW' ⟨a₀, ha₀W'⟩ isOpen_univ (mem_univ x)
    let OA : Set K := W' ∩ {a : K | η / 8 < |f (a, y₁) - q₀|}
    have hOA_open : IsOpen OA := hW'.inter
      (isOpen_lt continuous_const ((hfK y₁).sub continuous_const).abs)
    obtain ⟨U₀, hU₀, ha₁U₀, hU₀cl⟩ :=
      exists_regular_nhds hOA_open ⟨ha₁W', by dsimp; linarith⟩
    exact ⟨⟨((a₁, y₁), (U₀, univ)), ha₁U₀, hU₀, hU₀cl.trans inter_subset_left,
      mem_univ x, isOpen_univ⟩, fun a ha ↦ (hU₀cl (subset_closure ha)).2⟩
  have hstep : ∀ (n : ℕ) (s : State),
      ∃ s' : State,
        closure s'.1.2.1 ⊆ s.1.2.1 ∧
        closure s'.1.2.2 ⊆ s.1.2.2 ∧
        (∀ a ∈ s'.1.2.1, η / 8 < |f (a, s'.1.1.2) - q₀|) ∧
        (∀ y ∈ s'.1.2.2, |f (s'.1.1.1, y) - f (s'.1.1.1, x)| < (1 / 2 : ℝ) ^ (n + 1)) ∧
        s'.1.1.2 ∈ s.1.2.2 := by
    intro n s
    obtain ⟨a', ha'U, y', hy'V, hf'⟩ :=
      hbad s.1.2.1 s.1.2.2 q₀ s.2.2.1 ⟨s.1.1.1, s.2.1⟩ s.2.2.2.2.2 s.2.2.2.2.1
    let OA : Set K := s.1.2.1 ∩ {a : K | η / 8 < |f (a, y') - q₀|}
    have hOA_open : IsOpen OA := s.2.2.1.inter
      (isOpen_lt continuous_const ((hfK y').sub continuous_const).abs)
    obtain ⟨U', hU', ha'U', hU'cl⟩ :=
      exists_regular_nhds hOA_open ⟨ha'U, by dsimp; linarith⟩
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    let OV : Set X := s.1.2.2 ∩ {y : X | |f (a', y) - f (a', x)| < (1 / 2 : ℝ) ^ (n + 1)}
    have hOV_open : IsOpen OV := s.2.2.2.2.2.inter
      (isOpen_lt ((hfX a').sub continuous_const).abs continuous_const)
    obtain ⟨V', hV', hxV', hV'cl⟩ :=
      exists_regular_nhds hOV_open ⟨s.2.2.2.2.1, by simp⟩
    refine ⟨⟨((a', y'), (U', V')), ha'U', hU',
      (hU'cl.trans inter_subset_left).trans (subset_closure.trans s.2.2.2.1),
      hxV', hV'⟩,
      hU'cl.trans inter_subset_left, hV'cl.trans inter_subset_left,
      fun a ha ↦ (hU'cl (subset_closure ha)).2, fun y hy ↦ (hV'cl (subset_closure hy)).2,
      hy'V⟩
  choose s₀ hs₀ using hstep0
  choose step hstepU hstepV hstepQ hstepY hstepYmem using hstep
  let seq : ℕ → State := Nat.rec s₀ step
  have hU_le : ∀ {i j : ℕ}, i ≤ j → (seq j).1.2.1 ⊆ (seq i).1.2.1 := by
    intro i j hij
    induction hij with
    | refl => exact Subset.rfl
    | step _ ih => exact (subset_closure.trans (hstepU _ _)).trans ih
  have hV_le : ∀ {i j : ℕ}, i ≤ j → (seq j).1.2.2 ⊆ (seq i).1.2.2 := by
    intro i j hij
    induction hij with
    | refl => exact Subset.rfl
    | step _ ih => exact (subset_closure.trans (hstepV _ _)).trans ih
  have hQ_all : ∀ (n : ℕ), ∀ a ∈ (seq n).1.2.1, η / 8 < |f (a, (seq n).1.1.2) - q₀| := by
    intro n
    cases n with
    | zero => exact hs₀
    | succ m => exact hstepQ m (seq m)
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨a_star, _, ha_lim⟩ := (isCompact_univ (X := K)).ultrafilter_le_nhds
    (𝒰.map fun n ↦ (seq n).1.1.1)
    (Filter.le_principal_iff.mpr (Eventually.of_forall fun a : K ↦ mem_univ a))
  obtain ⟨y_star, _, hy_lim⟩ := (isCompact_univ (X := X)).ultrafilter_le_nhds
    (𝒰.map fun n ↦ (seq n).1.1.2)
    (Filter.le_principal_iff.mpr (Eventually.of_forall fun y : X ↦ mem_univ y))
  have ha_star_mem : ∀ N : ℕ, a_star ∈ closure (seq N).1.2.1 := by
    intro N
    refine isClosed_closure.mem_of_tendsto ha_lim ?_
    filter_upwards [h𝒰_le (eventually_ge_atTop N)] with n hn
    exact subset_closure (hU_le hn (seq n).2.1)
  have hy_star_mem : ∀ N : ℕ, y_star ∈ closure (seq N).1.2.2 := by
    intro N
    refine isClosed_closure.mem_of_tendsto hy_lim ?_
    filter_upwards [h𝒰_le (eventually_ge_atTop (N + 1))] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact subset_closure (hV_le (by omega) (hstepYmem m (seq m)))
  have ha_star_x : |f (a_star, x) - q₀| ≤ η / 16 :=
    (hW'cl (subset_closure ((seq 0).2.2.2.1 (ha_star_mem 0)))).le
  have ha_star_yn : ∀ n : ℕ, η / 8 ≤ |f (a_star, (seq n).1.1.2) - q₀| := by
    intro n
    have hle_set : closure (seq n).1.2.1 ⊆ {a : K | η / 8 ≤ |f (a, (seq n).1.1.2) - q₀|} :=
      closure_minimal (fun a ha ↦ (hQ_all n a ha).le)
        (isClosed_le continuous_const ((hfK _).sub continuous_const).abs)
    exact hle_set (ha_star_mem n)
  have ha_star_ystar : η / 8 ≤ |f (a_star, y_star) - q₀| := by
    have hlim : Tendsto (fun n : ℕ ↦ |f (a_star, (seq n).1.1.2) - q₀|) 𝒰
        (𝓝 |f (a_star, y_star) - q₀|) :=
      (((hfX a_star).sub continuous_const).abs).continuousAt.tendsto.comp hy_lim
    exact ge_of_tendsto' hlim ha_star_yn
  have hy_diag : ∀ n : ℕ, 1 ≤ n →
      |f ((seq n).1.1.1, y_star) - f ((seq n).1.1.1, x)| ≤ (1 / 2 : ℝ) ^ n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hle_set : closure (seq (m + 1)).1.2.2 ⊆
        {y : X | |f ((seq (m + 1)).1.1.1, y) - f ((seq (m + 1)).1.1.1, x)| ≤
          (1 / 2 : ℝ) ^ (m + 1)} :=
      closure_minimal (fun y hy ↦ (hstepY m (seq m) y hy).le)
        (isClosed_le ((hfX _).sub continuous_const).abs continuous_const)
    exact hle_set (hy_star_mem (m + 1))
  have heq_f : f (a_star, y_star) = f (a_star, x) := by
    have hlim1 : Tendsto (fun n : ℕ ↦ f ((seq n).1.1.1, y_star)) 𝒰
        (𝓝 (f (a_star, y_star))) :=
      (hfK y_star).continuousAt.tendsto.comp ha_lim
    have hlim2 : Tendsto (fun n : ℕ ↦ f ((seq n).1.1.1, x)) 𝒰
        (𝓝 (f (a_star, x))) :=
      (hfK x).continuousAt.tendsto.comp ha_lim
    have hpow_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 𝒰 (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mono_left h𝒰_le
    have hdiff_lim : Tendsto
        (fun n : ℕ ↦ |f ((seq n).1.1.1, y_star) - f ((seq n).1.1.1, x)|) 𝒰
        (𝓝 |f (a_star, y_star) - f (a_star, x)|) :=
      (hlim1.sub hlim2).abs
    have hle0 : |f (a_star, y_star) - f (a_star, x)| ≤ 0 := by
      refine le_of_tendsto_of_tendsto hdiff_lim hpow_lim ?_
      filter_upwards [h𝒰_le (eventually_ge_atTop 1)] with n hn
      exact hy_diag n hn
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  rw [heq_f] at ha_star_ystar
  linarith

private def oscLtSet {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (g : A × X → ℝ) (ε : ℝ) : Set A :=
  {a : A | ∃ W : Set A, IsOpen W ∧ a ∈ W ∧
    ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ b ∈ W, ∀ y ∈ V, ∀ b' ∈ W, ∀ y' ∈ V, |g (b, y) - g (b', y')| < ε / 2}

private lemma isOpen_oscLtSet {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (g : A × X → ℝ) (ε : ℝ) : IsOpen (oscLtSet g ε) := by
  rw [isOpen_iff_mem_nhds]
  intro a ⟨W, hW, haW, hosc⟩
  exact Filter.mem_of_superset (hW.mem_nhds haW) fun a' ha'W ↦ ⟨W, hW, ha'W, hosc⟩

private lemma iInter_oscLtSet_subset_jointContinuityPoints {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (g : A × X → ℝ) :
    (⋂ n : ℕ, oscLtSet g (1 / ((n : ℝ) + 1))) ⊆
      {a : A | ∀ x : X, ContinuousAt g (a, x)} := by
  intro a ha x
  rw [continuousAt_def]
  intro U hU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn1 : 1 / ((n : ℝ) + 1) < δ := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
    nlinarith
  obtain ⟨W, hW, haW, hosc⟩ := mem_iInter.mp ha n
  obtain ⟨V, hV, hxV, hbound⟩ := hosc x
  refine Filter.mem_of_superset ((hW.prod hV).mem_nhds ⟨haW, hxV⟩) fun p hp ↦ hball ?_
  rw [Metric.mem_ball, Real.dist_eq]
  have hlt := hbound p.1 hp.1 p.2 hp.2 a haW x hxV
  linarith

private lemma dense_oscLtSet_of_secondCountable {K Y : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    (f : K × Y → ℝ)
    (hfK : ∀ y : Y, Continuous fun a : K ↦ f (a, y))
    (hfY : ∀ a : K, Continuous fun y : Y ↦ f (a, y))
    {ε : ℝ} (hε : 0 < ε) :
    Dense (oscLtSet f ε) := by
  rw [dense_iff_inter_open]
  intro W₀ hW₀ ⟨a₀, ha₀⟩
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨a₀, ha₀, W₀, hW₀, ha₀, fun y ↦ IsEmpty.elim hY y⟩
  let ℬ : Set (Set Y) := TopologicalSpace.countableBasis Y
  have hℬ_ne : ℬ.Nonempty := by
    obtain ⟨y₀⟩ := hY
    obtain ⟨B, hB, _, _⟩ :=
      (TopologicalSpace.isBasis_countableBasis (α := Y)).exists_subset_of_mem_open
        (mem_univ y₀) isOpen_univ
    exact ⟨B, hB⟩
  have hℬq_ne : (ℬ ×ˢ (univ : Set ℚ)).Nonempty :=
    ⟨(hℬ_ne.some, 0), hℬ_ne.choose_spec, mem_univ 0⟩
  have hℬq_cnt : (ℬ ×ˢ (univ : Set ℚ)).Countable :=
    (TopologicalSpace.countable_countableBasis (α := Y)).prod countable_univ
  obtain ⟨enum, henum⟩ := hℬq_cnt.exists_eq_range hℬq_ne
  let C : ℕ → Set K := fun n ↦
    {a : K | ∀ y ∈ (enum n).1, |f (a, y) - ((enum n).2 : ℝ)| ≤ ε / 8}
  let F : ℕ → Set K := fun n ↦ C n \ interior (C n)
  have hC_closed : ∀ n : ℕ, IsClosed (C n) := by
    intro n
    have hC_eq : C n = ⋂ y ∈ (enum n).1, {a : K | |f (a, y) - ((enum n).2 : ℝ)| ≤ ε / 8} := by
      ext a
      simp [C]
    rw [hC_eq]
    exact isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_le ((hfK y).sub continuous_const).abs continuous_const
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦
    (hC_closed n).inter (isClosed_compl_iff.mpr isOpen_interior)
  have hF_nwd : ∀ n : ℕ, IsNowhereDense (F n) := by
    intro n
    rw [IsNowhereDense, (hF_closed n).closure_eq]
    ext a
    simp only [mem_empty_iff_false, iff_false]
    intro ha
    have ha_intC : a ∈ interior (C n) := interior_mono sdiff_subset ha
    exact (interior_subset ha).2 ha_intC
  have h_empty : interior (⋃ n : ℕ, F n) = ∅ :=
    baireSpace_iff_interior_iUnion_eq_empty.mp inferInstance F hF_closed hF_nwd
  have hex_a : ∃ a ∈ W₀, a ∉ ⋃ n : ℕ, F n := by
    by_contra hall
    push Not at hall
    have ha₀_int : a₀ ∈ interior (⋃ n : ℕ, F n) :=
      interior_mono hall (mem_interior_iff_mem_nhds.mpr (hW₀.mem_nhds ha₀))
    rw [h_empty] at ha₀_int
    exact ha₀_int
  obtain ⟨a_star, ha_star_W₀, ha_star_not⟩ := hex_a
  refine ⟨a_star, ha_star_W₀, ?_⟩
  have hloc : ∀ y : Y, ∃ (W_y : Set K) (V_y : Set Y), IsOpen W_y ∧ a_star ∈ W_y ∧
      IsOpen V_y ∧ y ∈ V_y ∧
      ∀ b ∈ W_y, ∀ z ∈ V_y, ∀ b' ∈ W_y, ∀ z' ∈ V_y, |f (b, z) - f (b', z')| < ε / 2 := by
    intro y
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
      (by linarith [div_pos hε (by norm_num : (0 : ℝ) < 8)] :
        f (a_star, y) - ε / 8 < f (a_star, y) + ε / 8)
    have hy_mem : y ∈ {z : Y | |f (a_star, z) - (q : ℝ)| < ε / 8} :=
      show |f (a_star, y) - (q : ℝ)| < ε / 8 from abs_lt.mpr ⟨by linarith, by linarith⟩
    obtain ⟨B, hBℬ, hyB, hBsub⟩ :=
      (TopologicalSpace.isBasis_countableBasis (α := Y)).exists_subset_of_mem_open
        hy_mem (isOpen_lt ((hfY a_star).sub continuous_const).abs continuous_const)
    have hmem_range : (B, q) ∈ range enum :=
      henum ▸ (show (B, q) ∈ ℬ ×ˢ univ from ⟨hBℬ, mem_univ q⟩)
    obtain ⟨n, hn⟩ := mem_range.mp hmem_range
    have hB_eq : (enum n).1 = B := congrArg Prod.fst hn
    have hq_eq : (enum n).2 = q := congrArg Prod.snd hn
    have ha_star_C : a_star ∈ C n := by
      intro z hz
      have hzB : z ∈ B := hB_eq ▸ hz
      have hzq : |f (a_star, z) - ((enum n).2 : ℝ)| < ε / 8 := hq_eq.symm ▸ hBsub hzB
      exact hzq.le
    have ha_star_intC : a_star ∈ interior (C n) := by
      by_contra hnot
      exact ha_star_not (mem_iUnion.mpr ⟨n, ha_star_C, hnot⟩)
    refine ⟨interior (C n), (enum n).1, isOpen_interior, ha_star_intC,
      TopologicalSpace.isOpen_of_mem_countableBasis (hB_eq.symm ▸ hBℬ), hB_eq.symm ▸ hyB,
      fun b hb z hz b' hb' z' hz' ↦ ?_⟩
    have h1 := interior_subset hb z hz
    have h2 := interior_subset hb' z' hz'
    have htri : |f (b, z) - f (b', z')| ≤
        |f (b, z) - ((enum n).2 : ℝ)| + |f (b', z') - ((enum n).2 : ℝ)| := by
      simpa [abs_sub_comm] using abs_sub_le (f (b, z)) ((enum n).2 : ℝ) (f (b', z'))
    linarith
  choose W_y V_y hW_y haW_y hV_y hyV_y hosc_y using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V_y hV_y
    (fun y _ ↦ mem_iUnion.mpr ⟨y, hyV_y y⟩)
  refine ⟨W₀ ∩ ⋂ y ∈ t, W_y y, hW₀.inter (isOpen_biInter_finset fun y _ ↦ hW_y y),
    ⟨ha_star_W₀, mem_iInter₂.mpr fun y _ ↦ haW_y y⟩, fun y ↦ ?_⟩
  obtain ⟨y', hy't, hyV⟩ := mem_iUnion₂.mp (ht (mem_univ y))
  exact ⟨V_y y', hV_y y', hyV, fun b hb z hz b' hb' z' hz' ↦
    hosc_y y' b (mem_iInter₂.mp hb.2 y' hy't) z hz b' (mem_iInter₂.mp hb'.2 y' hy't) z' hz'⟩

private lemma dense_oscLtSet {A X : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [T2Space A]
    [TopologicalSpace X] [CompactSpace X]
    (g : A × X → ℝ)
    (hgA : ∀ x : X, Continuous fun a : A ↦ g (a, x))
    (hgX : ∀ a : A, Continuous fun x : X ↦ g (a, x))
    {ε : ℝ} (hε : 0 < ε) :
    Dense (oscLtSet g ε) := by
  rw [dense_iff_inter_open]
  intro W₀ hW₀ ⟨a₀, ha₀⟩
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨a₀, ha₀, W₀, hW₀, ha₀, fun x ↦ IsEmpty.elim hX x⟩
  obtain ⟨K', hK'_comp, ha₀W₁, hK'_sub⟩ := exists_compact_subset hW₀ ha₀
  let W₁ : Set A := interior K'
  have hW₁_open : IsOpen W₁ := isOpen_interior
  have hW₁cl_sub : closure W₁ ⊆ W₀ :=
    (closure_minimal interior_subset hK'_comp.isClosed).trans hK'_sub
  have hW₁cl_comp : IsCompact (closure W₁) :=
    hK'_comp.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hK'_comp.isClosed)
  let K := closure W₁
  have hK_comp : CompactSpace K := isCompact_iff_compactSpace.mp hW₁cl_comp
  have hK_ne : Nonempty K := ⟨⟨a₀, subset_closure ha₀W₁⟩⟩
  let f : K × X → ℝ := fun p ↦ g (p.1.1, p.2)
  have hfK : ∀ x : X, Continuous fun a : K ↦ f (a, x) := fun x ↦
    (hgA x).comp continuous_subtype_val
  have hfX : ∀ a : K, Continuous fun x : X ↦ f (a, x) := fun a ↦ hgX a.1
  let W₁K : Set K := ((↑) : K → A) ⁻¹' W₁
  have hW₁K_open : IsOpen W₁K := hW₁_open.preimage continuous_subtype_val
  let a₀K : K := ⟨a₀, subset_closure ha₀W₁⟩
  have ha₀W₁K : a₀K ∈ W₁K := ha₀W₁
  by_contra hno
  have hnot_osc_f : ∀ a ∈ W₁K, ∃ x : X, ∀ (W : Set K) (V : Set X),
      IsOpen W → a ∈ W → IsOpen V → x ∈ V → ∃ b ∈ W, ∃ y ∈ V, ε / 4 ≤ |f (b, y) - f (a, x)| := by
    intro a ha
    by_contra hall
    push Not at hall
    choose Wx Vx hWx haWx hVx hxVx hlt using hall
    have hexG : ∀ x : X, ∃ G : Set A, IsOpen G ∧ ((↑) : K → A) ⁻¹' G = Wx x :=
      fun x ↦ isOpen_induced_iff.mp (hWx x)
    choose Gx hGx hWx_eq using hexG
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover Vx hVx
      (fun x _ ↦ mem_iUnion.mpr ⟨x, hxVx x⟩)
    refine hno ⟨a.1, hW₁cl_sub a.2, ?_⟩
    refine ⟨W₁ ∩ ⋂ x ∈ t, Gx x, hW₁_open.inter (isOpen_biInter_finset fun x _ ↦ hGx x),
      ⟨ha, mem_iInter₂.mpr fun x _ ↦ (show a ∈ Subtype.val ⁻¹' Gx x from hWx_eq x ▸ haWx x)⟩,
      fun z ↦ ?_⟩
    obtain ⟨x, hxt, hzVx⟩ := mem_iUnion₂.mp (ht (mem_univ z))
    refine ⟨Vx x, hVx x, hzVx, fun b hb y hy b' hb' y' hy' ↦ ?_⟩
    let bK : K := ⟨b, subset_closure hb.1⟩
    let b'K : K := ⟨b', subset_closure hb'.1⟩
    have hbK : bK ∈ Wx x := hWx_eq x ▸ mem_iInter₂.mp hb.2 x hxt
    have hb'K : b'K ∈ Wx x := hWx_eq x ▸ mem_iInter₂.mp hb'.2 x hxt
    have h1 := hlt x bK hbK y hy
    have h2 := hlt x b'K hb'K y' hy'
    have htri := abs_sub_le (f (bK, y)) (f (a, x)) (f (b'K, y'))
    linarith [abs_sub_comm (f (a, x)) (f (b'K, y'))]
  choose x_bad hx_bad using hnot_osc_f
  let State (n : ℕ) := {p : Finset K × Finset X // ∀ a ∈ p.1, a ∈ W₁K}
  let hstep0 : State 0 := ⟨({a₀K}, {x_bad a₀K ha₀W₁K}), fun a ha ↦ by
    simp only [Finset.mem_singleton] at ha
    subst ha
    exact ha₀W₁K⟩
  have hstep : ∀ (n : ℕ) (s : State n),
      ∃ s' : State (n + 1),
        s.1.1 ⊆ s'.1.1 ∧ s.1.2 ⊆ s'.1.2 ∧
        (∀ a ∈ s'.1.1, ∀ ha : a ∈ W₁K, x_bad a ha ∈ s'.1.2) ∧
        (∀ (a : K) (ha : a ∈ s.1.1) (m : ℕ) (hm : m < n + 1),
          ∃ (b : K) (y : X), b ∈ s'.1.1 ∧ y ∈ s'.1.2 ∧
            (∀ x ∈ s.1.2, |f (b, x) - f (a, x)| < 1 / ((m : ℝ) + 1)) ∧
            (∀ a' ∈ s.1.1, |f (a', y) - f (a', x_bad a (s.2 a ha))| < 1 / ((m : ℝ) + 1)) ∧
            ε / 4 ≤ |f (b, y) - f (a, x_bad a (s.2 a ha))|) := by
    intro n s
    let Idx := {a : K // a ∈ s.1.1} × Fin (n + 1)
    have hex_pair : ∀ p : Idx, ∃ q : K × X,
        q.1 ∈ W₁K ∧
        (∀ x ∈ s.1.2, |f (q.1, x) - f (p.1.1, x)| < 1 / ((p.2.1 : ℝ) + 1)) ∧
        (∀ a' ∈ s.1.1, |f (a', q.2) - f (a', x_bad p.1.1 (s.2 p.1.1 p.1.2))| <
          1 / ((p.2.1 : ℝ) + 1)) ∧
        ε / 4 ≤ |f (q.1, q.2) - f (p.1.1, x_bad p.1.1 (s.2 p.1.1 p.1.2))| := by
      intro ⟨⟨a, ha_mem⟩, ⟨m, hm⟩⟩
      have haW : a ∈ W₁K := s.2 a ha_mem
      have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      let W_am : Set K := W₁K ∩
        ⋂ x ∈ s.1.2, {b : K | |f (b, x) - f (a, x)| < 1 / ((m : ℝ) + 1)}
      let V_am : Set X :=
        ⋂ a' ∈ s.1.1, {y : X | |f (a', y) - f (a', x_bad a haW)| < 1 / ((m : ℝ) + 1)}
      have hW_am : IsOpen W_am := hW₁K_open.inter
        (isOpen_biInter_finset fun x _ ↦
          isOpen_lt ((hfK x).sub continuous_const).abs continuous_const)
      have hV_am : IsOpen V_am :=
        isOpen_biInter_finset fun a' _ ↦
          isOpen_lt ((hfX a').sub continuous_const).abs continuous_const
      have ha_Wam : a ∈ W_am := ⟨haW, mem_iInter₂.mpr fun x _ ↦ by simpa using hm_pos⟩
      have hx_Vam : x_bad a haW ∈ V_am := mem_iInter₂.mpr fun a' _ ↦ by simpa using hm_pos
      obtain ⟨b, hb, y, hy, hge⟩ := hx_bad a haW W_am V_am hW_am ha_Wam hV_am hx_Vam
      exact ⟨(b, y), hb.1, fun x hx ↦ mem_iInter₂.mp hb.2 x hx,
        fun a' ha' ↦ mem_iInter₂.mp hy a' ha', hge⟩
    choose pick hpickW hpickX hpickA hpickGe using hex_pair
    let newA : Finset K := Finset.univ.image fun p : Idx ↦ (pick p).1
    let A' : Finset K := s.1.1 ∪ newA
    have hA' : ∀ a ∈ A', a ∈ W₁K := by
      intro a ha
      rcases Finset.mem_union.mp ha with ha₁ | ha₂
      · exact s.2 a ha₁
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha₂
        exact hpickW p
    let X' : Finset X := s.1.2 ∪
      (A'.attach.image fun q ↦ x_bad q.1 (hA' q.1 q.2)) ∪
      (Finset.univ.image fun p : Idx ↦ (pick p).2)
    refine ⟨⟨(A', X'), hA'⟩, Finset.subset_union_left,
      Finset.subset_union_left.trans Finset.subset_union_left, ?_, ?_⟩
    · intro a ha haW
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩
    · intro a ha m hm
      let p : Idx := (⟨a, ha⟩, ⟨m, hm⟩)
      refine ⟨(pick p).1, (pick p).2,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩),
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩),
        hpickX p, hpickA p, hpickGe p⟩
  choose step hstepA hstepX hstepXbad hstepPick using hstep
  let seq : ∀ n : ℕ, State n := Nat.rec hstep0 step
  have hA_mono : ∀ {i j : ℕ}, i ≤ j → (seq i).1.1 ⊆ (seq j).1.1 := by
    intro i j hij
    induction hij with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans (hstepA _ _)
  have hX_mono : ∀ {i j : ℕ}, i ≤ j → (seq i).1.2 ⊆ (seq j).1.2 := by
    intro i j hij
    induction hij with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans (hstepX _ _)
  let A_inf : Set K := ⋃ n : ℕ, ((seq n).1.1 : Set K)
  let X_inf : Set X := ⋃ n : ℕ, ((seq n).1.2 : Set X)
  have hA_cnt : Countable A_inf :=
    (Set.countable_iUnion fun n ↦ (seq n).1.1.countable_toSet).to_subtype
  have hX_cnt : Countable X_inf :=
    (Set.countable_iUnion fun n ↦ (seq n).1.2.countable_toSet).to_subtype
  let K₀ := closure A_inf
  let X₀ := closure X_inf
  have hK₀_comp : CompactSpace K₀ := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hX₀_comp : CompactSpace X₀ := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have ha₀_Ainf : a₀K ∈ A_inf :=
    mem_iUnion.mpr ⟨0, Finset.mem_singleton_self a₀K⟩
  have hx₀_Xinf : x_bad a₀K ha₀W₁K ∈ X_inf :=
    mem_iUnion.mpr ⟨0, Finset.mem_singleton_self _⟩
  have hK₀_ne : Nonempty K₀ := ⟨⟨a₀K, subset_closure ha₀_Ainf⟩⟩
  have hX₀_ne : Nonempty X₀ := ⟨⟨x_bad a₀K ha₀W₁K, subset_closure hx₀_Xinf⟩⟩
  let Ψ : K₀ → (X_inf → ℝ) := fun b x ↦ f (b.1, x.1)
  let Φ : X₀ → (A_inf → ℝ) := fun y a ↦ f (a.1, y.1)
  have hΨ_cont : Continuous Ψ := continuous_pi fun x ↦ (hfK x.1).comp continuous_subtype_val
  have hΦ_cont : Continuous Φ := continuous_pi fun a ↦ (hfX a.1).comp continuous_subtype_val
  let K_Z := range Ψ
  let Z := range Φ
  have hKZ_comp : CompactSpace K_Z :=
    isCompact_iff_compactSpace.mp (isCompact_range hΨ_cont)
  have hZ_comp : CompactSpace Z :=
    isCompact_iff_compactSpace.mp (isCompact_range hΦ_cont)
  have hKZ_ne : Nonempty K_Z := ⟨⟨Ψ ⟨a₀K, subset_closure ha₀_Ainf⟩, _, rfl⟩⟩
  have hZ_ne : Nonempty Z := ⟨⟨Φ ⟨x_bad a₀K ha₀W₁K, subset_closure hx₀_Xinf⟩, _, rfl⟩⟩
  let Ψ_surj : K₀ → K_Z := fun b ↦ ⟨Ψ b, b, rfl⟩
  let Φ_surj : X₀ → Z := fun y ↦ ⟨Φ y, y, rfl⟩
  have hΨ_surj_cont : Continuous Ψ_surj := hΨ_cont.subtype_mk _
  have hΦ_surj_cont : Continuous Φ_surj := hΦ_cont.subtype_mk _
  have hΨ_quot : Topology.IsQuotientMap Ψ_surj :=
    hΨ_surj_cont.isClosedMap.isQuotientMap hΨ_surj_cont
      fun z ↦ ⟨z.2.choose, Subtype.ext z.2.choose_spec⟩
  have hΦ_quot : Topology.IsQuotientMap Φ_surj :=
    hΦ_surj_cont.isClosedMap.isQuotientMap hΦ_surj_cont
      fun z ↦ ⟨z.2.choose, Subtype.ext z.2.choose_spec⟩
  let fbar : K_Z × Z → ℝ := fun p ↦ f ((Classical.choose p.1.2).1, (Classical.choose p.2.2).1)
  have hfbar_eq : ∀ (b : K₀) (y : X₀), fbar (Ψ_surj b, Φ_surj y) = f (b.1, y.1) := by
    intro b y
    let b' : K₀ := Classical.choose (Ψ_surj b).2
    let y' : X₀ := Classical.choose (Φ_surj y).2
    have hb'_spec : Ψ b' = Ψ b := Classical.choose_spec (Ψ_surj b).2
    have hy'_spec : Φ y' = Φ y := Classical.choose_spec (Φ_surj y).2
    have hstep1 : f (b'.1, y'.1) = f (b'.1, y.1) := by
      have hcl : A_inf ⊆ {a : K | f (a, y'.1) = f (a, y.1)} := by
        intro a ha
        exact congrFun hy'_spec ⟨a, ha⟩
      exact closure_minimal hcl (isClosed_eq (hfK y'.1) (hfK y.1)) b'.2
    have hstep2 : f (b'.1, y.1) = f (b.1, y.1) := by
      have hcl : X_inf ⊆ {x : X | f (b'.1, x) = f (b.1, x)} := by
        intro x hx
        exact congrFun hb'_spec ⟨x, hx⟩
      exact closure_minimal hcl (isClosed_eq (hfX b'.1) (hfX b.1)) y.2
    exact hstep1.trans hstep2
  have hfbarK : ∀ z : Z, Continuous fun p : K_Z ↦ fbar (p, z) := by
    intro z
    obtain ⟨y, hy_eq⟩ := z.2
    obtain rfl : z = Φ_surj y := Subtype.ext hy_eq.symm
    rw [hΨ_quot.continuous_iff]
    have heq : ((fun p ↦ fbar (p, Φ_surj y)) ∘ Ψ_surj) = fun b : K₀ ↦ f (b.1, y.1) :=
      funext fun b ↦ hfbar_eq b y
    rw [heq]
    exact (hfK y.1).comp continuous_subtype_val
  have hfbarZ : ∀ p : K_Z, Continuous fun z : Z ↦ fbar (p, z) := by
    intro p
    obtain ⟨b, hb_eq⟩ := p.2
    obtain rfl : p = Ψ_surj b := Subtype.ext hb_eq.symm
    rw [hΦ_quot.continuous_iff]
    have heq : ((fun z ↦ fbar (Ψ_surj b, z)) ∘ Φ_surj) = fun y : X₀ ↦ f (b.1, y.1) :=
      funext fun y ↦ hfbar_eq b y
    rw [heq]
    exact (hfX b.1).comp continuous_subtype_val
  obtain ⟨z₀, _, hz₀_osc⟩ :=
    dense_oscLtSet_of_secondCountable fbar hfbarK hfbarZ (half_pos hε)
      |>.inter_open_nonempty univ isOpen_univ univ_nonempty
  have hpre_open : IsOpen (Ψ_surj ⁻¹' oscLtSet fbar (ε / 2)) :=
    (isOpen_oscLtSet fbar (ε / 2)).preimage hΨ_surj_cont
  obtain ⟨b₀, hb₀_eq⟩ := z₀.2
  obtain rfl : z₀ = Ψ_surj b₀ := Subtype.ext hb₀_eq.symm
  obtain ⟨G_pre, hG_pre, hG_pre_eq⟩ := isOpen_induced_iff.mp hpre_open
  have hb₀_G : b₀.1 ∈ G_pre :=
    show b₀ ∈ Subtype.val ⁻¹' G_pre from hG_pre_eq.symm ▸ hz₀_osc
  obtain ⟨a_sel, ha_sel_G, ha_sel_Ainf⟩ :=
    mem_closure_iff.mp b₀.2 G_pre hG_pre hb₀_G
  obtain ⟨n, ha_sel_An⟩ := mem_iUnion.mp ha_sel_Ainf
  have ha_sel_W₁K : a_sel ∈ W₁K := (seq n).2 a_sel ha_sel_An
  let aK₀ : K₀ := ⟨a_sel, subset_closure ha_sel_Ainf⟩
  have haK₀_osc : Ψ_surj aK₀ ∈ oscLtSet fbar (ε / 2) :=
    show aK₀ ∈ Ψ_surj ⁻¹' oscLtSet fbar (ε / 2) from
      hG_pre_eq ▸ (show aK₀ ∈ Subtype.val ⁻¹' G_pre from ha_sel_G)
  have hx_An1 : x_bad a_sel ha_sel_W₁K ∈ (seq (n + 1)).1.2 :=
    hstepXbad n (seq n) a_sel (hstepA n (seq n) ha_sel_An) ha_sel_W₁K
  let xX₀ : X₀ := ⟨x_bad a_sel ha_sel_W₁K, subset_closure (mem_iUnion.mpr ⟨n + 1, hx_An1⟩)⟩
  obtain ⟨W_Z, hW_Z, haW_Z, hosc_Z⟩ := haK₀_osc
  obtain ⟨V_Z, hV_Z, hxV_Z, hbound_Z⟩ := hosc_Z (Φ_surj xX₀)
  obtain ⟨G_KZ, hG_KZ, hWZ_eq⟩ := isOpen_induced_iff.mp hW_Z
  obtain ⟨G_Z, hG_Z, hVZ_eq⟩ := isOpen_induced_iff.mp hV_Z
  have hΨ_nhds : G_KZ ∈ 𝓝 (Ψ aK₀) :=
    hG_KZ.mem_nhds (show Ψ_surj aK₀ ∈ Subtype.val ⁻¹' G_KZ from hWZ_eq.symm ▸ haW_Z)
  have hΦ_nhds : G_Z ∈ 𝓝 (Φ xX₀) :=
    hG_Z.mem_nhds (show Φ_surj xX₀ ∈ Subtype.val ⁻¹' G_Z from hVZ_eq.symm ▸ hxV_Z)
  rw [nhds_pi, Filter.mem_pi] at hΨ_nhds hΦ_nhds
  obtain ⟨I_X, hI_X_fin, t_X, ht_X, ht_X_sub⟩ := hΨ_nhds
  obtain ⟨I_A, hI_A_fin, t_A, ht_A, ht_A_sub⟩ := hΦ_nhds
  have hδX : ∀ x ∈ I_X, ∃ δ > 0, Metric.ball (Ψ aK₀ x) δ ⊆ t_X x := fun x _ ↦
    Metric.mem_nhds_iff.mp (ht_X x)
  have hδA : ∀ a ∈ I_A, ∃ δ > 0, Metric.ball (Φ xX₀ a) δ ⊆ t_A a := fun a _ ↦
    Metric.mem_nhds_iff.mp (ht_A a)
  choose δX hδX_pos hδX_ball using hδX
  choose δA hδA_pos hδA_ball using hδA
  have hIX_lvl : ∀ x : hI_X_fin.toFinset, ∃ k : ℕ, x.1.1 ∈ (seq k).1.2 :=
    fun x ↦ mem_iUnion.mp x.1.2
  have hIA_lvl : ∀ a : hI_A_fin.toFinset, ∃ k : ℕ, a.1.1 ∈ (seq k).1.1 :=
    fun a ↦ mem_iUnion.mp a.1.2
  choose kX hkX using hIX_lvl
  choose kA hkA using hIA_lvl
  let N₁ : ℕ := max (n + 1)
    (max (hI_X_fin.toFinset.attach.sup kX) (hI_A_fin.toFinset.attach.sup kA))
  have hδX_min : ∃ dX > 0, ∀ (x : X_inf) (hx : x ∈ I_X), dX ≤ δX x hx := by
    have hfin : ∀ (S : Finset X_inf) (hS : ∀ x ∈ S, x ∈ I_X),
        ∃ dX > 0, ∀ (x : X_inf) (hx : x ∈ S), dX ≤ δX x (hS x hx) := by
      intro S
      induction S using Finset.induction with
      | empty => intro _; exact ⟨1, zero_lt_one, fun x hx ↦ absurd hx (Finset.notMem_empty x)⟩
      | @insert x s _ ih =>
        intro hS
        obtain ⟨d, hd, hle⟩ := ih fun y hy ↦ hS y (Finset.mem_insert_of_mem hy)
        refine ⟨min d (δX x (hS x (Finset.mem_insert_self x s))),
          lt_min hd (hδX_pos x (hS x (Finset.mem_insert_self x s))), fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hle y hy')
    obtain ⟨dX, hdX, hle⟩ := hfin hI_X_fin.toFinset fun x hx ↦ hI_X_fin.mem_toFinset.mp hx
    exact ⟨dX, hdX, fun x hx ↦ hle x (hI_X_fin.mem_toFinset.mpr hx)⟩
  have hδA_min : ∃ dA > 0, ∀ (a : A_inf) (ha : a ∈ I_A), dA ≤ δA a ha := by
    have hfin : ∀ (S : Finset A_inf) (hS : ∀ a ∈ S, a ∈ I_A),
        ∃ dA > 0, ∀ (a : A_inf) (ha : a ∈ S), dA ≤ δA a (hS a ha) := by
      intro S
      induction S using Finset.induction with
      | empty => intro _; exact ⟨1, zero_lt_one, fun a ha ↦ absurd ha (Finset.notMem_empty a)⟩
      | @insert a s _ ih =>
        intro hS
        obtain ⟨d, hd, hle⟩ := ih fun y hy ↦ hS y (Finset.mem_insert_of_mem hy)
        refine ⟨min d (δA a (hS a (Finset.mem_insert_self a s))),
          lt_min hd (hδA_pos a (hS a (Finset.mem_insert_self a s))), fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hle y hy')
    obtain ⟨dA, hdA, hle⟩ := hfin hI_A_fin.toFinset fun a ha ↦ hI_A_fin.mem_toFinset.mp ha
    exact ⟨dA, hdA, fun a ha ↦ hle a (hI_A_fin.mem_toFinset.mpr ha)⟩
  obtain ⟨dX, hdX, hdX_le⟩ := hδX_min
  obtain ⟨dA, hdA, hdA_le⟩ := hδA_min
  let δ_min : ℝ := min dX dA
  have hδ_min : 0 < δ_min := lt_min hdX hdA
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / δ_min)
  let m : ℕ := max N₁ m₀
  have hm_lt : 1 / ((m : ℝ) + 1) < δ_min := by
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 : 1 < (m₀ : ℝ) * δ_min := (div_lt_iff₀ hδ_min).mp hm₀
    have hm_ge : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    nlinarith
  have ha_sel_Am : a_sel ∈ (seq m).1.1 := hA_mono (by omega) ha_sel_An
  obtain ⟨b_pick, y_pick, hb_pick, hy_pick, hpick_X, hpick_A, hpick_ge⟩ :=
    hstepPick m (seq m) a_sel ha_sel_Am m (Nat.lt_succ_self m)
  let bK₀ : K₀ := ⟨b_pick, subset_closure (mem_iUnion.mpr ⟨m + 1, hb_pick⟩)⟩
  let yX₀ : X₀ := ⟨y_pick, subset_closure (mem_iUnion.mpr ⟨m + 1, hy_pick⟩)⟩
  have hbK₀_WZ : Ψ_surj bK₀ ∈ W_Z := by
    rw [← hWZ_eq]
    refine ht_X_sub fun x hx ↦ hδX_ball x hx ?_
    rw [Metric.mem_ball, Real.dist_eq]
    have hx_mem_m : x.1 ∈ (seq m).1.2 := by
      let x' : hI_X_fin.toFinset := ⟨x, hI_X_fin.mem_toFinset.mpr hx⟩
      have hle_N₁ : kX x' ≤ N₁ := (Finset.le_sup (Finset.mem_attach _ x')).trans
        ((le_max_left _ _).trans (le_max_right _ _))
      exact hX_mono (hle_N₁.trans (le_max_left _ _)) (hkX x')
    exact (hpick_X x.1 hx_mem_m).trans (hm_lt.trans_le ((min_le_left _ _).trans (hdX_le x hx)))
  have hyX₀_VZ : Φ_surj yX₀ ∈ V_Z := by
    rw [← hVZ_eq]
    refine ht_A_sub fun a ha ↦ hδA_ball a ha ?_
    rw [Metric.mem_ball, Real.dist_eq]
    have ha_mem_m : a.1 ∈ (seq m).1.1 := by
      let a' : hI_A_fin.toFinset := ⟨a, hI_A_fin.mem_toFinset.mpr ha⟩
      have hle_N₁ : kA a' ≤ N₁ := (Finset.le_sup (Finset.mem_attach _ a')).trans
        ((le_max_right _ _).trans (le_max_right _ _))
      exact hA_mono (hle_N₁.trans (le_max_left _ _)) (hkA a')
    exact (hpick_A a.1 ha_mem_m).trans (hm_lt.trans_le ((min_le_right _ _).trans (hdA_le a ha)))
  have hlt_bar := hbound_Z (Ψ_surj bK₀) hbK₀_WZ (Φ_surj yX₀) hyX₀_VZ
    (Ψ_surj aK₀) haW_Z (Φ_surj xX₀) hxV_Z
  rw [hfbar_eq, hfbar_eq] at hlt_bar
  linarith

end NamiokaHelpers

section JointContinuityPoints

/-- The set of points $a \in A$ at which $g : A \times X \to M$ is jointly continuous at
$(a, x)$ for every $x \in X$. -/
def jointContinuityPoints {A X M : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace M] (g : A × X → M) : Set A :=
  {a : A | ∀ x : X, ContinuousAt g (a, x)}

theorem jointContinuityPoints_def {A X M : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace M] (g : A × X → M) :
    jointContinuityPoints g = {a : A | ∀ x : X, ContinuousAt g (a, x)} :=
  rfl

@[simp, grind =]
theorem mem_jointContinuityPoints_iff {A X M : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace M] {g : A × X → M} {a : A} :
    a ∈ jointContinuityPoints g ↔ ∀ x : X, ContinuousAt g (a, x) :=
  Iff.rfl

theorem jointContinuityPoints_eq_univ_of_continuous {A X M : Type*}
    [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace M]
    {g : A × X → M} (hg : Continuous g) :
    jointContinuityPoints g = univ := by
  ext a
  simp only [mem_jointContinuityPoints_iff, mem_univ, iff_true]
  exact fun x ↦ hg.continuousAt

end JointContinuityPoints

section NamiokaTheorem

/-- **Namioka's Joint Continuity Theorem**: if $A$ is locally compact Hausdorff, $X$ is a compact
topological space, and $g : A \times X \to \mathbb{R}$ is separately continuous, then the set of
joint continuity points of $g$ contains a dense $G_\delta$ subset of $A$. -/
theorem jointContinuityPoints_dense_of_separatelyContinuous {A X : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [T2Space A]
    [TopologicalSpace X] [CompactSpace X]
    (g : A × X → ℝ)
    (hgA : ∀ x : X, Continuous fun a : A ↦ g (a, x))
    (hgX : ∀ a : A, Continuous fun x : X ↦ g (a, x)) :
    ∃ G : Set A, IsGδ G ∧ Dense G ∧ G ⊆ jointContinuityPoints g := by
  let _ : BaireSpace A := BaireSpace.of_t2Space_locallyCompactSpace
  let G : Set A := ⋂ n : ℕ, oscLtSet g (1 / ((n : ℝ) + 1))
  refine ⟨G, IsGδ.iInter_of_isOpen fun n ↦ isOpen_oscLtSet g _, ?_,
    iInter_oscLtSet_subset_jointContinuityPoints g⟩
  exact dense_iInter_of_isOpen_nat (fun n ↦ isOpen_oscLtSet g _)
    (fun n ↦ dense_oscLtSet g hgA hgX (by positivity))

/-- Corollary of Namioka's theorem: under the hypotheses of
`jointContinuityPoints_dense_of_separatelyContinuous`, `jointContinuityPoints g` is dense in `A`. -/
theorem dense_jointContinuityPoints_of_separatelyContinuous {A X : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [T2Space A]
    [TopologicalSpace X] [CompactSpace X]
    (g : A × X → ℝ)
    (hgA : ∀ x : X, Continuous fun a : A ↦ g (a, x))
    (hgX : ∀ a : A, Continuous fun x : X ↦ g (a, x)) :
    Dense (jointContinuityPoints g) := by
  obtain ⟨G, _, hGdense, hGsub⟩ :=
    jointContinuityPoints_dense_of_separatelyContinuous g hgA hgX
  exact hGdense.mono hGsub

/-- Existence of a joint continuity fiber for a separately continuous real-valued function on
$A \times X$ with $A$ nonempty locally compact Hausdorff and $X$ a compact topological space. -/
theorem exists_continuousAt_of_separatelyContinuous {A X : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [T2Space A] [Nonempty A]
    [TopologicalSpace X] [CompactSpace X]
    (g : A × X → ℝ)
    (hgA : ∀ x : X, Continuous fun a : A ↦ g (a, x))
    (hgX : ∀ a : A, Continuous fun x : X ↦ g (a, x)) :
    ∃ a : A, ∀ x : X, ContinuousAt g (a, x) := by
  obtain ⟨a, ha⟩ := (dense_jointContinuityPoints_of_separatelyContinuous g hgA hgX).nonempty
  exact ⟨a, ha⟩

end NamiokaTheorem

section Witnesses

/-- Positive instantiation of Namioka's theorem on $\mathbb{R} \times \mathrm{Bool}$. -/
theorem jointContinuityPoints_dense_real_bool (g : ℝ × Bool → ℝ)
    (hgA : ∀ b : Bool, Continuous fun a : ℝ ↦ g (a, b)) :
    ∃ G : Set ℝ, IsGδ G ∧ Dense G ∧ G ⊆ jointContinuityPoints g :=
  jointContinuityPoints_dense_of_separatelyContinuous g hgA
    (fun _ ↦ continuous_of_discreteTopology)

/-- Classic sharpness counterexample showing compactness of $X$ cannot be omitted in Namioka's
theorem: $g(a, x) = 2ax / (a^2 + x^2)$ for $(a, x) \neq (0, 0)$ and $g(0, 0) = 0$. -/
noncomputable def namiokaCounterexample (p : ℝ × ℝ) : ℝ :=
  if p.1 = 0 ∧ p.2 = 0 then 0 else 2 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

theorem namiokaCounterexample_def (p : ℝ × ℝ) :
    namiokaCounterexample p =
      if p.1 = 0 ∧ p.2 = 0 then 0 else 2 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2) :=
  rfl

@[simp, grind =]
theorem namiokaCounterexample_apply (a x : ℝ) :
    namiokaCounterexample (a, x) =
      if a = 0 ∧ x = 0 then 0 else 2 * a * x / (a ^ 2 + x ^ 2) :=
  rfl

/-- For every fixed $x \in \mathbb{R}$, $a \mapsto \mathrm{namiokaCounterexample}(a, x)$ is
continuous on $\mathbb{R}$. -/
theorem continuous_namiokaCounterexample_left (x : ℝ) :
    Continuous fun a : ℝ ↦ namiokaCounterexample (a, x) := by
  by_cases hx : x = 0
  · subst hx
    have hfun : (fun a : ℝ ↦ namiokaCounterexample (a, 0)) = fun _ ↦ 0 := by
      ext a
      simp [namiokaCounterexample_apply]
    rw [hfun]
    exact continuous_const
  · have hfun : (fun a : ℝ ↦ namiokaCounterexample (a, x)) =
        fun a : ℝ ↦ 2 * a * x / (a ^ 2 + x ^ 2) := by
      ext a
      simp [namiokaCounterexample_apply, hx]
    rw [hfun]
    refine Continuous.div (by fun_prop) (by fun_prop) fun a ↦ ?_
    positivity

/-- For every fixed $a \in \mathbb{R}$, $x \mapsto \mathrm{namiokaCounterexample}(a, x)$ is
continuous on $\mathbb{R}$. -/
theorem continuous_namiokaCounterexample_right (a : ℝ) :
    Continuous fun x : ℝ ↦ namiokaCounterexample (a, x) := by
  by_cases ha : a = 0
  · subst ha
    have hfun : (fun x : ℝ ↦ namiokaCounterexample (0, x)) = fun _ ↦ 0 := by
      ext x
      simp [namiokaCounterexample_apply]
    rw [hfun]
    exact continuous_const
  · have hfun : (fun x : ℝ ↦ namiokaCounterexample (a, x)) =
        fun x : ℝ ↦ 2 * a * x / (a ^ 2 + x ^ 2) := by
      ext x
      simp [namiokaCounterexample_apply, ha]
    rw [hfun]
    refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_
    positivity

/-- `namiokaCounterexample` is not jointly continuous at $(0, 0)$, since along the diagonal
$t \mapsto (t, t)$ with $t \neq 0$ its value is constantly $1 \neq 0$. -/
theorem not_continuousAt_namiokaCounterexample_zero :
    ¬ ContinuousAt namiokaCounterexample (0, 0) := by
  intro hcont
  have hdiag : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1), (1 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (0, 0)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h1.prodMk_nhds h1
  have hlim1 : Tendsto
      (fun n : ℕ ↦ namiokaCounterexample ((1 : ℝ) / ((n : ℝ) + 1), (1 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (namiokaCounterexample (0, 0))) :=
    hcont.tendsto.comp hdiag
  have hconst : (fun n : ℕ ↦
      namiokaCounterexample ((1 : ℝ) / ((n : ℝ) + 1), (1 : ℝ) / ((n : ℝ) + 1))) = fun _ ↦ 1 := by
    ext n
    have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    simp only [namiokaCounterexample_apply, hpos.ne', and_self, ↓reduceIte]
    field_simp [hpos.ne']
    ring
  rw [hconst, namiokaCounterexample_apply] at hlim1
  simp only [and_self, ↓reduceIte] at hlim1
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim1
  norm_num at h01

end Witnesses

end Topology
