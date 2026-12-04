module

public import PaperLib.RepresentationTheory.Weingarten.MonotoneFactorization
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import TauCeti.GroupTheory.Perm.Cycle.Enumeration
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Weakly Monotone Transposition Walks and the Catalan Geodesic Formula

This module develops weakly monotone transposition walks in the symmetric group $\mathfrak{S}_d$
and proves the Catalan geodesic product formula:

- `Equiv.Perm.IsWeaklyMonotoneTranspositionList`: transposition lists $(i_1, j_1), \dots,$
  $(i_r, j_r)$ with $i_m < j_m$ and weakly increasing second coordinates $j_1 \le \dots \le j_r$.
- `Equiv.Perm.weaklyMonotoneWalkCount`: the number $\vec{W}_k(\rho, \sigma)$ of weakly monotone
  transposition walks from $\rho$ to $\sigma$ of length $|\rho^{-1}\sigma| + 2k$.
- `Equiv.Perm.weaklyMonotoneWalkCount_zero_eq_prod_catalan`,
  `Equiv.Perm.weaklyMonotoneWalkCount_zero_eq_prod_choose_div`, and
  `Equiv.Perm.weaklyMonotoneWalkCount_zero_cast_eq_prod_inv_mul_choose`: the geodesic ($k = 0$) walk
  count equals $\prod_{c \in \mathrm{cycleType}(\rho^{-1}\sigma)} C_{c - 1}
  = \prod_{c \in \mathrm{cycleType}(\rho^{-1}\sigma)} \frac{1}{c}\binom{2c - 2}{c - 1}$.

## Main declarations

- `Equiv.Perm.IsWeaklyMonotoneTranspositionList`,
  `Equiv.Perm.isWeaklyMonotoneTranspositionList_iff`,
  `Equiv.Perm.isStrictlyMonotoneTranspositionList_nil`,
  `Equiv.Perm.IsStrictlyMonotoneTranspositionList.isWeaklyMonotoneTranspositionList`.
- `Equiv.Perm.weaklyMonotoneWalkCount`, `Equiv.Perm.weaklyMonotoneWalkCount_def`,
  `Equiv.Perm.weaklyMonotoneWalkCount_eq_one_inv_mul`,
  `Equiv.Perm.weaklyMonotoneWalkCount_zero_one_one`.
- `Equiv.Perm.weaklyMonotoneWalkCount_zero_eq_prod_catalan`,
  `Equiv.Perm.weaklyMonotoneWalkCount_zero_eq_prod_choose_div`,
  `Equiv.Perm.weaklyMonotoneWalkCount_zero_cast_eq_prod_inv_mul_choose`.
-/

public section

/-! ### Weakly monotone walks and the Catalan geodesic product formula -/

namespace Equiv.Perm

/-- A list of index pairs `L : List (Fin d × Fin d)` is **weakly monotone** if every `(i, j) ∈ L`
satisfies `i < j` and the second coordinates `L.map Prod.snd` are non-decreasing (`≤`). -/
def IsWeaklyMonotoneTranspositionList {d : ℕ} (L : List (Fin d × Fin d)) : Prop :=
  (∀ p ∈ L, p.1 < p.2) ∧ (L.map Prod.snd).Pairwise (· ≤ ·)

/-- Unfolding characterization of `Equiv.Perm.IsWeaklyMonotoneTranspositionList`. -/
@[simp, grind =]
theorem isWeaklyMonotoneTranspositionList_iff {d : ℕ} (L : List (Fin d × Fin d)) :
    IsWeaklyMonotoneTranspositionList L ↔
      (∀ p ∈ L, p.1 < p.2) ∧ (L.map Prod.snd).Pairwise (· ≤ ·) := Iff.rfl

/-- Every strictly monotone transposition list is also weakly monotone. -/
theorem IsStrictlyMonotoneTranspositionList.isWeaklyMonotoneTranspositionList {d : ℕ}
    {L : List (Fin d × Fin d)} (hL : IsStrictlyMonotoneTranspositionList L) :
    IsWeaklyMonotoneTranspositionList L := by
  rw [isStrictlyMonotoneTranspositionList_iff] at hL
  exact ⟨hL.1, hL.2.imp fun h ↦ le_of_lt h⟩

/-- The number of weakly monotone transposition walks from `ρ` to `σ` in `|ρ⁻¹ * σ| + 2 * k`
steps: weakly monotone transposition lists `L` of length `(ρ⁻¹ * σ).transpositionWordNorm + 2 * k`
whose product equals `ρ⁻¹ * σ`. -/
noncomputable def weaklyMonotoneWalkCount {d : ℕ} (k : ℕ) (ρ σ : Equiv.Perm (Fin d)) : ℕ :=
  Nat.card { L : List (Fin d × Fin d) //
    IsWeaklyMonotoneTranspositionList L ∧
      L.length = (ρ⁻¹ * σ).transpositionWordNorm + 2 * k ∧
      (L.map fun p ↦ Equiv.swap p.1 p.2).prod = ρ⁻¹ * σ }

/-- Definitional formula for `Equiv.Perm.weaklyMonotoneWalkCount`. -/
theorem weaklyMonotoneWalkCount_def {d : ℕ} (k : ℕ) (ρ σ : Equiv.Perm (Fin d)) :
    weaklyMonotoneWalkCount k ρ σ =
      Nat.card { L : List (Fin d × Fin d) //
        IsWeaklyMonotoneTranspositionList L ∧
          L.length = (ρ⁻¹ * σ).transpositionWordNorm + 2 * k ∧
          (L.map fun p ↦ Equiv.swap p.1 p.2).prod = ρ⁻¹ * σ } :=
  (rfl)

/-- Left-invariance of `Equiv.Perm.weaklyMonotoneWalkCount`: walks from `ρ` to `σ` equal walks
from `1` to `ρ⁻¹ * σ`. -/
theorem weaklyMonotoneWalkCount_eq_one_inv_mul {d : ℕ} (k : ℕ) (ρ σ : Equiv.Perm (Fin d)) :
    weaklyMonotoneWalkCount k ρ σ = weaklyMonotoneWalkCount k 1 (ρ⁻¹ * σ) := by
  simp [weaklyMonotoneWalkCount_def]

/-- There is a unique `0`-step weakly monotone walk from `1` to `1`. -/
@[simp]
theorem weaklyMonotoneWalkCount_zero_one_one (d : ℕ) :
    weaklyMonotoneWalkCount 0 (1 : Equiv.Perm (Fin d)) 1 = 1 := by
  rw [weaklyMonotoneWalkCount_def]
  have huniq : Unique { L : List (Fin d × Fin d) //
      IsWeaklyMonotoneTranspositionList L ∧
        L.length = ((1 : Equiv.Perm (Fin d))⁻¹ * 1).transpositionWordNorm + 2 * 0 ∧
        (L.map fun p ↦ Equiv.swap p.1 p.2).prod = (1 : Equiv.Perm (Fin d))⁻¹ * 1 } :=
    { default := ⟨[], ⟨by simp, List.Pairwise.nil⟩, by simp, by simp⟩
      uniq := fun ⟨L, _, hlen, _⟩ ↦ Subtype.ext <| by
        simp only [inv_one, one_mul, transpositionWordNorm_one, mul_zero, add_zero,
          List.length_eq_zero_iff] at hlen
        exact hlen }
  exact Nat.card_unique

private abbrev GeoWalk (d : ℕ) (π : Equiv.Perm (Fin d)) : Type :=
  { L : List (Fin d × Fin d) //
    IsWeaklyMonotoneTranspositionList L ∧
      L.length = π.transpositionWordNorm ∧
      (L.map fun p ↦ Equiv.swap p.1 p.2).prod = π }

private instance finiteGeoWalk (d : ℕ) (π : Equiv.Perm (Fin d)) : Finite (GeoWalk d π) := by
  refine Finite.of_injective (fun L : GeoWalk d π ↦
    fun i : Fin π.transpositionWordNorm ↦ L.1[i.val]'(by rw [L.2.2.1]; exact i.isLt)) ?_
  intro L₁ L₂ h
  apply Subtype.ext
  apply List.ext_getElem (L₁.2.2.1.trans L₂.2.2.1.symm)
  intro i hi₁ hi₂
  exact congrFun h ⟨i, by rw [← L₁.2.2.1]; exact hi₁⟩

private theorem fixed_of_forall_snd_lt {d : ℕ} {L : List (Fin d × Fin d)}
    {y : Fin d} (hy : ∀ p ∈ L, p.1 < p.2 ∧ p.2 < y) :
    (L.map fun p ↦ Equiv.swap p.1 p.2).prod y = y := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      ih (fun q hq ↦ hy q (List.mem_cons_of_mem _ hq))]
    have hp := hy p List.mem_cons_self
    exact Equiv.swap_apply_of_ne_of_ne (hp.1.trans hp.2).ne' hp.2.ne'

private theorem last_snd_moved_of_geoWalk {d : ℕ} {L : List (Fin d × Fin d)} {i j : Fin d}
    (hgeo : IsWeaklyMonotoneTranspositionList (L ++ [(i, j)]) ∧
      (L ++ [(i, j)]).length =
        ((L ++ [(i, j)]).map fun p ↦ Equiv.swap p.1 p.2).prod.transpositionWordNorm) :
    ((L ++ [(i, j)]).map fun p ↦ Equiv.swap p.1 p.2).prod j ≠ j := by
  rcases hgeo with ⟨⟨hlt, hpair⟩, hlen⟩
  rw [List.map_append, List.pairwise_append] at hpair
  have hij : i < j := hlt (i, j) (by simp)
  have hL_lt : ∀ p ∈ L, p.1 < p.2 ∧ p.2 ≤ j := fun p hp ↦
    ⟨hlt p (List.mem_append_left _ hp), hpair.2.2 p.2 (List.mem_map_of_mem hp) j (by simp)⟩
  let π₀ := (L.map fun p ↦ Equiv.swap p.1 p.2).prod
  have hprod : ((L ++ [(i, j)]).map fun p ↦ Equiv.swap p.1 p.2).prod = π₀ * Equiv.swap i j := by
    rw [List.map_append, List.prod_append]; simp [π₀]
  rw [hprod, List.length_append, List.length_singleton] at hlen
  have hle0 : π₀.transpositionWordNorm ≤ L.length := by
    dsimp only [π₀]
    rw [← List.length_map (f := fun p : Fin d × Fin d ↦ Equiv.swap p.1 p.2)]
    refine transpositionWordNorm_le_length_of_prod_swap fun τ hτ ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact ⟨p.1, p.2, (hL_lt p hp).1.ne, rfl⟩
  have hstep := π₀.orbitCount_mul_swap_ite hij.ne
  have hnot : ¬ π₀.SameCycle i j := fun hsc ↦ by
    rw [ite_eq_left hsc] at hstep
    rw [transpositionWordNorm_def, hstep] at hlen
    rw [transpositionWordNorm_def] at hle0
    have := π₀.orbitCount_fin_le; have := (π₀ * Equiv.swap i j).orbitCount_fin_le; omega
  intro hfix
  have hπ₀i : π₀ i = j := by
    have := hfix; rw [hprod, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at this; exact this
  exact hnot ⟨1, by simpa using hπ₀i⟩

private theorem snd_le_of_geoWalk_of_fixed_gt {d : ℕ} {π : Equiv.Perm (Fin d)}
    {jMax : Fin d} (hfix : ∀ y : Fin d, jMax < y → π y = y)
    (L : GeoWalk d π) : ∀ p ∈ L.1, p.2 ≤ jMax := by
  induction hL : L.1 using List.reverseRecOn with
  | nil => intro p hp; simp at hp
  | append_singleton M q _ =>
    have hgeo : IsWeaklyMonotoneTranspositionList (M ++ [q]) ∧
        (M ++ [q]).length =
          ((M ++ [q]).map fun p ↦ Equiv.swap p.1 p.2).prod.transpositionWordNorm :=
      ⟨hL ▸ L.2.1, by rw [← hL, L.2.2.1, L.2.2.2]⟩
    have hmov := last_snd_moved_of_geoWalk hgeo
    rw [← hL, L.2.2.2] at hmov
    have hq2 : q.2 ≤ jMax := le_of_not_gt fun hgt ↦ hmov (hfix q.2 hgt)
    rcases (hL ▸ L.2.1).2 with hpair
    rw [List.map_append, List.pairwise_append] at hpair
    intro p hp
    rcases List.mem_append.mp hp with hpM | hq'
    · exact (hpair.2.2 p.2 (List.mem_map_of_mem hpM) q.2 (by simp)).trans hq2
    · simp only [List.mem_singleton] at hq'; subst hq'; exact hq2

private theorem card_sameCycle_eq_minimalPeriod {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (z : α) :
    Fintype.card { w : α // σ.SameCycle z w } = Function.minimalPeriod σ z := by
  let c := Function.minimalPeriod σ z
  have hc : 0 < c := Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts z)
  let e : Fin c ≃ { w : α // σ.SameCycle z w } :=
    { toFun i := ⟨(σ ^ i.val) z, ⟨(i.val : ℤ), by simp⟩⟩
      invFun w := ⟨(Classical.choose (SameCycle.exists_nat_pow_eq w.2)) % c, Nat.mod_lt _ hc⟩
      left_inv i := Fin.ext <| by
        let w : { w : α // σ.SameCycle z w } := ⟨(σ ^ i.val) z, ⟨(i.val : ℤ), by simp⟩⟩
        let m := Classical.choose (SameCycle.exists_nat_pow_eq w.2)
        have hsp : (⇑σ)^[m] z = w.1 := by
          simpa [Equiv.Perm.coe_pow] using Classical.choose_spec (SameCycle.exists_nat_pow_eq w.2)
        rw [← Function.iterate_mod_minimalPeriod_eq] at hsp
        dsimp only [w] at hsp
        rw [Equiv.Perm.coe_pow] at hsp
        exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hc) i.isLt).mp hsp
      right_inv w := Subtype.ext <| by
        have hsp := Classical.choose_spec (SameCycle.exists_nat_pow_eq w.2)
        rw [Equiv.Perm.coe_pow] at hsp
        change (⇑σ)^[(Classical.choose (SameCycle.exists_nat_pow_eq w.2)) % c] z = w.1
        rw [Function.iterate_mod_minimalPeriod_eq, hsp] }
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin c)

private theorem cycleType_mul_swap_of_sameCycle {d : ℕ} (π : Equiv.Perm (Fin d))
    {jMax : Fin d} (hjMax : π jMax ≠ jMax)
    (k : Fin (Function.minimalPeriod π jMax - 1)) :
    let c := Function.minimalPeriod π jMax
    let x := (π ^ (k.val + 1)) jMax
    let π' := π * Equiv.swap x jMax
    (π'.cycleType.map fun b ↦ catalan (b - 1)).prod * catalan (c - 1) =
      (π.cycleType.map fun b ↦ catalan (b - 1)).prod *
        (catalan k.val * catalan ((c - 2) - k.val)) := by
  intro c x π'
  have hc_pos : 0 < c :=
    Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts jMax)
  have hc_ge : 2 ≤ c := by
    by_contra hlt; have hc1 : c = 1 := by omega
    have hfp := Function.isPeriodicPt_minimalPeriod π jMax
    rw [show Function.minimalPeriod (⇑π) jMax = c from rfl, hc1] at hfp
    exact hjMax hfp
  let pt (r : ℕ) : Fin d := (π ^ r) jMax
  have hpt_inj : ∀ r₁ r₂, r₁ < c → r₂ < c → pt r₁ = pt r₂ → r₁ = r₂ := fun r₁ r₂ hr₁ hr₂ h ↦ by
    dsimp only [pt] at h
    rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow,
      Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hr₁ hr₂] at h
    exact h
  let p : Fin d → Prop := fun z ↦ π.SameCycle jMax z
  have hp_iff : ∀ z, p z ↔ ∃ r < c, z = pt r := fun z ↦ by
    refine ⟨fun hsc ↦ ?_, fun ⟨r, _, hzr⟩ ↦ ⟨(r : ℤ), by rw [hzr]; simp [pt]⟩⟩
    obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
    refine ⟨m % c, Nat.mod_lt m hc_pos, ?_⟩
    dsimp only [pt]; rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq,
      ← Equiv.Perm.coe_pow, hm]
  have hp_π : ∀ z, p (π z) ↔ p z := fun _ ↦ sameCycle_apply_right
  have hp_π' : ∀ z, p (π' z) ↔ p z := fun z ↦ by
    dsimp only [p, π']; rw [Equiv.Perm.mul_apply, sameCycle_apply_right]
    rcases eq_or_ne z x with rfl | hzx
    · rw [Equiv.swap_apply_left]
      exact iff_of_true (SameCycle.refl π jMax)
        ⟨((k.val + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
    · rcases eq_or_ne z jMax with rfl | hzj
      · rw [Equiv.swap_apply_right]
        exact iff_of_true ⟨((k.val + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
          (SameCycle.refl π z)
      · rw [Equiv.swap_apply_of_ne_of_ne hzx hzj]
  have hsub_out : (π'.subtypePerm (p := fun z ↦ ¬ p z) fun z ↦ not_congr (hp_π' z)) =
      (π.subtypePerm (p := fun z ↦ ¬ p z) fun z ↦ not_congr (hp_π z)) := by
    ext ⟨z, hnz⟩
    have hzx : z ≠ x := fun h ↦ hnz (h ▸ ⟨((k.val + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩)
    have hzj : z ≠ jMax := fun h ↦ hnz (h ▸ SameCycle.refl π jMax)
    simp [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzj]
  have hfct_π_in : (π.subtypePerm hp_π).fullCycleType = {c} := by
    rw [(π.subtypePerm hp_π).fullCycleType_of_forall_sameCycle (x := ⟨jMax, SameCycle.refl π jMax⟩)
      fun z ↦ Equiv.Perm.sameCycle_subtypePerm.mpr z.2]
    congr 1; exact card_sameCycle_eq_minimalPeriod π jMax
  have hfct_π'_in : (π'.subtypePerm hp_π').fullCycleType = {k.val + 1, (c - 1) - k.val} := by
    let idxOf (z : { z : Fin d // p z }) : ℕ := Classical.choose ((hp_iff z.1).mp z.2)
    have hidx_spec (z : { z : Fin d // p z }) : idxOf z < c ∧ z.1 = pt (idxOf z) :=
      Classical.choose_spec ((hp_iff z.1).mp z.2)
    have hidx_pt {r : ℕ} (hr : r < c) : idxOf ⟨pt r, ⟨(r : ℤ), by simp [pt]⟩⟩ = r :=
      hpt_inj _ r (hidx_spec _).1 hr (hidx_spec _).2.symm
    let lbl (z : { z : Fin d // p z }) : Bool := decide (0 < idxOf z ∧ idxOf z ≤ k.val + 1)
    have hπ'_pt {r : ℕ} (hr : r < c) :
        π' (pt r) = if r = 0 then pt (k.val + 2)
          else if r = k.val + 1 then pt 1 else pt (r + 1) := by
      dsimp only [π', Equiv.Perm.mul_apply]
      by_cases hr0 : r = 0
      · subst hr0; have hp0 : pt 0 = jMax := by simp [pt]
        rw [hp0, Equiv.swap_apply_right]
        simp only [↓reduceIte]
        dsimp only [x, pt]; rw [← Equiv.Perm.mul_apply, ← pow_succ']
      · rw [ite_eq_right hr0]
        by_cases hrk : r = k.val + 1
        · subst hrk; have hpk : pt (k.val + 1) = x := rfl
          rw [hpk, Equiv.swap_apply_left]
          simp only [↓reduceIte]
          dsimp only [pt]; simp
        · rw [ite_eq_right hrk]
          have hne_x : pt r ≠ x := fun h ↦ hrk (hpt_inj r (k.val + 1) hr (by omega) h)
          have hne_j : pt r ≠ jMax := fun h ↦ hr0 (hpt_inj r 0 hr hc_pos (by simpa [pt] using h))
          rw [Equiv.swap_apply_of_ne_of_ne hne_x hne_j]
          dsimp only [pt]; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hpt_c : pt c = pt 0 := by
      dsimp only [pt]; rw [Equiv.Perm.coe_pow, Function.isPeriodicPt_minimalPeriod π jMax,
        pow_zero, one_apply]
    have hlbl_step : ∀ z : { z : Fin d // p z }, lbl (π'.subtypePerm hp_π' z) = lbl z := by
      intro z
      obtain ⟨r, hr, hzr⟩ := (hp_iff z.1).mp z.2
      have hz_eq : z = ⟨pt r, ⟨(r : ℤ), by simp [pt]⟩⟩ := Subtype.ext hzr
      rw [hz_eq]; dsimp only [lbl]; rw [hidx_pt hr]
      have hnext : (π'.subtypePerm hp_π' ⟨pt r, ⟨(r : ℤ), by simp [pt]⟩⟩).1 =
          if r = 0 then pt (k.val + 2)
          else if r = k.val + 1 then pt 1 else pt (r + 1) := hπ'_pt hr
      by_cases hr0 : r = 0
      · subst hr0
        by_cases hkc : k.val + 2 = c
        · have heq1 : (π'.subtypePerm hp_π' ⟨pt 0, ⟨(0 : ℤ), by simp [pt]⟩⟩) =
              ⟨pt 0, ⟨(0 : ℤ), by simp [pt]⟩⟩ := by
            apply Subtype.ext; rw [hnext]; simp [hkc, hpt_c]
          rw [heq1, hidx_pt hc_pos]
        · have hk_lt : k.val + 2 < c := by
            have := k.isLt; dsimp only [c] at *; omega
          have heq1 : (π'.subtypePerm hp_π' ⟨pt 0, ⟨(0 : ℤ), by simp [pt]⟩⟩) =
              ⟨pt (k.val + 2), ⟨((k.val + 2 : ℕ) : ℤ), by rw [zpow_natCast]⟩⟩ := by
            apply Subtype.ext; rw [hnext]; simp
          rw [heq1, hidx_pt hk_lt]; simp
      · by_cases hrk : r = k.val + 1
        · subst hrk
          have heq1 : (π'.subtypePerm hp_π' ⟨pt (k.val + 1),
              ⟨((k.val + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩⟩) =
              ⟨pt 1, ⟨(1 : ℤ), by simp [pt]⟩⟩ := by
            apply Subtype.ext; rw [hnext]; simp
          rw [heq1, hidx_pt (by omega)]; simp
        · by_cases hrc : r + 1 = c
          · have heq1 : (π'.subtypePerm hp_π' ⟨pt r, ⟨(r : ℤ), by simp [pt]⟩⟩) =
                ⟨pt 0, ⟨(0 : ℤ), by simp [pt]⟩⟩ := by
              apply Subtype.ext; rw [hnext]; simp [hr0, hrk, hrc, hpt_c]
            rw [heq1, hidx_pt hc_pos]; simp; omega
          · have heq1 : (π'.subtypePerm hp_π' ⟨pt r, ⟨(r : ℤ), by simp [pt]⟩⟩) =
                ⟨pt (r + 1), ⟨((r + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩⟩ := by
              apply Subtype.ext; rw [hnext]; simp [hr0, hrk]
            rw [heq1, hidx_pt (by omega)]; simp only [decide_eq_decide]; omega
    have hreach_true : ∀ (t : ℕ) (ht : t ≤ k.val),
        (π'.subtypePerm hp_π').SameCycle
          ⟨pt (t + 1), ⟨((t + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩⟩
          ⟨pt 1, ⟨(1 : ℤ), by simp [pt]⟩⟩ := by
      intro t; induction t with
      | zero => intro _; exact SameCycle.refl _ _
      | succ t iht =>
        intro ht
        have hk_lt : k.val < c - 1 := k.isLt
        have hstep : (π'.subtypePerm hp_π')
            ⟨pt (t + 1), ⟨((t + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩⟩ =
            ⟨pt (t + 2), ⟨((t + 2 : ℕ) : ℤ), by rw [zpow_natCast]⟩⟩ := by
          apply Subtype.ext; dsimp only [Equiv.Perm.subtypePerm_apply]
          rw [hπ'_pt (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact (SameCycle.symm ⟨1, by simpa using hstep⟩).trans (iht (by omega))
    have hreach_false : ∀ (t : ℕ) (ht : k.val + 2 + t < c),
        (π'.subtypePerm hp_π').SameCycle
          ⟨pt (k.val + 2 + t), ⟨((k.val + 2 + t : ℕ) : ℤ), by rw [zpow_natCast]⟩⟩
          ⟨pt 0, ⟨(0 : ℤ), by simp [pt]⟩⟩ := by
      intro t; induction t with
      | zero =>
        intro _
        have hstep : (π'.subtypePerm hp_π') ⟨pt 0, ⟨(0 : ℤ), by simp [pt]⟩⟩ =
            ⟨pt (k.val + 2), ⟨((k.val + 2 : ℕ) : ℤ), by rw [zpow_natCast]⟩⟩ := by
          apply Subtype.ext; dsimp only [Equiv.Perm.subtypePerm_apply]
          rw [hπ'_pt hc_pos]; simp only [↓reduceIte]
        exact SameCycle.symm ⟨1, by simpa using congrArg Subtype.val hstep⟩
      | succ t iht =>
        intro ht
        have hstep : (π'.subtypePerm hp_π')
            ⟨pt (k.val + 2 + t), ⟨((k.val + 2 + t : ℕ) : ℤ), by rw [zpow_natCast]⟩⟩ =
            ⟨pt (k.val + 2 + (t + 1)),
              ⟨((k.val + 2 + (t + 1) : ℕ) : ℤ), by rw [zpow_natCast]⟩⟩ := by
          apply Subtype.ext; dsimp only [Equiv.Perm.subtypePerm_apply]
          rw [hπ'_pt (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1
        exact (SameCycle.symm ⟨1, by simpa using hstep⟩).trans (iht (by omega))
    have hsame_iff : ∀ z₁ z₂ : { z : Fin d // p z },
        (π'.subtypePerm hp_π').SameCycle z₁ z₂ ↔ lbl z₁ = lbl z₂ := by
      intro z₁ z₂; refine ⟨fun hsc ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
        induction n with
        | zero => simp
        | succ n ihn =>
          have hstep1 : (π'.subtypePerm hp_π').SameCycle
              ((π'.subtypePerm hp_π' ^ n) z₁) ((π'.subtypePerm hp_π' ^ (n + 1)) z₁) :=
            ⟨1, by rw [pow_succ', Equiv.Perm.mul_apply]; simp⟩
          rw [pow_succ', Equiv.Perm.mul_apply, hlbl_step, ihn (hsc.trans hstep1.symm)]
      · suffices hrep : ∀ z : { z : Fin d // p z },
            (π'.subtypePerm hp_π').SameCycle z
              (if lbl z then ⟨pt 1, ⟨(1 : ℤ), by simp [pt]⟩⟩
               else ⟨pt 0, ⟨(0 : ℤ), by simp [pt]⟩⟩) by
          have h1 := hrep z₁; have h2 := hrep z₂; rw [heq] at h1; exact h1.trans h2.symm
        intro z
        obtain ⟨r, hr, hzr⟩ := (hp_iff z.1).mp z.2
        have hz_eq : z = ⟨pt r, ⟨(r : ℤ), by simp [pt]⟩⟩ := Subtype.ext hzr
        have hlbl_r : lbl ⟨pt r, ⟨(r : ℤ), by simp [pt]⟩⟩ = decide (0 < r ∧ r ≤ k.val + 1) := by
          dsimp only [lbl]; rw [hidx_pt hr]
        rw [hz_eq, hlbl_r]
        by_cases hcond : 0 < r ∧ r ≤ k.val + 1
        · rw [decide_eq_true_iff.mpr hcond]; simp only [↓reduceIte]
          convert hreach_true (r - 1) (by omega) using 2; ext; dsimp only; congr 2; omega
        · rw [decide_eq_false_iff_not.mpr hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
          rcases Nat.eq_zero_or_pos r with rfl | hrpos
          · exact SameCycle.refl _ _
          · convert hreach_false (r - (k.val + 2)) (by omega) using 2
            ext; dsimp only; congr 2; omega
    let st := SameCycle.setoid (π'.subtypePerm hp_π')
    let eQuot : Quotient st ≃ Bool :=
      Equiv.ofBijective (Quotient.lift lbl fun a b hab ↦ (hsame_iff a b).mp hab)
        ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦
          Quotient.sound ((hsame_iff a b).mpr hab)) h,
         fun b ↦ by
           cases b
           · refine ⟨Quotient.mk st ⟨pt 0, ⟨(0 : ℤ), by simp [pt]⟩⟩, ?_⟩
             change lbl ⟨pt 0, _⟩ = false
             dsimp only [lbl]; rw [hidx_pt hc_pos]; simp
           · refine ⟨Quotient.mk st ⟨pt 1, ⟨(1 : ℤ), by simp [pt]⟩⟩, ?_⟩
             change lbl ⟨pt 1, _⟩ = true
             dsimp only [lbl]; rw [hidx_pt (by omega)]; simp⟩
    let sz : Bool → ℕ := fun b ↦ if b then k.val + 1 else (c - 1) - k.val
    rw [Equiv.Perm.fullCycleType_eq_map_univ _ eQuot (f := sz) (fun z ↦ ?_)]
    · rw [Fintype.univ_bool]; simp [sz, Multiset.insert_eq_cons]
    · rw [← card_sameCycle_eq_minimalPeriod]
      have heq_z : eQuot (Quotient.mk (SameCycle.setoid (π'.subtypePerm hp_π')) z) = lbl z := rfl
      change sz (eQuot (Quotient.mk (SameCycle.setoid (π'.subtypePerm hp_π')) z)) = _
      rw [heq_z]
      cases hbz : lbl z
      · simp only [sz, Bool.false_eq_true, ↓reduceIte]
        have hbi : Fin ((c - 1) - k.val) ≃ { w : { z : Fin d // p z } //
            (π'.subtypePerm hp_π').SameCycle z w } :=
          { toFun t :=
              let idx := if t.val = 0 then 0 else k.val + 1 + t.val
              ⟨⟨pt idx, ⟨(idx : ℤ), by simp [pt]⟩⟩,
                (hsame_iff z _).mpr (by
                  rw [hbz]; dsimp only [lbl]; rw [hidx_pt (by dsimp [idx]; split_ifs <;> omega)]
                  dsimp [idx]; split_ifs with ht0
                  · simp
                  · simp; omega)⟩
            invFun w :=
              ⟨if idxOf w.1 = 0 then 0 else idxOf w.1 - (k.val + 1), by
                have hlw : lbl w.1 = false := hbz ▸ ((hsame_iff z w.1).mp w.2).symm
                dsimp only [lbl] at hlw; rw [decide_eq_false_iff_not] at hlw
                have := (hidx_spec w.1).1; split_ifs <;> omega⟩
            left_inv t := Fin.ext <| by
              dsimp only; rw [hidx_pt (by split_ifs <;> omega)]; split_ifs <;> omega
            right_inv w := Subtype.ext <| Subtype.ext <| by
              have hlw : lbl w.1 = false := hbz ▸ ((hsame_iff z w.1).mp w.2).symm
              dsimp only [lbl] at hlw; rw [decide_eq_false_iff_not] at hlw
              have hsp := hidx_spec w.1
              dsimp only; split_ifs with h0 h1
              · rw [hsp.2, h0]
              · exfalso; omega
              · exfalso; omega
              · rw [hsp.2]; congr 1; omega }
        rw [← Fintype.card_congr hbi, Fintype.card_fin]
      · simp only [sz, ↓reduceIte]
        have hbi : Fin (k.val + 1) ≃ { w : { z : Fin d // p z } //
            (π'.subtypePerm hp_π').SameCycle z w } :=
          { toFun t :=
              ⟨⟨pt (t.val + 1), ⟨((t.val + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩⟩,
                (hsame_iff z _).mpr
                  (by rw [hbz]; dsimp only [lbl]; rw [hidx_pt (by omega)]; simp; omega)⟩
            invFun w :=
              ⟨idxOf w.1 - 1, by
                have hlw : lbl w.1 = true := hbz ▸ ((hsame_iff z w.1).mp w.2).symm
                dsimp only [lbl] at hlw; rw [decide_eq_true_iff] at hlw; omega⟩
            left_inv t := Fin.ext <| by dsimp only; rw [hidx_pt (by omega)]; omega
            right_inv w := Subtype.ext <| Subtype.ext <| by
              have hlw : lbl w.1 = true := hbz ▸ ((hsame_iff z w.1).mp w.2).symm
              dsimp only [lbl] at hlw; rw [decide_eq_true_iff] at hlw
              have hsp := hidx_spec w.1
              dsimp only; rw [hsp.2]; congr 1; omega }
        rw [← Fintype.card_congr hbi, Fintype.card_fin]
  have hfull : π'.fullCycleType + {c} = π.fullCycleType + {k.val + 1, (c - 1) - k.val} := by
    rw [π'.fullCycleType_eq_add_subtypePerm p hp_π', π.fullCycleType_eq_add_subtypePerm p hp_π,
      hsub_out, hfct_π'_in, hfct_π_in]
    abel
  have hfilt := congrArg (Multiset.filter (fun n ↦ 2 ≤ n)) hfull
  simp only [Multiset.filter_add, Multiset.filter_singleton,
    Multiset.insert_eq_cons, Multiset.filter_cons] at hfilt
  have hfc1 : Multiset.filter (fun n ↦ 2 ≤ n) π'.fullCycleType = π'.cycleType :=
    π'.filter_fullCycleType_eq_cycleType
  have hfc2 : Multiset.filter (fun n ↦ 2 ≤ n) π.fullCycleType = π.cycleType :=
    π.filter_fullCycleType_eq_cycleType
  rw [hfc1, hfc2, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ c) h)] at hfilt
  have hmap := congrArg (fun M : Multiset ℕ ↦ (M.map fun b ↦ catalan (b - 1)).prod) hfilt
  simp only [Multiset.map_add, Multiset.prod_add] at hmap
  have hsing : (Multiset.map (fun b ↦ catalan (b - 1)) ({c} : Multiset ℕ)).prod =
      catalan (c - 1) := by simp
  rw [hsing] at hmap
  have hprod2 :
      (Multiset.map (fun b ↦ catalan (b - 1))
        (if 2 ≤ k.val + 1 then {k.val + 1} else (0 : Multiset ℕ))).prod *
      (Multiset.map (fun b ↦ catalan (b - 1))
        (if 2 ≤ (c - 1) - k.val then {(c - 1) - k.val} else ∅)).prod =
      catalan k.val * catalan ((c - 2) - k.val) := by
    have hkv_lt : k.val < Function.minimalPeriod (⇑π) jMax - 1 := k.isLt
    have hm_ge : 2 ≤ Function.minimalPeriod (⇑π) jMax := hc_ge
    dsimp only [c] at *
    obtain ⟨m, hm_eq⟩ : ∃ m, Function.minimalPeriod (⇑π) jMax = m := ⟨_, rfl⟩
    obtain ⟨kv, hkv_eq⟩ : ∃ kv, k.val = kv := ⟨_, rfl⟩
    rw [hkv_eq] at hkv_lt ⊢
    split_ifs with h1 h2 h2
    · rw [hm_eq] at h2 hkv_lt hm_ge ⊢
      simp only [Multiset.map_singleton, Multiset.prod_singleton, Nat.add_sub_cancel]
      congr 1; congr 1; omega
    · rw [hm_eq] at h2 hkv_lt hm_ge ⊢
      simp only [Multiset.map_singleton, Multiset.prod_singleton, Nat.add_sub_cancel]
      have h0 : m - 2 - kv = 0 := by omega
      rw [h0]; simp
    · rw [hm_eq] at h2 hkv_lt hm_ge ⊢
      have hk0 : kv = 0 := by omega
      subst hk0
      simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, Multiset.map_singleton,
        Multiset.prod_singleton, Nat.sub_zero, catalan_zero]
      congr 1
    · rw [hm_eq] at h2 hkv_lt hm_ge ⊢
      have hk0 : kv = 0 := by omega
      have hm2 : m = 2 := by omega
      subst hk0 hm2
      simp
  rwa [hprod2] at hmap

private def listSnoc {α : Type*} : (l : List α) → l ≠ [] → List α × α
  | [], h => absurd rfl h
  | [a], _ => ([], a)
  | a :: b :: t, _ =>
    let r := listSnoc (b :: t) (List.cons_ne_nil _ _)
    (a :: r.1, r.2)

private theorem listSnoc_spec {α : Type*} : ∀ (l : List α) (hl : l ≠ []),
    l = (listSnoc l hl).1 ++ [(listSnoc l hl).2]
  | [], h => absurd rfl h
  | [a], _ => rfl
  | a :: b :: t, _ => by
    have ih := listSnoc_spec (b :: t) (List.cons_ne_nil _ _)
    simp only [listSnoc, List.cons_append]
    exact congrArg (a :: ·) ih

private theorem minimalPeriod_mem_cycleType {d : ℕ} (π : Equiv.Perm (Fin d)) {z : Fin d}
    (hz : π z ≠ z) : Function.minimalPeriod π z ∈ π.cycleType := by
  let p : Fin d → Prop := fun w ↦ π.SameCycle z w
  have hp : ∀ w, p (π w) ↔ p w := fun _ ↦ sameCycle_apply_right
  have hc_pos : 0 < Function.minimalPeriod π z :=
    Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts z)
  have hc_ge : 2 ≤ Function.minimalPeriod π z := by
    by_contra hlt; have hc1 : Function.minimalPeriod π z = 1 := by omega
    have hfp := Function.isPeriodicPt_minimalPeriod π z
    rw [hc1] at hfp
    exact hz hfp
  have hsub : (π.subtypePerm hp).fullCycleType = {Function.minimalPeriod π z} := by
    rw [(π.subtypePerm hp).fullCycleType_of_forall_sameCycle (x := ⟨z, SameCycle.refl π z⟩)
      fun ⟨w, hw⟩ ↦ Equiv.Perm.sameCycle_subtypePerm.mpr hw]
    congr 1; exact card_sameCycle_eq_minimalPeriod π z
  have hmem_full : Function.minimalPeriod π z ∈ π.fullCycleType := by
    rw [π.fullCycleType_eq_add_subtypePerm p hp, hsub]
    simp
  rw [← π.filter_fullCycleType_eq_cycleType]
  exact Multiset.mem_filter.mpr ⟨hmem_full, hc_ge⟩

private noncomputable def geoWalkSplit {d r : ℕ} (π : Equiv.Perm (Fin d))
    (hr : π.transpositionWordNorm = r + 1)
    {jMax : Fin d} (hjMax : π jMax ≠ jMax) (hjMax_fix : ∀ y : Fin d, jMax < y → π y = y)
    (L : GeoWalk d π) :
    Σ k : Fin (Function.minimalPeriod π jMax - 1),
      GeoWalk d (π * Equiv.swap ((π ^ (k.val + 1)) jMax) jMax) := by
  let c := Function.minimalPeriod π jMax
  have hc_pos : 0 < c :=
    Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts jMax)
  let x (k : Fin (c - 1)) : Fin d := (π ^ (k.val + 1)) jMax
  have hx_ne : ∀ k : Fin (c - 1), x k ≠ jMax := fun k ↦ by
    dsimp only [x]; rw [Equiv.Perm.coe_pow]
    exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) (by omega)
  have hx_sc : ∀ k : Fin (c - 1), π.SameCycle (x k) jMax := fun k ↦ by
    have h1 : π.SameCycle jMax (x k) :=
      ⟨((k.val + 1 : ℕ) : ℤ), by dsimp only [x]; rw [zpow_natCast]⟩
    exact h1.symm
  have hne_nil : L.1 ≠ [] := fun h ↦ by have := L.2.2.1; simp [h, hr] at this
  let M := (listSnoc L.1 hne_nil).1
  let q := (listSnoc L.1 hne_nil).2
  have hL_eq : L.1 = M ++ [q] := listSnoc_spec L.1 hne_nil
  have hgeo : IsWeaklyMonotoneTranspositionList (M ++ [q]) ∧
      (M ++ [q]).length =
        ((M ++ [q]).map fun p ↦ Equiv.swap p.1 p.2).prod.transpositionWordNorm :=
    ⟨hL_eq ▸ L.2.1, by rw [← hL_eq, L.2.2.1, L.2.2.2]⟩
  have hmov := last_snd_moved_of_geoWalk hgeo
  rw [← hL_eq, L.2.2.2] at hmov
  have hq2_le : q.2 ≤ jMax := le_of_not_gt fun hgt ↦ hmov (hjMax_fix q.2 hgt)
  have hq2_ge : jMax ≤ q.2 := by
    by_contra hlt_q
    have hall_lt : ∀ p ∈ L.1, p.1 < p.2 ∧ p.2 < jMax := by
      rcases (hL_eq ▸ L.2.1) with ⟨hlt, hpair⟩
      rw [List.map_append, List.pairwise_append] at hpair
      intro p hp; rw [hL_eq] at hp
      rcases List.mem_append.mp hp with hpM | hq'
      · have hle_q2 : p.2 ≤ q.2 :=
          hpair.2.2 p.2 (List.mem_map_of_mem hpM) q.2 (by simp)
        exact ⟨hlt p (List.mem_append_left _ hpM), lt_of_le_of_lt hle_q2 (not_le.mp hlt_q)⟩
      · rw [List.mem_singleton] at hq'; subst hq'
        exact ⟨hlt q (by simp), not_le.mp hlt_q⟩
    exact hjMax ((L.2.2.2 ▸ fixed_of_forall_snd_lt hall_lt))
  have hq2 : q.2 = jMax := le_antisymm hq2_le hq2_ge
  have hq1_lt : q.1 < jMax := hq2 ▸ (hL_eq ▸ L.2.1).1 q (by simp)
  have hprod : (M.map fun p ↦ Equiv.swap p.1 p.2).prod = π * Equiv.swap q.1 jMax := by
    have hp := L.2.2.2
    have hq_pair : q = (q.1, jMax) := Prod.ext rfl hq2
    rw [hL_eq, hq_pair, List.map_append, List.prod_append] at hp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp
    simpa [mul_assoc] using congrArg (· * Equiv.swap q.1 jMax) hp
  have hM_wm : IsWeaklyMonotoneTranspositionList M := by
    rcases (hL_eq ▸ L.2.1) with ⟨hlt, hpair⟩
    rw [List.map_append, List.pairwise_append] at hpair
    exact ⟨fun p hp ↦ hlt p (List.mem_append_left _ hp), hpair.1⟩
  have hM_len : M.length = r := by
    have hl := L.2.2.1
    rw [hL_eq, List.length_append, List.length_singleton, hr] at hl
    omega
  have hle_norm : (π * Equiv.swap q.1 jMax).transpositionWordNorm ≤ r := by
    rw [← hprod, ← hM_len, ← List.length_map (f := fun p : Fin d × Fin d ↦ Equiv.swap p.1 p.2)]
    refine transpositionWordNorm_le_length_of_prod_swap fun τ hτ ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact ⟨p.1, p.2, (hM_wm.1 p hp).ne, rfl⟩
  have hsc_q : π.SameCycle q.1 jMax := by
    have hst := π.orbitCount_mul_swap_ite hq1_lt.ne
    by_contra hnot
    rw [ite_eq_right hnot] at hst
    simp only [transpositionWordNorm_def] at hst hle_norm hr
    have := π.orbitCount_fin_le; omega
  let m := Classical.choose hsc_q.symm.exists_nat_pow_eq
  have hm : (π ^ m) jMax = q.1 := Classical.choose_spec hsc_q.symm.exists_nat_pow_eq
  have hm_mod : (π ^ (m % c)) jMax = q.1 := by
    rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hm]
  have hm_pos : 0 < m % c := by
    by_contra h0
    have h0' : m % c = 0 := by omega
    rw [h0', pow_zero, one_apply] at hm_mod
    exact hq1_lt.ne hm_mod.symm
  let k : Fin (c - 1) := ⟨m % c - 1, by have := Nat.mod_lt m hc_pos; omega⟩
  have hxk : x k = q.1 := by dsimp only [x, k]; rw [← hm_mod]; congr 2; omega
  have hnorm_k : (π * Equiv.swap (x k) jMax).transpositionWordNorm = r := by
    have hst := π.orbitCount_mul_swap_ite (hx_ne k)
    rw [ite_eq_left (hx_sc k)] at hst
    simp only [transpositionWordNorm_def] at hr ⊢
    have := π.orbitCount_fin_le; omega
  have hxk' : (π ^ (k.val + 1)) jMax = q.1 := hxk
  exact ⟨k, ⟨M, hM_wm, by rw [hM_len, hnorm_k], by rw [hprod, hxk']⟩⟩

private theorem geoWalkSplit_spec {d r : ℕ} (π : Equiv.Perm (Fin d))
    (hr : π.transpositionWordNorm = r + 1)
    {jMax : Fin d} (hjMax : π jMax ≠ jMax) (hjMax_fix : ∀ y : Fin d, jMax < y → π y = y)
    (L : GeoWalk d π) :
    let res := geoWalkSplit π hr hjMax hjMax_fix L
    res.2.1 ++ [((π ^ (res.1.val + 1)) jMax, jMax)] = L.1 := by
  dsimp only [geoWalkSplit]
  set hne_nil : L.1 ≠ [] := fun h ↦ by have := L.2.2.1; simp [h, hr] at this
  set M := (listSnoc L.1 hne_nil).1
  set q := (listSnoc L.1 hne_nil).2
  have hL_eq : L.1 = M ++ [q] := listSnoc_spec L.1 hne_nil
  have hgeo : IsWeaklyMonotoneTranspositionList (M ++ [q]) ∧
      (M ++ [q]).length =
        ((M ++ [q]).map fun p ↦ Equiv.swap p.1 p.2).prod.transpositionWordNorm :=
    ⟨hL_eq ▸ L.2.1, by rw [← hL_eq, L.2.2.1, L.2.2.2]⟩
  have hmov := last_snd_moved_of_geoWalk hgeo
  rw [← hL_eq, L.2.2.2] at hmov
  have hq2_le : q.2 ≤ jMax := le_of_not_gt fun hgt ↦ hmov (hjMax_fix q.2 hgt)
  have hq2_ge : jMax ≤ q.2 := by
    by_contra hlt_q
    have hall_lt : ∀ p ∈ L.1, p.1 < p.2 ∧ p.2 < jMax := by
      rcases (hL_eq ▸ L.2.1) with ⟨hlt, hpair⟩
      rw [List.map_append, List.pairwise_append] at hpair
      intro p hp; rw [hL_eq] at hp
      rcases List.mem_append.mp hp with hpM | hq'
      · have hle_q2 : p.2 ≤ q.2 := hpair.2.2 p.2 (List.mem_map_of_mem hpM) q.2 (by simp)
        exact ⟨hlt p (List.mem_append_left _ hpM), lt_of_le_of_lt hle_q2 (not_le.mp hlt_q)⟩
      · rw [List.mem_singleton] at hq'; subst hq'
        exact ⟨hlt q (by simp), not_le.mp hlt_q⟩
    exact hjMax ((L.2.2.2 ▸ fixed_of_forall_snd_lt hall_lt))
  have hq2 : q.2 = jMax := le_antisymm hq2_le hq2_ge
  have hq1_lt : q.1 < jMax := hq2 ▸ (hL_eq ▸ L.2.1).1 q (by simp)
  have hprod : (M.map fun p ↦ Equiv.swap p.1 p.2).prod = π * Equiv.swap q.1 jMax := by
    have hp := L.2.2.2
    have hq_pair : q = (q.1, jMax) := Prod.ext rfl hq2
    rw [hL_eq, hq_pair, List.map_append, List.prod_append] at hp
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp
    simpa [mul_assoc] using congrArg (· * Equiv.swap q.1 jMax) hp
  have hM_wm : IsWeaklyMonotoneTranspositionList M := by
    rcases (hL_eq ▸ L.2.1) with ⟨hlt, hpair⟩
    rw [List.map_append, List.pairwise_append] at hpair
    exact ⟨fun p hp ↦ hlt p (List.mem_append_left _ hp), hpair.1⟩
  have hM_len : M.length = r := by
    have hl := L.2.2.1
    rw [hL_eq, List.length_append, List.length_singleton, hr] at hl
    omega
  have hle_norm : (π * Equiv.swap q.1 jMax).transpositionWordNorm ≤ r := by
    rw [← hprod, ← hM_len, ← List.length_map (f := fun p : Fin d × Fin d ↦ Equiv.swap p.1 p.2)]
    refine transpositionWordNorm_le_length_of_prod_swap fun τ hτ ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact ⟨p.1, p.2, (hM_wm.1 p hp).ne, rfl⟩
  have hsc_q : π.SameCycle q.1 jMax := by
    have hst := π.orbitCount_mul_swap_ite hq1_lt.ne
    by_contra hnot
    rw [ite_eq_right hnot] at hst
    simp only [transpositionWordNorm_def] at hst hle_norm hr
    have := π.orbitCount_fin_le; omega
  have hsp := Classical.choose_spec hsc_q.symm.exists_nat_pow_eq
  set c := Function.minimalPeriod π jMax
  have hc_pos : 0 < c :=
    Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts jMax)
  have hm_mod : (π ^ ((Classical.choose hsc_q.symm.exists_nat_pow_eq) % c)) jMax = q.1 := by
    rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hsp]
  have hm_pos : 0 < (Classical.choose hsc_q.symm.exists_nat_pow_eq) % c := by
    by_contra h0
    have h0' : (Classical.choose hsc_q.symm.exists_nat_pow_eq) % c = 0 := by omega
    rw [h0', pow_zero, one_apply] at hm_mod
    exact hq1_lt.ne hm_mod.symm
  have hxk : (π ^ ((Classical.choose hsc_q.symm.exists_nat_pow_eq) % c - 1 + 1)) jMax = q.1 := by
    calc (π ^ ((Classical.choose hsc_q.symm.exists_nat_pow_eq) % c - 1 + 1)) jMax
        = (π ^ ((Classical.choose hsc_q.symm.exists_nat_pow_eq) % c)) jMax := by congr 2; omega
      _ = q.1 := hm_mod
  rw [hxk, ← hq2, Prod.mk.eta, ← hL_eq]

/-- **Catalan Geodesic Product Formula**: the number of weakly monotone transposition walks from
`ρ` to `σ` of minimal length `(ρ⁻¹ * σ).transpositionWordNorm` equals
`∏ c ∈ (ρ⁻¹ * σ).cycleType, catalan (c - 1)`. -/
theorem weaklyMonotoneWalkCount_zero_eq_prod_catalan {d : ℕ} (ρ σ : Equiv.Perm (Fin d)) :
    weaklyMonotoneWalkCount 0 ρ σ =
      ((ρ⁻¹ * σ).cycleType.map fun c ↦ catalan (c - 1)).prod := by
  have hmain : ∀ (r : ℕ) (π : Equiv.Perm (Fin d)),
      π.transpositionWordNorm = r →
      Nat.card (GeoWalk d π) = (π.cycleType.map fun c ↦ catalan (c - 1)).prod := by
    intro r
    induction r with
    | zero =>
      intro π hr
      have hπ : π = 1 := by
        rw [transpositionWordNorm_def] at hr
        have hcc : TauCeti.orbitCount π = d := by have := π.orbitCount_fin_le; omega
        let _ : Fintype (Quotient (SameCycle.setoid π)) := Fintype.ofFinite _
        rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card] at hcc
        have hcc' : Fintype.card (Quotient (SameCycle.setoid π)) = Fintype.card (Fin d) := by
          rw [hcc, Fintype.card_fin]
        have hbij := (Fintype.bijective_iff_surjective_and_card
          (Quotient.mk (SameCycle.setoid π))).mpr ⟨Quotient.mk_surjective, hcc'.symm⟩
        ext x
        have hq : Quotient.mk (SameCycle.setoid π) x = Quotient.mk (SameCycle.setoid π) (π x) :=
          Quotient.sound ⟨1, by simp⟩
        have hxeq : x = π x := hbij.1 hq
        exact congrArg Fin.val hxeq.symm
      subst hπ
      have huniq : Unique (GeoWalk d 1) :=
        { default := ⟨[], ⟨by simp, List.Pairwise.nil⟩, by simp, by simp⟩
          uniq := fun ⟨L, _, hlen, _⟩ ↦ Subtype.ext <| by
            simp only [transpositionWordNorm_one, List.length_eq_zero_iff] at hlen; exact hlen }
      rw [Nat.card_unique]; simp
    | succ r ih =>
      intro π hr
      have hne1 : π ≠ 1 := fun h ↦ by simp [h] at hr
      have hsupp_ne : π.support.Nonempty := by
        have hex : ∃ x₀ : Fin d, π x₀ ≠ x₀ := by
          by_contra hall
          push Not at hall
          exact hne1 (Equiv.Perm.ext hall)
        obtain ⟨x₀, hx₀⟩ := hex
        exact ⟨x₀, Equiv.Perm.mem_support.mpr hx₀⟩
      let jMax := π.support.max' hsupp_ne
      have hjMax : π jMax ≠ jMax := Equiv.Perm.mem_support.mp (Finset.max'_mem _ _)
      have hjMax_fix : ∀ y : Fin d, jMax < y → π y = y := fun y hy ↦ by
        by_contra hmov
        exact hy.not_ge (Finset.le_max' _ y (Equiv.Perm.mem_support.mpr hmov))
      let c := Function.minimalPeriod π jMax
      have hc_pos : 0 < c :=
        Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts jMax)
      have hc_ge : 2 ≤ c := by
        by_contra hlt; have hc1 : c = 1 := by omega
        have hfp := Function.isPeriodicPt_minimalPeriod π jMax
        rw [show Function.minimalPeriod (⇑π) jMax = c from rfl, hc1] at hfp
        exact hjMax hfp
      let x (k : Fin (c - 1)) : Fin d := (π ^ (k.val + 1)) jMax
      have hx_ne : ∀ k : Fin (c - 1), x k ≠ jMax := fun k ↦ by
        dsimp only [x]; rw [Equiv.Perm.coe_pow]
        exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) (by omega)
      have hx_lt : ∀ k : Fin (c - 1), x k < jMax := fun k ↦ by
        have hsupp : x k ∈ π.support := by
          rw [Equiv.Perm.mem_support]; intro hfix
          have h1 : (π ^ (k.val + 2)) jMax = (π ^ (k.val + 1)) jMax := by
            rw [pow_succ', Equiv.Perm.mul_apply]; exact hfix
          have h2 : π jMax = jMax := by
            have := congrArg (π⁻¹ ^ (k.val + 1)) h1
            simpa [pow_succ', mul_assoc] using this
          exact hjMax h2
        exact lt_of_le_of_ne (Finset.le_max' _ _ hsupp) (hx_ne k)
      have hx_inj : Function.Injective x := fun k₁ k₂ h ↦ Fin.ext <| by
        dsimp only [x] at h
        rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow,
          Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega) (by omega)] at h
        omega
      have hx_sc : ∀ k : Fin (c - 1), π.SameCycle (x k) jMax := fun k ↦ by
        have h1 : π.SameCycle jMax (x k) :=
          ⟨((k.val + 1 : ℕ) : ℤ), by dsimp only [x]; rw [zpow_natCast]⟩
        exact h1.symm
      let invF : (Σ k : Fin (c - 1), GeoWalk d (π * Equiv.swap (x k) jMax)) → GeoWalk d π :=
        fun ⟨k, M⟩ ↦
          have hnorm_k : (π * Equiv.swap (x k) jMax).transpositionWordNorm = r := by
            have hst := π.orbitCount_mul_swap_ite (hx_ne k)
            rw [ite_eq_left (hx_sc k)] at hst
            simp only [transpositionWordNorm_def] at hr ⊢
            have := π.orbitCount_fin_le; omega
          have hM_le : ∀ q ∈ M.1, q.2 ≤ jMax := snd_le_of_geoWalk_of_fixed_gt
            (fun y hy ↦ by
              simp only [Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne ((hx_lt k).trans hy).ne' hy.ne']
              exact hjMax_fix y hy) M
          ⟨M.1 ++ [(x k, jMax)],
            ⟨fun q hq ↦ by
              rcases List.mem_append.mp hq with hqM | hq'
              · exact M.2.1.1 q hqM
              · rw [List.mem_singleton] at hq'; subst hq'; exact hx_lt k,
             by
              rw [List.map_append, List.pairwise_append]
              refine ⟨M.2.1.2, List.pairwise_singleton _ _, fun y hy z hz ↦ ?_⟩
              simp only [List.map_cons, List.map_nil, List.mem_singleton] at hz; subst hz
              obtain ⟨q, hqM, rfl⟩ := List.mem_map.mp hy
              exact hM_le q hqM⟩,
            by rw [List.length_append, List.length_singleton, M.2.2.1, hnorm_k, hr],
            by rw [List.map_append, List.prod_append, M.2.2.2]; simp [mul_assoc]⟩
      have hequiv : GeoWalk d π ≃ Σ k : Fin (c - 1), GeoWalk d (π * Equiv.swap (x k) jMax) :=
        { toFun := geoWalkSplit π hr hjMax hjMax_fix
          invFun := invF
          left_inv L := Subtype.ext (geoWalkSplit_spec π hr hjMax hjMax_fix L)
          right_inv p := by
            rcases p with ⟨k, M⟩
            let L : GeoWalk d π := invF ⟨k, M⟩
            have hsp := geoWalkSplit_spec π hr hjMax hjMax_fix L
            dsimp only at hsp
            have hL_val : L.1 = M.1 ++ [(x k, jMax)] := rfl
            rw [hL_val] at hsp
            have hlen_eq : (geoWalkSplit π hr hjMax hjMax_fix L).2.1.length = M.1.length := by
              have hlc := congrArg List.length hsp
              simp only [List.length_append, List.length_singleton] at hlc
              omega
            have hpop := List.append_inj hsp hlen_eq
            have hk_eq : (geoWalkSplit π hr hjMax hjMax_fix L).1 = k :=
              hx_inj (Prod.mk.inj (List.singleton_inj.mp hpop.2)).1
            exact Sigma.subtype_ext hk_eq hpop.1 }
      rw [Nat.card_congr hequiv, Nat.card_sigma]
      let _ : Fintype (Fin (c - 1)) := inferInstance
      rw [Finset.sum_congr rfl fun k _ ↦ ih (π * Equiv.swap (x k) jMax) (by
        have hst := π.orbitCount_mul_swap_ite (hx_ne k)
        rw [ite_eq_left (hx_sc k)] at hst
        simp only [transpositionWordNorm_def] at hr ⊢
        have := π.orbitCount_fin_le; omega)]
      have hc_mem : c ∈ π.cycleType := minimalPeriod_mem_cycleType π hjMax
      obtain ⟨M, hM⟩ := Multiset.exists_cons_of_mem hc_mem
      have hprod_split : (π.cycleType.map fun b ↦ catalan (b - 1)).prod =
          (M.map fun b ↦ catalan (b - 1)).prod * catalan (c - 1) := by
        rw [hM, Multiset.map_cons, Multiset.prod_cons, mul_comm]
      have hsum_eq : ∑ k : Fin (c - 1),
          ((π * Equiv.swap (x k) jMax).cycleType.map fun b ↦ catalan (b - 1)).prod =
          (M.map fun b ↦ catalan (b - 1)).prod *
            ∑ k : Fin (c - 1), catalan k.val * catalan ((c - 2) - k.val) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 := cycleType_mul_swap_of_sameCycle π hjMax k
        dsimp only at h1
        rw [hprod_split] at h1
        have hpos_cat : 0 < catalan (c - 1) := by
          rw [catalan_eq_centralBinom_div]
          exact Nat.div_pos (Nat.le_of_dvd (Nat.centralBinom_pos _) (Nat.succ_dvd_centralBinom _))
            (Nat.succ_pos _)
        have hassoc : (M.map fun b ↦ catalan (b - 1)).prod *
            (catalan k.val * catalan ((c - 2) - k.val)) * catalan (c - 1) =
            (M.map fun b ↦ catalan (b - 1)).prod * catalan (c - 1) *
              (catalan k.val * catalan ((c - 2) - k.val)) := by ring
        exact Nat.eq_of_mul_eq_mul_right hpos_cat (h1.trans hassoc.symm)
      have hcat_sum : (∑ k : Fin (c - 1), catalan k.val * catalan ((c - 2) - k.val)) =
          catalan (c - 1) := by
        have hidx : c - 1 = (c - 2) + 1 := by omega
        calc (∑ k : Fin (c - 1), catalan k.val * catalan ((c - 2) - k.val))
            = ∑ k : Fin ((c - 2) + 1), catalan k.val * catalan ((c - 2) - k.val) :=
              Finset.sum_equiv (finCongr hidx) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
          _ = catalan ((c - 2) + 1) := (catalan_succ (c - 2)).symm
          _ = catalan (c - 1) := by congr 1; omega
      rw [hsum_eq, hcat_sum, ← hprod_split]
  rw [weaklyMonotoneWalkCount_def]
  exact hmain (ρ⁻¹ * σ).transpositionWordNorm (ρ⁻¹ * σ) rfl

/-- Explicit central-binomial floor-quotient formula for `catalan (c - 1)` when `1 ≤ c`. -/
theorem catalan_sub_one_eq_choose_div {c : ℕ} (hc : 1 ≤ c) :
    catalan (c - 1) = Nat.choose (2 * c - 2) (c - 1) / c := by
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
  congr 2 <;> omega

/-- Explicit rational formula `(catalan (c - 1) : ℚ) = (c : ℚ)⁻¹ * Nat.choose (2 * c - 2) (c - 1)`
when `1 ≤ c`. -/
theorem catalan_sub_one_cast_eq_inv_mul_choose {c : ℕ} (hc : 1 ≤ c) :
    (catalan (c - 1) : ℚ) = (c : ℚ)⁻¹ * (Nat.choose (2 * c - 2) (c - 1) : ℕ) := by
  have hdvd : c ∣ Nat.centralBinom (c - 1) := by
    simpa [Nat.sub_add_cancel hc] using Nat.succ_dvd_centralBinom (c - 1)
  have hdiv : (catalan (c - 1) : ℚ) =
      ((Nat.choose (2 * c - 2) (c - 1) : ℕ) : ℚ) / (c : ℚ) := by
    rw [catalan_sub_one_eq_choose_div hc, Nat.cast_div (by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (c - 1) = 2 * c - 2 by omega] at hdvd
      exact hdvd) (Nat.cast_ne_zero.mpr (by omega))]
  rw [hdiv, div_eq_inv_mul]

/-- **Catalan Geodesic Product Formula (binomial quotient form)**: the number of minimal-length
weakly monotone transposition walks from `ρ` to `σ` equals
`∏ c ∈ (ρ⁻¹ * σ).cycleType, Nat.choose (2 * c - 2) (c - 1) / c`. -/
theorem weaklyMonotoneWalkCount_zero_eq_prod_choose_div {d : ℕ} (ρ σ : Equiv.Perm (Fin d)) :
    weaklyMonotoneWalkCount 0 ρ σ =
      ((ρ⁻¹ * σ).cycleType.map fun c ↦ Nat.choose (2 * c - 2) (c - 1) / c).prod := by
  rw [weaklyMonotoneWalkCount_zero_eq_prod_catalan]
  congr 1
  exact Multiset.map_congr rfl fun c hc ↦
    catalan_sub_one_eq_choose_div
      (Nat.succ_le_of_lt (lt_trans Nat.zero_lt_one (Equiv.Perm.one_lt_of_mem_cycleType hc)))

/-- **Catalan Geodesic Product Formula (rational form)**: over `ℚ`, the minimal-length weakly
monotone transposition walk count from `ρ` to `σ` equals
`∏ c ∈ (ρ⁻¹ * σ).cycleType, (c : ℚ)⁻¹ * Nat.choose (2 * c - 2) (c - 1)`. -/
theorem weaklyMonotoneWalkCount_zero_cast_eq_prod_inv_mul_choose {d : ℕ}
    (ρ σ : Equiv.Perm (Fin d)) :
    (weaklyMonotoneWalkCount 0 ρ σ : ℚ) =
      ((ρ⁻¹ * σ).cycleType.map fun c ↦
        let binom : ℕ := Nat.choose (2 * c - 2) (c - 1)
        (c : ℚ)⁻¹ * (binom : ℚ)).prod := by
  rw [weaklyMonotoneWalkCount_zero_eq_prod_catalan, Nat.cast_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun c hc ↦ ?_
  exact catalan_sub_one_cast_eq_inv_mul_choose
    (Nat.succ_le_of_lt (lt_trans Nat.zero_lt_one (Equiv.Perm.one_lt_of_mem_cycleType hc)))

end Equiv.Perm
