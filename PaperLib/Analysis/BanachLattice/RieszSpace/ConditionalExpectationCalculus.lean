module

public import PaperLib.Analysis.BanachLattice.RieszSpace.NaturalDomain
public import Mathlib.Analysis.Convex.Continuous

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Functional Calculus and Algebraic Closure of Conditional Expectation Range

This module develops the functional calculus and algebraic closure properties on the extended range
`PaperLib.RieszSpace.condExpRange` of a conditional expectation operator `F : E →ₗ[ℝ] E` in the
universal completion `PaperLib.RieszSpace.UniversalCompletion E`:

- **Principal band units**:
  `PaperLib.RieszSpace.extendedContinuousPrincipalBandUnit_mem_condExpRange` shows that
  `1 ⊓ (⨆ n : ℕ, n • h⁺)` lies in `PaperLib.RieszSpace.condExpRange e F hF`.
- **Component multiplication**: `PaperLib.RieszSpace.condExpRange_mul_mem_of_component` shows that
  if `p` is a unit component in `PaperLib.RieszSpace.condExpRange e F hF` and
  `u ∈ condExpRange e F hF`, then `p * u ∈ condExpRange e F hF`.
- **Continuous functional calculus and algebraic operations**:
  `PaperLib.RieszSpace.condExpRange_compReal_mem` shows closure of
  `PaperLib.RieszSpace.condExpRange e F hF` under `ExtendedContinuous.compReal φ` for any continuous
  `φ : ℝ → ℝ`, yielding closure under multiplication (`PaperLib.RieszSpace.condExpRange_mul_mem`),
  truncated reciprocals (`PaperLib.RieszSpace.condExpRange_invOfGeOne_mem`), and positive real
  powers (`PaperLib.RieszSpace.condExpRange_rpowPos_mem`).

## Main declarations

- `PaperLib.RieszSpace.extendedContinuousPrincipalBandUnit_mem_condExpRange`
- `PaperLib.RieszSpace.condExpRange_mul_mem_of_component`
- `PaperLib.RieszSpace.condExpRange_compReal_mem`
- `PaperLib.RieszSpace.condExpRange_mul_mem`
- `PaperLib.RieszSpace.condExpRange_invOfGeOne_mem`
- `PaperLib.RieszSpace.condExpRange_rpowPos_mem`
-/

public section

namespace PaperLib.RieszSpace

open Set

universe u

section Helpers

private lemma eq_zero_of_forall_pos_nat_inv_smul_le {G : Type*} [AddCommGroup G] [PartialOrder G]
    [Module ℝ G] [PosSMulMono ℝ G] [IsArchimedeanLatticeGroup G]
    {x y : G} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hbound : ∀ n : ℕ, 0 < n → x ≤ ((n : ℝ)⁻¹ • y)) : x = 0 := by
  refine IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hx hy fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hy
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 := smul_le_smul_of_nonneg_left (hbound n hn) hpos.le
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at h1
    simpa [Nat.cast_smul_eq_nsmul] using h1

private lemma ereal_coe_max (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe h)]

private lemma ereal_coe_min (a b : ℝ) : ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe h)]

private lemma finiteLocus_eq_univ_of_bounded_unit {K : Type*} [TopologicalSpace K]
    {p : ExtendedContinuous K} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p.finiteLocus = Set.univ := by
  ext ω
  simp only [ExtendedContinuous.mem_finiteLocus, Set.mem_univ, iff_true]
  refine ⟨(lt_of_le_of_lt (hp1 ω) ?_).ne, (lt_of_lt_of_le ?_ (hp0 ω)).ne'⟩
  · change (1 : ExtendedContinuous K) ω < ⊤
    rw [ExtendedContinuous.one_apply, ← EReal.coe_one]
    exact EReal.coe_lt_top (1 : ℝ)
  · change ⊥ < (0 : ExtendedContinuous K) ω
    rw [ExtendedContinuous.zero_apply, ← EReal.coe_zero]
    exact EReal.bot_lt_coe (0 : ℝ)

private lemma component_apply_zero_or_one {K : Type*} [TopologicalSpace K]
    [ExtremallyDisconnected K] {p : ExtendedContinuous K} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp_disj : p ⊓ (1 - p) = 0) (ω : K) : p ω = 0 ∨ p ω = 1 := by
  have hpfin : ω ∈ p.finiteLocus := by
    rw [finiteLocus_eq_univ_of_bounded_unit hp0 hp1]; exact trivial
  have h1fin : ω ∈ (1 : ExtendedContinuous K).finiteLocus := by
    rw [ExtendedContinuous.finiteLocus_one]; exact trivial
  have hmin : (p ⊓ (1 - p)) ω = 0 := by rw [hp_disj, ExtendedContinuous.zero_apply]
  rw [ExtendedContinuous.inf_apply, ExtendedContinuous.sub_apply_of_mem h1fin hpfin,
    ExtendedContinuous.one_apply, ← EReal.coe_toReal hpfin.1 hpfin.2] at hmin
  change min ((p ω).toReal : EReal) (((1 : ℝ) - (p ω).toReal : ℝ) : EReal) = ((0 : ℝ) : EReal)
    at hmin
  rw [← ereal_coe_min, EReal.coe_eq_coe_iff] at hmin
  rcases le_total (p ω).toReal (1 - (p ω).toReal) with hle | hle
  · left
    rw [min_eq_left hle] at hmin
    rw [← EReal.coe_toReal hpfin.1 hpfin.2, hmin, EReal.coe_zero]
  · right
    rw [min_eq_right hle] at hmin
    have hp_real : (p ω).toReal = 1 := by linarith
    rw [← EReal.coe_toReal hpfin.1 hpfin.2, hp_real, EReal.coe_one]

private lemma extendedContinuous_compReal_sum {K : Type*} [TopologicalSpace K]
    [ExtremallyDisconnected K] {ι : Type*} (s : Finset ι) (f : ι → C(ℝ, ℝ))
    (X : ExtendedContinuous K) :
    ExtendedContinuous.compReal (∑ i ∈ s, f i) X =
      ∑ i ∈ s, ExtendedContinuous.compReal (f i) X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ExtendedContinuous.compReal_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ExtendedContinuous.compReal_add, ih]

end Helpers

section RangeCalculus

variable {E : Type u} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
  {e : E} [IsWeakUnit e] {F : E →ₗ[ℝ] E}

/-- If `h ∈ condExpRange e F hF`, then its principal band unit
`extendedContinuousPrincipalBandUnit h` also lies in `condExpRange e F hF`. -/
theorem extendedContinuousPrincipalBandUnit_mem_condExpRange (hF : IsConditionalExpectation e F)
    {h : UniversalCompletion E} (hh : h ∈ condExpRange e F hF) :
    extendedContinuousPrincipalBandUnit h ∈ condExpRange e F hF := by
  rw [extendedContinuousPrincipalBandUnit_def]
  refine condExpRange_sSup_mem hF (Set.range_nonempty _) ⟨1, ?_⟩ ?_
  · rintro _ ⟨n, rfl⟩; exact inf_le_left
  · rintro _ ⟨n, rfl⟩
    exact condExpRange_inf_mem hF (one_mem_condExpRange hF)
      ((condExpRange e F hF).smul_mem (n : ℝ) (condExpRange_posPart_mem hF hh))

private lemma component_mul_nonneg_isLUB {K : Type*} [TopologicalSpace K] [ExtremallyDisconnected K]
    {p v : ExtendedContinuous K} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp_disj : p ⊓ (1 - p) = 0)
    (hv : 0 ≤ v) :
    IsLUB (Set.range fun k : ℕ ↦ v ⊓ (k : ℝ) • p) (p * v) := by
  have hpfin : ∀ ω : K, ω ∈ p.finiteLocus := fun ω ↦ by
    rw [finiteLocus_eq_univ_of_bounded_unit hp0 hp1]; exact trivial
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩
    refine ExtendedContinuous.le_of_dense v.dense_finiteLocus fun ω hωv ↦ ?_
    rw [ExtendedContinuous.inf_apply, ExtendedContinuous.mul_apply_of_mem (hpfin ω) hωv,
      ExtendedContinuous.smul_apply_of_mem (k : ℝ) (hpfin ω)]
    rcases component_apply_zero_or_one hp0 hp1 hp_disj ω with h0 | h1
    · rw [h0, mul_zero, zero_mul]
      exact min_le_right _ _
    · rw [h1, one_mul]
      exact min_le_left _ _
  · refine ExtendedContinuous.le_of_dense v.dense_finiteLocus fun ω hωv ↦ ?_
    rw [ExtendedContinuous.mul_apply_of_mem (hpfin ω) hωv]
    rcases component_apply_zero_or_one hp0 hp1 hp_disj ω with h0 | h1
    · rw [h0, zero_mul]
      have h0_mem : (v ⊓ ((0 : ℕ) : ℝ) • p) ω ≤ w ω := hw ⟨0, rfl⟩ ω
      rw [ExtendedContinuous.inf_apply, ExtendedContinuous.smul_apply_of_mem _ (hpfin ω),
        h0, mul_zero] at h0_mem
      have hvω : (0 : EReal) ≤ v ω := by
        rw [← ExtendedContinuous.zero_apply (K := K) ω]
        exact hv ω
      rwa [min_eq_right hvω] at h0_mem
    · obtain ⟨k, hk⟩ := exists_nat_ge (v ω).toReal
      have hv_le : v ω ≤ ((k : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hωv.1 hωv.2]
        exact EReal.coe_le_coe hk
      have hk_mem : (v ⊓ (k : ℝ) • p) ω ≤ w ω := hw ⟨k, rfl⟩ ω
      rw [ExtendedContinuous.inf_apply, ExtendedContinuous.smul_apply_of_mem (k : ℝ) (hpfin ω),
        h1, mul_one, min_eq_left hv_le] at hk_mem
      rwa [h1, one_mul]

/-- `condExpRange e F hF` is closed under multiplication by any component of `1` in
`condExpRange e F hF`. -/
theorem condExpRange_mul_mem_of_component (hF : IsConditionalExpectation e F)
    {p u : UniversalCompletion E} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp_disj : p ⊓ (1 - p) = 0)
    (hp : p ∈ condExpRange e F hF) (hu : u ∈ condExpRange e F hF) :
    p * u ∈ condExpRange e F hF := by
  have hpos : ∀ {v : UniversalCompletion E}, 0 ≤ v → v ∈ condExpRange e F hF →
      p * v ∈ condExpRange e F hF := by
    intro v hv0 hvR
    have hlub := component_mul_nonneg_isLUB hp0 hp1 hp_disj hv0
    rw [← hlub.csSup_eq (Set.range_nonempty _)]
    refine condExpRange_sSup_mem hF (Set.range_nonempty _) ⟨v, ?_⟩ ?_
    · rintro _ ⟨k, rfl⟩; exact inf_le_left
    · rintro _ ⟨k, rfl⟩
      exact condExpRange_inf_mem hF hvR ((condExpRange e F hF).smul_mem (k : ℝ) hp)
  have hu_split : u = u⁺ - u⁻ := (posPart_sub_negPart u).symm
  rw [hu_split, mul_sub]
  exact (condExpRange e F hF).sub_mem
    (hpos (posPart_nonneg u) (condExpRange_posPart_mem hF hu))
    (hpos (negPart_nonneg u) (condExpRange_negPart_mem hF hu))

private lemma exists_hat_approx_of_continuous (hF : IsConditionalExpectation e F)
    (φ : C(ℝ, ℝ)) (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    ∃ ℓ : C(ℝ, ℝ),
      (∀ u ∈ condExpRange e F hF, ExtendedContinuous.compReal ℓ u ∈ condExpRange e F hF) ∧
        (∀ x ∈ Set.Icc (-R) R, |ℓ x - φ x| ≤ ε) := by
  have huc : UniformContinuousOn φ (Set.Icc (-R) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous φ.continuous.continuousOn
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 * R / δ)
  let m : ℕ := max 1 m₀
  have hm1 : 1 ≤ m := le_max_left 1 m₀
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm1)
  let h : ℝ := 2 * R / (m : ℝ)
  have hhpos : 0 < h := div_pos (by linarith) hm_real
  have hh_lt_δ : h < δ := by
    have hm_gt : 2 * R / δ < (m : ℝ) := lt_of_lt_of_le hm₀ (Nat.cast_le.mpr (le_max_right 1 m₀))
    exact (div_lt_iff₀ hm_real).mpr (by
      have := (div_lt_iff₀ hδpos).mp hm_gt
      linarith)
  let t : Fin (m + 1) → ℝ := fun j ↦ -R + (j : ℝ) * h
  let hat : Fin (m + 1) → C(ℝ, ℝ) := fun j ↦
    (0 : C(ℝ, ℝ)) ⊔ ((1 : C(ℝ, ℝ)) - h⁻¹ • |ContinuousMap.id ℝ - ContinuousMap.const ℝ (t j)|)
  have hhat_nonneg : ∀ (j : Fin (m + 1)) (x : ℝ), 0 ≤ hat j x := fun j x ↦ le_sup_left
  have hhat_zero : ∀ (j : Fin (m + 1)) (x : ℝ), h ≤ |x - t j| → hat j x = 0 := by
    intro j x hdist
    have hle : 1 - h⁻¹ * |x - t j| ≤ 0 := by
      have hmul : 1 ≤ h⁻¹ * |x - t j| := by
        rw [inv_mul_eq_div, le_div_iff₀ hhpos, one_mul]
        exact hdist
      linarith
    exact sup_eq_left.mpr hle
  have hhat_sum : ∀ x ∈ Set.Icc (-R) R, ∑ j : Fin (m + 1), hat j x = 1 := by
    intro x hx
    have hquo_nonneg : 0 ≤ (x + R) / h := div_nonneg (by linarith [hx.1]) hhpos.le
    have hquo_le_m : (x + R) / h ≤ (m : ℝ) := by
      rw [div_le_iff₀ hhpos]
      have hmh : (m : ℝ) * h = 2 * R := by simp only [h]; field_simp [hm_real.ne']
      linarith [hx.2]
    let k₀ : ℕ := Nat.floor ((x + R) / h)
    have hex_k : ∃ k : ℕ, ∃ hkm : k < m,
        t ⟨k, Nat.lt_succ_of_lt hkm⟩ ≤ x ∧ x ≤ t ⟨k + 1, Nat.succ_lt_succ hkm⟩ := by
      by_cases hk : k₀ < m
      · refine ⟨k₀, hk, ?_, ?_⟩
        · have hk_le : (k₀ : ℝ) ≤ (x + R) / h := Nat.floor_le hquo_nonneg
          have hmul : (k₀ : ℝ) * h ≤ x + R := (le_div_iff₀ hhpos).mp hk_le
          simp only [t]; linarith
        · have hlt_k : (x + R) / h < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hlt_k' : (x + R) / h < ((k₀ + 1 : ℕ) : ℝ) := by push_cast; exact hlt_k
          have hmul : x + R ≤ ((k₀ + 1 : ℕ) : ℝ) * h := ((div_lt_iff₀ hhpos).mp hlt_k').le
          simp only [t]; linarith
      · have hm_le_k₀ : m ≤ k₀ := not_lt.mp hk
        have hquo_eq : (x + R) / h = (m : ℝ) :=
          le_antisymm hquo_le_m (le_trans (Nat.cast_le.mpr hm_le_k₀) (Nat.floor_le hquo_nonneg))
        have hx_eq : x = R := by
          have hmul : x + R = (m : ℝ) * h := (div_eq_iff hhpos.ne').mp hquo_eq
          have hmh : (m : ℝ) * h = 2 * R := by simp only [h]; field_simp [hm_real.ne']
          linarith
        refine ⟨m - 1, Nat.sub_lt hm1 Nat.zero_lt_one, ?_, ?_⟩
        · have hstep : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) :=
            Nat.cast_le.mpr (Nat.sub_le m 1)
          have hmh : (m : ℝ) * h = 2 * R := by simp only [h]; field_simp [hm_real.ne']
          simp only [t]
          nlinarith [hhpos]
        · have hsub1 : m - 1 + 1 = m := Nat.sub_add_cancel hm1
          have hmh : (m : ℝ) * h = 2 * R := by simp only [h]; field_simp [hm_real.ne']
          simp only [t, hsub1]; linarith
    obtain ⟨k, hkm, htk_le, hx_le_tk1⟩ := hex_k
    let jk : Fin (m + 1) := ⟨k, Nat.lt_succ_of_lt hkm⟩
    let jk1 : Fin (m + 1) := ⟨k + 1, Nat.succ_lt_succ hkm⟩
    have hjk_ne : jk ≠ jk1 := by simp [jk, jk1]
    have hzero_other : ∀ j : Fin (m + 1), j ≠ jk → j ≠ jk1 → hat j x = 0 := by
      intro j hjk hjk1
      apply hhat_zero
      have hne1 : j.1 ≠ k := fun heq ↦ hjk (Fin.ext heq)
      have hne2 : j.1 ≠ k + 1 := fun heq ↦ hjk1 (Fin.ext heq)
      rcases lt_or_gt_of_ne hne1 with hj_lt | hj_gt
      · have hj1 : (j.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj_lt
        have hdiff : t jk - t j ≥ h := by simp only [t, jk]; nlinarith [hhpos]
        have hx_ge : x - t j ≥ h := by linarith
        exact le_trans hx_ge (le_abs_self _)
      · have hj2 : ((k + 1 : ℕ) : ℝ) + 1 ≤ (j.1 : ℝ) := by
          have : k + 2 ≤ j.1 := by omega
          exact_mod_cast this
        have hdiff : t j - t jk1 ≥ h := by simp only [t, jk1]; nlinarith [hhpos]
        have hx_le : h ≤ -(x - t j) := by linarith
        exact le_trans hx_le (neg_le_abs _)
    have hsum2 : ∑ j : Fin (m + 1), hat j x = hat jk x + hat jk1 x := by
      have hs1 := Finset.add_sum_erase Finset.univ (fun j ↦ hat j x) (Finset.mem_univ jk)
      have hs2 := Finset.add_sum_erase (Finset.univ.erase jk) (fun j ↦ hat j x)
        (Finset.mem_erase.mpr ⟨hjk_ne.symm, Finset.mem_univ jk1⟩)
      have hrest : ∑ j ∈ (Finset.univ.erase jk).erase jk1, hat j x = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hj
        exact hzero_other j hj.2.1 hj.1
      linarith
    rw [hsum2]
    have htk1_eq : t jk1 = t jk + h := by
      simp only [t, jk, jk1]; push_cast; ring
    have hx_sub_nonneg : 0 ≤ x - t jk := sub_nonneg.mpr htk_le
    have hx_sub_le : x - t jk ≤ h := by linarith [hx_le_tk1, htk1_eq]
    have hk_val : hat jk x = 1 - (x - t jk) / h := by
      change max 0 (1 - h⁻¹ * |x - t jk|) = 1 - (x - t jk) / h
      rw [abs_of_nonneg hx_sub_nonneg, inv_mul_eq_div]
      exact sup_eq_right.mpr (by rw [sub_nonneg, div_le_one hhpos]; exact hx_sub_le)
    have hk1_val : hat jk1 x = (x - t jk) / h := by
      change max 0 (1 - h⁻¹ * |x - t jk1|) = (x - t jk) / h
      have habs : |x - t jk1| = h - (x - t jk) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hx_le_tk1), neg_sub, htk1_eq]; ring
      rw [habs, inv_mul_eq_div]
      have hsimp : 1 - (h - (x - t jk)) / h = (x - t jk) / h := by
        field_simp [hhpos.ne']; ring
      rw [hsimp]
      exact sup_eq_right.mpr (div_nonneg hx_sub_nonneg hhpos.le)
    rw [hk_val, hk1_val]; ring
  refine ⟨∑ j : Fin (m + 1), φ (t j) • hat j, ?_, ?_⟩
  · intro u hu
    rw [extendedContinuous_compReal_sum]
    refine (condExpRange e F hF).sum_mem fun j _ ↦ ?_
    rw [ExtendedContinuous.compReal_smul]
    refine (condExpRange e F hF).smul_mem _ ?_
    simp only [hat, ExtendedContinuous.compReal_sup, ExtendedContinuous.compReal_zero,
      ExtendedContinuous.compReal_sub, ExtendedContinuous.compReal_one,
      ExtendedContinuous.compReal_smul, ExtendedContinuous.compReal_abs,
      ExtendedContinuous.compReal_id, ExtendedContinuous.compReal_const]
    exact condExpRange_sup_mem hF (condExpRange e F hF).zero_mem
      ((condExpRange e F hF).sub_mem (one_mem_condExpRange hF)
        ((condExpRange e F hF).smul_mem h⁻¹
          (condExpRange_abs_mem hF ((condExpRange e F hF).sub_mem hu
            ((condExpRange e F hF).smul_mem (t j) (one_mem_condExpRange hF))))))
  · intro x hx
    have hsum_eval : (∑ j : Fin (m + 1), φ (t j) • hat j) x =
        ∑ j : Fin (m + 1), φ (t j) * hat j x := by
      simp
    have hsum_id : (∑ j : Fin (m + 1), φ (t j) * hat j x) - φ x =
        ∑ j : Fin (m + 1), (φ (t j) - φ x) * hat j x := by
      have h1 : φ x = ∑ j : Fin (m + 1), φ x * hat j x := by
        rw [← Finset.mul_sum, hhat_sum x hx, mul_one]
      calc (∑ j : Fin (m + 1), φ (t j) * hat j x) - φ x
          = (∑ j : Fin (m + 1), φ (t j) * hat j x) - ∑ j : Fin (m + 1), φ x * hat j x := by
              rw [← h1]
        _ = ∑ j : Fin (m + 1), (φ (t j) - φ x) * hat j x := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hsum_eval, hsum_id]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j : Fin (m + 1), |(φ (t j) - φ x) * hat j x| ≤ ε * hat j x := fun j ↦ by
      rw [abs_mul, abs_of_nonneg (hhat_nonneg j x)]
      by_cases hdist : h ≤ |x - t j|
      · rw [hhat_zero j x hdist, mul_zero, mul_zero]
      · have hlt : |t j - x| < δ := by
          rw [abs_sub_comm]; exact lt_trans (not_le.mp hdist) hh_lt_δ
        have htj_mem : t j ∈ Set.Icc (-R) R := by
          have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
          have hmh : (m : ℝ) * h = 2 * R := by simp only [h]; field_simp [hm_real.ne']
          refine ⟨by simp only [t]; nlinarith [hhpos], by simp only [t]; nlinarith [hhpos]⟩
        have hφ_le : |φ (t j) - φ x| ≤ ε := (hδ (t j) htj_mem x hx hlt).le
        exact mul_le_mul_of_nonneg_right hφ_le (hhat_nonneg j x)
    calc ∑ j : Fin (m + 1), |(φ (t j) - φ x) * hat j x|
        ≤ ∑ j : Fin (m + 1), ε * hat j x := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ε := by rw [← Finset.mul_sum, hhat_sum x hx, mul_one]

private lemma compReal_mem_condExpRange_of_bounded (hF : IsConditionalExpectation e F)
    (φ : C(ℝ, ℝ)) {u : UniversalCompletion E} (hu : u ∈ condExpRange e F hF)
    {N : ℕ} (hbu : |u| ≤ (N : ℝ) • (1 : UniversalCompletion E)) :
    ExtendedContinuous.compReal φ u ∈ condExpRange e F hF := by
  let R : ℝ := (N : ℝ) + 1
  have hR : 0 < R := by positivity
  choose ℓ hℓ_mem hℓ_err using fun k : ℕ ↦
    exists_hat_approx_of_continuous hF φ R hR ((k + 1 : ℕ) : ℝ)⁻¹ (by positivity)
  let seq : ℕ → UniversalCompletion E := fun k ↦
    ExtendedContinuous.compReal (ℓ k) u - (((k + 1 : ℕ) : ℝ)⁻¹) • (1 : UniversalCompletion E)
  have hseq_mem : ∀ k : ℕ, seq k ∈ condExpRange e F hF := fun k ↦
    (condExpRange e F hF).sub_mem (hℓ_mem k u hu)
      ((condExpRange e F hF).smul_mem _ (one_mem_condExpRange hF))
  have hseq_le : ∀ k : ℕ, seq k ≤ ExtendedContinuous.compReal φ u := fun k ↦ by
    refine ExtendedContinuous.le_of_dense u.dense_finiteLocus fun ω hω ↦ ?_
    have h1fin : ω ∈ (1 : UniversalCompletion E).finiteLocus := by
      rw [ExtendedContinuous.finiteLocus_one]; exact trivial
    have hcomp_fin : ω ∈ (ExtendedContinuous.compReal (ℓ k) u).finiteLocus :=
      ExtendedContinuous.finiteLocus_subset_compReal (ℓ k) u hω
    have hsmul_fin : ω ∈ ((((k + 1 : ℕ) : ℝ)⁻¹) • (1 : UniversalCompletion E)).finiteLocus := by
      rw [ExtendedContinuous.mem_finiteLocus,
        ExtendedContinuous.smul_apply_of_mem _ h1fin, ExtendedContinuous.one_apply, mul_one]
      exact ⟨(EReal.coe_lt_top _).ne, (EReal.bot_lt_coe _).ne'⟩
    have hu_abs_le : |(u ω).toReal| ≤ R := by
      have hbu_ω : (|u| : UniversalCompletion E) ω ≤
          ((N : ℝ) • (1 : UniversalCompletion E)) ω := hbu ω
      rw [ExtendedContinuous.smul_apply_of_mem (N : ℝ) h1fin, ExtendedContinuous.one_apply,
        mul_one] at hbu_ω
      have hax : |u| ω = u ω ⊔ (-u ω) := rfl
      have hpos : (u ω).toReal ≤ R := by
        have h1 : u ω ≤ ((N : ℝ) : EReal) := (le_sup_left.trans_eq hax.symm).trans hbu_ω
        rw [← EReal.coe_toReal hω.1 hω.2, EReal.coe_le_coe_iff] at h1
        linarith
      have hneg : -(u ω).toReal ≤ R := by
        have h1 : -u ω ≤ ((N : ℝ) : EReal) := by
          have := (le_sup_right.trans_eq hax.symm).trans hbu_ω
          simpa [ExtendedContinuous.neg_apply] using this
        rw [← EReal.coe_toReal hω.1 hω.2, ← EReal.coe_neg, EReal.coe_le_coe_iff] at h1
        linarith
      exact abs_le.mpr ⟨by linarith, hpos⟩
    have herr := hℓ_err k (u ω).toReal ⟨by linarith [neg_le_abs (u ω).toReal],
      by linarith [le_abs_self (u ω).toReal]⟩
    have hsub_le : (ℓ k) (u ω).toReal - ((k + 1 : ℕ) : ℝ)⁻¹ ≤ φ (u ω).toReal := by
      linarith [(abs_le.mp herr).2]
    change seq k ω ≤ ExtendedContinuous.compReal φ u ω
    simp only [seq]
    rw [ExtendedContinuous.sub_apply_of_mem hcomp_fin hsmul_fin,
      ExtendedContinuous.compReal_apply_of_mem hω,
      ExtendedContinuous.smul_apply_of_mem _ h1fin, ExtendedContinuous.one_apply, mul_one,
      ← EReal.coe_sub, ExtendedContinuous.compReal_apply_of_mem hω]
    exact EReal.coe_le_coe hsub_le
  have hlub : IsLUB (Set.range seq) (ExtendedContinuous.compReal φ u) := by
    refine ⟨by rintro _ ⟨k, rfl⟩; exact hseq_le k, fun w hw ↦ ?_⟩
    have hdiff_bound : ∀ k : ℕ, 0 < k →
        (ExtendedContinuous.compReal φ u - w)⁺ ≤
          ((k : ℝ)⁻¹) • ((2 : ℝ) • (1 : UniversalCompletion E)) := fun k hk ↦ by
      let m := k - 1
      have hm1 : m + 1 = k := Nat.sub_add_cancel hk
      have hstep : ExtendedContinuous.compReal φ u -
          (2 * ((k : ℝ)⁻¹)) • (1 : UniversalCompletion E) ≤ w := by
        refine le_trans ?_ (hw ⟨m, rfl⟩)
        refine ExtendedContinuous.le_of_dense u.dense_finiteLocus fun ω hω ↦ ?_
        have h1fin : ω ∈ (1 : UniversalCompletion E).finiteLocus := by
          rw [ExtendedContinuous.finiteLocus_one]; exact trivial
        have hφ_fin := ExtendedContinuous.finiteLocus_subset_compReal φ u hω
        have hℓ_fin := ExtendedContinuous.finiteLocus_subset_compReal (ℓ m) u hω
        have h2fin : ω ∈ ((2 * (k : ℝ)⁻¹) • (1 : UniversalCompletion E)).finiteLocus := by
          rw [ExtendedContinuous.mem_finiteLocus,
            ExtendedContinuous.smul_apply_of_mem _ h1fin, ExtendedContinuous.one_apply, mul_one]
          exact ⟨(EReal.coe_lt_top _).ne, (EReal.bot_lt_coe _).ne'⟩
        have h1kfin : ω ∈ (((m + 1 : ℕ) : ℝ)⁻¹ • (1 : UniversalCompletion E)).finiteLocus := by
          rw [ExtendedContinuous.mem_finiteLocus,
            ExtendedContinuous.smul_apply_of_mem _ h1fin, ExtendedContinuous.one_apply, mul_one]
          exact ⟨(EReal.coe_lt_top _).ne, (EReal.bot_lt_coe _).ne'⟩
        have hu_abs_le : |(u ω).toReal| ≤ R := by
          have hbu_ω : (|u| : UniversalCompletion E) ω ≤
              ((N : ℝ) • (1 : UniversalCompletion E)) ω := hbu ω
          rw [ExtendedContinuous.smul_apply_of_mem (N : ℝ) h1fin, ExtendedContinuous.one_apply,
            mul_one] at hbu_ω
          have hax : |u| ω = u ω ⊔ (-u ω) := rfl
          have hpos : (u ω).toReal ≤ R := by
            have h1 : u ω ≤ ((N : ℝ) : EReal) := (le_sup_left.trans_eq hax.symm).trans hbu_ω
            rw [← EReal.coe_toReal hω.1 hω.2, EReal.coe_le_coe_iff] at h1
            linarith
          have hneg : -(u ω).toReal ≤ R := by
            have h1 : -u ω ≤ ((N : ℝ) : EReal) := by
              have := (le_sup_right.trans_eq hax.symm).trans hbu_ω
              simpa [ExtendedContinuous.neg_apply] using this
            rw [← EReal.coe_toReal hω.1 hω.2, ← EReal.coe_neg, EReal.coe_le_coe_iff] at h1
            linarith
          exact abs_le.mpr ⟨by linarith, hpos⟩
        have herr := hℓ_err m (u ω).toReal ⟨by linarith [neg_le_abs (u ω).toReal],
          by linarith [le_abs_self (u ω).toReal]⟩
        have hmeq : ((m + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hm1
        have herr' : |(ℓ m) (u ω).toReal - φ (u ω).toReal| ≤ (k : ℝ)⁻¹ := hmeq ▸ herr
        have hreal : φ (u ω).toReal - 2 * (k : ℝ)⁻¹ ≤
            (ℓ m) (u ω).toReal - ((m + 1 : ℕ) : ℝ)⁻¹ := by
          rw [hmeq]
          have hkinv : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hk)
          linarith [(abs_le.mp herr').1, hkinv]
        change (ExtendedContinuous.compReal φ u -
            (2 * (k : ℝ)⁻¹) • (1 : UniversalCompletion E)) ω ≤ seq m ω
        simp only [seq]
        rw [ExtendedContinuous.sub_apply_of_mem hφ_fin h2fin,
          ExtendedContinuous.sub_apply_of_mem hℓ_fin h1kfin,
          ExtendedContinuous.compReal_apply_of_mem hω,
          ExtendedContinuous.compReal_apply_of_mem hω,
          ExtendedContinuous.smul_apply_of_mem _ h1fin,
          ExtendedContinuous.smul_apply_of_mem _ h1fin,
          ExtendedContinuous.one_apply, mul_one, mul_one,
          ← EReal.coe_sub, ← EReal.coe_sub]
        exact EReal.coe_le_coe hreal
      have hdiff_le : ExtendedContinuous.compReal φ u - w ≤
          (k : ℝ)⁻¹ • ((2 : ℝ) • (1 : UniversalCompletion E)) := by
        rw [smul_smul, mul_comm (k : ℝ)⁻¹ 2]
        exact sub_le_iff_le_add.mpr (sub_le_iff_le_add'.mp hstep)
      exact sup_le hdiff_le (smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
        (smul_nonneg (by norm_num) zero_le_one))
    have hpos_eq0 : (ExtendedContinuous.compReal φ u - w)⁺ = 0 := by
      have : IsArchimedeanLatticeGroup (UniversalCompletion E) :=
        isArchimedeanLatticeGroup_of_conditionallyComplete (UniversalCompletion E)
      exact eq_zero_of_forall_pos_nat_inv_smul_le (posPart_nonneg _)
        (smul_nonneg (by norm_num) zero_le_one) hdiff_bound
    exact sub_nonpos.mp (posPart_eq_zero.mp hpos_eq0)
  rw [← hlub.csSup_eq (Set.range_nonempty _)]
  exact condExpRange_sSup_mem hF (Set.range_nonempty _)
    ⟨ExtendedContinuous.compReal φ u, by rintro _ ⟨k, rfl⟩; exact hseq_le k⟩
    (by rintro _ ⟨k, rfl⟩; exact hseq_mem k)

private lemma band_partition_props (hF : IsConditionalExpectation e F)
    {u : UniversalCompletion E} (hu : u ∈ condExpRange e F hF) :
    let p : ℕ → UniversalCompletion E := fun n ↦
      extendedContinuousPrincipalBandUnit (|u| - (n : ℝ) • (1 : UniversalCompletion E))
    let b : ℕ → UniversalCompletion E := fun n ↦ 1 - p n
    let q : ℕ → UniversalCompletion E := fun n ↦ Nat.casesOn n (b 0) (fun m ↦ b (m + 1) - b m)
    (∀ n : ℕ, q n ∈ condExpRange e F hF) ∧
      (∀ n : ℕ, 0 ≤ q n ∧ q n ≤ 1 ∧ q n ⊓ (1 - q n) = 0) ∧
      (∀ m n : ℕ, m ≠ n → q m ⊓ q n = 0) ∧
      (∀ n : ℕ, |q n * u| ≤ (n : ℝ) • (1 : UniversalCompletion E)) ∧
      (∀ ω ∈ u.finiteLocus, ∃ n : ℕ, q n ω = 1) := by
  intro p b q
  have hp_mem : ∀ n : ℕ, p n ∈ condExpRange e F hF := fun n ↦
    extendedContinuousPrincipalBandUnit_mem_condExpRange hF
      ((condExpRange e F hF).sub_mem (condExpRange_abs_mem hF hu)
        ((condExpRange e F hF).smul_mem (n : ℝ) (one_mem_condExpRange hF)))
  have hb_mem : ∀ n : ℕ, b n ∈ condExpRange e F hF := fun n ↦
    (condExpRange e F hF).sub_mem (one_mem_condExpRange hF) (hp_mem n)
  have hq_mem : ∀ n : ℕ, q n ∈ condExpRange e F hF := fun n ↦ by
    cases n with
    | zero => exact hb_mem 0
    | succ m => exact (condExpRange e F hF).sub_mem (hb_mem (m + 1)) (hb_mem m)
  have hp_anti : Antitone p := antitone_nat_of_succ_le fun n ↦ by
    change extendedContinuousPrincipalBandUnit (|u| - ((n + 1 : ℕ) : ℝ) • 1) ≤
      extendedContinuousPrincipalBandUnit (|u| - (n : ℝ) • 1)
    rw [extendedContinuousPrincipalBandUnit_def, extendedContinuousPrincipalBandUnit_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    refine le_trans ?_ (le_csSup (⟨1, by rintro _ ⟨k', rfl⟩; exact inf_le_left⟩) ⟨k, rfl⟩)
    refine inf_le_inf_left 1 (smul_le_smul_of_nonneg_left ?_ (Nat.cast_nonneg k))
    refine sup_le_sup_right (sub_le_sub_left ?_ |u|) 0
    exact smul_le_smul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) zero_le_one
  have hp0 : ∀ n : ℕ, 0 ≤ p n := fun n ↦ extendedContinuousPrincipalBandUnit_nonneg _
  have hp1 : ∀ n : ℕ, p n ≤ 1 := fun n ↦ extendedContinuousPrincipalBandUnit_le_one _
  have hp_disj : ∀ n : ℕ, p n ⊓ (1 - p n) = 0 := fun n ↦
    extendedContinuousPrincipalBandUnit_disjoint _
  have hb_mono : Monotone b := fun m n hmn ↦ sub_le_sub_left (hp_anti hmn) 1
  have hb_nonneg : ∀ n : ℕ, 0 ≤ b n := fun n ↦ sub_nonneg.mpr (hp1 n)
  have hb_le1 : ∀ n : ℕ, b n ≤ 1 := fun n ↦ sub_le_self 1 (hp0 n)
  have hq_01 : ∀ (n : ℕ) (ω : VectorLattice.OgasawaraSpace E), q n ω = 0 ∨ q n ω = 1 := by
    intro n ω
    have hb_01 : ∀ k : ℕ, b k ω = 0 ∨ b k ω = 1 := fun k ↦ by
      rcases component_apply_zero_or_one (hp0 k) (hp1 k) (hp_disj k) ω with h0 | h1
      · right
        have h1fin : ω ∈ (1 : UniversalCompletion E).finiteLocus := by
          rw [ExtendedContinuous.finiteLocus_one]; exact trivial
        have hpfin : ω ∈ (p k).finiteLocus := by
          rw [finiteLocus_eq_univ_of_bounded_unit (hp0 k) (hp1 k)]; exact trivial
        change (1 - p k) ω = 1
        rw [ExtendedContinuous.sub_apply_of_mem h1fin hpfin, ExtendedContinuous.one_apply, h0,
          sub_zero]
      · left
        have h1fin : ω ∈ (1 : UniversalCompletion E).finiteLocus := by
          rw [ExtendedContinuous.finiteLocus_one]; exact trivial
        have hpfin : ω ∈ (p k).finiteLocus := by
          rw [finiteLocus_eq_univ_of_bounded_unit (hp0 k) (hp1 k)]; exact trivial
        change (1 - p k) ω = 0
        rw [ExtendedContinuous.sub_apply_of_mem h1fin hpfin, h1, ExtendedContinuous.one_apply,
          ← EReal.coe_one, ← EReal.coe_sub, sub_self, EReal.coe_zero]
    cases n with
    | zero => exact hb_01 0
    | succ m =>
      have hm_fin : ω ∈ (b m).finiteLocus := by
        rw [finiteLocus_eq_univ_of_bounded_unit (hb_nonneg m) (hb_le1 m)]; exact trivial
      have hm1_fin : ω ∈ (b (m + 1)).finiteLocus := by
        rw [finiteLocus_eq_univ_of_bounded_unit (hb_nonneg (m + 1)) (hb_le1 (m + 1))]; exact trivial
      have hle_ω : b m ω ≤ b (m + 1) ω := hb_mono (Nat.le_succ m) ω
      change (b (m + 1) - b m) ω = 0 ∨ (b (m + 1) - b m) ω = 1
      rw [ExtendedContinuous.sub_apply_of_mem hm1_fin hm_fin]
      rcases hb_01 (m + 1) with h1 | h1 <;> rcases hb_01 m with h0 | h0
      · left; rw [h1, h0, sub_zero]
      · exfalso; rw [h1, h0] at hle_ω; exact one_ne_zero (le_antisymm hle_ω zero_le_one)
      · right; rw [h1, h0, sub_zero]
      · left
        rw [h1, h0, ← EReal.coe_one, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  have hq_comp : ∀ n : ℕ, 0 ≤ q n ∧ q n ≤ 1 ∧ q n ⊓ (1 - q n) = 0 := fun n ↦ by
    have hq0 : 0 ≤ q n := fun ω ↦ by
      dsimp only
      rw [ExtendedContinuous.zero_apply]
      rcases hq_01 n ω with h | h
      · rw [h]
      · rw [h]; exact zero_le_one
    have hq1 : q n ≤ 1 := fun ω ↦ by
      dsimp only
      rw [ExtendedContinuous.one_apply]
      rcases hq_01 n ω with h | h
      · rw [h]; exact zero_le_one
      · rw [h]
    have hq_fin : ∀ ω, ω ∈ (q n).finiteLocus := fun ω ↦ by
      rw [finiteLocus_eq_univ_of_bounded_unit hq0 hq1]; exact trivial
    have h1_fin : ∀ ω, ω ∈ (1 : UniversalCompletion E).finiteLocus := fun _ ↦ by
      rw [ExtendedContinuous.finiteLocus_one]; exact trivial
    refine ⟨hq0, hq1, ExtendedContinuous.ext_on_dense dense_univ fun ω _ ↦ ?_⟩
    rw [ExtendedContinuous.inf_apply, ExtendedContinuous.sub_apply_of_mem (h1_fin ω) (hq_fin ω),
      ExtendedContinuous.one_apply, ExtendedContinuous.zero_apply]
    rcases hq_01 n ω with h | h <;> rw [h]
    · simp
    · rw [← EReal.coe_one, ← EReal.coe_sub, sub_self, EReal.coe_zero, EReal.coe_one,
        min_eq_right (zero_le_one : (0 : EReal) ≤ 1)]
  have hq_le_b : ∀ n : ℕ, q n ≤ b n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ m => exact sub_le_self (b (m + 1)) (hb_nonneg m)
  have hq_disj : ∀ m n : ℕ, m ≠ n → q m ⊓ q n = 0 := by
    suffices hlt : ∀ m n : ℕ, m < n → q m ⊓ q n = 0 by
      intro m n hmn
      rcases lt_or_gt_of_ne hmn with h | h
      · exact hlt m n h
      · rw [inf_comm]; exact hlt n m h
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    have hmk : m ≤ m + k := Nat.le_add_right m k
    refine ExtendedContinuous.ext_on_dense dense_univ fun ω _ ↦ ?_
    rw [ExtendedContinuous.inf_apply, ExtendedContinuous.zero_apply]
    rcases hq_01 m ω with hm0 | hm1
    · rw [hm0]
      exact min_eq_left ((hq_comp (m + k + 1)).1 ω)
    · have hbm1 : b m ω = 1 := le_antisymm (hb_le1 m ω) (hm1 ▸ hq_le_b m ω)
      have hbk1 : b (m + k) ω = 1 := le_antisymm (hb_le1 _ ω) (hbm1 ▸ hb_mono hmk ω)
      have hbk2 : b (m + k + 1) ω = 1 :=
        le_antisymm (hb_le1 _ ω) (hbk1 ▸ hb_mono (Nat.le_succ _) ω)
      have hk_fin : ω ∈ (b (m + k)).finiteLocus := by
        rw [finiteLocus_eq_univ_of_bounded_unit (hb_nonneg _) (hb_le1 _)]; exact trivial
      have hk1_fin : ω ∈ (b (m + k + 1)).finiteLocus := by
        rw [finiteLocus_eq_univ_of_bounded_unit (hb_nonneg _) (hb_le1 _)]; exact trivial
      have hqn0 : q (m + k + 1) ω = 0 := by
        change (b (m + k + 1) - b (m + k)) ω = 0
        rw [ExtendedContinuous.sub_apply_of_mem hk1_fin hk_fin, hbk2, hbk1,
          ← EReal.coe_one, ← EReal.coe_sub, sub_self, EReal.coe_zero]
      rw [hqn0]
      exact min_eq_right ((hq_comp m).1 ω)
  have hq_bound : ∀ n : ℕ, |q n * u| ≤ (n : ℝ) • (1 : UniversalCompletion E) := fun n ↦ by
    have : VectorLattice.IsFAlgebra (UniversalCompletion E) := extendedContinuous_isFAlgebra
    have hq0 := (hq_comp n).1
    rw [VectorLattice.abs_mul, abs_of_nonneg hq0]
    have h1 : q n * |u| ≤ b n * |u| := VectorLattice.mul_mono_right (hq_le_b n) (abs_nonneg u)
    have h2 : b n * (|u| - (n : ℝ) • (1 : UniversalCompletion E)) ≤ 0 := by
      rw [show b n = 1 - p n from rfl,
        extendedContinuous_one_sub_principalBandUnit_mul (|u| - (n : ℝ) • 1), neg_nonpos]
      exact negPart_nonneg _
    have h3 : b n * |u| ≤ (n : ℝ) • b n := by
      refine ExtendedContinuous.le_of_dense u.dense_finiteLocus fun ω hω ↦ ?_
      have hbfin : ω ∈ (b n).finiteLocus := by
        rw [finiteLocus_eq_univ_of_bounded_unit (hb_nonneg n) (hb_le1 n)]; exact trivial
      have habsfin : ω ∈ (|u|).finiteLocus := by
        change (u ⊔ -u) ω ≠ ⊤ ∧ (u ⊔ -u) ω ≠ ⊥
        rw [ExtendedContinuous.sup_apply, ExtendedContinuous.neg_apply,
          ← EReal.coe_toReal hω.1 hω.2, ← EReal.coe_neg, ← ereal_coe_max]
        exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
      have h1fin : ω ∈ (1 : UniversalCompletion E).finiteLocus := by
        rw [ExtendedContinuous.finiteLocus_one]; exact trivial
      have hnfin : ω ∈ ((n : ℝ) • (1 : UniversalCompletion E)).finiteLocus := by
        rw [ExtendedContinuous.mem_finiteLocus, ExtendedContinuous.smul_apply_of_mem (n : ℝ) h1fin,
          ExtendedContinuous.one_apply, mul_one]
        exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
      have hsubfin : ω ∈ (|u| - (n : ℝ) • (1 : UniversalCompletion E)).finiteLocus := by
        rw [ExtendedContinuous.mem_finiteLocus, ExtendedContinuous.sub_apply_of_mem habsfin hnfin,
          ← EReal.coe_toReal habsfin.1 habsfin.2,
          ← EReal.coe_toReal hnfin.1 hnfin.2, ← EReal.coe_sub]
        exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
      have h2ω : (b n * (|u| - (n : ℝ) • (1 : UniversalCompletion E))) ω ≤
          (0 : UniversalCompletion E) ω := h2 ω
      rw [ExtendedContinuous.mul_apply_of_mem hbfin hsubfin,
        ExtendedContinuous.sub_apply_of_mem habsfin hnfin,
        ExtendedContinuous.smul_apply_of_mem (n : ℝ) h1fin, ExtendedContinuous.one_apply, mul_one,
        ExtendedContinuous.zero_apply, ← EReal.coe_toReal hbfin.1 hbfin.2,
        ← EReal.coe_toReal habsfin.1 habsfin.2, ← EReal.coe_sub, ← EReal.coe_mul,
        ← EReal.coe_zero, EReal.coe_le_coe_iff] at h2ω
      rw [ExtendedContinuous.mul_apply_of_mem hbfin habsfin,
        ExtendedContinuous.smul_apply_of_mem (n : ℝ) hbfin,
        ← EReal.coe_toReal hbfin.1 hbfin.2, ← EReal.coe_toReal habsfin.1 habsfin.2,
        ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      nlinarith
    have h4 : (n : ℝ) • b n ≤ (n : ℝ) • (1 : UniversalCompletion E) :=
      smul_le_smul_of_nonneg_left (hb_le1 n) (Nat.cast_nonneg n)
    exact h1.trans (h3.trans h4)
  have hq_cover : ∀ ω ∈ u.finiteLocus, ∃ n : ℕ, q n ω = 1 := by
    classical
    intro ω hω
    obtain ⟨N, hN⟩ := exists_nat_gt |(u ω).toReal|
    have h_abs_lt : |u| ω < ((N : ℝ) : EReal) := by
      change (u ⊔ -u) ω < ((N : ℝ) : EReal)
      rw [ExtendedContinuous.sup_apply, ExtendedContinuous.neg_apply,
        ← EReal.coe_toReal hω.1 hω.2, ← EReal.coe_neg, ← ereal_coe_max, EReal.coe_lt_coe_iff]
      simpa [abs_eq_max_neg] using hN
    let O : Set (VectorLattice.OgasawaraSpace E) :=
      {τ | |u| τ < ((N : ℝ) : EReal)}
    have hO_open : IsOpen O := isOpen_lt (|u|).toContinuousMap.continuous continuous_const
    have hωO : ω ∈ O := h_abs_lt
    have hpos_zero_O : ∀ τ ∈ O, (|u| - (N : ℝ) • (1 : UniversalCompletion E))⁺ τ = 0 := by
      intro τ hτ
      let W := O ∩ u.finiteLocus
      have hτ_cl : τ ∈ closure W := by
        rw [mem_closure_iff]
        intro U hU hτU
        obtain ⟨y, hyUO, hyfin⟩ :=
          u.dense_finiteLocus.inter_open_nonempty _ (hU.inter hO_open) ⟨τ, hτU, hτ⟩
        exact ⟨y, hyUO.1, hyUO.2, hyfin⟩
      have hclosed : IsClosed
          {z : VectorLattice.OgasawaraSpace E |
            (|u| - (N : ℝ) • (1 : UniversalCompletion E))⁺ z = 0} :=
        isClosed_eq ((|u| - (N : ℝ) • (1 : UniversalCompletion E))⁺).toContinuousMap.continuous
          continuous_const
      refine hclosed.closure_subset_iff.mpr (fun y hy ↦ ?_) hτ_cl
      rcases hy with ⟨hyO, hyfin⟩
      have hy_abs_fin : y ∈ (|u|).finiteLocus := by
        change (u ⊔ -u) y ≠ ⊤ ∧ (u ⊔ -u) y ≠ ⊥
        rw [ExtendedContinuous.sup_apply, ExtendedContinuous.neg_apply,
          ← EReal.coe_toReal hyfin.1 hyfin.2, ← EReal.coe_neg, ← ereal_coe_max]
        exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
      have hy1_fin : y ∈ ((N : ℝ) • (1 : UniversalCompletion E)).finiteLocus := by
        rw [ExtendedContinuous.mem_finiteLocus,
          ExtendedContinuous.smul_apply_of_mem (N : ℝ)
            (by rw [ExtendedContinuous.finiteLocus_one]; exact trivial),
          ExtendedContinuous.one_apply, mul_one]
        exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
      have hy_lt : (|u| y).toReal < (N : ℝ) := by
        change |u| y < ((N : ℝ) : EReal) at hyO
        rw [← EReal.coe_toReal hy_abs_fin.1 hy_abs_fin.2, EReal.coe_lt_coe_iff] at hyO
        exact hyO
      change ((|u| - (N : ℝ) • (1 : UniversalCompletion E)) ⊔ 0) y = 0
      rw [ExtendedContinuous.sup_apply,
        ExtendedContinuous.sub_apply_of_mem hy_abs_fin hy1_fin,
        ExtendedContinuous.smul_apply_of_mem (N : ℝ)
          (by rw [ExtendedContinuous.finiteLocus_one]; exact trivial),
        ExtendedContinuous.one_apply, mul_one, ExtendedContinuous.zero_apply,
        ← EReal.coe_toReal hy_abs_fin.1 hy_abs_fin.2, ← EReal.coe_sub,
        ← EReal.coe_zero, ← ereal_coe_max, EReal.coe_eq_coe_iff]
      exact max_eq_right (sub_nonpos.mpr hy_lt.le)
    let S_p : Set C(VectorLattice.OgasawaraSpace E, EReal) :=
      ExtendedContinuous.toContinuousMap ''
        Set.range fun k : ℕ ↦ (1 : UniversalCompletion E) ⊓
          (k : ℝ) • (|u| - (N : ℝ) • (1 : UniversalCompletion E))⁺
    have hnot_cut : ω ∉ PaperLib.ContinuousMap.erealCutSet S_p (1 / 2) := by
      intro hmem
      obtain ⟨τ, hτO, hτu⟩ := mem_closure_iff.mp hmem O hO_open hωO
      obtain ⟨_, ⟨f, ⟨k, rfl⟩, rfl⟩, hτf⟩ := Set.mem_iUnion₂.mp hτu
      have hfk_fin : τ ∈ ((|u| - (N : ℝ) • (1 : UniversalCompletion E))⁺).finiteLocus := by
        rw [ExtendedContinuous.mem_finiteLocus, hpos_zero_O τ hτO]
        exact ⟨EReal.coe_ne_top 0, EReal.coe_ne_bot 0⟩
      have hfk0 : ((1 : UniversalCompletion E) ⊓
          (k : ℝ) • (|u| - (N : ℝ) • (1 : UniversalCompletion E))⁺) τ = 0 := by
        rw [ExtendedContinuous.inf_apply, ExtendedContinuous.one_apply,
          ExtendedContinuous.smul_apply_of_mem (k : ℝ) hfk_fin, hpos_zero_O τ hτO,
          mul_zero, min_eq_right zero_le_one]
      change ((1 / 2 : ℝ) : EReal) < ((1 : UniversalCompletion E) ⊓
          (k : ℝ) • (|u| - (N : ℝ) • (1 : UniversalCompletion E))⁺) τ at hτf
      rw [hfk0] at hτf
      exact not_lt_of_ge (EReal.coe_le_coe (by norm_num : (0 : ℝ) ≤ 1 / 2)) hτf
    have hpN_lt : p N ω < 1 := by
      dsimp only [p]
      rw [extendedContinuousPrincipalBandUnit_def]
      have hcoe_sup := ExtendedContinuous.coe_sSup_of_bddAbove (Set.range_nonempty _)
        (⟨1, by rintro _ ⟨k, rfl⟩; exact inf_le_left⟩ :
          BddAbove (Set.range fun k : ℕ ↦ (1 : UniversalCompletion E) ⊓
            (k : ℝ) • (|u| - (N : ℝ) • (1 : UniversalCompletion E))⁺))
      have heq : (sSup (Set.range fun k : ℕ ↦ (1 : UniversalCompletion E) ⊓
            (k : ℝ) • (|u| - (N : ℝ) • (1 : UniversalCompletion E))⁺)) ω =
          PaperLib.ContinuousMap.erealSupFun S_p ω := by
        exact congrArg (fun g : C(VectorLattice.OgasawaraSpace E, EReal) ↦ g ω) hcoe_sup
      rw [heq]
      exact PaperLib.ContinuousMap.erealSupFun_lt_coe_iff.mpr ⟨1 / 2, by norm_num, hnot_cut⟩
    have hpN_0 : p N ω = 0 := by
      rcases component_apply_zero_or_one (hp0 N) (hp1 N) (hp_disj N) ω with h0 | h1
      · exact h0
      · exfalso; rw [h1] at hpN_lt; exact lt_irrefl (1 : EReal) hpN_lt
    have hbN_1 : b N ω = 1 := by
      have h1fin : ω ∈ (1 : UniversalCompletion E).finiteLocus := by
        rw [ExtendedContinuous.finiteLocus_one]; exact trivial
      have hpfin : ω ∈ (p N).finiteLocus := by
        rw [finiteLocus_eq_univ_of_bounded_unit (hp0 N) (hp1 N)]; exact trivial
      change (1 - p N) ω = 1
      rw [ExtendedContinuous.sub_apply_of_mem h1fin hpfin, ExtendedContinuous.one_apply, hpN_0,
        sub_zero]
    have hex_b : ∃ m : ℕ, b m ω = 1 := ⟨N, hbN_1⟩
    let m := Nat.find hex_b
    have hm1 : b m ω = 1 := Nat.find_spec hex_b
    cases hm_eq : m with
    | zero =>
      refine ⟨0, ?_⟩
      change b 0 ω = 1
      simpa [m, hm_eq] using hm1
    | succ k =>
      have hk_lt : k < m := by omega
      have hk_ne : b k ω ≠ 1 := Nat.find_min hex_b hk_lt
      have hk0 : b k ω = 0 := by
        have hb_01 : b k ω = 0 ∨ b k ω = 1 := by
          rcases component_apply_zero_or_one (hp0 k) (hp1 k) (hp_disj k) ω with h0 | h1
          · right
            have h1fin : ω ∈ (1 : UniversalCompletion E).finiteLocus := by
              rw [ExtendedContinuous.finiteLocus_one]; exact trivial
            have hpfin : ω ∈ (p k).finiteLocus := by
              rw [finiteLocus_eq_univ_of_bounded_unit (hp0 k) (hp1 k)]; exact trivial
            change (1 - p k) ω = 1
            rw [ExtendedContinuous.sub_apply_of_mem h1fin hpfin, ExtendedContinuous.one_apply,
              h0, sub_zero]
          · left
            have h1fin : ω ∈ (1 : UniversalCompletion E).finiteLocus := by
              rw [ExtendedContinuous.finiteLocus_one]; exact trivial
            have hpfin : ω ∈ (p k).finiteLocus := by
              rw [finiteLocus_eq_univ_of_bounded_unit (hp0 k) (hp1 k)]; exact trivial
            change (1 - p k) ω = 0
            rw [ExtendedContinuous.sub_apply_of_mem h1fin hpfin, h1, ExtendedContinuous.one_apply,
              ← EReal.coe_one, ← EReal.coe_sub, sub_self, EReal.coe_zero]
        exact hb_01.resolve_right hk_ne
      have hk_fin : ω ∈ (b k).finiteLocus := by
        rw [finiteLocus_eq_univ_of_bounded_unit (hb_nonneg k) (hb_le1 k)]; exact trivial
      have hk1_fin : ω ∈ (b (k + 1)).finiteLocus := by
        rw [finiteLocus_eq_univ_of_bounded_unit (hb_nonneg (k + 1)) (hb_le1 (k + 1))]; exact trivial
      refine ⟨k + 1, ?_⟩
      change (b (k + 1) - b k) ω = 1
      rw [ExtendedContinuous.sub_apply_of_mem hk1_fin hk_fin, show b (k + 1) ω = 1 by
        simpa [m, hm_eq] using hm1, hk0, sub_zero]
  exact ⟨hq_mem, hq_comp, hq_disj, hq_bound, hq_cover⟩

/-- `condExpRange e F hF` is closed under continuous functional calculus
`ExtendedContinuous.compReal φ`. -/
theorem condExpRange_compReal_mem (hF : IsConditionalExpectation e F) (φ : C(ℝ, ℝ))
    {u : UniversalCompletion E} (hu : u ∈ condExpRange e F hF) :
    ExtendedContinuous.compReal φ u ∈ condExpRange e F hF := by
  let p : ℕ → UniversalCompletion E := fun n ↦
    extendedContinuousPrincipalBandUnit (|u| - (n : ℝ) • (1 : UniversalCompletion E))
  let b : ℕ → UniversalCompletion E := fun n ↦ 1 - p n
  let q : ℕ → UniversalCompletion E := fun n ↦ Nat.casesOn n (b 0) (fun m ↦ b (m + 1) - b m)
  obtain ⟨hq_mem, hq_comp, hq_disj, hq_bound, hq_cover⟩ := band_partition_props hF hu
  let v : UniversalCompletion E := ExtendedContinuous.compReal φ u
  let y : ℕ → UniversalCompletion E := fun n ↦ q n * ExtendedContinuous.compReal φ (q n * u)
  have hy_mem : ∀ n : ℕ, y n ∈ condExpRange e F hF := fun n ↦
    condExpRange_mul_mem_of_component hF (hq_comp n).1 (hq_comp n).2.1 (hq_comp n).2.2 (hq_mem n)
      (compReal_mem_condExpRange_of_bounded hF φ
        (condExpRange_mul_mem_of_component hF (hq_comp n).1 (hq_comp n).2.1
          (hq_comp n).2.2 (hq_mem n) hu)
        (hq_bound n))
  have hy_eq : ∀ n : ℕ, y n = q n * v := fun n ↦ by
    refine ExtendedContinuous.ext_on_dense u.dense_finiteLocus fun ω hω ↦ ?_
    have hq_fin : ω ∈ (q n).finiteLocus := by
      rw [finiteLocus_eq_univ_of_bounded_unit (hq_comp n).1 (hq_comp n).2.1]; exact trivial
    have hqu_fin : ω ∈ (q n * u).finiteLocus := by
      rw [ExtendedContinuous.mem_finiteLocus, ExtendedContinuous.mul_apply_of_mem hq_fin hω,
        ← EReal.coe_toReal hq_fin.1 hq_fin.2, ← EReal.coe_toReal hω.1 hω.2, ← EReal.coe_mul]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    have hcomp1_fin := ExtendedContinuous.finiteLocus_subset_compReal φ (q n * u) hqu_fin
    have hcomp2_fin := ExtendedContinuous.finiteLocus_subset_compReal φ u hω
    change (q n * ExtendedContinuous.compReal φ (q n * u)) ω = (q n * v) ω
    rw [ExtendedContinuous.mul_apply_of_mem hq_fin hcomp1_fin,
      ExtendedContinuous.mul_apply_of_mem hq_fin hcomp2_fin]
    rcases component_apply_zero_or_one (hq_comp n).1 (hq_comp n).2.1 (hq_comp n).2.2 ω with
      h0 | h1
    · rw [h0, zero_mul, zero_mul]
    · have hqu_val : (q n * u) ω = u ω := by
        rw [ExtendedContinuous.mul_apply_of_mem hq_fin hω, h1, one_mul]
      rw [h1, one_mul, one_mul, ExtendedContinuous.compReal_apply_of_mem hqu_fin,
        ExtendedContinuous.compReal_apply_of_mem hω, hqu_val]
  let Spos : Set (UniversalCompletion E) := Set.range fun n : ℕ ↦ q n * v⁺
  let Sneg : Set (UniversalCompletion E) := Set.range fun n : ℕ ↦ q n * v⁻
  have hSpos_mem : ∀ s ∈ Spos, s ∈ condExpRange e F hF := by
    rintro _ ⟨n, rfl⟩
    change q n * v⁺ ∈ condExpRange e F hF
    rw [← extendedContinuous_mul_posPart (hq_comp n).1, ← hy_eq n]
    exact condExpRange_posPart_mem hF (hy_mem n)
  have hSneg_mem : ∀ s ∈ Sneg, s ∈ condExpRange e F hF := by
    rintro _ ⟨n, rfl⟩
    change q n * v⁻ ∈ condExpRange e F hF
    rw [← extendedContinuous_mul_negPart (hq_comp n).1, ← hy_eq n]
    exact condExpRange_negPart_mem hF (hy_mem n)
  have hSpos_disj : ∀ s ∈ Spos, ∀ t ∈ Spos, s ≠ t → s ⊓ t = 0 := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    have hmn : m ≠ n := fun h ↦ hne (congrArg (fun k ↦ q k * v⁺) h)
    refine ExtendedContinuous.ext_on_dense v.dense_finiteLocus fun ω hωv ↦ ?_
    have hv_pos_fin : ω ∈ (v⁺).finiteLocus := by
      change (v ⊔ 0) ω ≠ ⊤ ∧ (v ⊔ 0) ω ≠ ⊥
      rw [ExtendedContinuous.sup_apply, ExtendedContinuous.zero_apply,
        ← EReal.coe_toReal hωv.1 hωv.2, ← EReal.coe_zero, ← ereal_coe_max]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    have hm_fin : ω ∈ (q m).finiteLocus := by
      rw [finiteLocus_eq_univ_of_bounded_unit (hq_comp m).1 (hq_comp m).2.1]; exact trivial
    have hn_fin : ω ∈ (q n).finiteLocus := by
      rw [finiteLocus_eq_univ_of_bounded_unit (hq_comp n).1 (hq_comp n).2.1]; exact trivial
    have h0_inf : (q m ⊓ q n) ω = 0 := by rw [hq_disj m n hmn, ExtendedContinuous.zero_apply]
    rw [ExtendedContinuous.inf_apply, ExtendedContinuous.zero_apply,
      ExtendedContinuous.mul_apply_of_mem hm_fin hv_pos_fin,
      ExtendedContinuous.mul_apply_of_mem hn_fin hv_pos_fin]
    have hq_nonneg_ω : ∀ k : ℕ, 0 ≤ q k ω := fun k ↦
      ExtendedContinuous.zero_apply (K := VectorLattice.OgasawaraSpace E) ω ▸ (hq_comp k).1 ω
    have hv_pos_ω : 0 ≤ v⁺ ω :=
      ExtendedContinuous.zero_apply (K := VectorLattice.OgasawaraSpace E) ω ▸ posPart_nonneg v ω
    rcases min_cases (q m ω) (q n ω) with ⟨hl, _⟩ | ⟨hr, _⟩
    · have hqm0 : q m ω = 0 := hl.symm.trans (by simpa [ExtendedContinuous.inf_apply] using h0_inf)
      rw [hqm0, zero_mul]
      exact min_eq_left (mul_nonneg (hq_nonneg_ω n) hv_pos_ω)
    · have hqn0 : q n ω = 0 := hr.symm.trans (by simpa [ExtendedContinuous.inf_apply] using h0_inf)
      rw [hqn0, zero_mul]
      exact min_eq_right (mul_nonneg (hq_nonneg_ω m) hv_pos_ω)
  have hSneg_disj : ∀ s ∈ Sneg, ∀ t ∈ Sneg, s ≠ t → s ⊓ t = 0 := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    have hmn : m ≠ n := fun h ↦ hne (congrArg (fun k ↦ q k * v⁻) h)
    refine ExtendedContinuous.ext_on_dense v.dense_finiteLocus fun ω hωv ↦ ?_
    have hv_neg_fin : ω ∈ (v⁻).finiteLocus := by
      change (-v ⊔ 0) ω ≠ ⊤ ∧ (-v ⊔ 0) ω ≠ ⊥
      rw [ExtendedContinuous.sup_apply, ExtendedContinuous.neg_apply,
        ExtendedContinuous.zero_apply, ← EReal.coe_toReal hωv.1 hωv.2, ← EReal.coe_neg,
        ← EReal.coe_zero, ← ereal_coe_max]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    have hm_fin : ω ∈ (q m).finiteLocus := by
      rw [finiteLocus_eq_univ_of_bounded_unit (hq_comp m).1 (hq_comp m).2.1]; exact trivial
    have hn_fin : ω ∈ (q n).finiteLocus := by
      rw [finiteLocus_eq_univ_of_bounded_unit (hq_comp n).1 (hq_comp n).2.1]; exact trivial
    have h0_inf : (q m ⊓ q n) ω = 0 := by rw [hq_disj m n hmn, ExtendedContinuous.zero_apply]
    rw [ExtendedContinuous.inf_apply, ExtendedContinuous.zero_apply,
      ExtendedContinuous.mul_apply_of_mem hm_fin hv_neg_fin,
      ExtendedContinuous.mul_apply_of_mem hn_fin hv_neg_fin]
    have hq_nonneg_ω : ∀ k : ℕ, 0 ≤ q k ω := fun k ↦
      ExtendedContinuous.zero_apply (K := VectorLattice.OgasawaraSpace E) ω ▸ (hq_comp k).1 ω
    have hv_neg_ω : 0 ≤ v⁻ ω :=
      ExtendedContinuous.zero_apply (K := VectorLattice.OgasawaraSpace E) ω ▸ negPart_nonneg v ω
    rcases min_cases (q m ω) (q n ω) with ⟨hl, _⟩ | ⟨hr, _⟩
    · have hqm0 : q m ω = 0 := hl.symm.trans (by simpa [ExtendedContinuous.inf_apply] using h0_inf)
      rw [hqm0, zero_mul]
      exact min_eq_left (mul_nonneg (hq_nonneg_ω n) hv_neg_ω)
    · have hqn0 : q n ω = 0 := hr.symm.trans (by simpa [ExtendedContinuous.inf_apply] using h0_inf)
      rw [hqn0, zero_mul]
      exact min_eq_right (mul_nonneg (hq_nonneg_ω m) hv_neg_ω)
  have hsup_pos : sSup Spos = v⁺ := by
    refine IsLUB.csSup_eq ⟨?_, fun w hw ↦ ?_⟩ (Set.range_nonempty _)
    · rintro _ ⟨n, rfl⟩
      have hmul := mul_le_mul_of_nonneg_right (hq_comp n).2.1 (posPart_nonneg v)
      rwa [one_mul] at hmul
    · refine ExtendedContinuous.le_of_dense
        (ExtendedContinuous.dense_inter₃_finiteLocus u v w) fun ω ⟨⟨hωu, hωv⟩, _⟩ ↦ ?_
      obtain ⟨n, hqn1⟩ := hq_cover ω hωu
      have hqn_fin : ω ∈ (q n).finiteLocus := by
        rw [finiteLocus_eq_univ_of_bounded_unit (hq_comp n).1 (hq_comp n).2.1]; exact trivial
      have hv_pos_fin : ω ∈ (v⁺).finiteLocus := by
        change (v ⊔ 0) ω ≠ ⊤ ∧ (v ⊔ 0) ω ≠ ⊥
        rw [ExtendedContinuous.sup_apply, ExtendedContinuous.zero_apply,
          ← EReal.coe_toReal hωv.1 hωv.2, ← EReal.coe_zero, ← ereal_coe_max]
        exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
      have h1 : (q n * v⁺) ω ≤ w ω := hw ⟨n, rfl⟩ ω
      rwa [ExtendedContinuous.mul_apply_of_mem hqn_fin hv_pos_fin, hqn1, one_mul] at h1
  have hsup_neg : sSup Sneg = v⁻ := by
    refine IsLUB.csSup_eq ⟨?_, fun w hw ↦ ?_⟩ (Set.range_nonempty _)
    · rintro _ ⟨n, rfl⟩
      have hmul := mul_le_mul_of_nonneg_right (hq_comp n).2.1 (negPart_nonneg v)
      rwa [one_mul] at hmul
    · refine ExtendedContinuous.le_of_dense
        (ExtendedContinuous.dense_inter₃_finiteLocus u v w) fun ω ⟨⟨hωu, hωv⟩, _⟩ ↦ ?_
      obtain ⟨n, hqn1⟩ := hq_cover ω hωu
      have hqn_fin : ω ∈ (q n).finiteLocus := by
        rw [finiteLocus_eq_univ_of_bounded_unit (hq_comp n).1 (hq_comp n).2.1]; exact trivial
      have hv_neg_fin : ω ∈ (v⁻).finiteLocus := by
        change (-v ⊔ 0) ω ≠ ⊤ ∧ (-v ⊔ 0) ω ≠ ⊥
        rw [ExtendedContinuous.sup_apply, ExtendedContinuous.neg_apply,
          ExtendedContinuous.zero_apply, ← EReal.coe_toReal hωv.1 hωv.2, ← EReal.coe_neg,
          ← EReal.coe_zero, ← ereal_coe_max]
        exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
      have h1 : (q n * v⁻) ω ≤ w ω := hw ⟨n, rfl⟩ ω
      rwa [ExtendedContinuous.mul_apply_of_mem hqn_fin hv_neg_fin, hqn1, one_mul] at h1
  have hvpos_mem : v⁺ ∈ condExpRange e F hF := by
    rw [← hsup_pos]
    exact condExpRange_sSup_mem_of_disjoint hF (Set.range_nonempty _) hSpos_mem
      (by rintro _ ⟨n, rfl⟩; exact mul_nonneg (hq_comp n).1 (posPart_nonneg v)) hSpos_disj
  have hvneg_mem : v⁻ ∈ condExpRange e F hF := by
    rw [← hsup_neg]
    exact condExpRange_sSup_mem_of_disjoint hF (Set.range_nonempty _) hSneg_mem
      (by rintro _ ⟨n, rfl⟩; exact mul_nonneg (hq_comp n).1 (negPart_nonneg v)) hSneg_disj
  change v ∈ condExpRange e F hF
  rw [← posPart_sub_negPart v]
  exact (condExpRange e F hF).sub_mem hvpos_mem hvneg_mem

/-- `condExpRange e F hF` is closed under multiplication. -/
theorem condExpRange_mul_mem (hF : IsConditionalExpectation e F)
    {a b : UniversalCompletion E} (ha : a ∈ condExpRange e F hF) (hb : b ∈ condExpRange e F hF) :
    a * b ∈ condExpRange e F hF := by
  let sq : C(ℝ, ℝ) := ContinuousMap.id ℝ * ContinuousMap.id ℝ
  have hsq : ∀ x : UniversalCompletion E, ExtendedContinuous.compReal sq x = x * x := fun x ↦ by
    rw [show sq = ContinuousMap.id ℝ * ContinuousMap.id ℝ from rfl,
      ExtendedContinuous.compReal_mul, ExtendedContinuous.compReal_id]
  have hpol : a * b = (1 / 4 : ℝ) •
      (ExtendedContinuous.compReal sq (a + b) - ExtendedContinuous.compReal sq (a - b)) := by
    rw [hsq, hsq]
    refine ExtendedContinuous.ext_on_dense (ExtendedContinuous.dense_inter_finiteLocus a b)
      fun ω ⟨hωa, hωb⟩ ↦ ?_
    have hab_fin : ω ∈ (a + b).finiteLocus := by
      rw [ExtendedContinuous.mem_finiteLocus, ExtendedContinuous.add_apply_of_mem hωa hωb,
        ← EReal.coe_toReal hωa.1 hωa.2, ← EReal.coe_toReal hωb.1 hωb.2, ← EReal.coe_add]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    have hsub_fin : ω ∈ (a - b).finiteLocus := by
      rw [ExtendedContinuous.mem_finiteLocus, ExtendedContinuous.sub_apply_of_mem hωa hωb,
        ← EReal.coe_toReal hωa.1 hωa.2, ← EReal.coe_toReal hωb.1 hωb.2, ← EReal.coe_sub]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    have hsq1_fin : ω ∈ ((a + b) * (a + b)).finiteLocus := by
      rw [ExtendedContinuous.mem_finiteLocus, ExtendedContinuous.mul_apply_of_mem hab_fin hab_fin,
        ExtendedContinuous.add_apply_of_mem hωa hωb, ← EReal.coe_toReal hωa.1 hωa.2,
        ← EReal.coe_toReal hωb.1 hωb.2, ← EReal.coe_add, ← EReal.coe_mul]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    have hsq2_fin : ω ∈ ((a - b) * (a - b)).finiteLocus := by
      rw [ExtendedContinuous.mem_finiteLocus, ExtendedContinuous.mul_apply_of_mem hsub_fin hsub_fin,
        ExtendedContinuous.sub_apply_of_mem hωa hωb, ← EReal.coe_toReal hωa.1 hωa.2,
        ← EReal.coe_toReal hωb.1 hωb.2, ← EReal.coe_sub, ← EReal.coe_mul]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    have hdiff_fin : ω ∈ ((a + b) * (a + b) - (a - b) * (a - b)).finiteLocus := by
      rw [ExtendedContinuous.mem_finiteLocus, ExtendedContinuous.sub_apply_of_mem hsq1_fin hsq2_fin,
        ExtendedContinuous.mul_apply_of_mem hab_fin hab_fin,
        ExtendedContinuous.mul_apply_of_mem hsub_fin hsub_fin,
        ExtendedContinuous.add_apply_of_mem hωa hωb,
        ExtendedContinuous.sub_apply_of_mem hωa hωb,
        ← EReal.coe_toReal hωa.1 hωa.2, ← EReal.coe_toReal hωb.1 hωb.2]
      simp only [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_mul]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    rw [ExtendedContinuous.mul_apply_of_mem hωa hωb,
      ExtendedContinuous.smul_apply_of_mem (1 / 4 : ℝ) hdiff_fin,
      ExtendedContinuous.sub_apply_of_mem hsq1_fin hsq2_fin,
      ExtendedContinuous.mul_apply_of_mem hab_fin hab_fin,
      ExtendedContinuous.mul_apply_of_mem hsub_fin hsub_fin,
      ExtendedContinuous.add_apply_of_mem hωa hωb,
      ExtendedContinuous.sub_apply_of_mem hωa hωb,
      ← EReal.coe_toReal hωa.1 hωa.2, ← EReal.coe_toReal hωb.1 hωb.2]
    simp only [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_mul]
    exact congrArg (fun r : ℝ ↦ (r : EReal)) (by ring)
  rw [hpol]
  exact (condExpRange e F hF).smul_mem _
    ((condExpRange e F hF).sub_mem
      (condExpRange_compReal_mem hF sq ((condExpRange e F hF).add_mem ha hb))
      (condExpRange_compReal_mem hF sq ((condExpRange e F hF).sub_mem ha hb)))

/-- `condExpRange e F hF` is closed under truncated reciprocals `extendedContinuousInvOfGeOne`. -/
theorem condExpRange_invOfGeOne_mem (hF : IsConditionalExpectation e F)
    {h : UniversalCompletion E} (hh : h ∈ condExpRange e F hF) :
    extendedContinuousInvOfGeOne h ∈ condExpRange e F hF := by
  rw [extendedContinuousInvOfGeOne_def]
  exact condExpRange_compReal_mem hF _ hh

/-- `condExpRange e F hF` is closed under positive real powers `extendedContinuousRpowPos p`. -/
theorem condExpRange_rpowPos_mem (hF : IsConditionalExpectation e F)
    {p : ℝ} (hp : 0 < p) {f : UniversalCompletion E} (hf : f ∈ condExpRange e F hF) :
    extendedContinuousRpowPos p f ∈ condExpRange e F hF := by
  rw [extendedContinuousRpowPos_of_pos hp]
  exact condExpRange_compReal_mem hF _ hf

end RangeCalculus

end PaperLib.RieszSpace
