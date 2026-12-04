/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.DualNorm.Basic

import PaperLib.Analysis.Convex.FenchelRockafellar

/-!
# Dual Norms and Dual Balls of Conic Combinations

Polar unit balls (`PaperLib.NormedSpace.polarUnitBall`), Fenchel–Rockafellar characterization of the
polar and dual unit ball of a nonnegative finite linear combination of norms as a Minkowski sum of
scaled dual unit balls, and attained infimal-convolution gauge formulas on finite-dimensional real
inner product spaces.

## Main definitions

* `PaperLib.NormedSpace.polarUnitBall`: the polar unit ball
  `{y : E | ∀ x : E, ⟪x, y⟫_ℝ ≤ p x}` of a functional `p : E → ℝ`.

## Main results

* `PaperLib.NormedSpace.IsNormFun.normUnitBall_dualNorm_eq_polarUnitBall`,
  `PaperLib.NormedSpace.IsNormFun.polarUnitBall_const_mul`: identification of dual unit balls with
  polar unit balls and nonnegative scaling.
* `PaperLib.NormedSpace.polarUnitBall_add_gauge`,
  `PaperLib.NormedSpace.polarUnitBall_finset_sum_norm`,
  `PaperLib.NormedSpace.normUnitBall_dualNorm_add_smul`,
  `PaperLib.NormedSpace.normUnitBall_dualNorm_finset_sum`: Minkowski-sum decomposition of polar and
  dual unit balls for conic combinations of norms.
* `PaperLib.NormedSpace.IsNormFun.isLeast_dualNorm_add_smul`,
  `PaperLib.NormedSpace.IsNormFun.dualNorm_add_smul_eq_sInf`,
  `PaperLib.NormedSpace.IsNormFun.dualNorm_add_smul_zero_right`,
  `PaperLib.NormedSpace.IsNormFun.dualNorm_add_smul_zero_left`: attained infimal-convolution gauge
  formula for the dual norm of a binary conic combination.

## References

* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 1993,
  `doi:10.1017/cbo9780511526282`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, `doi:10.1007/978-0-387-70914-7`.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, CMS Books in Mathematics, Springer, 2017, `doi:10.1007/978-3-319-48311-5`.
-/

public section

noncomputable section

open Convex Set Topology
open scoped Pointwise InnerProductSpace RealInnerProductSpace

namespace PaperLib.NormedSpace

section PolarAndMinkowski

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The polar unit ball `{y : E | ∀ x : E, ⟪x, y⟫_ℝ ≤ p x}` of a functional `p : E → ℝ`,
coinciding with `normUnitBall (dualNorm p)` for norms and `{0}` when `p = 0`. -/
@[expose] def polarUnitBall (p : E → ℝ) : Set E := {y | ∀ x : E, ⟪x, y⟫_ℝ ≤ p x}

/-- Definitional expansion of `PaperLib.NormedSpace.polarUnitBall`. -/
theorem polarUnitBall_def (p : E → ℝ) : polarUnitBall p = {y | ∀ x : E, ⟪x, y⟫_ℝ ≤ p x} := by rfl

/-- Membership characterization for `PaperLib.NormedSpace.polarUnitBall`. -/
@[grind =] theorem mem_polarUnitBall_iff {p : E → ℝ} {y : E} :
    y ∈ polarUnitBall p ↔ ∀ x : E, ⟪x, y⟫_ℝ ≤ p x := Iff.rfl

/-- The polar unit ball of the zero functional is the singleton `{0}`. -/
@[simp] theorem polarUnitBall_zero : polarUnitBall (fun _ : E ↦ (0 : ℝ)) = {0} := by
  ext y
  rw [mem_polarUnitBall_iff, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h x ↦ by rw [h, inner_zero_right]⟩
  have hle := h y
  rw [real_inner_self_eq_norm_sq] at hle
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

omit [InnerProductSpace ℝ E] in
private lemma infimalConv_erealIndicator (A B : Set E) :
    TauCeti.infimalConv (TauCeti.erealIndicator A) (TauCeti.erealIndicator B) =
      TauCeti.erealIndicator (A + B) := by
  ext y
  rw [TauCeti.infimalConv_apply]
  by_cases hy : y ∈ A + B
  · rw [TauCeti.erealIndicator_of_mem hy]
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hy
    refine le_antisymm ?_ (le_iInf fun z ↦ add_nonneg (TauCeti.erealIndicator_nonneg A z)
      (TauCeti.erealIndicator_nonneg B (a + b - z)))
    exact iInf_le_of_le a (by simp [ha, hb])
  · rw [TauCeti.erealIndicator_of_notMem hy]
    refine eq_top_iff.mpr (le_iInf fun z ↦ ?_)
    by_cases hz : z ∈ A
    · have hsub : y - z ∉ B := fun hB ↦ hy (Set.mem_add.mpr ⟨z, hz, y - z, hB, add_sub_cancel z y⟩)
      rw [TauCeti.erealIndicator_of_mem hz, TauCeti.erealIndicator_of_notMem hsub, zero_add]
    · rw [TauCeti.erealIndicator_of_notMem hz,
        EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot B _)]

variable [FiniteDimensional ℝ E]

/-- For any `IsNormFun p`, the dual unit ball equals `polarUnitBall p`. -/
theorem IsNormFun.normUnitBall_dualNorm_eq_polarUnitBall {p : E → ℝ} (hp : IsNormFun p) :
    normUnitBall (dualNorm p) = polarUnitBall p := by
  ext y
  rw [mem_normUnitBall_iff, mem_polarUnitBall_iff]
  refine ⟨fun hy x ↦ ?_, fun hy ↦ hp.dualNorm_le_iff.mpr fun x hx ↦ ?_⟩
  · calc ⟪x, y⟫_ℝ = ⟪y, x⟫_ℝ := real_inner_comm y x
      _ ≤ dualNorm p y * p x := hp.inner_le_dualNorm_mul y x
      _ ≤ 1 * p x := mul_le_mul_of_nonneg_right hy (hp.nonneg x)
      _ = p x := one_mul _
  · calc ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ := real_inner_comm x y
      _ ≤ p x := hy x
      _ ≤ 1 := mem_normUnitBall_iff.mp hx

/-- For `t ≥ 0` and `IsNormFun p`,
`polarUnitBall (fun x ↦ t * p x) = t • normUnitBall (dualNorm p)`. -/
theorem IsNormFun.polarUnitBall_const_mul {p : E → ℝ} (hp : IsNormFun p) {t : ℝ} (ht : 0 ≤ t) :
    polarUnitBall (fun x ↦ t * p x) = t • normUnitBall (dualNorm p) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_mul, polarUnitBall_zero]
    exact (Set.zero_smul_set hp.isNormFun_dualNorm.normUnitBall_nonempty).symm
  · rw [← (hp.const_mul ht_pos).normUnitBall_dualNorm_eq_polarUnitBall]
    ext y
    rw [mem_normUnitBall_iff, hp.dualNorm_const_mul ht_pos,
      Set.mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne', mem_normUnitBall_iff,
      hp.dualNorm_smul, abs_of_pos (inv_pos.mpr ht_pos)]

omit [FiniteDimensional ℝ E] in
private theorem fenchelConjugate_innerₗ_coe_isGauge {p : E → ℝ} (hp : IsGauge p) :
    TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (p x : EReal)) =
      TauCeti.erealIndicator (polarUnitBall p) := by
  ext y
  rw [TauCeti.fenchelConjugate_apply]
  have hzero_le : (0 : EReal) ≤
      ⨆ x : E, (innerₗ E x y : EReal) - (p x : EReal) :=
    le_iSup_of_le 0 (by simp [hp.map_zero])
  have hnb : (⨆ x : E, (innerₗ E x y : EReal) - (p x : EReal)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hzero_le
  by_cases hy : y ∈ polarUnitBall p
  · rw [TauCeti.erealIndicator_of_mem hy]
    refine le_antisymm (iSup_le fun x ↦ ?_) hzero_le
    rw [innerₗ_apply_apply, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff,
      sub_nonpos]
    exact mem_polarUnitBall_iff.mp hy x
  · rw [TauCeti.erealIndicator_of_notMem hy]
    by_contra hnt
    set S_er : EReal := ⨆ x : E, (innerₗ E x y : EReal) - (p x : EReal)
    set S : ℝ := S_er.toReal
    have hS : (S : EReal) = S_er := EReal.coe_toReal hnt hnb
    rw [mem_polarUnitBall_iff, not_forall] at hy
    obtain ⟨x₀, hx₀⟩ := hy
    rw [not_le] at hx₀
    set δ : ℝ := ⟪x₀, y⟫_ℝ - p x₀
    have hδ : 0 < δ := sub_pos.mpr hx₀
    let r : ℝ := (max S 0 + 1) / δ
    have hr : 0 < r := div_pos (by positivity) hδ
    have hle : ((⟪r • x₀, y⟫_ℝ - p (r • x₀) : ℝ) : EReal) ≤ (S : EReal) := by
      rw [hS]
      exact le_iSup (fun x ↦ (innerₗ E x y : EReal) - (p x : EReal)) (r • x₀)
    rw [EReal.coe_le_coe_iff, inner_smul_left, RCLike.conj_to_real, hp.posHom x₀ hr.le] at hle
    have hdelta : r * ⟪x₀, y⟫_ℝ - r * p x₀ = max S 0 + 1 := by
      rw [← mul_sub, show ⟪x₀, y⟫_ℝ - p x₀ = δ from rfl]
      simp only [r]; field_simp [hδ.ne']
    linarith [le_max_left S 0]

/-- Binary Fenchel–Rockafellar polar additivity: for two convex gauges `p₁, p₂` on a
finite-dimensional real inner product space,
`polarUnitBall (p₁ + p₂) = polarUnitBall p₁ + polarUnitBall p₂`. -/
theorem polarUnitBall_add_gauge {p₁ p₂ : E → ℝ} (hp₁ : IsGauge p₁) (hp₂ : IsGauge p₂) :
    polarUnitBall (fun x ↦ p₁ x + p₂ x) = polarUnitBall p₁ + polarUnitBall p₂ := by
  let f : E → EReal := fun x ↦ (p₁ x : EReal)
  let g : E → EReal := fun x ↦ (p₂ x : EReal)
  have hf_conv : Convex ℝ {q : E × ℝ | f q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, f, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
    have hconv := hp₁.convexOn.2 (mem_univ q₁.1) (mem_univ q₂.1) ha hb hab
    simp only [smul_eq_mul] at hconv
    exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left hq₁ ha)
      (mul_le_mul_of_nonneg_left hq₂ hb))
  have hg_conv : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, g, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
    have hconv := hp₂.convexOn.2 (mem_univ q₁.1) (mem_univ q₂.1) ha hb hab
    simp only [smul_eq_mul] at hconv
    exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left hq₁ ha)
      (mul_le_mul_of_nonneg_left hq₂ hb))
  have hqual : ∃ x₀ : E, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ M := by
    refine ⟨0, EReal.coe_ne_top _, EReal.coe_ne_top _, 1, ?_⟩
    have hcont : Continuous fun w : E ↦ (p₂ w : ℝ) := hp₂.continuous_of_finiteDimensional
    have hlt : p₂ 0 < 1 := by rw [hp₂.map_zero]; exact zero_lt_one
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hlt] with w hw
    exact EReal.coe_le_coe_iff.mpr hw.le
  obtain ⟨hconj, -⟩ := TauCeti.fenchelConjugate_innerₗ_add_eq_infimalConv hf_conv hg_conv
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual
  have hsum_eq : f + g = fun x ↦ ((p₁ x + p₂ x : ℝ) : EReal) := by ext x; simp [f, g]
  rw [hsum_eq, fenchelConjugate_innerₗ_coe_isGauge (hp₁.add hp₂),
    show TauCeti.fenchelConjugate (innerₗ E) f = TauCeti.erealIndicator (polarUnitBall p₁) from
      fenchelConjugate_innerₗ_coe_isGauge hp₁,
    show TauCeti.fenchelConjugate (innerₗ E) g = TauCeti.erealIndicator (polarUnitBall p₂) from
      fenchelConjugate_innerₗ_coe_isGauge hp₂,
    infimalConv_erealIndicator] at hconj
  ext y
  have hy := congrArg (· = (0 : EReal)) (congrFun hconj y)
  simp only [TauCeti.erealIndicator_eq_zero_iff] at hy
  exact iff_of_eq hy

/-- Polar unit ball of any nonnegative finite linear combination of norms equals the Minkowski sum
of the scaled dual unit balls (without requiring any weight to be strictly positive). -/
theorem polarUnitBall_finset_sum_norm {ι : Type*} (s : Finset ι) {α : ι → ℝ} {p : ι → E → ℝ}
    (hp : ∀ i ∈ s, IsNormFun (p i)) (hα : ∀ i ∈ s, 0 ≤ α i) :
    polarUnitBall (fun x ↦ ∑ i ∈ s, α i * p i x) =
      ∑ i ∈ s, α i • normUnitBall (dualNorm (p i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert a t hat ih =>
    have hpa : IsNormFun (p a) := hp a (Finset.mem_insert_self a t)
    have hpt : ∀ i ∈ t, IsNormFun (p i) := fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    have hαa : 0 ≤ α a := hα a (Finset.mem_insert_self a t)
    have hαt : ∀ i ∈ t, 0 ≤ α i := fun i hi ↦ hα i (Finset.mem_insert_of_mem hi)
    have hga : IsGauge (fun x ↦ α a * p a x) := hpa.isGauge.smul hαa
    have hgt : IsGauge (fun x ↦ ∑ i ∈ t, α i * p i x) :=
      ⟨⟨convex_univ, fun x _ y _ u v hu hv hab ↦ by
        simp only [smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hconv := (hpt i hi).convexOn.2 (mem_univ x) (mem_univ y) hu hv hab
        simp only [smul_eq_mul] at hconv
        have hmul := mul_le_mul_of_nonneg_left hconv (hαt i hi)
        linarith⟩,
      fun x ↦ Finset.sum_nonneg fun i hi ↦ mul_nonneg (hαt i hi) ((hpt i hi).nonneg x),
      fun x c hc ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [(hpt i hi).isGauge.posHom x hc]; ring⟩
    simp_rw [Finset.sum_insert hat]
    rw [polarUnitBall_add_gauge hga hgt, hpa.polarUnitBall_const_mul hαa, ih hpt hαt]

/-- Dual unit ball of a conic combination of two norms (`α ≥ 0`, `β ≥ 0`, `0 < α ∨ 0 < β`)
equals the Minkowski sum `α • normUnitBall (dualNorm p₁) + β • normUnitBall (dualNorm p₂)`. -/
theorem normUnitBall_dualNorm_add_smul {p₁ p₂ : E → ℝ} (hp₁ : IsNormFun p₁) (hp₂ : IsNormFun p₂)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hpos : 0 < α ∨ 0 < β) :
    normUnitBall (dualNorm (fun x ↦ α * p₁ x + β * p₂ x)) =
      α • normUnitBall (dualNorm p₁) + β • normUnitBall (dualNorm p₂) := by
  have hnorm : IsNormFun (fun x ↦ α * p₁ x + β * p₂ x) := by
    rcases hpos with hαpos | hβpos
    · rcases eq_or_lt_of_le hβ with rfl | hβpos
      · simpa only [zero_mul, add_zero] using hp₁.const_mul hαpos
      · exact (hp₁.const_mul hαpos).add (hp₂.const_mul hβpos)
    · rcases eq_or_lt_of_le hα with rfl | hαpos
      · simpa only [zero_mul, zero_add] using hp₂.const_mul hβpos
      · exact (hp₁.const_mul hαpos).add (hp₂.const_mul hβpos)
  rw [hnorm.normUnitBall_dualNorm_eq_polarUnitBall,
    polarUnitBall_add_gauge (hp₁.isGauge.smul hα) (hp₂.isGauge.smul hβ),
    hp₁.polarUnitBall_const_mul hα, hp₂.polarUnitBall_const_mul hβ]

/-- **Dual ball of a conic combination of norms**: for `s : Finset ι`, norms `p i`, and
nonnegative coefficients `α i` with at least one `0 < α i`, `normUnitBall` of
`dualNorm (fun x ↦ ∑ i ∈ s, α i * p i x)` equals `∑ i ∈ s, α i • normUnitBall (dualNorm (p i))`.
-/
theorem normUnitBall_dualNorm_finset_sum {ι : Type*} (s : Finset ι) {α : ι → ℝ} {p : ι → E → ℝ}
    (hp : ∀ i ∈ s, IsNormFun (p i)) (hα : ∀ i ∈ s, 0 ≤ α i) (hpos : ∃ i ∈ s, 0 < α i) :
    normUnitBall (dualNorm (fun x ↦ ∑ i ∈ s, α i * p i x)) =
      ∑ i ∈ s, α i • normUnitBall (dualNorm (p i)) := by
  have hnorm : IsNormFun (fun x ↦ ∑ i ∈ s, α i * p i x) :=
    IsNormFun.finset_sum s hp hα hpos
  rw [hnorm.normUnitBall_dualNorm_eq_polarUnitBall, polarUnitBall_finset_sum_norm s hp hα]

end PolarAndMinkowski

/-! ### 2. Infimal-convolution gauge formula for binary conic combinations -/

section InfimalGauge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Attained infimal-gauge characterization** of the dual norm of `α • p₁ + β • p₂`:
`dualNorm (fun x ↦ α * p₁ x + β * p₂ x) y` is the minimum `t` such that there exists `z : E`
with `dualNorm p₁ z ≤ α * t` and `dualNorm p₂ (y - z) ≤ β * t`. -/
theorem IsNormFun.isLeast_dualNorm_add_smul {p₁ p₂ : E → ℝ}
    (hp₁ : IsNormFun p₁) (hp₂ : IsNormFun p₂) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hpos : 0 < α ∨ 0 < β) (y : E) :
    IsLeast {t : ℝ | ∃ z : E, dualNorm p₁ z ≤ α * t ∧ dualNorm p₂ (y - z) ≤ β * t}
      (dualNorm (fun x ↦ α * p₁ x + β * p₂ x) y) := by
  have hcomb : IsNormFun (fun x ↦ α * p₁ x + β * p₂ x) := by
    rcases hpos with hαp | hβp
    · rcases eq_or_lt_of_le hβ with rfl | hβp
      · simpa only [zero_mul, add_zero] using hp₁.const_mul hαp
      · exact (hp₁.const_mul hαp).add (hp₂.const_mul hβp)
    · rcases eq_or_lt_of_le hα with rfl | hαp
      · simpa only [zero_mul, zero_add] using hp₂.const_mul hβp
      · exact (hp₁.const_mul hαp).add (hp₂.const_mul hβp)
  set t₀ : ℝ := dualNorm (fun x ↦ α * p₁ x + β * p₂ x) y
  have ht₀_nn : 0 ≤ t₀ := hcomb.dualNorm_nonneg y
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ht₀_nn with ht0 | ht_pos
    · have hy0 : y = 0 := hcomb.dualNorm_eq_zero_iff.mp ht0.symm
      subst hy0
      refine ⟨0, ?_, ?_⟩ <;> simp [← ht0]
    · have hmem : t₀⁻¹ • y ∈ normUnitBall (dualNorm (fun x ↦ α * p₁ x + β * p₂ x)) := by
        rw [mem_normUnitBall_iff, hcomb.dualNorm_smul, abs_of_pos (inv_pos.mpr ht_pos),
          inv_mul_cancel₀ ht_pos.ne']
      rw [normUnitBall_dualNorm_add_smul hp₁ hp₂ hα hβ hpos, Set.mem_add] at hmem
      obtain ⟨z₁, hz₁, z₂, hz₂, hsum⟩ := hmem
      obtain ⟨u₁, hu₁, rfl⟩ := hz₁
      obtain ⟨u₂, hu₂, rfl⟩ := hz₂
      refine ⟨t₀ • (α • u₁), ?_, ?_⟩
      · rw [hp₁.isNormFun_dualNorm.smul, abs_of_pos ht_pos, hp₁.dualNorm_smul, abs_of_nonneg hα]
        calc t₀ * (α * dualNorm p₁ u₁) ≤ t₀ * (α * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (mem_normUnitBall_iff.mp hu₁) hα) ht_pos.le
          _ = α * t₀ := by ring
      · have hsub : y - t₀ • (α • u₁) = t₀ • (β • u₂) := by
          have h := congrArg (t₀ • ·) hsum
          rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, smul_add] at h
          exact sub_eq_of_eq_add' h.symm
        rw [hsub, hp₂.isNormFun_dualNorm.smul, abs_of_pos ht_pos, hp₂.dualNorm_smul,
          abs_of_nonneg hβ]
        calc t₀ * (β * dualNorm p₂ u₂) ≤ t₀ * (β * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (mem_normUnitBall_iff.mp hu₂) hβ) ht_pos.le
          _ = β * t₀ := by ring
  · rintro t ⟨z, hz₁, hz₂⟩
    have ht_nn : 0 ≤ t := by
      rcases hpos with hαp | hβp
      · exact nonneg_of_mul_nonneg_right ((hp₁.dualNorm_nonneg z).trans hz₁) hαp
      · exact nonneg_of_mul_nonneg_right ((hp₂.dualNorm_nonneg (y - z)).trans hz₂) hβp
    refine hcomb.dualNorm_le_iff.mpr fun x hx ↦ ?_
    have hsplit : ⟪y, x⟫_ℝ = ⟪z, x⟫_ℝ + ⟪y - z, x⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    have hx_le : α * p₁ x + β * p₂ x ≤ 1 := mem_normUnitBall_iff.mp hx
    calc ⟪y, x⟫_ℝ = ⟪z, x⟫_ℝ + ⟪y - z, x⟫_ℝ := hsplit
      _ ≤ dualNorm p₁ z * p₁ x + dualNorm p₂ (y - z) * p₂ x :=
            add_le_add (hp₁.inner_le_dualNorm_mul z x) (hp₂.inner_le_dualNorm_mul (y - z) x)
      _ ≤ (α * t) * p₁ x + (β * t) * p₂ x :=
            add_le_add (mul_le_mul_of_nonneg_right hz₁ (hp₁.nonneg x))
              (mul_le_mul_of_nonneg_right hz₂ (hp₂.nonneg x))
      _ = t * (α * p₁ x + β * p₂ x) := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hx_le ht_nn
      _ = t := mul_one t

/-- Infimum formula for `dualNorm (fun x ↦ α * p₁ x + β * p₂ x) y`. -/
theorem IsNormFun.dualNorm_add_smul_eq_sInf {p₁ p₂ : E → ℝ}
    (hp₁ : IsNormFun p₁) (hp₂ : IsNormFun p₂) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hpos : 0 < α ∨ 0 < β) (y : E) :
    dualNorm (fun x ↦ α * p₁ x + β * p₂ x) y =
      sInf {t : ℝ | ∃ z : E, dualNorm p₁ z ≤ α * t ∧ dualNorm p₂ (y - z) ≤ β * t} :=
  (hp₁.isLeast_dualNorm_add_smul hp₂ hα hβ hpos y).csInf_eq.symm

/-- Endpoint `α = 1, β = 0` of the infimal-gauge formula reduces to `dualNorm p₁ y`. -/
theorem IsNormFun.dualNorm_add_smul_zero_right {p₁ p₂ : E → ℝ}
    (hp₁ : IsNormFun p₁) (hp₂ : IsNormFun p₂) (y : E) :
    sInf {t : ℝ | ∃ z : E, dualNorm p₁ z ≤ 1 * t ∧ dualNorm p₂ (y - z) ≤ 0 * t} =
      dualNorm p₁ y := by
  have heq := (hp₁.dualNorm_add_smul_eq_sInf hp₂ zero_le_one le_rfl (Or.inl zero_lt_one) y).symm
  simpa only [one_mul, zero_mul, add_zero] using heq

/-- Endpoint `α = 0, β = 1` of the infimal-gauge formula reduces to `dualNorm p₂ y`. -/
theorem IsNormFun.dualNorm_add_smul_zero_left {p₁ p₂ : E → ℝ}
    (hp₁ : IsNormFun p₁) (hp₂ : IsNormFun p₂) (y : E) :
    sInf {t : ℝ | ∃ z : E, dualNorm p₁ z ≤ 0 * t ∧ dualNorm p₂ (y - z) ≤ 1 * t} =
      dualNorm p₂ y := by
  have heq := (hp₁.dualNorm_add_smul_eq_sInf hp₂ le_rfl zero_le_one (Or.inr zero_lt_one) y).symm
  simpa only [zero_mul, one_mul, zero_add] using heq

end InfimalGauge

/-! ### 3. Concrete conic-combination and degeneracy witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witnesses for conic combinations of dual balls, the
attained infimal gauge formula, and the `α = 0` boundary where `polarUnitBall` separates from
`normUnitBall (dualNorm 0)`. -/
theorem exists_dualNorm_conicCombination_witness_euclidean_fin_two :
    let p₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0| + |x 1|
    let p₂ : EuclideanSpace ℝ (Fin 2) → ℝ := norm
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    normUnitBall (dualNorm (fun x ↦ (1 / 2 : ℝ) * p₁ x + (1 / 2 : ℝ) * p₂ x)) =
      (1 / 2 : ℝ) • normUnitBall (dualNorm p₁) + (1 / 2 : ℝ) • normUnitBall (dualNorm p₂) ∧
    IsLeast {t : ℝ | ∃ z : EuclideanSpace ℝ (Fin 2),
      dualNorm p₁ z ≤ (1 / 2 : ℝ) * t ∧ dualNorm p₂ (y - z) ≤ (1 / 2 : ℝ) * t}
      (dualNorm (fun x ↦ (1 / 2 : ℝ) * p₁ x + (1 / 2 : ℝ) * p₂ x) y) ∧
    polarUnitBall (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = {0} ∧
    (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      normUnitBall (dualNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))) ∧
    (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∉
      polarUnitBall (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) := by
  let p₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0| + |x 1|
  let p₂ : EuclideanSpace ℝ (Fin 2) → ℝ := norm
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hp₁ : IsNormFun p₁ := exists_dualNorm_witness_euclidean_fin_two.1
  have hp₂ : IsNormFun p₂ := isNormFun_norm
  have hy_in : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      normUnitBall (dualNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))) := by
    rw [mem_normUnitBall_iff, dualNorm_def]
    have h0 : (0 : ℝ) ≤ 1 := zero_le_one
    have huniv : normUnitBall (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = univ := by
      ext z; simp
    have hnotbdd : ¬ BddAbove ((fun z : EuclideanSpace ℝ (Fin 2) ↦
        ⟪(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)), z⟫_ℝ) '' univ) := by
      rintro ⟨M, hM⟩
      let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![max M 0 + 1, 0]
      have hle := hM ⟨w, mem_univ w, rfl⟩
      dsimp only at hle
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hle
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, add_zero, w] at hle
      linarith [le_max_left M 0]
    rw [huniv, Real.sSup_of_not_bddAbove hnotbdd]
    exact h0
  have hy_out : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∉
      polarUnitBall (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) := by
    rw [polarUnitBall_zero, mem_singleton_iff]
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp at h1
  exact ⟨normUnitBall_dualNorm_add_smul hp₁ hp₂ (by norm_num) (by norm_num) (Or.inl (by norm_num)),
    hp₁.isLeast_dualNorm_add_smul hp₂ (by norm_num) (by norm_num) (Or.inl (by norm_num)) y,
    polarUnitBall_zero, hy_in, hy_out⟩

end Witnesses

end PaperLib.NormedSpace

end
