module

public import PaperLib.AlgebraicGeometry.BridgelandStability.MassGrowth
public import PaperLib.CategoryTheory.Triangulated.ShiftingNumber
public import Mathlib.Topology.LocallyConstant.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Ikeda's Mass Growth, Connected-Component Invariance, and Shifting Numbers via Stability

This module defines Ikeda's mass growth function $h_{\sigma, t}(F)$ for an endofunctor $F$ of a
triangulated category equipped with a Bridgeland pre-stability condition $\sigma$, proves Ikeda's
mass–entropy theorem (generator attainment on split generators, the upper bound
$h_{\sigma, t}(F) \le h_t(F) < \infty$, and local constancy / connected-component invariance on
`BridgelandStabilitySpace`), and proves the Fan–Filip theorem computing upper and lower shifting
numbers from Harder–Narasimhan extremal phases and asymptotic slopes of mass growth.

## Main declarations

- `CategoryTheory.Triangulated.BridgelandPreStability.massGrowthObj`, `massGrowthObj_def`,
  `massGrowthSup`, `massGrowthSup_def`, `massGrowth`, `massGrowth_def`,
  `massGrowthObj_zero_obj`, `massGrowthObj_congr`, `massGrowthObj_shift`,
  `massGrowthObj_le_massGrowthSup`: object-wise and global mass growth and basic invariance API.
- `CategoryTheory.Triangulated.BridgelandPreStability.massGrowthSup_eq_massGrowthObj`,
  `massGrowthSup_lt_top`, `massGrowthSup_ne_bot`, `massGrowth_coe_eq_massGrowthSup`,
  `massGrowth_zero_nonneg`, `massGrowthSup_le_categoricalEntropy`,
  `massGrowth_le_categoricalEntropy`: Ikeda's generator-attainment theorem, finiteness under a
  semistable charge floor, and Ikeda's mass–entropy bound $h_{\sigma, t}(F) \le h_t(F)$.
- `CategoryTheory.Triangulated.BridgelandStabilitySpace.weightedMass_le_of_slicing_edist_le`,
  `isLocallyConstant_massGrowthObj`, `isLocallyConstant_massGrowthSup`,
  `massGrowthObj_eq_of_mem_connectedComponent`, `massGrowthSup_eq_of_mem_connectedComponent`,
  `massGrowth_eq_of_mem_connectedComponent`: uniform mass comparison on slicing-metric balls and
  connected-component invariance of mass growth on `BridgelandStabilitySpace`.
- `CategoryTheory.Triangulated.BridgelandPreStability.extTopShift_le_topPhase_sub_botPhase`,
  `botPhase_sub_topPhase_serre_le_extBotShift`,
  `tendsto_topPhase_div_upperShiftingNumber`, `tendsto_topPhase_sub_div_upperShiftingNumber`,
  `tendsto_massGrowth_div_atTop_upperShiftingNumber`, `mul_upperShiftingNumber_le_massGrowth`,
  `massGrowth_le_zero_add_mul_upperShiftingNumber`,
  `tendsto_botPhase_div_lowerShiftingNumber`, `tendsto_botPhase_sub_div_lowerShiftingNumber`,
  `tendsto_massGrowth_div_atBot_lowerShiftingNumber`, `mul_lowerShiftingNumber_le_massGrowth`,
  `massGrowth_le_zero_add_mul_lowerShiftingNumber`: Fan–Filip shifting numbers via stability
  conditions and linear mass-growth envelopes.
- `massGrowthSup_shiftFunctor`, `massGrowth_shiftFunctor`,
  `massGrowthSup_shiftFunctor_boundedDerivedRat`, `massGrowth_shiftFunctor_boundedDerivedRat`:
  exact evaluation on shift functors and concrete `[Nontrivial]` witnesses on
  `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace CategoryTheory.Triangulated

open Category Limits Preadditive Pretriangulated ZeroObject
open PaperLib.CategoryTheory (shiftFunctorIterIso)
open PaperLib.CategoryTheory.Functor (iter iterOneIso iterAddIso)

universe u_k w v u

/-! ### Private `EReal` and `ℝ` `limsup` / `liminf` helpers -/

section LimsupHelpers

private lemma ereal_limsup_le_of_eventually_le_add_const_div {f g : ℕ → EReal} {c : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, f n ≤ ((c / (n : ℝ) : ℝ) : EReal) + g n) :
    Filter.limsup f atTop ≤ Filter.limsup g atTop := by
  by_cases htop : Filter.limsup g atTop = ⊤
  · rw [htop]; exact le_top
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  obtain ⟨a, ha1, ha2⟩ := exists_between hb
  obtain ⟨d, hd1, hd2⟩ := exists_between ha2
  have ha_ne_bot : a ≠ ⊥ := ne_of_gt (bot_le.trans_lt ha1)
  have ha_ne_top : a ≠ ⊤ := ne_of_lt (ha2.trans_le le_top)
  have hd_ne_bot : d ≠ ⊥ := ne_of_gt (bot_le.trans_lt (ha1.trans hd1))
  have hd_ne_top : d ≠ ⊤ := ne_of_lt (hd2.trans_le le_top)
  set x : ℝ := a.toReal
  set y : ℝ := d.toReal
  have hax : (x : EReal) = a := EReal.coe_toReal ha_ne_top ha_ne_bot
  have hdy : (y : EReal) = d := EReal.coe_toReal hd_ne_top hd_ne_bot
  have hxy : x < y := EReal.coe_lt_coe_iff.mp (hax.symm ▸ hdy.symm ▸ hd1)
  have hg_ev : ∀ᶠ n : ℕ in atTop, g n < (x : EReal) :=
    Filter.eventually_lt_of_limsup_lt (hax.symm ▸ ha1)
  have hc_ev : ∀ᶠ n : ℕ in atTop, c / (n : ℝ) < y - x :=
    ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (sub_pos.mpr hxy))
  have hf_ev : ∀ᶠ n : ℕ in atTop, f n ≤ (y : EReal) := by
    filter_upwards [h, hg_ev, hc_ev] with n hfn hgn hcn
    refine hfn.trans ((add_le_add_right hgn.le _).trans ?_)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  exact (Filter.limsup_le_of_le (by isBoundedDefault) hf_ev).trans (hdy ▸ hd2.le)

private lemma ereal_limsup_le_coe_of_tendsto {f : ℕ → EReal} {g : ℕ → ℝ} {L : ℝ}
    (hle : ∀ᶠ n : ℕ in atTop, f n ≤ (g n : EReal)) (hg : Tendsto g atTop (𝓝 L)) :
    Filter.limsup f atTop ≤ (L : EReal) := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  obtain ⟨a, ha1, ha2⟩ := exists_between hb
  have ha_ne_bot : a ≠ ⊥ := ne_of_gt (bot_le.trans_lt ha1)
  have ha_ne_top : a ≠ ⊤ := ne_of_lt (ha2.trans_le le_top)
  set x : ℝ := a.toReal
  have hax : (x : EReal) = a := EReal.coe_toReal ha_ne_top ha_ne_bot
  have hLx : L < x := EReal.coe_lt_coe_iff.mp (hax.symm ▸ ha1)
  have hf_ev : ∀ᶠ n : ℕ in atTop, f n ≤ (x : EReal) := by
    filter_upwards [hle, hg.eventually (gt_mem_nhds hLx)] with n hfn hgn
    exact hfn.trans (EReal.coe_le_coe_iff.mpr hgn.le)
  exact (Filter.limsup_le_of_le (by isBoundedDefault) hf_ev).trans (hax ▸ ha2.le)

private lemma ereal_coe_le_limsup_of_tendsto {f : ℕ → EReal} {g : ℕ → ℝ} {L : ℝ}
    (hle : ∀ᶠ n : ℕ in atTop, (g n : EReal) ≤ f n) (hg : Tendsto g atTop (𝓝 L)) :
    (L : EReal) ≤ Filter.limsup f atTop := by
  have h1 : Filter.limsup (fun n ↦ (g n : EReal)) atTop ≤ Filter.limsup f atTop :=
    Filter.limsup_le_limsup hle
  have h2 : Tendsto (fun n ↦ (g n : EReal)) atTop (𝓝 (L : EReal)) :=
    (continuous_coe_real_ereal.tendsto L).comp hg
  exact h2.limsup_eq ▸ h1

private lemma ereal_coe_limsup_eq {a : ℕ → ℝ}
    (hup : Filter.IsBoundedUnder (· ≤ ·) atTop a)
    (hlo : Filter.IsBoundedUnder (· ≥ ·) atTop a) :
    ((Filter.limsup a atTop : ℝ) : EReal) = Filter.limsup (fun n ↦ (a n : EReal)) atTop := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    obtain ⟨c, hc1, hc2⟩ := exists_between hb
    have hc_ne_bot : c ≠ ⊥ := ne_of_gt (bot_le.trans_lt hc1)
    have hc_ne_top : c ≠ ⊤ := ne_of_lt (hc2.trans_le le_top)
    set x : ℝ := c.toReal
    have hcx : (x : EReal) = c := EReal.coe_toReal hc_ne_top hc_ne_bot
    have ha_ev : ∀ᶠ n : ℕ in atTop, a n ≤ x :=
      (Filter.eventually_lt_of_limsup_lt (hcx.symm ▸ hc1)).mono fun _ h ↦
        (EReal.coe_lt_coe_iff.mp h).le
    exact (EReal.coe_le_coe_iff.mpr
      (Filter.limsup_le_of_le hlo.isCoboundedUnder_le ha_ev)).trans (hcx ▸ hc2.le)
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    obtain ⟨c, hc1, hc2⟩ := exists_between hb
    have hc_ne_bot : c ≠ ⊥ := ne_of_gt (bot_le.trans_lt hc1)
    have hc_ne_top : c ≠ ⊤ := ne_of_lt (hc2.trans_le le_top)
    set x : ℝ := c.toReal
    have hcx : (x : EReal) = c := EReal.coe_toReal hc_ne_top hc_ne_bot
    have hx : Filter.limsup a atTop < x := EReal.coe_lt_coe_iff.mp (hcx.symm ▸ hc1)
    have ha_ev : ∀ᶠ n : ℕ in atTop, (a n : EReal) ≤ (x : EReal) :=
      (Filter.eventually_lt_of_limsup_lt hx hup).mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h.le
    exact (Filter.limsup_le_of_le (by isBoundedDefault) ha_ev).trans (hcx ▸ hc2.le)

private lemma real_isBoundedUnder_le_of_eventually {a : ℕ → ℝ} {M : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, a n ≤ M) : Filter.IsBoundedUnder (· ≤ ·) atTop a :=
  ⟨M, eventually_map.mpr h⟩

private lemma real_isBoundedUnder_ge_of_eventually {a : ℕ → ℝ} {m : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, m ≤ a n) : Filter.IsBoundedUnder (· ≥ ·) atTop a :=
  ⟨m, eventually_map.mpr h⟩

private lemma real_isBoundedUnder_add_le {a b : ℕ → ℝ}
    (ha : Filter.IsBoundedUnder (· ≤ ·) atTop a) (hb : Filter.IsBoundedUnder (· ≤ ·) atTop b) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ a n + b n) := by
  obtain ⟨M₁, hM₁⟩ := ha; obtain ⟨M₂, hM₂⟩ := hb
  exact real_isBoundedUnder_le_of_eventually <|
    (eventually_map.mp hM₁).and (eventually_map.mp hM₂) |>.mono fun _ ⟨h1, h2⟩ ↦ add_le_add h1 h2

private lemma real_isBoundedUnder_add_ge {a b : ℕ → ℝ}
    (ha : Filter.IsBoundedUnder (· ≥ ·) atTop a) (hb : Filter.IsBoundedUnder (· ≥ ·) atTop b) :
    Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ a n + b n) := by
  obtain ⟨m₁, hm₁⟩ := ha; obtain ⟨m₂, hm₂⟩ := hb
  exact real_isBoundedUnder_ge_of_eventually <|
    (eventually_map.mp hm₁).and (eventually_map.mp hm₂) |>.mono fun _ ⟨h1, h2⟩ ↦ add_le_add h1 h2

private lemma real_limsup_add_le {a b : ℕ → ℝ}
    (ha_up : Filter.IsBoundedUnder (· ≤ ·) atTop a)
    (ha_lo : Filter.IsBoundedUnder (· ≥ ·) atTop a)
    (hb_up : Filter.IsBoundedUnder (· ≤ ·) atTop b)
    (hb_lo : Filter.IsBoundedUnder (· ≥ ·) atTop b) :
    Filter.limsup (fun n ↦ a n + b n) atTop ≤
      Filter.limsup a atTop + Filter.limsup b atTop := by
  have hab_lo := real_isBoundedUnder_add_ge ha_lo hb_lo
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 := Filter.eventually_lt_of_limsup_lt (b := Filter.limsup a atTop + ε / 2)
    (by linarith) ha_up
  have h2 := Filter.eventually_lt_of_limsup_lt (b := Filter.limsup b atTop + ε / 2)
    (by linarith) hb_up
  refine Filter.limsup_le_of_le hab_lo.isCoboundedUnder_le ?_
  filter_upwards [h1, h2] with n hn1 hn2; linarith

private lemma real_limsup_const_mul_of_nonneg {a : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha_up : Filter.IsBoundedUnder (· ≤ ·) atTop a)
    (ha_lo : Filter.IsBoundedUnder (· ≥ ·) atTop a) :
    Filter.limsup (fun n ↦ t * a n) atTop = t * Filter.limsup a atTop := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  have hta_up : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ t * a n) := by
    obtain ⟨M, hM⟩ := ha_up
    exact real_isBoundedUnder_le_of_eventually <|
      (eventually_map.mp hM).mono fun _ h ↦ mul_le_mul_of_nonneg_left h ht
  have hta_lo : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ t * a n) := by
    obtain ⟨m, hm⟩ := ha_lo
    exact real_isBoundedUnder_ge_of_eventually <|
      (eventually_map.mp hm).mono fun _ h ↦ mul_le_mul_of_nonneg_left h ht
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := Filter.eventually_lt_of_limsup_lt (b := Filter.limsup a atTop + ε / t)
      (by linarith [div_pos hε hpos]) ha_up
    refine Filter.limsup_le_of_le hta_lo.isCoboundedUnder_le (h1.mono fun n hn ↦ ?_)
    have := mul_le_mul_of_nonneg_left hn.le ht
    rw [mul_add, mul_div_cancel₀ _ hpos.ne'] at this; exact this
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := Filter.eventually_lt_of_limsup_lt
      (b := Filter.limsup (fun n ↦ t * a n) atTop + ε) (by linarith) hta_up
    have ha_le : Filter.limsup a atTop ≤
        (Filter.limsup (fun n ↦ t * a n) atTop + ε) / t :=
      Filter.limsup_le_of_le ha_lo.isCoboundedUnder_le (h1.mono fun n hn ↦
        (le_div_iff₀' hpos).mpr hn.le)
    exact (le_div_iff₀' hpos).mp ha_le

private lemma real_limsup_const_mul_of_nonpos {a : ℕ → ℝ} {t : ℝ} (ht : t ≤ 0)
    (ha_up : Filter.IsBoundedUnder (· ≤ ·) atTop a)
    (ha_lo : Filter.IsBoundedUnder (· ≥ ·) atTop a) :
    Filter.limsup (fun n ↦ t * a n) atTop = t * Filter.liminf a atTop := by
  rcases eq_or_lt_of_le ht with rfl | hneg
  · simp
  have hpos : 0 < -t := neg_pos.mpr hneg
  have hta_up : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ t * a n) := by
    obtain ⟨m, hm⟩ := ha_lo
    exact real_isBoundedUnder_le_of_eventually <|
      (eventually_map.mp hm).mono fun _ h ↦ mul_le_mul_of_nonpos_left h ht
  have hta_lo : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ t * a n) := by
    obtain ⟨M, hM⟩ := ha_up
    exact real_isBoundedUnder_ge_of_eventually <|
      (eventually_map.mp hM).mono fun _ h ↦ mul_le_mul_of_nonpos_left h ht
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := Filter.eventually_lt_of_lt_liminf (b := Filter.liminf a atTop - ε / (-t))
      (by linarith [div_pos hε hpos]) ha_lo
    refine Filter.limsup_le_of_le hta_lo.isCoboundedUnder_le (h1.mono fun n hn ↦ ?_)
    have := mul_le_mul_of_nonpos_left hn.le ht
    have hsimp : t * (Filter.liminf a atTop - ε / (-t)) = t * Filter.liminf a atTop + ε := by
      have : t ≠ 0 := hneg.ne; field_simp; ring
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := Filter.eventually_lt_of_limsup_lt
      (b := Filter.limsup (fun n ↦ t * a n) atTop + ε) (by linarith) hta_up
    have ha_ge : (Filter.limsup (fun n ↦ t * a n) atTop + ε) / t ≤ Filter.liminf a atTop :=
      Filter.le_liminf_of_le ha_up.isCoboundedUnder_ge (h1.mono fun n hn ↦
        (div_le_iff_of_neg' hneg).mpr hn.le)
    have := (div_le_iff_of_neg' hneg).mp ha_ge; linarith

private lemma real_const_div_bounded (c : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ c / (n : ℝ)) ∧
      Filter.IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ c / (n : ℝ)) := by
  have hc_tend : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop
  exact ⟨real_isBoundedUnder_le_of_eventually (hc_tend.eventually (gt_mem_nhds zero_lt_one)
      |>.mono fun _ h ↦ h.le),
    real_isBoundedUnder_ge_of_eventually (hc_tend.eventually
      (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)) |>.mono fun _ h ↦ h.le)⟩

private lemma real_limsup_const_div_add {a : ℕ → ℝ} (c : ℝ)
    (ha_up : Filter.IsBoundedUnder (· ≤ ·) atTop a)
    (ha_lo : Filter.IsBoundedUnder (· ≥ ·) atTop a) :
    Filter.limsup (fun n : ℕ ↦ c / (n : ℝ) + a n) atTop = Filter.limsup a atTop := by
  have hc_tend : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop
  have hnc_tend : Tendsto (fun n : ℕ ↦ -c / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := -c)).div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨hc_up, hc_lo⟩ := real_const_div_bounded c
  obtain ⟨hnc_up, hnc_lo⟩ := real_const_div_bounded (-c)
  refine le_antisymm ?_ ?_
  · simpa [hc_tend.limsup_eq] using real_limsup_add_le hc_up hc_lo ha_up ha_lo
  · have hrew : a = fun n : ℕ ↦ -c / (n : ℝ) + (c / (n : ℝ) + a n) := by
      ext n; rw [neg_div]; ring
    conv_lhs => rw [hrew]
    simpa [hnc_tend.limsup_eq] using real_limsup_add_le hnc_up hnc_lo
      (real_isBoundedUnder_add_le hc_up ha_up) (real_isBoundedUnder_add_ge hc_lo ha_lo)

private lemma real_limsup_sandwich_exp {c t : ℝ} (hc : 0 < c) {m m0 ψ : ℕ → ℝ}
    (hm_up : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ Real.log (m n) / (n : ℝ)))
    (hm_lo : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ Real.log (m n) / (n : ℝ)))
    (hm0_up : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ Real.log (m0 n) / (n : ℝ)))
    (hm0_lo : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ Real.log (m0 n) / (n : ℝ)))
    (htψ_up : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ t * (ψ n / (n : ℝ))))
    (htψ_lo : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ t * (ψ n / (n : ℝ))))
    (hbounds : ∀ n : ℕ, 0 < n →
      0 < m n ∧ 0 < m0 n ∧ c * Real.exp (ψ n * t) ≤ m n ∧ m n ≤ m0 n * Real.exp (ψ n * t)) :
    Filter.limsup (fun n : ℕ ↦ t * (ψ n / (n : ℝ))) atTop ≤
        Filter.limsup (fun n : ℕ ↦ Real.log (m n) / (n : ℝ)) atTop ∧
      Filter.limsup (fun n : ℕ ↦ Real.log (m n) / (n : ℝ)) atTop ≤
        Filter.limsup (fun n : ℕ ↦ Real.log (m0 n) / (n : ℝ)) atTop +
          Filter.limsup (fun n : ℕ ↦ t * (ψ n / (n : ℝ))) atTop := by
  refine ⟨?_, ?_⟩
  · have hstep : ∀ᶠ n : ℕ in atTop,
        Real.log c / (n : ℝ) + t * (ψ n / (n : ℝ)) ≤ Real.log (m n) / (n : ℝ) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hlog := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (hbounds n hn).2.2.1
      rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
      rw [add_div] at hdiv
      linarith [show ψ n * t / (n : ℝ) = t * (ψ n / (n : ℝ)) by ring]
    have hcob := (real_isBoundedUnder_add_ge (real_const_div_bounded (Real.log c)).2
      htψ_lo).isCoboundedUnder_le
    calc Filter.limsup (fun n : ℕ ↦ t * (ψ n / (n : ℝ))) atTop
        = Filter.limsup (fun n : ℕ ↦ Real.log c / (n : ℝ) + t * (ψ n / (n : ℝ))) atTop :=
          (real_limsup_const_div_add (Real.log c) htψ_up htψ_lo).symm
      _ ≤ Filter.limsup (fun n : ℕ ↦ Real.log (m n) / (n : ℝ)) atTop :=
          Filter.limsup_le_limsup hstep hcob hm_up
  · have hstep : ∀ᶠ n : ℕ in atTop,
        Real.log (m n) / (n : ℝ) ≤ Real.log (m0 n) / (n : ℝ) + t * (ψ n / (n : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      obtain ⟨hpm, hpm0, _, hup⟩ := hbounds n hn
      have hlog := Real.log_le_log hpm hup
      rw [Real.log_mul hpm0.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
      rw [add_div] at hdiv
      linarith [show ψ n * t / (n : ℝ) = t * (ψ n / (n : ℝ)) by ring]
    exact (Filter.limsup_le_limsup hstep hm_lo.isCoboundedUnder_le
      (real_isBoundedUnder_add_le hm0_up htψ_up)).trans
      (real_limsup_add_le hm0_up hm0_lo htψ_up htψ_lo)

end LimsupHelpers

/-! ### Ikeda's mass growth function and basic invariance API -/

section MassGrowthDefs

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  [EssentiallySmall.{w} D]

namespace BridgelandPreStability

/-- Object-wise mass growth
$\limsup_{n \to \infty} \frac{\log m_{\sigma, t}(F^n E)}{n} \in [-\infty, +\infty]$, assigning
`⊥` (`-∞`) at iterates where `F^n E` is zero so zero objects never distort the supremum. -/
noncomputable def massGrowthObj (σ : BridgelandPreStability D) (E : D) (F : D ⥤ D) (t : ℝ) :
    EReal :=
  by classical
    exact Filter.limsup (fun n : ℕ ↦
      if IsZero ((iter F n).obj E) then (⊥ : EReal)
      else ((Real.log (σ.weightedMass ((iter F n).obj E) t) / (n : ℝ) : ℝ) : EReal)) Filter.atTop

/-- Definitional unfolding of `BridgelandPreStability.massGrowthObj`. -/
theorem massGrowthObj_def (σ : BridgelandPreStability D) (E : D) (F : D ⥤ D) (t : ℝ) :
    σ.massGrowthObj E F t = by
      classical
      exact Filter.limsup (fun n : ℕ ↦
        if IsZero ((iter F n).obj E) then (⊥ : EReal)
        else ((Real.log (σ.weightedMass ((iter F n).obj E) t) / (n : ℝ) : ℝ) : EReal))
        Filter.atTop := rfl

/-- Extended-real mass growth function
$h_{\sigma, t}(F) = \sup_{E \in \mathcal{D}} \limsup_{n \to \infty}
\frac{\log m_{\sigma, t}(F^n E)}{n} \in [-\infty, +\infty]$. -/
noncomputable def massGrowthSup (σ : BridgelandPreStability D) (F : D ⥤ D) (t : ℝ) : EReal :=
  ⨆ E : D, σ.massGrowthObj E F t

/-- Definitional unfolding of `BridgelandPreStability.massGrowthSup`. -/
theorem massGrowthSup_def (σ : BridgelandPreStability D) (F : D ⥤ D) (t : ℝ) :
    σ.massGrowthSup F t = ⨆ E : D, σ.massGrowthObj E F t := rfl

/-- Real-valued mass growth function `σ.massGrowth F t = (σ.massGrowthSup F t).toReal`. -/
noncomputable def massGrowth (σ : BridgelandPreStability D) (F : D ⥤ D) (t : ℝ) : ℝ :=
  (σ.massGrowthSup F t).toReal

/-- Definitional unfolding of `BridgelandPreStability.massGrowth`. -/
theorem massGrowth_def (σ : BridgelandPreStability D) (F : D ⥤ D) (t : ℝ) :
    σ.massGrowth F t = (σ.massGrowthSup F t).toReal := rfl

/-- Every object's mass growth is bounded above by `σ.massGrowthSup F t`. -/
theorem massGrowthObj_le_massGrowthSup (σ : BridgelandPreStability D) (E : D) (F : D ⥤ D)
    (t : ℝ) : σ.massGrowthObj E F t ≤ σ.massGrowthSup F t :=
  le_iSup (fun X : D ↦ σ.massGrowthObj X F t) E

/-- A zero object has object-wise mass growth `⊥` (`-∞`) for every additive endofunctor `F`. -/
@[simp, grind =]
theorem massGrowthObj_zero_obj (σ : BridgelandPreStability D) {E : D} (hE : IsZero E)
    (F : D ⥤ D) [F.Additive] (t : ℝ) : σ.massGrowthObj E F t = ⊥ := by
  classical
  have hz : ∀ n : ℕ, IsZero ((iter F n).obj E) := fun n ↦ by
    induction n with
    | zero => exact hE
    | succ _ ih => exact F.map_isZero ih
  simp [massGrowthObj_def, hz]

section TriangulatedMassGrowth

variable [IsTriangulated D]

/-- Isomorphic objects have equal object-wise mass growth. -/
theorem massGrowthObj_congr (σ : BridgelandPreStability D) {E E' : D} (e : E ≅ E')
    (F : D ⥤ D) (t : ℝ) : σ.massGrowthObj E F t = σ.massGrowthObj E' F t := by
  classical
  simp only [massGrowthObj_def]
  congr 1; ext n
  have he : (iter F n).obj E ≅ (iter F n).obj E' := (iter F n).mapIso e
  by_cases h0 : IsZero ((iter F n).obj E)
  · simp [h0, h0.of_iso he.symm]
  · have h0' : ¬ IsZero ((iter F n).obj E') := fun h ↦ h0 (h.of_iso he)
    simp [h0, h0', σ.weightedMass_congr he t]

private instance instCommShiftIterMG (F : D ⥤ D) [F.CommShift ℤ] : ∀ n : ℕ, (iter F n).CommShift ℤ
  | 0 => inferInstanceAs ((𝟭 D).CommShift ℤ)
  | n + 1 => let _ := instCommShiftIterMG F n; inferInstanceAs ((iter F n ⋙ F).CommShift ℤ)

private instance instIsTriangulatedIterMG (F : D ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    ∀ n : ℕ, (iter F n).IsTriangulated
  | 0 => inferInstanceAs ((𝟭 D).IsTriangulated)
  | n + 1 => let _ := instIsTriangulatedIterMG F n; inferInstanceAs ((iter F n ⋙ F).IsTriangulated)

/-- Shift invariance of object-wise mass growth for a shift-commuting endofunctor `F`. -/
@[simp, grind =]
theorem massGrowthObj_shift (σ : BridgelandPreStability D) (k : ℤ) (E : D) (F : D ⥤ D)
    [F.CommShift ℤ] (t : ℝ) : σ.massGrowthObj (E⟦k⟧) F t = σ.massGrowthObj E F t := by
  have hle : ∀ (m : ℤ) (X : D), σ.massGrowthObj (X⟦m⟧) F t ≤ σ.massGrowthObj X F t := fun m X ↦ by
    classical
    rw [massGrowthObj_def, massGrowthObj_def]
    refine ereal_limsup_le_of_eventually_le_add_const_div (c := (m : ℝ) * t) ?_
    filter_upwards [eventually_gt_atTop 0] with n _
    have e : (iter F n).obj (X⟦m⟧) ≅ ((iter F n).obj X)⟦m⟧ :=
      ((iter F n).commShiftIso m).app X
    by_cases h0 : IsZero ((iter F n).obj X)
    · have h0' : IsZero ((iter F n).obj (X⟦m⟧)) :=
        ((CategoryTheory.shiftFunctor D m).map_isZero h0).of_iso e
      simp [h0, h0']
    · have h0' : ¬ IsZero ((iter F n).obj (X⟦m⟧)) := fun h ↦
        h0 (((CategoryTheory.shiftFunctor D (-m)).map_isZero (h.of_iso e.symm)).of_iso
          ((shiftEquiv D m).unitIso.app _))
      simp only [h0, h0', ↓reduceIte]
      rw [σ.weightedMass_congr e t, σ.weightedMass_shift,
        Real.log_mul (Real.exp_pos _).ne' ((σ.weightedMass_pos_iff t).mpr h0).ne', Real.log_exp,
        add_div, EReal.coe_add]
  refine le_antisymm (hle k E) ?_
  have hback := hle (-k) (E⟦k⟧)
  rwa [σ.massGrowthObj_congr (shiftShiftNeg E k) F t] at hback

omit [IsTriangulated D] in
private lemma massGrowthObj_le_of_pos_bound {σ₁ σ₂ : BridgelandPreStability D} {E₁ E₂ : D}
    {F : D ⥤ D} {t C : ℝ}
    (hle : ∀ n : ℕ, σ₁.weightedMass ((iter F n).obj E₁) t ≤
      C * σ₂.weightedMass ((iter F n).obj E₂) t) :
    σ₁.massGrowthObj E₁ F t ≤ σ₂.massGrowthObj E₂ F t := by
  classical
  rw [massGrowthObj_def, massGrowthObj_def]
  refine ereal_limsup_le_of_eventually_le_add_const_div (c := Real.log (max C 1)) ?_
  filter_upwards [eventually_gt_atTop 0] with n _
  by_cases h1 : IsZero ((iter F n).obj E₁)
  · simp [h1]
  · have hpos1 : 0 < σ₁.weightedMass ((iter F n).obj E₁) t :=
      (σ₁.weightedMass_pos_iff t).mpr h1
    have hC1 : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hstep : σ₁.weightedMass ((iter F n).obj E₁) t ≤
        max C 1 * σ₂.weightedMass ((iter F n).obj E₂) t :=
      (hle n).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (σ₂.weightedMass_nonneg _ t))
    have hpos2 : 0 < σ₂.weightedMass ((iter F n).obj E₂) t :=
      pos_of_mul_pos_right (hpos1.trans_le hstep) hC1.le
    have h2 : ¬ IsZero ((iter F n).obj E₂) := (σ₂.weightedMass_pos_iff t).mp hpos2
    simp only [h1, h2, ↓reduceIte]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    exact (Real.log_le_log hpos1 hstep).trans_eq (Real.log_mul hC1.ne' hpos2.ne')

/-! ### Ikeda's theorem: generator attainment and mass–entropy bound -/

/-- **Ikeda's generator-attainment theorem**: if `G` is a split generator of `D` and `F` is a
triangulated endofunctor, then the supremum defining `σ.massGrowthSup F t` is attained at `G`. -/
theorem massGrowthSup_eq_massGrowthObj (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D}
    [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G) (t : ℝ) :
    σ.massGrowthSup F t = σ.massGrowthObj G F t := by
  refine le_antisymm ?_ (σ.massGrowthObj_le_massGrowthSup G F t)
  rw [massGrowthSup_def]
  refine iSup_le fun E ↦ ?_
  have hGE : complexity G E t < ⊤ := (isSplitGenerator_iff_forall_complexity_lt_top G t).mp hG E
  refine massGrowthObj_le_of_pos_bound (C := (complexity G E t).toReal) fun n ↦ ?_
  have hmap : complexity ((iter F n).obj G) ((iter F n).obj E) t ≤ complexity G E t :=
    complexity_map_le (iter F n) G E t
  have hlt : complexity ((iter F n).obj G) ((iter F n).obj E) t < ⊤ := hmap.trans_lt hGE
  have hm := (σ.weightedMass_le_complexity_mul hlt).trans (mul_le_mul_left hmap _)
  rw [← ENNReal.ofReal_toReal hGE.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hm
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg ENNReal.toReal_nonneg (σ.weightedMass_nonneg _ t))).mp hm

omit [EssentiallySmall.{w} D] in
private lemma complexity_iter_submul_mg {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (t : ℝ) (m n : ℕ) :
    complexity G ((iter F (m + n)).obj G) t ≤
      complexity G ((iter F m).obj G) t * complexity G ((iter F n).obj G) t := by
  have h1 := (isSplitGenerator_iff_forall_complexity_lt_top G t).mp hG ((iter F n).obj G)
  have h2 := complexity_map_le (iter F n) G ((iter F m).obj G) t
  have h2lt := h2.trans_lt ((isSplitGenerator_iff_forall_complexity_lt_top G t).mp hG _)
  rw [complexity_congr (Iso.refl G) ((iterAddIso F m n).app G) t]
  exact (complexity_comp_le h1 h2lt).trans (by rw [mul_comm]; exact mul_le_mul_left h2 _)

omit [EssentiallySmall.{w} D] in
private lemma complexity_iter_pow_le_mg {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (t : ℝ) (n : ℕ) :
    complexity G ((iter F n).obj G) t ≤ complexity G (F.obj G) t ^ n := by
  induction n with
  | zero => simpa using complexity_self_le_one G t
  | succ n ih =>
    have h := complexity_iter_submul_mg (F := F) hG t n 1
    rw [complexity_congr (Iso.refl G) ((iterOneIso F).app G) t] at h
    exact h.trans (by rw [pow_succ]; exact mul_le_mul_left ih _)

private lemma weightedMass_iter_le_pow_mul (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D}
    [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G) (t : ℝ) (n : ℕ) :
    σ.weightedMass ((iter F n).obj G) t ≤
      (complexity G (F.obj G) t).toReal ^ n * σ.weightedMass G t := by
  have h1 := (isSplitGenerator_iff_forall_complexity_lt_top G t).mp hG (F.obj G)
  have hn := (isSplitGenerator_iff_forall_complexity_lt_top G t).mp hG ((iter F n).obj G)
  have hle := (σ.weightedMass_le_complexity_mul hn).trans
    (mul_le_mul_left (complexity_iter_pow_le_mg hG t n) _)
  rw [← ENNReal.ofReal_toReal h1.ne, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (pow_nonneg ENNReal.toReal_nonneg _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (pow_nonneg ENNReal.toReal_nonneg _) (σ.weightedMass_nonneg G t))).mp hle

/-- **Finiteness from above of mass growth**: whenever `D` has a split generator `G` and `F` is a
triangulated endofunctor, `σ.massGrowthSup F t < ⊤`. -/
theorem massGrowthSup_lt_top (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D}
    [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G) (t : ℝ) :
    σ.massGrowthSup F t < ⊤ := by
  classical
  rw [σ.massGrowthSup_eq_massGrowthObj hG t, massGrowthObj_def]
  set C : ℝ := max (complexity G (F.obj G) t).toReal 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set M : ℝ := max (σ.weightedMass G t) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hten : Tendsto (fun n : ℕ ↦ Real.log C + Real.log M / (n : ℝ)) atTop (𝓝 (Real.log C)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := Real.log M)).div_atTop tendsto_natCast_atTop_atTop)
  have hle : Filter.limsup (fun n : ℕ ↦
      if IsZero ((iter F n).obj G) then (⊥ : EReal)
      else ((Real.log (σ.weightedMass ((iter F n).obj G) t) / (n : ℝ) : ℝ) : EReal)) atTop ≤
      (Real.log C : EReal) := by
    refine ereal_limsup_le_coe_of_tendsto ?_ hten
    filter_upwards [eventually_gt_atTop 0] with n hn
    by_cases hz : IsZero ((iter F n).obj G)
    · simp [hz]
    · simp only [hz, ↓reduceIte, EReal.coe_le_coe_iff]
      have hpos : 0 < σ.weightedMass ((iter F n).obj G) t := (σ.weightedMass_pos_iff t).mpr hz
      have hbd : σ.weightedMass ((iter F n).obj G) t ≤ C ^ n * M :=
        (σ.weightedMass_iter_le_pow_mul hG t n).trans
          (mul_le_mul (pow_le_pow_left₀ ENNReal.toReal_nonneg (le_max_left _ _) n)
            (le_max_left _ _) (σ.weightedMass_nonneg G t) (pow_nonneg hC.le n))
      have hlog := (Real.log_le_log hpos hbd).trans_eq
        (by rw [Real.log_mul (pow_pos hC n).ne' hM.ne', Real.log_pow])
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn), add_mul,
        div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
      linarith
  exact hle.trans_lt (EReal.coe_lt_top _)

private lemma phase_div_bounded_of_chargeFloor (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D}
    [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G) (hF : IsNotVirtuallyZero F)
    (hfloor : σ.HasSemistableChargeFloor) :
    let hFnz := not_isZero_iter_of_isSplitGenerator hG hF
    ∃ A B : ℝ, ∀ n : ℕ, 0 < n →
      A ≤ σ.slicing.botPhase ((iter F n).obj G) (hFnz n) / (n : ℝ) ∧
      σ.slicing.topPhase ((iter F n).obj G) (hFnz n) / (n : ℝ) ≤ B := by
  intro hFnz
  obtain ⟨c, hc, hch⟩ := BridgelandPreStability.hasSemistableChargeFloor_iff.mp hfloor
  have hGnz : ¬ IsZero G := hFnz 0
  set C₁ : ℝ := max (complexity G (F.obj G) 1).toReal 1
  set C₂ : ℝ := max (complexity G (F.obj G) (-1)).toReal 1
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₂ : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm₁ : 0 < σ.weightedMass G 1 := (σ.weightedMass_pos_iff 1).mpr hGnz
  have hm₂ : 0 < σ.weightedMass G (-1) := (σ.weightedMass_pos_iff (-1)).mpr hGnz
  set K₁ : ℝ := max (Real.log (σ.weightedMass G 1 / c)) 0
  set K₂ : ℝ := max (Real.log (σ.weightedMass G (-1) / c)) 0
  refine ⟨-(Real.log C₂ + K₂), Real.log C₁ + K₁, fun n hn ↦ ?_⟩
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have htop : σ.slicing.topPhase ((iter F n).obj G) (hFnz n) / (n : ℝ) ≤ Real.log C₁ + K₁ := by
    have h1 := σ.mul_exp_topPhase_le_weightedMass hch (hFnz n) 1
    have h2 : σ.weightedMass ((iter F n).obj G) 1 ≤ C₁ ^ n * σ.weightedMass G 1 :=
      (σ.weightedMass_iter_le_pow_mul (F := F) hG 1 n).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ENNReal.toReal_nonneg (le_max_left _ 1) n)
          (σ.weightedMass_nonneg G 1))
    have h3 : Real.exp (σ.slicing.topPhase ((iter F n).obj G) (hFnz n)) ≤
        C₁ ^ n * (σ.weightedMass G 1 / c) := by
      have := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_pos.mpr hc).le
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, mul_one] at this
      exact this.trans_eq (by ring)
    have hlog := Real.log_le_log (Real.exp_pos _) h3
    rw [Real.log_exp, Real.log_mul (pow_pos hC₁ n).ne' (div_pos hm₁ hc).ne', Real.log_pow] at hlog
    rw [div_le_iff₀ hnpos, add_mul]
    have hK₁ : Real.log (σ.weightedMass G 1 / c) ≤ K₁ * (n : ℝ) :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hn1)
    linarith
  have hbot : -(Real.log C₂ + K₂) ≤ σ.slicing.botPhase ((iter F n).obj G) (hFnz n) / (n : ℝ) := by
    have h1 := σ.mul_exp_botPhase_le_weightedMass hch (hFnz n) (-1)
    have h2 : σ.weightedMass ((iter F n).obj G) (-1) ≤ C₂ ^ n * σ.weightedMass G (-1) :=
      (σ.weightedMass_iter_le_pow_mul (F := F) hG (-1) n).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ENNReal.toReal_nonneg (le_max_left _ 1) n)
          (σ.weightedMass_nonneg G (-1)))
    have h3 : Real.exp (-σ.slicing.botPhase ((iter F n).obj G) (hFnz n)) ≤
        C₂ ^ n * (σ.weightedMass G (-1) / c) := by
      have := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_pos.mpr hc).le
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, mul_neg_one] at this
      exact this.trans_eq (by ring)
    have hlog := Real.log_le_log (Real.exp_pos _) h3
    rw [Real.log_exp, Real.log_mul (pow_pos hC₂ n).ne' (div_pos hm₂ hc).ne', Real.log_pow] at hlog
    rw [le_div_iff₀ hnpos]
    have hK₂ : Real.log (σ.weightedMass G (-1) / c) ≤ K₂ * (n : ℝ) :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hn1)
    nlinarith
  exact ⟨hbot, htop⟩

private lemma log_weightedMass_div_bounded (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D}
    [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G) (hF : IsNotVirtuallyZero F)
    (hfloor : σ.HasSemistableChargeFloor) (t : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ Real.log (σ.weightedMass ((iter F n).obj G) t) / (n : ℝ)) ∧
    Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ Real.log (σ.weightedMass ((iter F n).obj G) t) / (n : ℝ)) := by
  have hFnz := not_isZero_iter_of_isSplitGenerator hG hF
  obtain ⟨c, hc, hch⟩ := BridgelandPreStability.hasSemistableChargeFloor_iff.mp hfloor
  obtain ⟨A, B, hAB⟩ := σ.phase_div_bounded_of_chargeFloor hG hF hfloor
  set C : ℝ := max (complexity G (F.obj G) t).toReal 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hmG : 0 < σ.weightedMass G t := (σ.weightedMass_pos_iff t).mpr (hFnz 0)
  refine ⟨real_isBoundedUnder_le_of_eventually
      (M := Real.log C + max (Real.log (σ.weightedMass G t)) 0) ?_,
    real_isBoundedUnder_ge_of_eventually (m := min (Real.log c) 0 + min (A * t) (B * t)) ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : 0 < σ.weightedMass ((iter F n).obj G) t := (σ.weightedMass_pos_iff t).mpr (hFnz n)
    have hbd : σ.weightedMass ((iter F n).obj G) t ≤ C ^ n * σ.weightedMass G t :=
      (σ.weightedMass_iter_le_pow_mul (F := F) hG t n).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ENNReal.toReal_nonneg (le_max_left _ 1) n)
          (σ.weightedMass_nonneg G t))
    have hlog := (Real.log_le_log hpos hbd).trans_eq
      (by rw [Real.log_mul (pow_pos hC n).ne' hmG.ne', Real.log_pow])
    rw [div_le_iff₀ hnpos, add_mul]
    have hM : Real.log (σ.weightedMass G t) ≤ max (Real.log (σ.weightedMass G t)) 0 * (n : ℝ) :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hn1)
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlo := σ.mul_exp_topPhase_le_weightedMass hch (hFnz n) t
    have hlog := Real.log_le_log (mul_pos hc (Real.exp_pos _)) hlo
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hph_lo : A ≤ σ.slicing.topPhase ((iter F n).obj G) (hFnz n) / (n : ℝ) :=
      (hAB n hn).1.trans (div_le_div_of_nonneg_right (σ.slicing.botPhase_le_topPhase _ _) hnpos.le)
    have hph_hi : σ.slicing.topPhase ((iter F n).obj G) (hFnz n) / (n : ℝ) ≤ B := (hAB n hn).2
    have hmul : min (A * t) (B * t) ≤
        σ.slicing.topPhase ((iter F n).obj G) (hFnz n) / (n : ℝ) * t := by
      by_cases ht : 0 ≤ t
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hph_lo ht)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hph_hi (le_of_not_ge ht))
    have hlc : min (Real.log c) 0 ≤ Real.log c / (n : ℝ) := by
      rw [le_div_iff₀ hnpos]
      nlinarith [min_le_right (Real.log c) 0, min_le_left (Real.log c) 0, hn1]
    have hdiv := div_le_div_of_nonneg_right hlog hnpos.le
    rw [add_div, mul_div_right_comm] at hdiv
    linarith

private lemma massGrowth_eq_real_limsup (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D}
    [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G) (hF : IsNotVirtuallyZero F)
    (hfloor : σ.HasSemistableChargeFloor) (t : ℝ) :
    ((Filter.limsup (fun n : ℕ ↦ Real.log (σ.weightedMass ((iter F n).obj G) t) / (n : ℝ))
        atTop : ℝ) : EReal) = σ.massGrowthSup F t := by
  classical
  have hFnz := not_isZero_iter_of_isSplitGenerator hG hF
  obtain ⟨hup, hlo⟩ := σ.log_weightedMass_div_bounded hG hF hfloor t
  rw [σ.massGrowthSup_eq_massGrowthObj hG t, massGrowthObj_def]
  simpa [hFnz] using ereal_coe_limsup_eq hup hlo

/-- Under a semistable charge floor, `σ.massGrowthSup F t ≠ ⊥` for every `t : ℝ`. -/
theorem massGrowthSup_ne_bot (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D}
    [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G) (hF : IsNotVirtuallyZero F)
    (hfloor : σ.HasSemistableChargeFloor) (t : ℝ) : σ.massGrowthSup F t ≠ ⊥ := by
  rw [← σ.massGrowth_eq_real_limsup hG hF hfloor t]
  exact EReal.coe_ne_bot _

/-- Under a semistable charge floor, the real-valued `σ.massGrowth F t` coerces exactly to
`σ.massGrowthSup F t`. -/
theorem massGrowth_coe_eq_massGrowthSup (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D}
    [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G) (hF : IsNotVirtuallyZero F)
    (hfloor : σ.HasSemistableChargeFloor) (t : ℝ) :
    ((σ.massGrowth F t : ℝ) : EReal) = σ.massGrowthSup F t :=
  EReal.coe_toReal (σ.massGrowthSup_lt_top hG t).ne (σ.massGrowthSup_ne_bot hG hF hfloor t)

/-- At `t = 0`, under a semistable charge floor, `0 ≤ σ.massGrowth F 0`. -/
theorem massGrowth_zero_nonneg (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D}
    [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G) (hF : IsNotVirtuallyZero F)
    (hfloor : σ.HasSemistableChargeFloor) : 0 ≤ σ.massGrowth F 0 := by
  classical
  obtain ⟨c, hc, hch⟩ := BridgelandPreStability.hasSemistableChargeFloor_iff.mp hfloor
  have hFnz := not_isZero_iter_of_isSplitGenerator hG hF
  have hle : ((0 : ℝ) : EReal) ≤ σ.massGrowthSup F 0 := by
    rw [σ.massGrowthSup_eq_massGrowthObj hG 0, massGrowthObj_def]
    refine ereal_coe_le_limsup_of_tendsto (g := fun n : ℕ ↦ Real.log c / (n : ℝ)) ?_ (by
      simpa using (tendsto_const_nhds (x := Real.log c)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop 0] with n _
    simp only [hFnz n, ↓reduceIte, EReal.coe_le_coe_iff]
    have hc_le : c ≤ σ.weightedMass ((iter F n).obj G) 0 := by
      simpa using σ.mul_exp_topPhase_le_weightedMass hch (hFnz n) 0
    exact div_le_div_of_nonneg_right (Real.log_le_log hc hc_le) (Nat.cast_nonneg n)
  rw [← σ.massGrowth_coe_eq_massGrowthSup hG hF hfloor 0, EReal.coe_le_coe_iff] at hle
  exact hle

/-- **Ikeda's mass–entropy bound (`EReal` form)**:
$h_{\sigma, t}(F) \le h_t(F) < \infty$. -/
theorem massGrowthSup_le_categoricalEntropy {k : Type u_k} [Field k] [Linear k D]
    [IsGradHomFinite k D] (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D}
    [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G)
    (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F) (t : ℝ) :
    σ.massGrowthSup F t ≤ (categoricalEntropy G F t : EReal) := by
  classical
  rw [σ.massGrowthSup_eq_massGrowthObj hG t, massGrowthObj_def]
  have hFnz := not_isZero_iter_of_isSplitGenerator hG hF
  have hmG : 0 < σ.weightedMass G t := (σ.weightedMass_pos_iff t).mpr (hFnz 0)
  have hten : Tendsto (fun n : ℕ ↦
      Real.log (complexity G ((iter F n).obj G) t).toReal / (n : ℝ) +
        Real.log (σ.weightedMass G t) / (n : ℝ)) atTop (𝓝 (categoricalEntropy G F t)) := by
    simpa using (tendsto_categoricalEntropy (k := k) hG hbound hF t).add
      ((tendsto_const_nhds (x := Real.log (σ.weightedMass G t))).div_atTop
        tendsto_natCast_atTop_atTop)
  refine ereal_limsup_le_coe_of_tendsto ?_ hten
  filter_upwards [eventually_gt_atTop 0] with n _
  simp only [hFnz n, ↓reduceIte, EReal.coe_le_coe_iff]
  obtain ⟨hp, hlt⟩ := complexity_toReal_pos_of_lowerBound k hG hbound (hFnz n) t
  have hle := σ.weightedMass_le_complexity_mul hlt
  rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hle
  have hreal : σ.weightedMass ((iter F n).obj G) t ≤
      (complexity G ((iter F n).obj G) t).toReal * σ.weightedMass G t :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hmG.le)).mp hle
  have hlog := (Real.log_le_log ((σ.weightedMass_pos_iff t).mpr (hFnz n)) hreal).trans_eq
    (Real.log_mul hp.ne' hmG.ne')
  rw [← add_div]
  exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)

/-- **Ikeda's mass–entropy bound (real-valued form)**: under a semistable charge floor,
$h_{\sigma, t}(F) \le h_t(F)$. -/
theorem massGrowth_le_categoricalEntropy {k : Type u_k} [Field k] [Linear k D]
    [IsGradHomFinite k D] (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D}
    [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G)
    (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    (hfloor : σ.HasSemistableChargeFloor) (t : ℝ) :
    σ.massGrowth F t ≤ categoricalEntropy G F t := by
  have h := σ.massGrowthSup_le_categoricalEntropy (k := k) hG hbound hF t
  rwa [← σ.massGrowth_coe_eq_massGrowthSup hG hF hfloor t, EReal.coe_le_coe_iff] at h

end TriangulatedMassGrowth
end BridgelandPreStability
end MassGrowthDefs

/-! ### Connected-component invariance of mass growth on `BridgelandStabilitySpace` -/

section ConnectedComponentInvariance

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [EssentiallySmall.{w} D]
  {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  {v : TauCeti.TriangulatedK0 D →+ V}

namespace BridgelandStabilitySpace

private lemma weightedMass_le_sum_tower (τ : BridgelandPreStability D)
    {slice : ℝ → ObjectProperty D} {E : D} (T : HarderNarasimhanTower slice E) (t : ℝ) :
    τ.weightedMass E t ≤ ∑ i : Fin T.length, τ.weightedMass (T.grade i) t := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ T.length),
      τ.weightedMass (T.obj ⟨k, Nat.lt_succ_of_le hk⟩) t ≤
        ∑ i : Fin k, τ.weightedMass (T.grade (Fin.castLE hk i)) t := fun k ↦ by
    induction k with
    | zero => intro _; simp [(τ.weightedMass_eq_zero_iff t).mpr T.isZero_zero]
    | succ k ih =>
      intro hk
      have htri : τ.weightedMass (T.obj ⟨k + 1, Nat.lt_succ_of_le hk⟩) t ≤
          τ.weightedMass (T.obj ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) t +
            τ.weightedMass (T.grade ⟨k, hk⟩) t :=
        τ.weightedMass_triangle_le (T.distinguished ⟨k, hk⟩) t
      have hprev := ih (Nat.le_of_succ_le hk)
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin k, Fin.castLE hk i.castSucc = Fin.castLE (Nat.le_of_succ_le hk) i :=
        fun _ ↦ Fin.ext rfl
      have hlast : Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ := Fin.ext rfl
      simp_rw [hcast, hlast]
      linarith
  have hfinal := hstep T.length le_rfl
  rw [τ.weightedMass_congr T.isoLast.symm t]
  exact hfinal.trans (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ rfl))

omit [IsTriangulated D] [EssentiallySmall.{w} D] in
private lemma abs_sub_phase_le_of_slicing_edist_le {P Q : Slicing D} {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : P.edist Q ≤ ENNReal.ofReal δ) {E : D} (hE : ¬ IsZero E) :
    |P.topPhase E hE - Q.topPhase E hE| ≤ δ ∧ |P.botPhase E hE - Q.botPhase E hE| ≤ δ := by
  have hle : ENNReal.ofReal
      (max |P.topPhase E hE - Q.topPhase E hE| |P.botPhase E hE - Q.botPhase E hE|) ≤
      ENNReal.ofReal δ := by
    rw [Slicing.edist_def] at hd
    exact (le_iSup₂ (f := fun (X : D) (hX : ¬ IsZero X) ↦
      ENNReal.ofReal (max |P.topPhase X hX - Q.topPhase X hX|
        |P.botPhase X hX - Q.botPhase X hX|)) E hE).trans hd
  have hmax : max |P.topPhase E hE - Q.topPhase E hE| |P.botPhase E hE - Q.botPhase E hE| ≤ δ :=
    (ENNReal.ofReal_le_ofReal_iff hδ).mp hle
  exact ⟨(le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax⟩

/-- **Uniform mass comparison on slicing-metric balls**: if `σ, τ : BridgelandStabilitySpace D v`
satisfy `σ.slicing.edist τ.slicing ≤ ENNReal.ofReal (1 / 4)`, then for every `t : ℝ` there is a
positive constant `K > 0` (independent of `E`) with
`τ.toPreStability.weightedMass E t ≤ K * σ.toPreStability.weightedMass E t` for all `E : D`. -/
theorem weightedMass_le_of_slicing_edist_le (σ τ : BridgelandStabilitySpace D v)
    (hd : σ.slicing.edist τ.slicing ≤ ENNReal.ofReal (1 / 4 : ℝ)) (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ E : D,
      τ.toPreStability.weightedMass E t ≤ K * σ.toPreStability.weightedMass E t := by
  obtain ⟨C, hC, hsupp⟩ := BridgelandPreStability.hasSupportProperty_iff.mp σ.hasSupportProperty
  set K : ℝ := 2 * (1 + ‖τ.linearCharge - σ.linearCharge‖ * C) * Real.exp ((1 / 4 : ℝ) * |t|)
  have hK : 0 < K := by positivity
  refine ⟨K, hK, fun E ↦ ?_⟩
  have hsemi : ∀ {φ : ℝ} {A : D}, σ.slicing.slice φ A →
      τ.toPreStability.weightedMass A t ≤ K * σ.toPreStability.weightedMass A t := fun {φ A} hA ↦ by
    by_cases hA0 : IsZero A
    · simp [(τ.toPreStability.weightedMass_eq_zero_iff t).mpr hA0,
        (σ.toPreStability.weightedMass_eq_zero_iff t).mpr hA0]
    · obtain ⟨htop_d, hbot_d⟩ := abs_sub_phase_le_of_slicing_edist_le (by norm_num) hd hA0
      rw [σ.slicing.topPhase_eq_of_slice hA0 hA] at htop_d
      rw [σ.slicing.botPhase_eq_of_slice hA0 hA] at hbot_d
      let Tτ := (τ.slicing.exists_harderNarasimhan A).some
      have hphase : ∀ j : Fin Tτ.length, |Tτ.phase j - φ| ≤ 1 / 4 := fun j ↦ by
        have hle_top : Tτ.phase j ≤ τ.slicing.topPhase A hA0 := by
          rw [τ.slicing.topPhase_eq_tower_phase hA0 Tτ]
          exact Tτ.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
        have hbot_le : τ.slicing.botPhase A hA0 ≤ Tτ.phase j := by
          rw [τ.slicing.botPhase_eq_tower_phase hA0 Tτ]
          exact Tτ.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.2))
        rw [abs_le]; rw [abs_le] at htop_d hbot_d; constructor <;> linarith
      have hmass_le : τ.toPreStability.mass A ≤
          2 * ‖τ.toPreStability.charge (TauCeti.TriangulatedK0.of A)‖ := by
        let rot : ℂ := Complex.exp (-((Real.pi * φ : ℝ) : ℂ) * Complex.I)
        have hrot_norm : ‖rot‖ = 1 := by
          dsimp only [rot]
          rw [show -((Real.pi * φ : ℝ) : ℂ) * Complex.I = ((-(Real.pi * φ) : ℝ) : ℂ) * Complex.I
            by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have hre_term : ∀ j : Fin Tτ.length,
            (1 / 2 : ℝ) * ‖τ.toPreStability.charge (TauCeti.TriangulatedK0.of (Tτ.grade j))‖ ≤
              (τ.toPreStability.charge (TauCeti.TriangulatedK0.of (Tτ.grade j)) * rot).re :=
          fun j ↦ by
            obtain ⟨m, hm, hZ⟩ :=
              τ.toPreStability.exists_pos_charge_eq (Tτ.phase j) (Tτ.grade_mem j)
                (Tτ.not_isZero_grade j)
            have harg : (Real.pi : ℂ) * (Tτ.phase j : ℂ) * Complex.I =
                ((Real.pi * Tτ.phase j : ℝ) : ℂ) * Complex.I := by push_cast; ring
            have hmn : ‖τ.toPreStability.charge (TauCeti.TriangulatedK0.of (Tτ.grade j))‖ = m := by
              rw [hZ, harg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
            have hprod : τ.toPreStability.charge (TauCeti.TriangulatedK0.of (Tτ.grade j)) * rot =
                (m : ℂ) * Complex.exp (((Real.pi * (Tτ.phase j - φ) : ℝ) : ℂ) * Complex.I) := by
              rw [hZ, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
            rw [hprod, hmn, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              sub_zero, Complex.exp_ofReal_mul_I_re]
            have hcos : (1 / 2 : ℝ) ≤ Real.cos (Real.pi * (Tτ.phase j - φ)) := by
              rw [← Real.cos_abs, ← Real.cos_pi_div_three]
              exact Real.strictAntiOn_cos.antitoneOn
                ⟨abs_nonneg _, by
                  rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos, hphase j]⟩
                ⟨by positivity, by linarith [Real.pi_pos]⟩
                (by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos, hphase j])
            nlinarith
        have hsum_le : (1 / 2 : ℝ) * τ.toPreStability.mass A ≤
            (τ.toPreStability.charge (TauCeti.TriangulatedK0.of A) * rot).re := by
          rw [τ.toPreStability.mass_def, Finset.mul_sum,
            BridgelandPreStability.triangulatedK0_of_tower Tτ, map_sum, Finset.sum_mul,
            Complex.re_sum]
          exact Finset.sum_le_sum fun j _ ↦ hre_term j
        have hre_norm : (τ.toPreStability.charge (TauCeti.TriangulatedK0.of A) * rot).re ≤
            ‖τ.toPreStability.charge (TauCeti.TriangulatedK0.of A)‖ :=
          (Complex.re_le_norm _).trans_eq (by rw [norm_mul, hrot_norm, mul_one])
        linarith
      have hcharge_le : ‖τ.toPreStability.charge (TauCeti.TriangulatedK0.of A)‖ ≤
          (1 + ‖τ.linearCharge - σ.linearCharge‖ * C) *
            ‖σ.toPreStability.charge (TauCeti.TriangulatedK0.of A)‖ := by
        simp only [toPreStability_charge_apply]
        have hdecomp : τ.linearCharge (v (TauCeti.TriangulatedK0.of A)) =
            σ.linearCharge (v (TauCeti.TriangulatedK0.of A)) +
              (τ.linearCharge - σ.linearCharge) (v (TauCeti.TriangulatedK0.of A)) := by
          simp [sub_eq_add_neg]
        have h1 : ‖τ.linearCharge (v (TauCeti.TriangulatedK0.of A))‖ ≤
            ‖σ.linearCharge (v (TauCeti.TriangulatedK0.of A))‖ +
              ‖τ.linearCharge - σ.linearCharge‖ * ‖v (TauCeti.TriangulatedK0.of A)‖ :=
          (hdecomp ▸ norm_add_le _ _).trans
            (add_le_add le_rfl ((τ.linearCharge - σ.linearCharge).le_opNorm _))
        have h2 : ‖v (TauCeti.TriangulatedK0.of A)‖ ≤
            C * ‖σ.linearCharge (v (TauCeti.TriangulatedK0.of A))‖ := hsupp φ hA hA0
        have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (τ.linearCharge - σ.linearCharge))
        nlinarith
      have hwm_le : τ.toPreStability.weightedMass A t ≤
          τ.toPreStability.mass A * Real.exp ((1 / 4 : ℝ) * |t|) * Real.exp (φ * t) := by
        rw [τ.toPreStability.weightedMass_def, τ.toPreStability.mass_def, Finset.sum_mul,
          Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        change Tτ.phase j * t ≤ (1 / 4 : ℝ) * |t| + φ * t
        have hdiff : (Tτ.phase j - φ) * t ≤ (1 / 4 : ℝ) * |t| :=
          (le_abs_self _).trans ((abs_mul _ _).trans_le
            (mul_le_mul_of_nonneg_right (hphase j) (abs_nonneg t)))
        linarith
      rw [σ.toPreStability.weightedMass_of_slice hA t]
      have h1 := hwm_le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmass_le (Real.exp_pos _).le) (Real.exp_pos _).le)
      have h2 := h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcharge_le zero_le_two)
          (Real.exp_pos _).le) (Real.exp_pos _).le)
      exact h2.trans_eq (by dsimp only [K]; ring)
  let Tσ := (σ.slicing.exists_harderNarasimhan E).some
  refine (weightedMass_le_sum_tower τ.toPreStability Tσ t).trans ?_
  calc ∑ i : Fin Tσ.length, τ.toPreStability.weightedMass (Tσ.grade i) t
      ≤ ∑ i : Fin Tσ.length, K * σ.toPreStability.weightedMass (Tσ.grade i) t :=
        Finset.sum_le_sum fun i _ ↦ hsemi (Tσ.grade_mem i)
    _ = K * ∑ i : Fin Tσ.length, σ.toPreStability.weightedMass (Tσ.grade i) t :=
        (Finset.mul_sum _ _ _).symm
    _ = K * σ.toPreStability.weightedMass E t := by
        congr 1
        rw [σ.toPreStability.weightedMass_eq_sum_tower Tσ t]
        exact Finset.sum_congr rfl fun i _ ↦
          σ.toPreStability.weightedMass_of_slice (Tσ.grade_mem i) t

private lemma massGrowthObj_eq_of_edist_lt {σ τ : BridgelandStabilitySpace D v}
    (hlt : edist τ σ < ENNReal.ofReal (1 / 4 : ℝ)) (E : D) (F : D ⥤ D) (t : ℝ) :
    τ.toPreStability.massGrowthObj E F t = σ.toPreStability.massGrowthObj E F t := by
  have hed : σ.slicing.edist τ.slicing ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [edist_comm, edist_def] at hlt; exact le_self_add.trans hlt.le
  obtain ⟨_, _, hle₁⟩ := weightedMass_le_of_slicing_edist_le σ τ hed t
  obtain ⟨_, _, hle₂⟩ := weightedMass_le_of_slicing_edist_le τ σ (by rwa [Slicing.edist_comm]) t
  exact le_antisymm
    (BridgelandPreStability.massGrowthObj_le_of_pos_bound fun n ↦ hle₁ ((iter F n).obj E))
    (BridgelandPreStability.massGrowthObj_le_of_pos_bound fun n ↦ hle₂ ((iter F n).obj E))

/-- On `BridgelandStabilitySpace D v`, the object-wise mass growth
`σ ↦ σ.toPreStability.massGrowthObj E F t` is locally constant. -/
theorem isLocallyConstant_massGrowthObj (E : D) (F : D ⥤ D) (t : ℝ) :
    IsLocallyConstant (fun σ : BridgelandStabilitySpace D v ↦
      σ.toPreStability.massGrowthObj E F t) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4 : ℝ) := ENNReal.ofReal_pos.mpr (by norm_num)
  filter_upwards [Metric.eball_mem_nhds σ hpos] with τ hτ
  exact massGrowthObj_eq_of_edist_lt hτ E F t

/-- On `BridgelandStabilitySpace D v`, the global mass growth
`σ ↦ σ.toPreStability.massGrowthSup F t` is locally constant. -/
theorem isLocallyConstant_massGrowthSup (F : D ⥤ D) (t : ℝ) :
    IsLocallyConstant (fun σ : BridgelandStabilitySpace D v ↦
      σ.toPreStability.massGrowthSup F t) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4 : ℝ) := ENNReal.ofReal_pos.mpr (by norm_num)
  filter_upwards [Metric.eball_mem_nhds σ hpos] with τ hτ
  simp only [BridgelandPreStability.massGrowthSup_def]
  congr 1; ext E
  exact massGrowthObj_eq_of_edist_lt hτ E F t

/-- **Connected-component invariance of object-wise mass growth** on `BridgelandStabilitySpace`. -/
theorem massGrowthObj_eq_of_mem_connectedComponent {σ τ : BridgelandStabilitySpace D v}
    (hmem : τ ∈ connectedComponent σ) (E : D) (F : D ⥤ D) (t : ℝ) :
    τ.toPreStability.massGrowthObj E F t = σ.toPreStability.massGrowthObj E F t :=
  (isLocallyConstant_massGrowthObj (D := D) (v := v) E F t).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent hmem mem_connectedComponent

/-- **Connected-component invariance of `massGrowthSup`**: if `σ, τ : BridgelandStabilitySpace D v`
lie in the same connected component, then
`τ.toPreStability.massGrowthSup F t = σ.toPreStability.massGrowthSup F t`. -/
theorem massGrowthSup_eq_of_mem_connectedComponent {σ τ : BridgelandStabilitySpace D v}
    (hmem : τ ∈ connectedComponent σ) (F : D ⥤ D) (t : ℝ) :
    τ.toPreStability.massGrowthSup F t = σ.toPreStability.massGrowthSup F t :=
  (isLocallyConstant_massGrowthSup (D := D) (v := v) F t).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent hmem mem_connectedComponent

/-- **Connected-component invariance of real-valued `massGrowth`**: if
`σ, τ : BridgelandStabilitySpace D v` lie in the same connected component, then
`τ.toPreStability.massGrowth F t = σ.toPreStability.massGrowth F t`. -/
theorem massGrowth_eq_of_mem_connectedComponent {σ τ : BridgelandStabilitySpace D v}
    (hmem : τ ∈ connectedComponent σ) (F : D ⥤ D) (t : ℝ) :
    τ.toPreStability.massGrowth F t = σ.toPreStability.massGrowth F t := by
  simp only [BridgelandPreStability.massGrowth_def,
    massGrowthSup_eq_of_mem_connectedComponent hmem F t]

end BridgelandStabilitySpace
end ConnectedComponentInvariance

/-! ### Fan–Filip shifting numbers via Bridgeland stability conditions -/

section ShiftingNumbersViaStability

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]

namespace BridgelandPreStability

private lemma sliceIoi_of_lt_botPhase (P : Slicing D) {E : D} (hE : ¬ IsZero E) {c : ℝ}
    (hc : c < P.botPhase E hE) : P.sliceIoi c E := by
  let T := (P.exists_harderNarasimhan E).some
  refine ⟨T, fun i ↦ hc.trans_le ?_⟩
  rw [P.botPhase_eq_tower_phase hE T]
  exact T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2))

private lemma sliceIic_of_topPhase_le (P : Slicing D) {E : D} (hE : ¬ IsZero E) {c : ℝ}
    (hc : P.topPhase E hE ≤ c) : P.sliceIic c E := by
  let T := (P.exists_harderNarasimhan E).some
  have hm : 0 < T.length := (P.tower_length_pos_iff T).mpr hE
  refine ⟨T, fun i ↦ ?_⟩
  have hle : T.phase i ≤ T.phase ⟨0, hm⟩ :=
    T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  exact hle.trans ((P.topPhase_eq_tower_phase hE T).symm.trans_le hc)

private noncomputable def shiftTowerNeg (P : Slicing D) {E : D}
    (T : HarderNarasimhanTower P.slice E) (m : ℤ) : HarderNarasimhanTower P.slice (E⟦-m⟧) where
  length := T.length
  obj i := (T.obj i)⟦-m⟧
  grade i := (T.grade i)⟦-m⟧
  phase i := T.phase i + (-m : ℤ)
  isZero_zero := (CategoryTheory.shiftFunctor D (-m)).map_isZero T.isZero_zero
  isoLast := (CategoryTheory.shiftFunctor D (-m)).mapIso T.isoLast
  phase_strictAnti _ _ hij := by dsimp; linarith [T.phase_strictAnti hij]
  grade_mem i := (P.slice_shift (-m) (T.phase i) (T.grade i)).mpr (T.grade_mem i)
  not_isZero_grade i hZ := T.not_isZero_grade i
    (((CategoryTheory.shiftFunctor D m).map_isZero hZ).of_iso (shiftNegShift (T.grade i) m).symm)
  mor₁ i := (-m).negOnePow • (T.mor₁ i)⟦-m⟧'
  mor₂ i := (-m).negOnePow • (T.mor₂ i)⟦-m⟧'
  mor₃ i := (-m).negOnePow • (T.mor₃ i)⟦-m⟧' ≫
    (shiftFunctorComm D 1 (-m)).hom.app (T.obj i.castSucc)
  distinguished i := Triangle.shift_distinguished _ (T.distinguished i) (-m)

variable [EssentiallySmall.{w} D]

private lemma mem_extSupport_le_topPhase_sub_botPhase (σ : BridgelandPreStability D)
    {G E : D} (hG : ¬ IsZero G) (hE : ¬ IsZero E) {m : ℤ} (hm : m ∈ extSupport G E) :
    (m : ℝ) ≤ σ.slicing.topPhase E hE - σ.slicing.botPhase G hG := by
  by_contra hgt; push Not at hgt
  have hEshift_nz : ¬ IsZero (E⟦-m⟧) := fun hz ↦
    hE (((CategoryTheory.shiftFunctor D m).map_isZero hz).of_iso (shiftNegShift E m).symm)
  have hEshift_top : σ.slicing.topPhase (E⟦-m⟧) hEshift_nz = σ.slicing.topPhase E hE - (m : ℝ) := by
    let T := (σ.slicing.exists_harderNarasimhan E).some
    rw [σ.slicing.topPhase_eq_tower_phase hEshift_nz (shiftTowerNeg σ.slicing T m),
      σ.slicing.topPhase_eq_tower_phase hE T]
    dsimp [shiftTowerNeg]; push_cast; ring
  set c : ℝ := σ.slicing.topPhase E hE - (m : ℝ)
  have hG_gt : σ.slicing.sliceIoi c G :=
    sliceIoi_of_lt_botPhase σ.slicing hG (by dsimp [c]; linarith)
  have hE_le : σ.slicing.sliceIic c (E⟦-m⟧) :=
    sliceIic_of_topPhase_le σ.slicing hEshift_nz hEshift_top.le
  exact hm ⟨fun f g ↦
    (σ.slicing.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hG_gt hE_le f).trans
      (σ.slicing.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hG_gt hE_le g).symm⟩

/-- **Upper Ext-shift vs Harder–Narasimhan phases**: on finite nonempty Ext-support,
$\varepsilon^+(G, E) \le \varphi^+_\sigma(E) - \varphi^-_\sigma(G)$. -/
theorem extTopShift_le_topPhase_sub_botPhase {k : Type u_k} [Field k] [Linear k D]
    [IsGradHomFinite k D] (σ : BridgelandPreStability D) {G E : D} (hG : ¬ IsZero G)
    (hE : ¬ IsZero E) (hne : (extSupport G E).Nonempty) :
    (extTopShift G E : ℝ) ≤ σ.slicing.topPhase E hE - σ.slicing.botPhase G hG :=
  σ.mem_extSupport_le_topPhase_sub_botPhase hG hE
    (extTopShift_mem_extSupport (finite_extSupport k G E) hne)

/-- **Lower Ext-shift vs Harder–Narasimhan phases under a Serre functor**: on finite nonempty
Ext-support, $\varphi^-_\sigma(E) - \varphi^+_\sigma(\mathbb{S} G) \le \varepsilon^-(G, E)$. -/
theorem botPhase_sub_topPhase_serre_le_extBotShift {k : Type u_k} [Field k] [Linear k D]
    [IsGradHomFinite k D] (S : SerreFunctor k D) (σ : BridgelandPreStability D) {G E : D}
    (hG : ¬ IsZero G) (hE : ¬ IsZero E) (hne : (extSupport G E).Nonempty) :
    σ.slicing.botPhase E hE -
        σ.slicing.topPhase (S.functor.obj G)
          (fun hz ↦ hG (IsZero.of_full_of_faithful_of_isZero S.functor G hz)) ≤
      (extBotShift G E : ℝ) := by
  set hSG : ¬ IsZero (S.functor.obj G) :=
    fun hz ↦ hG (IsZero.of_full_of_faithful_of_isZero S.functor G hz)
  set m : ℤ := extBotShift G E
  have hm : m ∈ extSupport G E := extBotShift_mem_extSupport (finite_extSupport k G E) hne
  have hm_serre : ¬ Subsingleton (E⟦-m⟧ ⟶ S.functor.obj G) :=
    fun hs ↦ hm ((S.subsingleton_hom_iff G (E⟦-m⟧)).mpr hs)
  by_contra hlt; push Not at hlt
  have hEshift_nz : ¬ IsZero (E⟦-m⟧) := fun hz ↦
    hE (((CategoryTheory.shiftFunctor D m).map_isZero hz).of_iso (shiftNegShift E m).symm)
  have hEshift_bot : σ.slicing.botPhase (E⟦-m⟧) hEshift_nz = σ.slicing.botPhase E hE - (m : ℝ) := by
    let T := (σ.slicing.exists_harderNarasimhan E).some
    rw [σ.slicing.botPhase_eq_tower_phase hEshift_nz (shiftTowerNeg σ.slicing T m),
      σ.slicing.botPhase_eq_tower_phase hE T]
    dsimp [shiftTowerNeg]; push_cast; ring
  set c : ℝ := σ.slicing.topPhase (S.functor.obj G) hSG
  have hE_gt : σ.slicing.sliceIoi c (E⟦-m⟧) :=
    sliceIoi_of_lt_botPhase σ.slicing hEshift_nz (by rw [hEshift_bot]; dsimp [c]; linarith)
  have hSG_le : σ.slicing.sliceIic c (S.functor.obj G) :=
    sliceIic_of_topPhase_le σ.slicing hSG le_rfl
  exact hm_serre ⟨fun f g ↦
    (σ.slicing.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hE_gt hSG_le f).trans
      (σ.slicing.hom_eq_zero_of_sliceIoi_sliceIic le_rfl hE_gt hSG_le g).symm⟩

section FanFilipTheorems

variable [IsTriangulated D]

private lemma massGrowth_envelope_limsup_topPhase (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D}
    [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G) (hF : IsNotVirtuallyZero F)
    (hfloor : σ.HasSemistableChargeFloor) {t : ℝ} (ht : 0 ≤ t) :
    let hFnz := not_isZero_iter_of_isSplitGenerator hG hF
    let L := Filter.limsup (fun n : ℕ ↦ σ.slicing.topPhase ((iter F n).obj G) (hFnz n) / (n : ℝ))
      atTop
    t * L ≤ σ.massGrowth F t ∧ σ.massGrowth F t ≤ σ.massGrowth F 0 + t * L := by
  intro hFnz L
  obtain ⟨c, hc, hch⟩ := BridgelandPreStability.hasSemistableChargeFloor_iff.mp hfloor
  obtain ⟨A, B, hAB⟩ := σ.phase_div_bounded_of_chargeFloor hG hF hfloor
  have hlo_n : ∀ n, 0 < n → A ≤ σ.slicing.topPhase ((iter F n).obj G) (hFnz n) / (n : ℝ) :=
    fun n hn ↦ (hAB n hn).1.trans
      (div_le_div_of_nonneg_right (σ.slicing.botPhase_le_topPhase _ _) (Nat.cast_nonneg n))
  have hph_up := real_isBoundedUnder_le_of_eventually
    (eventually_gt_atTop 0 |>.mono fun n hn ↦ (hAB n hn).2)
  have hph_lo := real_isBoundedUnder_ge_of_eventually (eventually_gt_atTop 0 |>.mono hlo_n)
  obtain ⟨hmt_up, hmt_lo⟩ := σ.log_weightedMass_div_bounded hG hF hfloor t
  obtain ⟨hm0_up, hm0_lo⟩ := σ.log_weightedMass_div_bounded hG hF hfloor 0
  have htmul_up := real_isBoundedUnder_le_of_eventually (eventually_gt_atTop 0 |>.mono fun n hn ↦
    mul_le_mul_of_nonneg_left (hAB n hn).2 ht)
  have htmul_lo := real_isBoundedUnder_ge_of_eventually (eventually_gt_atTop 0 |>.mono fun n hn ↦
    mul_le_mul_of_nonneg_left (hlo_n n hn) ht)
  have hmg : ∀ s : ℝ, σ.massGrowth F s =
      Filter.limsup (fun n : ℕ ↦ Real.log (σ.weightedMass ((iter F n).obj G) s) / (n : ℝ))
        atTop := fun s ↦ EReal.coe_eq_coe_iff.mp <|
    (σ.massGrowth_coe_eq_massGrowthSup hG hF hfloor s).trans
      (σ.massGrowth_eq_real_limsup hG hF hfloor s).symm
  rw [hmg t, hmg 0, ← real_limsup_const_mul_of_nonneg ht hph_up hph_lo]
  exact real_limsup_sandwich_exp hc hmt_up hmt_lo hm0_up hm0_lo htmul_up htmul_lo fun n _ ↦
    ⟨(σ.weightedMass_pos_iff t).mpr (hFnz n), (σ.weightedMass_pos_iff 0).mpr (hFnz n),
      σ.mul_exp_topPhase_le_weightedMass hch (hFnz n) t, by
        simpa [σ.weightedMass_zero_param] using σ.weightedMass_le_mass_mul_exp_topPhase (hFnz n) ht⟩

private lemma massGrowth_envelope_liminf_botPhase (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D}
    [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G) (hF : IsNotVirtuallyZero F)
    (hfloor : σ.HasSemistableChargeFloor) {t : ℝ} (ht : t ≤ 0) :
    let hFnz := not_isZero_iter_of_isSplitGenerator hG hF
    let l := Filter.liminf (fun n : ℕ ↦ σ.slicing.botPhase ((iter F n).obj G) (hFnz n) / (n : ℝ))
      atTop
    t * l ≤ σ.massGrowth F t ∧ σ.massGrowth F t ≤ σ.massGrowth F 0 + t * l := by
  intro hFnz l
  obtain ⟨c, hc, hch⟩ := BridgelandPreStability.hasSemistableChargeFloor_iff.mp hfloor
  obtain ⟨A, B, hAB⟩ := σ.phase_div_bounded_of_chargeFloor hG hF hfloor
  have hhi_n : ∀ n, 0 < n → σ.slicing.botPhase ((iter F n).obj G) (hFnz n) / (n : ℝ) ≤ B :=
    fun n hn ↦ (div_le_div_of_nonneg_right (σ.slicing.botPhase_le_topPhase _ _)
      (Nat.cast_nonneg n)).trans (hAB n hn).2
  have hph_lo := real_isBoundedUnder_ge_of_eventually
    (eventually_gt_atTop 0 |>.mono fun n hn ↦ (hAB n hn).1)
  have hph_up := real_isBoundedUnder_le_of_eventually (eventually_gt_atTop 0 |>.mono hhi_n)
  obtain ⟨hmt_up, hmt_lo⟩ := σ.log_weightedMass_div_bounded hG hF hfloor t
  obtain ⟨hm0_up, hm0_lo⟩ := σ.log_weightedMass_div_bounded hG hF hfloor 0
  have htmul_up := real_isBoundedUnder_le_of_eventually (eventually_gt_atTop 0 |>.mono fun n hn ↦
    mul_le_mul_of_nonpos_left (hAB n hn).1 ht)
  have htmul_lo := real_isBoundedUnder_ge_of_eventually (eventually_gt_atTop 0 |>.mono fun n hn ↦
    mul_le_mul_of_nonpos_left (hhi_n n hn) ht)
  have hmg : ∀ s : ℝ, σ.massGrowth F s =
      Filter.limsup (fun n : ℕ ↦ Real.log (σ.weightedMass ((iter F n).obj G) s) / (n : ℝ))
        atTop := fun s ↦ EReal.coe_eq_coe_iff.mp <|
    (σ.massGrowth_coe_eq_massGrowthSup hG hF hfloor s).trans
      (σ.massGrowth_eq_real_limsup hG hF hfloor s).symm
  rw [hmg t, hmg 0, ← real_limsup_const_mul_of_nonpos ht hph_up hph_lo]
  exact real_limsup_sandwich_exp hc hmt_up hmt_lo hm0_up hm0_lo htmul_up htmul_lo fun n _ ↦
    ⟨(σ.weightedMass_pos_iff t).mpr (hFnz n), (σ.weightedMass_pos_iff 0).mpr (hFnz n),
      σ.mul_exp_botPhase_le_weightedMass hch (hFnz n) t, by
        simpa [σ.weightedMass_zero_param] using σ.weightedMass_le_mass_mul_exp_botPhase (hFnz n) ht⟩

variable {k : Type u_k} [Field k] [Linear k D] [IsGradHomFinite k D]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Linear k]

/-- **Fan–Filip upper phase limit**: for any pre-stability condition `σ` with a semistable charge
floor, $\lim_{n \to \infty} \varphi^+_\sigma(F^n G) / n = \tau^+(F)$. -/
theorem tendsto_topPhase_div_upperShiftingNumber (σ : BridgelandPreStability D) {G : D}
    {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G)
    (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    (hfloor : σ.HasSemistableChargeFloor) :
    Tendsto (fun n : ℕ ↦
        σ.slicing.topPhase ((iter F n).obj G) (not_isZero_iter_of_isSplitGenerator hG hF n) /
          (n : ℝ)) atTop (𝓝 (upperShiftingNumber G F)) := by
  let hFnz := not_isZero_iter_of_isSplitGenerator hG hF
  have hG0 : ¬ IsZero G := hFnz 0
  let φ : ℕ → ℝ := fun n ↦ σ.slicing.topPhase ((iter F n).obj G) (hFnz n) / (n : ℝ)
  obtain ⟨A, B, hAB⟩ := σ.phase_div_bounded_of_chargeFloor hG hF hfloor
  have hph_up : Filter.IsBoundedUnder (· ≤ ·) atTop φ :=
    real_isBoundedUnder_le_of_eventually (eventually_gt_atTop 0 |>.mono fun n hn ↦ (hAB n hn).2)
  have hph_lo : Filter.IsBoundedUnder (· ≥ ·) atTop φ :=
    real_isBoundedUnder_ge_of_eventually (eventually_gt_atTop 0 |>.mono fun n hn ↦
      (hAB n hn).1.trans (div_le_div_of_nonneg_right (σ.slicing.botPhase_le_topPhase _ _)
        (Nat.cast_nonneg n)))
  set L : ℝ := Filter.limsup φ atTop
  have hmg_tend : Tendsto (fun t : ℝ ↦ σ.massGrowth F t / t) atTop (𝓝 L) := by
    have hup : Tendsto (fun t : ℝ ↦ σ.massGrowth F 0 / t + L) atTop (𝓝 L) := by
      simpa using ((tendsto_const_nhds (x := σ.massGrowth F 0)).div_atTop tendsto_id).add
        tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h1 := (σ.massGrowth_envelope_limsup_topPhase hG hF hfloor ht.le).1
      rwa [le_div_iff₀' ht]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h2 := (σ.massGrowth_envelope_limsup_topPhase hG hF hfloor ht.le).2
      rw [div_le_iff₀' ht, mul_add, mul_div_cancel₀ _ ht.ne']; exact h2
  have hL_le : L ≤ upperShiftingNumber G F :=
    le_of_tendsto_of_tendsto hmg_tend
      (tendsto_categoricalEntropy_div_atTop_upperShiftingNumber (k := k) hG hbound hF)
      (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦
        div_le_div_of_nonneg_right
          (σ.massGrowth_le_categoricalEntropy (k := k) hG hbound hF hfloor t) ht.le)
  have htau_le : upperShiftingNumber G F ≤ Filter.liminf φ atTop := by
    have hten_lo : Tendsto (fun n : ℕ ↦
        (extTopShift G ((iter F n).obj G) : ℝ) / (n : ℝ) +
          σ.slicing.botPhase G hG0 / (n : ℝ)) atTop (𝓝 (upperShiftingNumber G F)) := by
      simpa using (tendsto_extTopShift_div_upperShiftingNumber (k := k) hG hG hbound hF).add
        ((tendsto_const_nhds (x := σ.slicing.botPhase G hG0)).div_atTop tendsto_natCast_atTop_atTop)
    rw [← hten_lo.liminf_eq]
    refine Filter.liminf_le_liminf ?_
      (real_isBoundedUnder_ge_of_eventually (hten_lo.eventually
        (lt_mem_nhds (by linarith : upperShiftingNumber G F - 1 < upperShiftingNumber G F))
        |>.mono fun _ h ↦ h.le)) hph_up.isCoboundedUnder_ge
    filter_upwards [eventually_gt_atTop 0] with n _
    have hne := (extDistance_pos_of_lowerBound k hbound (hFnz n)).1
    have hineq := σ.extTopShift_le_topPhase_sub_botPhase (k := k) hG0 (hFnz n) hne
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  exact tendsto_of_le_liminf_of_limsup_le htau_le hL_le hph_up hph_lo

/-- **Fan–Filip upper phase displacement limit**:
$\lim_{n \to \infty} (\varphi^+_\sigma(F^n G) - \varphi^+_\sigma(G)) / n = \tau^+(F)$. -/
theorem tendsto_topPhase_sub_div_upperShiftingNumber (σ : BridgelandPreStability D) {G : D}
    {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G)
    (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    (hfloor : σ.HasSemistableChargeFloor) :
    Tendsto (fun n : ℕ ↦
        (σ.slicing.topPhase ((iter F n).obj G) (not_isZero_iter_of_isSplitGenerator hG hF n) -
          σ.slicing.topPhase G (not_isZero_iter_of_isSplitGenerator hG hF 0)) / (n : ℝ))
      atTop (𝓝 (upperShiftingNumber G F)) := by
  have h := (σ.tendsto_topPhase_div_upperShiftingNumber (k := k) hG hbound hF hfloor).sub
    ((tendsto_const_nhds
      (x := σ.slicing.topPhase G (not_isZero_iter_of_isSplitGenerator hG hF 0))).div_atTop
        tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h
  exact h.congr fun n ↦ (sub_div _ _ _).symm

/-- **Linear lower envelope for mass growth (`t ≥ 0`)**:
$t \cdot \tau^+(F) \le h_{\sigma, t}(F)$. -/
theorem mul_upperShiftingNumber_le_massGrowth (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D}
    [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G)
    (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    (hfloor : σ.HasSemistableChargeFloor) {t : ℝ} (ht : 0 ≤ t) :
    t * upperShiftingNumber G F ≤ σ.massGrowth F t := by
  have h := (σ.massGrowth_envelope_limsup_topPhase hG hF hfloor ht).1
  rwa [(σ.tendsto_topPhase_div_upperShiftingNumber (k := k) hG hbound hF hfloor).limsup_eq] at h

/-- **Linear upper envelope for mass growth (`t ≥ 0`)**:
$h_{\sigma, t}(F) \le h_{\sigma, 0}(F) + t \cdot \tau^+(F)$. -/
theorem massGrowth_le_zero_add_mul_upperShiftingNumber (σ : BridgelandPreStability D) {G : D}
    {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G)
    (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    (hfloor : σ.HasSemistableChargeFloor) {t : ℝ} (ht : 0 ≤ t) :
    σ.massGrowth F t ≤ σ.massGrowth F 0 + t * upperShiftingNumber G F := by
  have h := (σ.massGrowth_envelope_limsup_topPhase hG hF hfloor ht).2
  rwa [(σ.tendsto_topPhase_div_upperShiftingNumber (k := k) hG hbound hF hfloor).limsup_eq] at h

/-- **Fan–Filip asymptotic slope of mass growth as `t → +∞`**:
$\lim_{t \to +\infty} h_{\sigma, t}(F) / t = \tau^+(F)$. -/
theorem tendsto_massGrowth_div_atTop_upperShiftingNumber (σ : BridgelandPreStability D) {G : D}
    {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] (hG : IsSplitGenerator G)
    (hbound : HasExtComplexityLowerBound k G) (hF : IsNotVirtuallyZero F)
    (hfloor : σ.HasSemistableChargeFloor) :
    Tendsto (fun t : ℝ ↦ σ.massGrowth F t / t) atTop (𝓝 (upperShiftingNumber G F)) := by
  have hup : Tendsto (fun t : ℝ ↦ σ.massGrowth F 0 / t + upperShiftingNumber G F)
      atTop (𝓝 (upperShiftingNumber G F)) := by
    simpa using ((tendsto_const_nhds (x := σ.massGrowth F 0)).div_atTop tendsto_id).add
      tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [le_div_iff₀' ht]
    exact σ.mul_upperShiftingNumber_le_massGrowth (k := k) hG hbound hF hfloor ht.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [div_le_iff₀' ht, mul_add, mul_div_cancel₀ _ ht.ne']
    exact σ.massGrowth_le_zero_add_mul_upperShiftingNumber (k := k) hG hbound hF hfloor ht.le

/-- **Fan–Filip lower phase limit (with a Serre functor)**: for any pre-stability condition `σ`
with a semistable charge floor on a category admitting a Serre functor `S`,
$\lim_{n \to \infty} \varphi^-_\sigma(F^n G) / n = \tau^-(F)$. -/
theorem tendsto_botPhase_div_lowerShiftingNumber (S : SerreFunctor k D)
    (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) (hfloor : σ.HasSemistableChargeFloor) :
    Tendsto (fun n : ℕ ↦
        σ.slicing.botPhase ((iter F n).obj G) (not_isZero_iter_of_isSplitGenerator hG hF n) /
          (n : ℝ)) atTop (𝓝 (lowerShiftingNumber G F)) := by
  let hFnz := not_isZero_iter_of_isSplitGenerator hG hF
  have hG0 : ¬ IsZero G := hFnz 0
  let φ : ℕ → ℝ := fun n ↦ σ.slicing.botPhase ((iter F n).obj G) (hFnz n) / (n : ℝ)
  obtain ⟨A, B, hAB⟩ := σ.phase_div_bounded_of_chargeFloor hG hF hfloor
  have hph_lo : Filter.IsBoundedUnder (· ≥ ·) atTop φ :=
    real_isBoundedUnder_ge_of_eventually (eventually_gt_atTop 0 |>.mono fun n hn ↦ (hAB n hn).1)
  have hph_up : Filter.IsBoundedUnder (· ≤ ·) atTop φ :=
    real_isBoundedUnder_le_of_eventually (eventually_gt_atTop 0 |>.mono fun n hn ↦
      (div_le_div_of_nonneg_right (σ.slicing.botPhase_le_topPhase _ _) (Nat.cast_nonneg n)).trans
        (hAB n hn).2)
  set l : ℝ := Filter.liminf φ atTop
  have hmg_tend : Tendsto (fun t : ℝ ↦ σ.massGrowth F t / t) atBot (𝓝 l) := by
    have hlo : Tendsto (fun t : ℝ ↦ σ.massGrowth F 0 / t + l) atBot (𝓝 l) := by
      simpa using ((tendsto_const_nhds (x := σ.massGrowth F 0)).div_atBot tendsto_id).add
        tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      have h2 := (σ.massGrowth_envelope_liminf_botPhase hG hF hfloor ht.le).2
      rw [le_div_iff_of_neg' ht, mul_add, mul_div_cancel₀ _ ht.ne]; exact h2
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      have h1 := (σ.massGrowth_envelope_liminf_botPhase hG hF hfloor ht.le).1
      rwa [div_le_iff_of_neg' ht]
  have htau_le : lowerShiftingNumber G F ≤ l :=
    le_of_tendsto_of_tendsto
      (tendsto_categoricalEntropy_div_atBot_lowerShiftingNumber (k := k) hG hbound hF) hmg_tend
      (eventually_lt_atBot (0 : ℝ) |>.mono fun t ht ↦ by
        dsimp only; rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right
          (σ.massGrowth_le_categoricalEntropy (k := k) hG hbound hF hfloor t)
          (inv_nonpos.mpr ht.le))
  have hL_le : Filter.limsup φ atTop ≤ lowerShiftingNumber G F := by
    set hSG : ¬ IsZero (S.functor.obj G) :=
      fun hz ↦ hG0 (IsZero.of_full_of_faithful_of_isZero S.functor G hz)
    have hten_hi : Tendsto (fun n : ℕ ↦
        (extBotShift G ((iter F n).obj G) : ℝ) / (n : ℝ) +
          σ.slicing.topPhase (S.functor.obj G) hSG / (n : ℝ)) atTop
        (𝓝 (lowerShiftingNumber G F)) := by
      simpa using (tendsto_extBotShift_div_lowerShiftingNumber (k := k) hG hG hbound hF).add
        ((tendsto_const_nhds (x := σ.slicing.topPhase (S.functor.obj G) hSG)).div_atTop
          tendsto_natCast_atTop_atTop)
    rw [← hten_hi.limsup_eq]
    refine Filter.limsup_le_limsup ?_ hph_lo.isCoboundedUnder_le
      (real_isBoundedUnder_le_of_eventually (hten_hi.eventually
        (gt_mem_nhds (by linarith : lowerShiftingNumber G F < lowerShiftingNumber G F + 1))
        |>.mono fun _ h ↦ h.le))
    filter_upwards [eventually_gt_atTop 0] with n _
    have hne := (extDistance_pos_of_lowerBound k hbound (hFnz n)).1
    have hineq := σ.botPhase_sub_topPhase_serre_le_extBotShift S hG0 (hFnz n) hne
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  exact tendsto_of_le_liminf_of_limsup_le htau_le hL_le hph_up hph_lo

/-- **Fan–Filip lower phase displacement limit (with a Serre functor)**:
$\lim_{n \to \infty} (\varphi^-_\sigma(F^n G) - \varphi^-_\sigma(G)) / n = \tau^-(F)$. -/
theorem tendsto_botPhase_sub_div_lowerShiftingNumber (S : SerreFunctor k D)
    (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) (hfloor : σ.HasSemistableChargeFloor) :
    Tendsto (fun n : ℕ ↦
        (σ.slicing.botPhase ((iter F n).obj G) (not_isZero_iter_of_isSplitGenerator hG hF n) -
          σ.slicing.botPhase G (not_isZero_iter_of_isSplitGenerator hG hF 0)) / (n : ℝ))
      atTop (𝓝 (lowerShiftingNumber G F)) := by
  have h := (σ.tendsto_botPhase_div_lowerShiftingNumber S hG hbound hF hfloor).sub
    ((tendsto_const_nhds
      (x := σ.slicing.botPhase G (not_isZero_iter_of_isSplitGenerator hG hF 0))).div_atTop
        tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h
  exact h.congr fun n ↦ (sub_div _ _ _).symm

/-- **Linear lower envelope for mass growth (`t ≤ 0`, with a Serre functor)**:
$t \cdot \tau^-(F) \le h_{\sigma, t}(F)$. -/
theorem mul_lowerShiftingNumber_le_massGrowth (S : SerreFunctor k D)
    (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) (hfloor : σ.HasSemistableChargeFloor) {t : ℝ} (ht : t ≤ 0) :
    t * lowerShiftingNumber G F ≤ σ.massGrowth F t := by
  have h := (σ.massGrowth_envelope_liminf_botPhase hG hF hfloor ht).1
  rwa [(σ.tendsto_botPhase_div_lowerShiftingNumber S hG hbound hF hfloor).liminf_eq] at h

/-- **Linear upper envelope for mass growth (`t ≤ 0`, with a Serre functor)**:
$h_{\sigma, t}(F) \le h_{\sigma, 0}(F) + t \cdot \tau^-(F)$. -/
theorem massGrowth_le_zero_add_mul_lowerShiftingNumber (S : SerreFunctor k D)
    (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) (hfloor : σ.HasSemistableChargeFloor) {t : ℝ} (ht : t ≤ 0) :
    σ.massGrowth F t ≤ σ.massGrowth F 0 + t * lowerShiftingNumber G F := by
  have h := (σ.massGrowth_envelope_liminf_botPhase hG hF hfloor ht).2
  rwa [(σ.tendsto_botPhase_div_lowerShiftingNumber S hG hbound hF hfloor).liminf_eq] at h

/-- **Fan–Filip asymptotic slope of mass growth as `t → -∞` (with a Serre functor)**:
$\lim_{t \to -\infty} h_{\sigma, t}(F) / t = \tau^-(F)$. -/
theorem tendsto_massGrowth_div_atBot_lowerShiftingNumber (S : SerreFunctor k D)
    (σ : BridgelandPreStability D) {G : D} {F : D ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hG : IsSplitGenerator G) (hbound : HasExtComplexityLowerBound k G)
    (hF : IsNotVirtuallyZero F) (hfloor : σ.HasSemistableChargeFloor) :
    Tendsto (fun t : ℝ ↦ σ.massGrowth F t / t) atBot (𝓝 (lowerShiftingNumber G F)) := by
  have hlo : Tendsto (fun t : ℝ ↦ σ.massGrowth F 0 / t + lowerShiftingNumber G F)
      atBot (𝓝 (lowerShiftingNumber G F)) := by
    simpa using ((tendsto_const_nhds (x := σ.massGrowth F 0)).div_atBot tendsto_id).add
      tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    rw [le_div_iff_of_neg' ht, mul_add, mul_div_cancel₀ _ ht.ne]
    exact σ.massGrowth_le_zero_add_mul_lowerShiftingNumber S hG hbound hF hfloor ht.le
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    rw [div_le_iff_of_neg' ht]
    exact σ.mul_lowerShiftingNumber_le_massGrowth S hG hbound hF hfloor ht.le

end FanFilipTheorems

/-! ### Exact mass growth of shift functors -/

section ShiftFunctorMassGrowth

variable [IsTriangulated D]

private lemma massGrowthObj_shiftFunctor_of_not_isZero (σ : BridgelandPreStability D) {E : D}
    (hE : ¬ IsZero E) (m : ℤ) (t : ℝ) :
    σ.massGrowthObj E (CategoryTheory.shiftFunctor D m) t = (((m : ℝ) * t : ℝ) : EReal) := by
  classical
  rw [massGrowthObj_def]
  have hmE : 0 < σ.weightedMass E t := (σ.weightedMass_pos_iff t).mpr hE
  have hten : Tendsto (fun n : ℕ ↦
      (m : ℝ) * t + Real.log (σ.weightedMass E t) / (n : ℝ)) atTop (𝓝 ((m : ℝ) * t)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := Real.log (σ.weightedMass E t))).div_atTop
        tendsto_natCast_atTop_atTop)
  have htenE : Tendsto (fun n : ℕ ↦
      if IsZero ((iter (CategoryTheory.shiftFunctor D m) n).obj E) then (⊥ : EReal)
      else ((Real.log (σ.weightedMass ((iter (CategoryTheory.shiftFunctor D m) n).obj E) t) /
        (n : ℝ) : ℝ) : EReal)) atTop (𝓝 (((m : ℝ) * t : ℝ) : EReal)) := by
    refine ((continuous_coe_real_ereal.tendsto ((m : ℝ) * t)).comp hten).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have e : (iter (CategoryTheory.shiftFunctor D m) n).obj E ≅ E⟦(n : ℤ) * m⟧ :=
      (shiftFunctorIterIso D m n).app E
    have hnz : ¬ IsZero ((iter (CategoryTheory.shiftFunctor D m) n).obj E) := fun hz ↦
      hE (((CategoryTheory.shiftFunctor D (-((n : ℤ) * m))).map_isZero (hz.of_iso e.symm)).of_iso
        ((shiftEquiv D ((n : ℤ) * m)).unitIso.app E))
    simp only [hnz, ↓reduceIte, Function.comp_apply, EReal.coe_eq_coe_iff]
    rw [σ.weightedMass_congr e t, σ.weightedMass_shift,
      Real.log_mul (Real.exp_pos _).ne' hmE.ne', Real.log_exp, add_div]
    push_cast
    rw [mul_assoc, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne']
  exact htenE.limsup_eq

/-- On any triangulated category containing a nonzero object `E₀`, the extended-real mass growth
of `shiftFunctor D m` equals `((m : ℝ) * t : EReal)`. -/
theorem massGrowthSup_shiftFunctor (σ : BridgelandPreStability D) {E₀ : D} (hE₀ : ¬ IsZero E₀)
    (m : ℤ) (t : ℝ) :
    σ.massGrowthSup (CategoryTheory.shiftFunctor D m) t = (((m : ℝ) * t : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [massGrowthSup_def]
    refine iSup_le fun E ↦ ?_
    by_cases hE : IsZero E
    · rw [σ.massGrowthObj_zero_obj hE _ t]; exact bot_le
    · rw [σ.massGrowthObj_shiftFunctor_of_not_isZero hE m t]
  · rw [← σ.massGrowthObj_shiftFunctor_of_not_isZero hE₀ m t]
    exact σ.massGrowthObj_le_massGrowthSup E₀ _ t

/-- On any triangulated category containing a nonzero object `E₀`, the real-valued mass growth of
`shiftFunctor D m` equals `(m : ℝ) * t`. -/
theorem massGrowth_shiftFunctor (σ : BridgelandPreStability D) {E₀ : D} (hE₀ : ¬ IsZero E₀)
    (m : ℤ) (t : ℝ) :
    σ.massGrowth (CategoryTheory.shiftFunctor D m) t = (m : ℝ) * t := by
  rw [massGrowth_def, σ.massGrowthSup_shiftFunctor hE₀ m t, EReal.toReal_coe]

end ShiftFunctorMassGrowth

end BridgelandPreStability
end ShiftingNumbersViaStability

/-! ### Concrete `[Nontrivial]` witnesses on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` -/

section BoundedDerivedRatMassGrowthWitness

attribute [local instance] HasDerivedCategory.standard

local instance instEssentiallySmallBoundedDerivedRatIkeda :
    EssentiallySmall.{1} (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :=
  essentiallySmallSelf.{0} _

/-- Extended-real mass growth of `shiftFunctor _ m` on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`
equals `((m : ℝ) * t : EReal)`. -/
theorem massGrowthSup_shiftFunctor_boundedDerivedRat (m : ℤ) (t : ℝ) :
    boundedDerivedRatPreStability.massGrowthSup
        (CategoryTheory.shiftFunctor (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) m) t =
      (((m : ℝ) * t : ℝ) : EReal) :=
  boundedDerivedRatPreStability.massGrowthSup_shiftFunctor
    hasSupportProperty_boundedDerivedRatPreStability.1 m t

/-- Real-valued mass growth of `shiftFunctor _ m` on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`
equals `(m : ℝ) * t`. -/
theorem massGrowth_shiftFunctor_boundedDerivedRat (m : ℤ) (t : ℝ) :
    boundedDerivedRatPreStability.massGrowth
        (CategoryTheory.shiftFunctor (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) m) t =
      (m : ℝ) * t :=
  boundedDerivedRatPreStability.massGrowth_shiftFunctor
    hasSupportProperty_boundedDerivedRatPreStability.1 m t

end BoundedDerivedRatMassGrowthWitness

end CategoryTheory.Triangulated
