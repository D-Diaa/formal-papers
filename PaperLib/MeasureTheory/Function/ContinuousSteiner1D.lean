module

public import PaperLib.MeasureTheory.Function.Equimeasurable
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement

import PaperLib.MeasureTheory.Function.RieszRearrangement1D
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# One-Dimensional Continuous Steiner Symmetrization (Brock Flow)
Brock's continuous Steiner symmetrization on `(ℝ, volume)` (Brock 1995, 2000): `brockOpenFin`,
`brockSet1D`, and `brockFun1D`.
-/
public noncomputable section
open Set Metric Filter Topology
open ENNReal (ofReal ofReal_pos ofReal_ne_top ofReal_lt_top ofReal_add ofReal_sub ofReal_toReal
  toReal_ofReal toReal_nonneg toReal_mono toReal_pos toReal_lt_toReal toReal_le_toReal
  ofReal_le_ofReal ofReal_lt_ofReal_iff_of_nonneg rpow_le_rpow rpow_one edist_eq_max
  continuous_ofReal measurable_ofReal add_ne_top mul_ne_top sub_ne_top ofNat_ne_top one_ne_top
  zero_ne_top cancel_of_ne tendsto_nhds_zero ofReal_zero ofReal_one ofReal_eq_zero ofReal_div_of_pos
  ofReal_lt_iff_lt_toReal ofReal_ofNat add_halves add_thirds half_pos half_lt_self
  rpow_ne_top_of_nonneg rpow_add_of_nonneg sum_lt_top mul_lt_top continuousAt_toReal
  zero_rpow_of_pos top_sub zero_lt_top one_lt_top pow_pos toReal_zero toReal_add
  continuous_rpow_const rpow_lt_top_iff_of_pos top_rpow_of_pos inv_le_inv exists_inv_nat_lt
  lt_iff_exists_rat_btwn coe_lt_coe tendsto_pow_atTop_nhds_zero_of_lt_one add_lt_top)
open List (mem_cons mem_cons_self mem_cons_of_mem pairwise_cons pairwise_singleton map_cons map_nil
  map_congr_left mem_map mem_map_of_mem mem_filter sum_cons sum_nil map_id'' mem_singleton
  mem_append sum_nonneg)
open Real (volume_Ioo exp log exp_pos exp_log log_nonpos log_neg log_div log_exp eNorm_eq_ofReal_abs
  log_inv exp_lt_exp exp_le_exp exp_zero exp_add exp_le_one_iff continuous_exp
  tendsto_exp_neg_atTop_nhds_zero volume_Ico volume_Ioc ball_eq_Ioo toNNReal_pos rpow_zero)
open scoped ENNReal symmDiff
namespace MeasureTheory
open SimpleFunc (eapprox eapprox_lt_top iSup_eapprox_apply tendsto_eapprox mem_range_self)
private lemma mIoo {a b : ℝ} : MeasurableSet (Ioo a b) := measurableSet_Ioo
private lemma mIoi {a : ℝ} : MeasurableSet (Ioi a) := measurableSet_Ioi
local notation "R2" => ℝ × ℝ
local notation "μ₀" => (volume : Measure ℝ)
local notation "E0" => ℝ≥0∞
local macro "mci" : term => `(measurable_const.indicator)
local macro "mcom" : term => `(List.mem_cons_of_mem)
local macro "mcs" : term => `(List.mem_cons_self)
local macro "tz_le" : term => `(tsub_eq_zero_of_le)
local macro "l_cgr" : term => `(lintegral_congr)
local macro "l_rpow" : term => `(TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul)
local macro "v_res" : term => `(volume.restrict)
private def uIoo : List R2 → Set ℝ | [] => ∅ | p :: L => Ioo p.1 p.2 ∪ uIoo L
private lemma isOpen_uIoo (L : List R2) : IsOpen (uIoo L) :=
  L.rec isOpen_empty fun _ _ ih ↦ isOpen_Ioo.union ih
private lemma mSet_uIoo (L : List R2) : MeasurableSet (uIoo L) := (isOpen_uIoo L).measurableSet
private lemma mem_uIoo {L : List R2} {x : ℝ} : x ∈ uIoo L ↔ ∃ p ∈ L, x ∈ Ioo p.1 p.2 := by
  induction L <;> simp [uIoo, *]
private def DisjIoo (L : List R2) : Prop := (∀ p ∈ L, p.1 < p.2) ∧ L.Pairwise (·.2 ≤ ·.1)
private def SDisjIoo (L : List R2) : Prop := (∀ p ∈ L, p.1 < p.2) ∧ L.Pairwise (·.2 < ·.1)
private lemma SDisjIoo.disj {L : List R2} (h : SDisjIoo L) : DisjIoo L := ⟨h.1, h.2.imp le_of_lt⟩
private lemma DisjIoo.tl {p : R2} {L : List R2} (h : DisjIoo (p :: L)) : DisjIoo L := ⟨fun q hq ↦
  h.1 q (mcom _ hq), (pairwise_cons.1 h.2).2⟩
private lemma SDisjIoo.tl {p : R2} {L : List R2} (h : SDisjIoo (p :: L)) : SDisjIoo L := ⟨fun q hq ↦
  h.1 q (mcom _ hq), (pairwise_cons.1 h.2).2⟩
private lemma DisjIoo.disj_hd {p : R2} {L : List R2} (h : DisjIoo (p :: L)) : Disjoint (Ioo p.1 p.2)
  (uIoo L) := Set.disjoint_left.2 fun _ hx1 hx2 ↦ by
    obtain ⟨q, hq, hxq⟩ := mem_uIoo.1 hx2; exact (hx1.2.trans_le (((pairwise_cons.1 h.2).1 q
      hq).trans hxq.1.le)).false
private def sumLen (L : List R2) : ℝ := (L.map fun p ↦ p.2 - p.1).sum
private lemma sumLen_nn {L : List R2} (h : DisjIoo L) : 0 ≤ sumLen L := by
  induction L with
  | nil => simp [sumLen]
  | cons p L ih =>
    have := h.1 p mcs; have := ih h.tl; simp only [sumLen] at *; simp; linarith
private lemma sumLen_pos {L : List R2} (h : DisjIoo L) (hne : L ≠ []) : 0 < sumLen L := by
  cases L with
  | nil => exact absurd rfl hne
  | cons p L =>
    have := h.1 p mcs; have := sumLen_nn h.tl; simp only [sumLen] at *; simp; linarith
private lemma vol_uIoo {L : List R2} (h : DisjIoo L) : μ₀ (uIoo L) = ofReal (sumLen L) := by
  induction L with
  | nil => simp [uIoo, sumLen]
  | cons p L ih =>
    rw [uIoo, measure_union h.disj_hd (mSet_uIoo L), volume_Ioo, ih h.tl, ← ofReal_add (sub_nonneg.2
      (h.1 p mcs).le) (sumLen_nn h.tl)]; simp [sumLen]
private lemma Ioo_ae_union {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) : (Ioo a b : Set ℝ) =ᵐ[μ₀] Ioo a
  m ∪ Ioo m b := (Ioo_ae_eq_Icc.trans (by rw [← Icc_union_Icc_eq_Icc ham hmb])).trans
  (EventuallyEqSet.union Ioo_ae_eq_Icc.symm Ioo_ae_eq_Icc.symm)
private lemma Ioo_ae_u {a b : ℝ} (hab : a < b) {L : List R2} (hL : SDisjIoo L) : Ioo a b ≤ᵐ[μ₀] uIoo
  L ↔ ∃ q ∈ L, q.1 ≤ a ∧ b ≤ q.2 := by
  refine ⟨fun hs ↦ ?_, fun ⟨q, hq, h1, h2⟩ ↦ ae_subset.2 (by
    rw [sdiff_eq_empty.2 ((Ioo_subset_Ioo h1 h2).trans fun _ hx ↦ mem_uIoo.2 ⟨q, hq, hx⟩),
      measure_empty])⟩; have hpos : ∀ {u v : ℝ} {S : Set ℝ}, u < v → Disjoint (Ioo u v) S → Ioo u v
    ⊆ Ioo a b → ¬ (Ioo a b ≤ᵐ[μ₀] S) := fun {u v S} huv hd hsub hle ↦ (ofReal_pos.2 (sub_pos.2
    huv)).ne' <| le_zero_iff.1 (by
      rw [← volume_Ioo]; exact (measure_mono (s := Ioo u v) (t := Ioo a b \ S) fun x hx ↦ ⟨hsub hx,
        Set.disjoint_left.1 hd hx⟩).trans_eq (ae_subset.1 hle))
  induction L with
  | nil => exact (hpos hab (Set.disjoint_empty _) Subset.rfl hs).elim
  | cons q L ih =>
    have hqL : ∀ x ∈ uIoo L, q.2 < x := fun x hx ↦ by
      obtain ⟨r, hr, hxr⟩ := mem_uIoo.1 hx; exact ((pairwise_cons.1 hL.2).1 r hr).trans hxr.1
    rcases le_or_gt q.2 a with hqa | haq
    · obtain ⟨r, hr, h1, h2⟩ := ih hL.tl <| ae_subset.2 <| le_zero_iff.1 <| (measure_mono (s := Ioo
        a b \ uIoo L) (t := Ioo a b \ uIoo (q :: L)) fun x hx ↦ ⟨hx.1, fun hxU : x ∈ Ioo q.1 q.2 ∪
        uIoo L ↦ hx.2 (hxU.resolve_left fun hxq ↦ (hxq.2.trans_le (hqa.trans
        hx.1.1.le)).false)⟩).trans_eq (ae_subset.1 hs); exact ⟨r, mcom _ hr, h1, h2⟩
    · have hqa' : q.1 ≤ a := le_of_not_gt fun ha1 ↦ hpos (lt_min hab ha1) (Set.disjoint_left.2 fun x
        hx (hxU : x ∈ Ioo q.1 q.2 ∪ uIoo L) ↦ hxU.elim (fun hxq ↦ ((min_le_right _ _).trans_lt
        hxq.1).not_gt hx.2) fun hxL ↦ ((min_le_right _ _).trans_lt ((hL.1 q mcs).trans (hqL x
        hxL))).not_gt hx.2) (Ioo_subset_Ioo_right (min_le_left _ _)) hs; refine ⟨q, mcs, hqa',
        le_of_not_gt fun hqb ↦ ?_⟩
      let m := match L with | [] => b | r :: _ => min b r.1
      have hqm : q.2 < m := by
        cases L with
        | nil => exact hqb | cons r L => exact lt_min hqb ((pairwise_cons.1 hL.2).1 r mcs)
      have hmL : ∀ x ∈ uIoo L, m ≤ x := fun x hx ↦ by cases L with | nil => cases hx | cons r L =>
        exact (min_le_right b r.1).trans ((mem_uIoo.1 hx).elim fun w ⟨hw, hxw⟩ ↦ ((mem_cons.1
          hw).elim (fun h : w = r ↦ h ▸ le_rfl) fun hw' ↦ ((hL.tl.1 r mcs).trans ((pairwise_cons.1
          hL.tl.2).1 w hw')).le).trans hxw.1.le)
      exact hpos hqm (Set.disjoint_left.2 fun x hx (hxU : x ∈ Ioo q.1 q.2 ∪ uIoo L) ↦ hxU.elim (fun
        hxq ↦ hxq.2.not_gt hx.1) fun hxL ↦ (hmL x hxL).not_gt hx.2) (Ioo_subset_Ioo haq.le (by
          cases L <;> simp [m])) hs
private lemma Ioo_sub_u {a b : ℝ} (hab : a < b) {L : List R2} (hL : SDisjIoo L) : Ioo a b ⊆ uIoo L ↔
  ∃ q ∈ L, q.1 ≤ a ∧ b ≤ q.2 := ⟨fun hs ↦ (Ioo_ae_u hab hL).1 (ae_subset.2 (by
    rw [sdiff_eq_empty.2 hs, measure_empty])), fun ⟨q, hq, h1, h2⟩ ↦ (Ioo_subset_Ioo h1 h2).trans
  fun _ hx ↦ mem_uIoo.2 ⟨q, hq, hx⟩⟩
private lemma lim0_le {α : Type*} {l : Filter α} {f g : α → E0} (hg : Tendsto g l (𝓝 0)) (hle : ∀ᶠ x
  in l, f x ≤ g x) : Tendsto f l (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
  tendsto_const_nhds hg (.of_forall fun _ ↦ bot_le) hle
private lemma eq0_lim {x : E0} {f : ℕ → E0} (hf : Tendsto f atTop (𝓝 0)) (hle : ∀ n, x ≤ f n) : x =
  0 := le_zero_iff.1 (ge_of_tendsto hf (.of_forall hle))
private lemma uIoo_sub_ae {L₁ L₂ : List R2} (h₂ : SDisjIoo L₂) (hae : uIoo L₁ ≤ᵐ[μ₀] uIoo L₂) : uIoo
  L₁ ⊆ uIoo L₂ := fun x hx ↦ by
    obtain ⟨p, hp, hxp⟩ := mem_uIoo.1 hx; have hpL : Ioo p.1 p.2 ⊆ uIoo L₁ := fun _ hy ↦ mem_uIoo.2
      ⟨p, hp, hy⟩; exact (Ioo_sub_u (hxp.1.trans hxp.2) h₂).2 ((Ioo_ae_u (hxp.1.trans hxp.2) h₂).1
      ((ae_subset.2 (by rw [sdiff_eq_empty.2 hpL, measure_empty])).trans hae)) hxp
private lemma list_eq_ae {L₁ L₂ : List R2} (h₁ : SDisjIoo L₁) (h₂ : SDisjIoo L₂) (hae : uIoo L₁
  =ᵐ[μ₀] uIoo L₂) : L₁ = L₂ := by
  have heq := Subset.antisymm (uIoo_sub_ae h₂ hae.subset) (uIoo_sub_ae h₁ hae.symm.subset); have
    hne : ∀ {p : R2} {M}, SDisjIoo (p :: M) → uIoo (p :: M) ≠ ∅ := fun {p _} hM h0 ↦ notMem_empty
    ((p.1 + p.2) / 2) (by have := hM.1 p mcs; exact h0 ▸ Or.inl ⟨by linarith, by linarith⟩); clear
    hae; induction L₁ generalizing L₂ with
  | nil => cases L₂ with | nil => rfl | cons _ _ => exact (hne h₂ heq.symm).elim
  | cons p L₁ ih => cases L₂ with
  | nil => exact (hne h₁ heq).elim
  | cons q L₂ =>
    have hp := h₁.1 p mcs; have hq := h₂.1 q mcs; obtain ⟨r, hr, hr1, hr2⟩ := (Ioo_sub_u hp h₂).1
      (heq ▸ subset_union_left); obtain ⟨s, hs, hs1, hs2⟩ := (Ioo_sub_u hq h₁).1 (heq.symm ▸
      subset_union_left); have hr_eq : r = q := (mem_cons.1 hr).elim id fun hr' ↦ (by
        linarith [(pairwise_cons.1 h₂.2).1 r hr', (mem_cons.1 hs).elim (fun h : s = p ↦ h ▸ hs1) fun
          hs' ↦ (hp.trans ((pairwise_cons.1 h₁.2).1 s hs')).le.trans hs1] : False).elim; have hs_eq
      : s = p := (mem_cons.1 hs).elim id fun hs' ↦ (by
        linarith [(pairwise_cons.1 h₁.2).1 s hs', hr_eq ▸ hr1] : False).elim; obtain rfl : p = q :=
      Prod.ext (le_antisymm (hs_eq ▸ hs1) (hr_eq ▸ hr1)) (le_antisymm (hr_eq ▸ hr2) (hs_eq ▸ hs2));
      exact congrArg (p :: ·) (ih h₁.tl h₂.tl (ext fun x ↦ ⟨fun hx ↦ (heq ▸ Or.inr hx : x ∈ uIoo (p
      :: L₂)).resolve_left fun hxp ↦ Set.disjoint_left.1 h₁.disj.disj_hd hxp hx, fun hx ↦ (heq.symm
      ▸ Or.inr hx : x ∈ uIoo (p :: L₁)).resolve_left fun hxp ↦ Set.disjoint_left.1 h₂.disj.disj_hd
      hxp hx⟩))
private def insIoo (a b : ℝ) : List R2 → List R2
  | [] => [(a, b)]
  | p :: L =>
    if b < p.1 then (a, b) :: p :: L else if p.2 < a then p :: insIoo a b L else insIoo (min a p.1)
      (max b p.2) L
private lemma insIoo_spec {a b : ℝ} (hab : a < b) {L : List R2} (hL : SDisjIoo L) : SDisjIoo (insIoo
  a b L) ∧ uIoo (insIoo a b L) =ᵐ[μ₀] Ioo a b ∪ uIoo L ∧ (insIoo a b L).length ≤ L.length + 1 ∧ ((∃
  q ∈ L, a ≤ q.2 ∧ q.1 ≤ b) → (insIoo a b L).length ≤ L.length) ∧ ∀ c : ℝ, c < a → (∀ q ∈ L, c <
  q.1) → ∀ r ∈ insIoo a b L, c < r.1 := by
  induction L generalizing a b with
  | nil =>
    exact ⟨⟨by simpa [insIoo] using hab, pairwise_singleton _ _⟩, by
      simp [insIoo, uIoo], by simp [insIoo], by simp, fun _ hc _ ↦ by simpa [insIoo] using hc⟩
  | cons p L ih =>
    simp only [insIoo]; split_ifs with h1 h2
    · exact ⟨⟨fun r hr ↦ (mem_cons.1 hr).elim (· ▸ hab) (hL.1 r), pairwise_cons.2 ⟨fun r hr ↦
        (mem_cons.1 hr).elim (· ▸ h1) fun hr' ↦ h1.trans ((hL.1 p mcs).trans ((pairwise_cons.1
        hL.2).1 r hr')), hL.2⟩⟩, .rfl, le_rfl, fun ⟨q, hq, _, hqb⟩ ↦ absurd (h1.trans_le
        (((mem_cons.1 hq).elim (· ▸ le_rfl) fun hq' ↦ ((hL.1 p mcs).trans ((pairwise_cons.1 hL.2).1
        q hq')).le).trans hqb)) (lt_irrefl b), fun _ hc hM r hr ↦ (mem_cons.1 hr).elim (· ▸ hc) (hM
        r)⟩
    · obtain ⟨hrec, hae, hlen, hov, hgt⟩ := ih hab hL.tl; exact ⟨⟨fun r hr ↦ (mem_cons.1 hr).elim (·
        ▸ hL.1 p mcs) (hrec.1 r), pairwise_cons.2 ⟨hgt p.2 h2 (pairwise_cons.1 hL.2).1, hrec.2⟩⟩,
        (EventuallyEqSet.union .rfl hae).trans (by simp [uIoo, union_left_comm]),
        Nat.add_le_add_right hlen 1, fun ⟨q, hq, haq, hqb⟩ ↦ Nat.add_le_add_right (hov ⟨q,
        (mem_cons.1 hq).resolve_left (fun hpq ↦ (h2.trans_le (hpq ▸ haq)).false), haq, hqb⟩) 1, fun
        c hc hM r hr ↦ (mem_cons.1 hr).elim (· ▸ hM p mcs) (hgt c hc (fun q hq ↦ hM q (mcom _ hq))
        r)⟩
    · obtain ⟨hrec, hae, hlen, -, hgt⟩ := ih ((min_le_left a p.1).trans_lt (hab.trans_le
        (le_max_left b p.2))) hL.tl; refine ⟨hrec, hae.trans ?_, hlen.trans (Nat.le_succ _), fun _ ↦
        hlen, fun c hc hM ↦ hgt c (lt_min hc (hM p mcs)) fun q hq ↦ hM q (mcom _ hq)⟩; simp only
        [uIoo]; rw [← union_assoc]; exact EventuallyEqSet.union ((Ioo_ae_eq_Icc.trans (by
          rw [← Icc_union_Icc' (not_lt.1 h1) (not_lt.1 h2)])).trans (EventuallyEqSet.union
        Ioo_ae_eq_Icc.symm Ioo_ae_eq_Icc.symm)) .rfl
private def mTouch : List R2 → List R2 | [] => [] | p :: L => insIoo p.1 p.2 (mTouch L)
private lemma mTouch_spec {L : List R2} (h : ∀ p ∈ L, p.1 < p.2) : (mTouch L).length ≤ L.length ∧
  SDisjIoo (mTouch L) ∧ uIoo (mTouch L) =ᵐ[μ₀] uIoo L := by
  induction L with
  | nil => simp [mTouch, SDisjIoo]
  | cons p L ih =>
    obtain ⟨hlen, hs, hae⟩ := ih fun q hq ↦ h q (mcom _ hq); obtain ⟨hs', hae', hlen', -, -⟩ :=
      insIoo_spec (h p mcs) hs; exact ⟨hlen'.trans (Nat.add_le_add_right hlen 1), hs', hae'.trans
      (EventuallyEqSet.union .rfl hae)⟩
private def scIoo (α : ℝ) (p : R2) : R2 := (α * ((p.1 + p.2) / 2) - (p.2 - p.1) / 2, α * ((p.1 +
  p.2) / 2) + (p.2 - p.1) / 2)
private lemma scIoo_comp (α β : ℝ) (p : R2) : scIoo α (scIoo β p) = scIoo (α * β) p := by
  ext <;> simp [scIoo] <;> ring
private lemma sumLen_scIoo (α : ℝ) (L : List R2) : sumLen (L.map (scIoo α)) = sumLen L := by
  simp only [sumLen, List.map_map]; congr 1
  exact map_congr_left fun _ _ ↦ by simp only [Function.comp, scIoo]; ring
private def cFac : List R2 → List ℝ
  | [] | [_] => []
  | p :: q :: L => ((p.2 - p.1) + (q.2 - q.1)) / ((q.1 + q.2) - (p.1 + p.2)) :: cFac (q :: L)
private lemma cFac_Ioo {L} (h : SDisjIoo L) {a : ℝ} (ha : a ∈ cFac L) : 0 < a ∧ a < 1 := by
  match L with
  | [] | [_] => cases ha
  | p :: q :: L =>
    rcases mem_cons.1 ha with rfl | ha
    · have := h.1 p mcs; have := h.1 q (mcom _ mcs); have := (pairwise_cons.1 h.2).1 q mcs; exact
        ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    · exact cFac_Ioo h.tl ha
private lemma cFac_sc (L : List R2) (β : ℝ) : cFac (L.map (scIoo β)) = (cFac L).map (· / β) := by
  match L with
  | [] | [_] => simp [cFac]
  | p :: q :: L =>
    have ih := cFac_sc (q :: L) β; simp only [map_cons] at ih; have hl : ∀ u : R2, (scIoo β u).2 -
      (scIoo β u).1 = u.2 - u.1 := fun _ ↦ by simp only [scIoo]; ring
    have hc : ∀ u : R2, (scIoo β u).1 + (scIoo β u).2 = (u.1 + u.2) * β := fun _ ↦ by
      simp only [scIoo]; ring
    simp only [map_cons, cFac, hl, hc, ← sub_mul, div_mul_eq_div_div, ih]
private def maxFac : List ℝ → ℝ | [] => 0 | x :: xs => max x (maxFac xs)
private lemma le_maxFac {L : List ℝ} {x : ℝ} (hx : x ∈ L) : x ≤ maxFac L := by
  induction L with
  | nil => cases hx
  | cons _ _ ih =>
    exact (mem_cons.1 hx).elim (· ▸ le_max_left _ _) fun hx ↦ (ih hx).trans (le_max_right _ _)
private lemma maxFac_mem {L : List ℝ} (hne : L ≠ []) (hpos : ∀ x ∈ L, 0 < x) : maxFac L ∈ L := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a xs ih =>
    simp only [maxFac]; rcases eq_or_ne xs [] with rfl | hxs
    · simp [maxFac, (hpos a mcs).le]
    · rcases le_total a (maxFac xs) with h | h
      · rw [max_eq_right h]; exact mcom _ (ih hxs fun x hx ↦ hpos x (mcom _ hx))
      · rw [max_eq_left h]; exact mcs
private lemma maxFac_div (L : List ℝ) {b} (hb : 0 < b) : maxFac (L.map (· / b)) = maxFac L / b := by
  induction L with
  | nil => simp [maxFac]
  | cons _ _ ih => simp [maxFac, ih, max_div_div_right hb.le]
private lemma scIoo_pw {R : ℝ → ℝ → Prop} [IsTrans ℝ R] (hlt : ∀ {a b c : ℝ}, R a b → b < c → R a c)
  {L : List R2} {α : ℝ} (h : SDisjIoo L) (hstep : ∀ {p q : R2}, p ∈ L → q ∈ L → p.2 < q.1 → ((p.2 -
  p.1) + (q.2 - q.1)) / ((q.1 + q.2) - (p.1 + p.2)) ∈ cFac L → R (scIoo α p).2 (scIoo α q).1) : (∀ r
  ∈ L.map (scIoo α), r.1 < r.2) ∧ (L.map (scIoo α)).Pairwise fun p q ↦ R p.2 q.1 := by
  induction L with
  | nil => exact ⟨by simp, List.Pairwise.nil⟩
  | cons p L ih =>
    have hp : (scIoo α p).1 < (scIoo α p).2 := (by simp only [scIoo]; linarith [h.1 p mcs])
    cases L with
    | nil => exact ⟨fun r hr ↦ mem_singleton.1 hr ▸ hp, pairwise_singleton _ _⟩
    | cons q L =>
      have hpq := hstep mcs (mcom _ mcs) ((pairwise_cons.1 h.2).1 q mcs) mcs; obtain ⟨h1, h2⟩ := ih
        h.tl fun ha hb hab hm ↦ hstep (mcom _ ha) (mcom _ hb) hab (mcom _ hm); exact ⟨fun r hr ↦
        (mem_cons.1 hr).elim (· ▸ hp) (h1 r), pairwise_cons.2 ⟨fun r hr ↦ (mem_cons.1 hr).elim (· ▸
        hpq) fun hr' ↦ Trans.trans (hlt hpq (h1 _ mcs)) ((pairwise_cons.1 h2).1 r hr'), h2⟩⟩
private lemma scIoo_spec {L : List R2} (h : SDisjIoo L) {α : ℝ} (hα : ∀ s ∈ cFac L, s ≤ α) : DisjIoo
  (L.map (scIoo α)) ∧ ((∀ s ∈ cFac L, s < α) → SDisjIoo (L.map (scIoo α))) ∧ (α ∈ cFac L → (mTouch
  (L.map (scIoo α))).length < L.length) := by
  have hdisj : DisjIoo (L.map (scIoo α)) := scIoo_pw (R := (· ≤ ·)) (fun h1 h2 ↦ (h1.trans_lt
    h2).le) h fun ha hb hab hm ↦ by
      have := (div_le_iff₀ (by linarith [h.1 _ ha, h.1 _ hb])).1 (hα _ hm); simp only [scIoo];
      linarith
  refine ⟨hdisj, fun hst ↦ scIoo_pw (R := (· < ·)) (α := α) lt_trans h (fun ha hb hab hm ↦ by
    have := (div_lt_iff₀ (by linarith [h.1 _ ha, h.1 _ hb])).1 (hst _ hm); simp only [scIoo];
    linarith), fun hm ↦ ?_⟩
  cases L with
  | nil => cases hm
  | cons p L =>
    cases L with
    | nil => cases hm
    | cons q L =>
      have hp := hdisj.1 _ mcs; have hmt := mTouch_spec hdisj.tl.1; simp only [map_cons, mTouch];
        rcases mem_cons.1 hm with hαeq | hm
      · have hq := hdisj.1 _ (mcom _ mcs); have heq : (scIoo α p).2 = (scIoo α q).1 := (by
          have hden : (q.1 + q.2) - (p.1 + p.2) ≠ 0 := (by
            linarith [h.1 p mcs, h.1 q (mcom _ mcs), (pairwise_cons.1 h.2).1 q mcs]); rw [hαeq];
          simp only [scIoo]; field_simp [hden]; ring); obtain ⟨r, hr, hr1, hr2⟩ := (Ioo_sub_u hq
          hmt.2.1).1 (subset_union_left.trans (uIoo_sub_ae hmt.2.1 hmt.2.2.symm.subset)); exact
          ((insIoo_spec hp hmt.2.1).2.2.2.1 ⟨r, hr, by linarith, by linarith⟩).trans_lt
          (hmt.1.trans_lt (by simp))
      · exact (insIoo_spec hp hmt.2.1).2.2.1.trans_lt (Nat.add_lt_add_right ((scIoo_spec h.tl fun s
          hs ↦ hα s (by simp [cFac, hs])).2.2 hm) 1)
/-- A subset `U : Set ℝ` is a finite union of bounded open intervals (up to a Lebesgue null set). -/
def IsFinUnionIoo (U : Set ℝ) : Prop := ∃ L : List (ℝ × ℝ), (∀ p ∈ L, p.1 < p.2) ∧ L.Pairwise (·.2 <
  ·.1) ∧ (⋃ p ∈ L, Ioo p.1 p.2) =ᵐ[volume] U
local notation "FinU" => IsFinUnionIoo
/-- Equivalence characterization of `MeasureTheory.IsFinUnionIoo`. -/
@[grind =] theorem isFinUnionIoo_iff {U : Set ℝ} : IsFinUnionIoo U ↔ ∃ L : List (ℝ × ℝ), (∀ p ∈ L,
  p.1 < p.2) ∧ L.Pairwise (·.2 < ·.1) ∧ (⋃ p ∈ L, Ioo p.1 p.2) =ᵐ[volume] U := Iff.rfl
private lemma finIoo_iff {U : Set ℝ} : FinU U ↔ ∃ L : List R2, SDisjIoo L ∧ uIoo L =ᵐ[μ₀] U := by
  have heq : ∀ L : List R2, uIoo L = ⋃ p ∈ L, Ioo p.1 p.2 := fun L ↦ by
    induction L with | nil => simp [uIoo] | cons _ _ ih => simp [uIoo, ih]
  simp only [isFinUnionIoo_iff, SDisjIoo, heq, and_assoc]
/-- The empty set satisfies `IsFinUnionIoo`. -/
@[simp] theorem isFinUnionIoo_empty : IsFinUnionIoo ∅ := finIoo_iff.2 ⟨[], ⟨by
  simp, List.Pairwise.nil⟩, by simp [uIoo]⟩
/-- Every bounded open interval `Ioo a b` satisfies `IsFinUnionIoo`. -/
theorem isFinUnionIoo_Ioo (a b : ℝ) : IsFinUnionIoo (Ioo a b) := by
  rcases lt_or_ge a b with hab | hba
  · exact finIoo_iff.2 ⟨[(a, b)], ⟨by simpa using hab, pairwise_singleton _ _⟩, by simp [uIoo]⟩
  · rw [Ioo_eq_empty_of_le hba]; exact isFinUnionIoo_empty
/-- `IsFinUnionIoo` is invariant under Lebesgue almost-everywhere equality. -/
theorem IsFinUnionIoo.congr_ae {U V : Set ℝ} (hU : IsFinUnionIoo U) (h : U =ᵐ[volume] V) :
  IsFinUnionIoo V := let ⟨L, hL, hLU⟩ := finIoo_iff.1 hU; finIoo_iff.2 ⟨L, hL, hLU.trans h⟩
/-- `IsFinUnionIoo` is closed under finite unions. -/
theorem IsFinUnionIoo.union {U V : Set ℝ} (hU : IsFinUnionIoo U) (hV : IsFinUnionIoo V) :
  IsFinUnionIoo (U ∪ V) := by
  obtain ⟨L₁, hL₁, h₁⟩ := finIoo_iff.1 hU; obtain ⟨L₂, hL₂, h₂⟩ := finIoo_iff.1 hV; have happ : ∀ M
    : List R2, uIoo (M ++ L₂) = uIoo M ∪ uIoo L₂ := fun M ↦ by
    induction M with | nil => simp [uIoo] | cons _ _ ih => simp [uIoo, ih, union_assoc]
  have hm := mTouch_spec (L := L₁ ++ L₂) fun p hp ↦ (mem_append.1 hp).elim (hL₁.1 p) (hL₂.1 p);
    exact finIoo_iff.2 ⟨_, hm.2.1, hm.2.2.trans (happ L₁ ▸ EventuallyEqSet.union h₁ h₂)⟩
/-- Every `IsFinUnionIoo` set is null-measurable for Lebesgue measure. -/
theorem IsFinUnionIoo.nullMeasurableSet {U : Set ℝ} (hU : IsFinUnionIoo U) : NullMeasurableSet U
  volume := let ⟨L, _, hLU⟩ := finIoo_iff.1 hU; (mSet_uIoo L).nullMeasurableSet.congr hLU
/-- Every `IsFinUnionIoo` set has finite Lebesgue measure. -/
theorem IsFinUnionIoo.volume_lt_top {U : Set ℝ} (hU : IsFinUnionIoo U) : volume U < ∞ :=
  let ⟨_, hL, hLU⟩ := finIoo_iff.1 hU; measure_congr hLU ▸ vol_uIoo hL.disj ▸ ofReal_lt_top
private def mTime (L) := let α := maxFac (cFac L); if 0 < α ∧ α < 1 then ofReal (-log α) else ∞
private lemma mTime_le_one {L : List R2} (hlen : L.length ≤ 1) : mTime L = ∞ := by
  have hcf : cFac L = [] := by match L with | [] | [_] => rfl | _ :: _ :: _ => simp at hlen
  simp [mTime, hcf, maxFac]
private lemma mTime_ge_two {L : List R2} (h : SDisjIoo L) (hlen : 2 ≤ L.length) : 0 < maxFac (cFac
  L) ∧ maxFac (cFac L) < 1 ∧ maxFac (cFac L) ∈ cFac L ∧ mTime L = ofReal (-log (maxFac (cFac L))) ∧
  0 < mTime L ∧ mTime L < ∞ := by
  have hne : cFac L ≠ [] := by match L with | [] | [_] => simp at hlen | _ :: _ :: _ => simp [cFac]
  have hmem := maxFac_mem hne fun x hx ↦ (cFac_Ioo h hx).1; have hI := cFac_Ioo h hmem; exact ⟨hI.1,
    hI.2, hmem, by
      simp [mTime, hI.1, hI.2], by
        simp [mTime, hI.1, hI.2, neg_pos.2 (log_neg hI.1 hI.2)], by simp [mTime, hI.1, hI.2]⟩
private def bList (t : E0) (L : List R2) : List R2 := if t = ∞ then if L = [] then [] else
  [(-(sumLen L / 2), sumLen L / 2)] else let α := maxFac (cFac L); if 0 < α ∧ α < 1 ∧ exp
  (-t.toReal) ≤ α then if _ : (mTouch (L.map (scIoo α))).length < L.length then bList (t - ofReal
  (-log α)) (mTouch (L.map (scIoo α))) else L else L.map (scIoo (exp (-t.toReal)))
termination_by L.length
private lemma bList_top (L : List R2) : bList ∞ L = if L = [] then [] else [(-(sumLen L / 2), sumLen
  L / 2)] := by rw [bList.eq_def]; simp
private lemma bList_nil (t : E0) : bList t [] = [] := by
  rw [bList.eq_def]; by_cases ht : t = ∞ <;> simp [ht, cFac, maxFac]
private lemma exp_mTime {L : List R2} (h0 : 0 < maxFac (cFac L)) (h1 : maxFac (cFac L) < 1) : exp
  (-(mTime L).toReal) = maxFac (cFac L) := by
    rw [mTime, ite_eq_left ⟨h0, h1⟩, toReal_ofReal (by linarith [log_nonpos h0.le h1.le]), neg_neg,
      exp_log h0]
private lemma bList_lt {t : E0} {L : List R2} (ht : t < mTime L) : bList t L = L.map (scIoo (exp
  (-t.toReal))) := by
    have ht_ne : t ≠ ∞ := ne_top_of_lt ht; rw [bList.eq_def]; simp only [ht_ne, ↓reduceIte]; rw
      [ite_eq_right fun hc ↦ (exp_mTime hc.1 hc.2.1 ▸ exp_lt_exp.2 (neg_lt_neg ((toReal_lt_toReal
      ht_ne (by simp [mTime, hc.1, hc.2.1])).2 ht))).not_ge hc.2.2]
private lemma len_ge2 {t : E0} {L : List R2} (ht : t ≠ ∞) (hm : mTime L ≤ t) : 2 ≤ L.length := by
  by_contra hc; push Not at hc; rw [mTime_le_one (by omega)] at hm; exact ht (top_le_iff.1 hm)
private lemma bList_ge {t : E0} {L : List R2} (h : SDisjIoo L) (ht_ne : t ≠ ∞) (hmt : mTime L ≤ t) :
  bList t L = bList (t - mTime L) (mTouch (L.map (scIoo (maxFac (cFac L))))) := by
    obtain ⟨hα0, hα1, hmem, hmt_eq, _, hmt_lt⟩ := mTime_ge_two h (len_ge2 ht_ne hmt); have hexp :
      exp (-t.toReal) ≤ maxFac (cFac L) := exp_mTime hα0 hα1 ▸ exp_le_exp.2 (neg_le_neg
      ((toReal_le_toReal hmt_lt.ne ht_ne).2 hmt)); rw [bList.eq_def]; simp only [ht_ne, ↓reduceIte,
      hα0, hα1, hexp, and_self, (scIoo_spec h fun _ hs ↦ le_maxFac hs).2.2 hmem, ↓reduceDIte,
      hmt_eq]
private lemma bList_spec (t : E0) {L : List R2} (h : SDisjIoo L) : SDisjIoo (bList t L) ∧ sumLen
  (bList t L) = sumLen L ∧ (bList t L = [] ↔ L = []) := by
  induction hn : L.length using Nat.strong_induction_on generalizing L t with
  | ind n ih =>
    rcases eq_or_ne t ∞ with rfl | ht_ne
    · rw [bList_top]; split_ifs with hnil
      · subst hnil; simp [SDisjIoo, sumLen]
      · exact ⟨⟨by simpa using by linarith [sumLen_pos h.disj hnil], pairwise_singleton _ _⟩, by
          simp [sumLen], by simp [hnil]⟩
    · rcases lt_or_ge t (mTime L) with hlt | hle
      · rw [bList_lt hlt]; have hst : ∀ s ∈ cFac L, s < exp (-t.toReal) := fun s hs ↦ by
          obtain ⟨hα0, hα1, _, _, _, hmt_lt⟩ := mTime_ge_two h (by
            match L with | [] | [_] => cases hs | _ :: _ :: _ => simp)
          exact (le_maxFac hs).trans_lt (exp_mTime hα0 hα1 ▸ exp_lt_exp.2 (neg_lt_neg
            ((toReal_lt_toReal ht_ne hmt_lt.ne).2 hlt)))
        exact ⟨(scIoo_spec h fun s hs ↦ (hst s hs).le).2.1 hst, sumLen_scIoo _ _, by simp⟩
      · rw [bList_ge h ht_ne hle]; have hlen := len_ge2 ht_ne hle; obtain ⟨_, _, hmem, _, _, _⟩ :=
          mTime_ge_two h hlen; have hs := scIoo_spec h fun _ h' ↦ le_maxFac h'; have hm :=
          mTouch_spec hs.1.1; obtain ⟨hS', hsum', hnil'⟩ := ih _ (hn ▸ hs.2.2 hmem) (t - mTime L)
          hm.2.1 rfl; have hLne : L ≠ [] := fun h0 ↦ by simp [h0] at hlen
        have h1 := hm.2.2.measure_eq; rw [vol_uIoo hm.2.1.disj, vol_uIoo hs.1, sumLen_scIoo] at h1
        have hsum_step : sumLen (mTouch (L.map (scIoo (maxFac (cFac L))))) = sumLen L := by
          simpa [toReal_ofReal (sumLen_nn hm.2.1.disj), toReal_ofReal (sumLen_nn h.disj)] using
            congrArg ENNReal.toReal h1
        have hL'ne : mTouch (L.map (scIoo (maxFac (cFac L)))) ≠ [] := fun h0 ↦ by
          have := sumLen_pos h.disj hLne; rw [← hsum_step, h0, sumLen] at this; simp at this
        exact ⟨hS', hsum'.trans hsum_step, by simp [hnil', hLne, hL'ne]⟩
private lemma mTime_pos {L : List R2} (h : SDisjIoo L) : 0 < mTime L := by
  by_cases hlen : 2 ≤ L.length
  · exact (mTime_ge_two h hlen).2.2.2.2.1
  · rw [mTime_le_one (by omega)]; exact ENNReal.zero_lt_top
private lemma bList_zero {L : List R2} (h : SDisjIoo L) : bList 0 L = L := by
  rw [bList_lt (mTime_pos h), toReal_zero, neg_zero, exp_zero]; exact List.map_id'' (fun _ ↦ by
    ext <;> simp [scIoo] <;> ring) L
private lemma bList_add (s t) {L} (h : SDisjIoo L) : bList s (bList t L) = bList (s + t) L := by
  rcases eq_or_ne s ∞ with rfl | hs_ne
  · obtain ⟨_, hsum, hnil⟩ := bList_spec t h; rw [top_add, bList_top, bList_top, hsum]; simp [hnil]
  rcases eq_or_ne t ∞ with rfl | ht_ne
  · rw [add_top, bList_top]; split_ifs with hnil
    · exact bList_nil s
    · rw [bList_lt (by rw [mTime_le_one (by simp)]; exact hs_ne.lt_top)]; simp only [map_cons,
        map_nil, scIoo]; congr 1; ext <;> ring
  · induction hn : L.length using Nat.strong_induction_on generalizing L s t with
    | ind n ih =>
      have hst_ne := add_ne_top.2 ⟨hs_ne, ht_ne⟩; rcases le_or_gt (mTime L) t with hle | lt
      · obtain ⟨_, _, hmem, _, _, hmt_lt⟩ := mTime_ge_two h (len_ge2 ht_ne hle); have hs1 :=
          scIoo_spec h fun _ h' ↦ le_maxFac h'; have hm := mTouch_spec hs1.1.1; rw [bList_ge h ht_ne
          hle, bList_ge h hst_ne (hle.trans le_add_self), ih _ (hn ▸ hs1.2.2 hmem) s (t - mTime L)
          hm.2.1 hs_ne (sub_ne_top ht_ne) rfl, ← AddLECancellable.add_tsub_assoc_of_le (cancel_of_ne
          hmt_lt.ne) hle s]
      · rw [bList_lt lt]; set β := exp (-t.toReal); have hβ0 : 0 < β := exp_pos _; have hLb :
          SDisjIoo (L.map (scIoo β)) := (by have := (bList_spec t h).1; rwa [bList_lt lt] at this);
          have hmt_b : mTime (L.map (scIoo β)) = mTime L - t := by
          by_cases hlen : 2 ≤ L.length
          · obtain ⟨hα0, _, _, hmt_eq, _, _⟩ := mTime_ge_two h hlen; obtain ⟨_, _, _, hmt_b_eq, _,
              _⟩ := mTime_ge_two hLb (by simpa using hlen); rw [hmt_b_eq, cFac_sc L β, maxFac_div _
              hβ0, log_div hα0.ne' hβ0.ne', log_exp, show -(log (maxFac (cFac L)) - -t.toReal) =
              -log (maxFac (cFac L)) - t.toReal by
                ring, hmt_eq, ofReal_sub _ toReal_nonneg, ofReal_toReal ht_ne]
          · rw [mTime_le_one (by simp; omega), mTime_le_one (by omega), ENNReal.top_sub ht_ne]
        rcases lt_or_ge s (mTime L - t) with hs_lt | hs_le
        · rw [bList_lt (hmt_b ▸ hs_lt), bList_lt ((AddLECancellable.lt_tsub_iff_right (cancel_of_ne
            ht_ne)).1 hs_lt), List.map_map]; exact map_congr_left fun _ _ ↦ by
              simp only [Function.comp, scIoo_comp, toReal_add hs_ne ht_ne, neg_add, exp_add, β]
        · have hst_le : mTime L ≤ s + t := (by
            have := add_le_add_left hs_le t; rwa [tsub_add_cancel_of_le lt.le] at this); have hmt_lt
            := (mTime_ge_two h (len_ge2 hst_ne hst_le)).2.2.2.2.2; rw [bList_ge hLb hs_ne (hmt_b ▸
            hs_le), bList_ge h hst_ne hst_le, hmt_b, cFac_sc L β, maxFac_div _ hβ0, List.map_map,
            show List.map (scIoo (maxFac (cFac L) / β) ∘ scIoo β) L = List.map (scIoo (maxFac (cFac
            L))) L from map_congr_left fun _ _ ↦ by
              simp only [Function.comp, scIoo_comp, div_mul_cancel₀ _ hβ0.ne'], show s - (mTime L -
                t) = s + t - mTime L by
                  rw [← ofReal_toReal hs_ne, ← ofReal_toReal ht_ne, ← ofReal_toReal hmt_lt.ne, ←
                    ofReal_add toReal_nonneg toReal_nonneg, ← ofReal_sub _ toReal_nonneg, ←
                    ofReal_sub _ toReal_nonneg, ← ofReal_sub _ (sub_nonneg.2 ((toReal_le_toReal
                    ht_ne hmt_lt.ne).2 lt.le))]; congr 1; ring]
private lemma bList_ind2 (P : List R2 → List R2 → Prop) (hscale : ∀ {L₁ L₂ : List R2} {α : ℝ},
  SDisjIoo L₁ → SDisjIoo L₂ → 0 ≤ α → α ≤ 1 → DisjIoo (L₁.map (scIoo α)) → DisjIoo (L₂.map (scIoo
  α)) → P L₁ L₂ → P (mTouch (L₁.map (scIoo α))) (mTouch (L₂.map (scIoo α)))) {L₁ L₂ : List R2} (h₁ :
  SDisjIoo L₁) (h₂ : SDisjIoo L₂) (hP : P L₁ L₂) {t : E0} (ht_ne : t ≠ ∞) : P (bList t L₁) (bList t
  L₂) := by
  induction hn : L₁.length + L₂.length using Nat.strong_induction_on generalizing L₁ L₂ t with
  | ind n ih =>
    have hstep {M} {τ : E0} (hM : SDisjIoo M) (hτ_ne : τ ≠ ∞) (hτM : τ ≤ mTime M) : bList τ M =
      mTouch (M.map (scIoo (exp (-τ.toReal)))) ∧ DisjIoo (M.map (scIoo (exp (-τ.toReal)))) ∧ (bList
      τ M).length ≤ M.length ∧ (τ = mTime M → (bList τ M).length < M.length) := by
      rcases lt_or_eq_of_le hτM with hltM | rfl
      · have hS := (bList_spec τ hM).1; rw [bList_lt hltM] at hS ⊢; have hm := mTouch_spec hS.1;
          exact ⟨(list_eq_ae hm.2.1 hS hm.2.2).symm, hS.disj, by simp, fun h ↦ absurd h hltM.ne⟩
      · obtain ⟨hα0, hα1, hmem, _, _, _⟩ := mTime_ge_two hM (len_ge2 hτ_ne le_rfl); have hsM :=
          scIoo_spec hM fun _ h' ↦ le_maxFac h'; have hmM := mTouch_spec hsM.1.1; rw [exp_mTime hα0
          hα1, bList_ge hM hτ_ne le_rfl, tsub_self, bList_zero hmM.2.1]; exact ⟨rfl, hsM.1,
          hmM.1.trans (by simp), fun _ ↦ hsM.2.2 hmem⟩
    rcases lt_or_ge t (min (mTime L₁) (mTime L₂)) with hlt | hle
    · obtain ⟨heq1, hd1, _, _⟩ := hstep h₁ ht_ne (hlt.le.trans (min_le_left _ _)); obtain ⟨heq2,
        hd2, _, _⟩ := hstep h₂ ht_ne (hlt.le.trans (min_le_right _ _)); rw [heq1, heq2]; exact
        hscale h₁ h₂ (exp_pos _).le (exp_le_one_iff.2 (neg_nonpos.2 toReal_nonneg)) hd1 hd2 hP
    · set τ := min (mTime L₁) (mTime L₂); have hτ_ne : τ ≠ ∞ := ne_top_of_le_ne_top ht_ne hle;
        obtain ⟨heq1, hd1, hle1, hlt1⟩ := hstep h₁ hτ_ne (min_le_left _ _); obtain ⟨heq2, hd2, hle2,
        hlt2⟩ := hstep h₂ hτ_ne (min_le_right _ _); have hP' : P (bList τ L₁) (bList τ L₂) := (by
          rw [heq1, heq2]; exact hscale h₁ h₂ (exp_pos _).le (exp_le_one_iff.2 (neg_nonpos.2
            toReal_nonneg)) hd1 hd2 hP); have hlen_lt : (bList τ L₁).length + (bList τ L₂).length <
        n := (by
          rcases min_choice (mTime L₁) (mTime L₂) with h | h <;> [have := hlt1 h; have := hlt2 h]
            <;> omega); rw [show t = (t - τ) + τ from (tsub_add_cancel_of_le hle).symm, ← bList_add
        (t - τ) τ h₁, ← bList_add (t - τ) τ h₂]; exact ih _ hlen_lt (bList_spec τ h₁).1 (bList_spec
        τ h₂).1 hP' (sub_ne_top ht_ne) rfl
/-- **Brock's continuous Steiner symmetrization on finite unions of bounded open intervals.** -/
def brockOpenFin (t : ℝ≥0∞) (U : Set ℝ) : Set ℝ := by
  classical exact if h : FinU U then uIoo (bList t (finIoo_iff.1 h).choose) else ∅
local notation "bOF" => brockOpenFin
private lemma openFin_eq (t : E0) {U : Set ℝ} {L : List R2} (hL : SDisjIoo L) (hae : uIoo L =ᵐ[μ₀]
  U) : bOF t U = uIoo (bList t L) := by
  classical have hU : FinU U := finIoo_iff.2 ⟨L, hL, hae⟩
  have hch := (finIoo_iff.1 hU).choose_spec; rw [brockOpenFin, dite_eq_left hU, list_eq_ae hch.1 hL
    (hch.2.trans hae.symm)]
/-- `brockOpenFin t U` depends only on the Lebesgue a.e. equivalence class of `U`. -/
theorem brockOpenFin_congr_ae (t : ℝ≥0∞) {U V : Set ℝ} (hU : IsFinUnionIoo U) (h : U =ᵐ[volume] V) :
  brockOpenFin t U = brockOpenFin t V := by
    obtain ⟨L, hL, hLU⟩ := finIoo_iff.1 hU; rw [openFin_eq t hL hLU, openFin_eq t hL (hLU.trans h)]
/-- `brockOpenFin t U` is always an open subset of `ℝ`. -/
theorem isOpen_brockOpenFin (t : ℝ≥0∞) (U : Set ℝ) : IsOpen (brockOpenFin t U) := by
  classical by_cases h : FinU U
  · obtain ⟨L, hL, hLU⟩ := finIoo_iff.1 h; rw [openFin_eq t hL hLU]; exact isOpen_uIoo _
  · rw [brockOpenFin, dite_eq_right h]; exact isOpen_empty
/-- `brockOpenFin t U` is always Borel measurable. -/
@[measurability] theorem measurableSet_brockOpenFin (t : ℝ≥0∞) (U : Set ℝ) : MeasurableSet
  (brockOpenFin t U) := (isOpen_brockOpenFin t U).measurableSet
private lemma mbo (t : E0) (U : Set ℝ) : MeasurableSet (bOF t U) := measurableSet_brockOpenFin t U
/-- `brockOpenFin t U` is always a finite union of bounded open intervals. -/
theorem isFinUnionIoo_brockOpenFin (t : ℝ≥0∞) (U : Set ℝ) : IsFinUnionIoo (brockOpenFin t U) := by
  classical by_cases h : FinU U
  · obtain ⟨L, hL, hLU⟩ := finIoo_iff.1 h; rw [openFin_eq t hL hLU]; exact finIoo_iff.2 ⟨_,
      (bList_spec t hL).1, .rfl⟩
  · rw [brockOpenFin, dite_eq_right h]; exact isFinUnionIoo_empty
/-- The Brock flow preserves the empty set. -/
@[simp] theorem brockOpenFin_empty (t : ℝ≥0∞) : brockOpenFin t ∅ = ∅ := by
  rw [openFin_eq t (L := []) ⟨by simp, List.Pairwise.nil⟩ (by simp [uIoo]), bList_nil, uIoo]
/-- At `t = 0`, `brockOpenFin 0 U` agrees with `U` almost everywhere. -/
theorem brockOpenFin_zero {U : Set ℝ} (hU : IsFinUnionIoo U) : brockOpenFin 0 U =ᵐ[volume] U := by
  obtain ⟨L, hL, hLU⟩ := finIoo_iff.1 hU; rw [openFin_eq 0 hL hLU, bList_zero hL]; exact hLU
/-- At `t = ∞`, `brockOpenFin ⊤ U` is the centered open interval of the same Lebesgue measure. -/
theorem brockOpenFin_top {U : Set ℝ} (hU : IsFinUnionIoo U) : brockOpenFin ∞ U = Ioo (-volume.real U
  / 2) (volume.real U / 2) := by
  obtain ⟨L, hL, hLU⟩ := finIoo_iff.1 hU; have hvol : volume.real U = sumLen L := (by
    rw [Measure.real, ← measure_congr hLU, vol_uIoo hL.disj, toReal_ofReal (sumLen_nn hL.disj)]); rw
    [openFin_eq ∞ hL hLU, bList_top, hvol]; split_ifs with hnil
  · subst hnil; simp [uIoo, sumLen]
  · simp only [uIoo, union_empty, neg_div]
local notation "bOF_top" => brockOpenFin_top
/-- **Measure preservation** of `brockOpenFin`. -/
@[simp] theorem volume_brockOpenFin (t : ℝ≥0∞) {U : Set ℝ} (hU : IsFinUnionIoo U) : volume
  (brockOpenFin t U) = volume U := by
    obtain ⟨L, hL, hLU⟩ := finIoo_iff.1 hU; obtain ⟨hS, hsum, _⟩ := bList_spec t hL; rw [openFin_eq
      t hL hLU, vol_uIoo hS.disj, hsum, ← vol_uIoo hL.disj, measure_congr hLU]
local notation "v_bOF" => volume_brockOpenFin
/-- **Semigroup property** of `brockOpenFin`. -/
theorem brockOpenFin_add (s t : ℝ≥0∞) {U : Set ℝ} (hU : IsFinUnionIoo U) : brockOpenFin s
  (brockOpenFin t U) = brockOpenFin (s + t) U := by
    obtain ⟨L, hL, hLU⟩ := finIoo_iff.1 hU; rw [openFin_eq t hL hLU, openFin_eq s (bList_spec t
      hL).1 .rfl, bList_add s t hL, openFin_eq (s + t) hL hLU]
/-- **Inclusion monotonicity** of `brockOpenFin`. -/
theorem brockOpenFin_mono (t : ℝ≥0∞) {U V : Set ℝ} (hU : IsFinUnionIoo U) (hV : IsFinUnionIoo V)
  (hUV : U ⊆ V) : brockOpenFin t U ⊆ brockOpenFin t V := by
  rcases eq_or_ne t ∞ with rfl | ht_ne
  · rw [bOF_top hU, bOF_top hV]; have := toReal_mono hV.volume_lt_top.ne (measure_mono hUV); exact
      Ioo_subset_Ioo (by dsimp [Measure.real]; linarith) (by dsimp [Measure.real]; linarith)
  obtain ⟨L₁, hL₁, h₁⟩ := finIoo_iff.1 hU; obtain ⟨L₂, hL₂, h₂⟩ := finIoo_iff.1 hV; rw [openFin_eq t
    hL₁ h₁, openFin_eq t hL₂ h₂]; have hinit : uIoo L₁ ⊆ uIoo L₂ := uIoo_sub_ae hL₂ <|
    h₁.subset.trans ((ae_subset.2 (by rw [sdiff_eq_empty.2 hUV, measure_empty])).trans
    h₂.symm.subset); refine bList_ind2 (fun A B ↦ uIoo A ⊆ uIoo B) ?_ hL₁ hL₂ hinit ht_ne; intro M₁
    M₂ α _ hM₂ hα0 hα1 hMd₁ hMd₂ hsub; have hm₁ := mTouch_spec hMd₁.1; have hm₂ := mTouch_spec
    hMd₂.1; refine uIoo_sub_ae hm₂.2.1 (hm₁.2.2.subset.trans <| (ae_subset.2 (by
      rw [sdiff_eq_empty.2, measure_empty]; intro x hx; obtain ⟨p', hp', hxp'⟩ := mem_uIoo.1 hx;
      obtain ⟨p, hp, rfl⟩ := mem_map.1 hp'; have hp_lt : p.1 < p.2 := (by
        simp only [scIoo, mem_Ioo] at hxp'; linarith); obtain ⟨q, hq, hq1, hq2⟩ := (Ioo_sub_u hp_lt
        hM₂).1 fun y hy ↦ hsub (mem_uIoo.2 ⟨p, hp, hy⟩); exact mem_uIoo.2 ⟨scIoo α q, mem_map_of_mem
        hq, by simp only [scIoo, mem_Ioo] at hxp' ⊢; constructor <;> nlinarith⟩)).trans
    hm₂.2.2.symm.subset)
/-- **One-sided `L¹`-nonexpansivity** of `brockOpenFin`. -/
theorem volume_sdiff_brockOpenFin_le (t : ℝ≥0∞) {U V : Set ℝ} (hU : IsFinUnionIoo U) (hV :
  IsFinUnionIoo V) : volume (brockOpenFin t U \ brockOpenFin t V) ≤ volume (U \ V) := by
    have hUV := hU.union hV; refine (measure_mono (sdiff_subset_sdiff_left (brockOpenFin_mono t hU
      hUV subset_union_left))).trans_eq ?_; rw [measure_sdiff (brockOpenFin_mono t hV hUV
      subset_union_right) (mbo t V).nullMeasurableSet (by
        rw [v_bOF t hV]; exact hV.volume_lt_top.ne), v_bOF t hUV, v_bOF t hV, ← measure_sdiff
      subset_union_right hV.nullMeasurableSet hV.volume_lt_top.ne, union_sdiff_right]
/-- **`L¹`-nonexpansivity** of `brockOpenFin`. -/
theorem volume_symmDiff_brockOpenFin_le (t : ℝ≥0∞) {U V : Set ℝ} (hU : IsFinUnionIoo U) (hV :
  IsFinUnionIoo V) : volume (brockOpenFin t U ∆ brockOpenFin t V) ≤ volume (U ∆ V) := by
    rw [symmDiff_def, measure_union disjoint_sdiff_sdiff ((mbo t V).diff (mbo t U)), symmDiff_def,
      measure_union₀ (hV.nullMeasurableSet.diff hU.nullMeasurableSet)
      disjoint_sdiff_sdiff.aedisjoint]; exact add_le_add (volume_sdiff_brockOpenFin_le t hU hV)
      (volume_sdiff_brockOpenFin_le t hV hU)
local notation "vsym_bOF" => volume_symmDiff_brockOpenFin_le
private lemma vol_sd_sh (a b d : ℝ) : μ₀ (Ioo (a + d) (b + d) ∆ Ioo a b) ≤ ofReal (2 * |d|) := by
  have hsub : ∀ u v c : ℝ, μ₀ (Ioo (u + c) (v + c) \ Ioo u v) ≤ ofReal |c| := fun u v c ↦ by
    rcases le_total 0 c with hc | hc
    · refine (measure_mono (t := Ico v (v + c)) fun x hx ↦ ?_).trans (by
        rw [volume_Ico, add_sub_cancel_left, abs_of_nonneg hc]); simp only [Set.mem_sdiff, mem_Ioo,
        not_and_or, not_lt] at hx; exact ⟨hx.2.resolve_left (not_le.2 (by linarith [hx.1.1])),
        hx.1.2⟩
    · refine (measure_mono (t := Ioc (u + c) u) fun x hx ↦ ?_).trans (by
        rw [volume_Ioc, sub_add_cancel_left, abs_of_nonpos hc]); simp only [Set.mem_sdiff, mem_Ioo,
        not_and_or, not_lt] at hx; exact ⟨hx.1.1, hx.2.resolve_right (not_le.2 (by
          linarith [hx.1.2]))⟩
  rw [symmDiff_def]; exact (measure_union_le _ _).trans ((add_le_add (hsub a b d) (by
    simpa [add_neg_cancel_right, abs_neg] using hsub (a + d) (b + d) (-d))).trans <| by
      rw [← ofReal_add (abs_nonneg _) (abs_nonneg _), two_mul])
private lemma vol_sd_sc (L : List R2) (α β : ℝ) : μ₀ (uIoo (L.map (scIoo α)) ∆ uIoo (L.map (scIoo
  β))) ≤ ofReal (|α - β| * (L.map fun p ↦ |p.1 + p.2|).sum) := by
  induction L with
  | nil => simp [uIoo]
  | cons p L ih =>
    simp only [map_cons, uIoo, sum_cons, mul_add]; have htri : (Ioo (scIoo α p).1 (scIoo α p).2 ∪
      uIoo (L.map (scIoo α))) ∆ (Ioo (scIoo β p).1 (scIoo β p).2 ∪ uIoo (L.map (scIoo β))) ⊆ (Ioo
      (scIoo α p).1 (scIoo α p).2 ∆ Ioo (scIoo β p).1 (scIoo β p).2) ∪ (uIoo (L.map (scIoo α)) ∆
      uIoo (L.map (scIoo β))) := fun _ hx ↦ by
        simp only [mem_symmDiff, mem_union, not_or] at hx ⊢; tauto
    have h1 := vol_sd_sh (scIoo β p).1 (scIoo β p).2 ((α - β) * ((p.1 + p.2) / 2)); rw [show Ioo
      ((scIoo β p).1 + (α - β) * ((p.1 + p.2) / 2)) ((scIoo β p).2 + (α - β) * ((p.1 + p.2) / 2)) =
      Ioo (scIoo α p).1 (scIoo α p).2 by
        congr 1 <;> simp only [scIoo] <;> ring, show 2 * |(α - β) * ((p.1 + p.2) / 2)| = |α - β| *
          |p.1 + p.2| by rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring] at h1;
      exact ((measure_mono htri).trans (measure_union_le _ _)).trans <| (add_le_add h1 ih).trans_eq
      (ofReal_add (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (sum_nonneg
      fun _ hx ↦ by obtain ⟨_, _, rfl⟩ := mem_map.1 hx; exact abs_nonneg _))).symm
/-- **`L¹`-continuity in time** of `brockOpenFin` on the entire extended half-line `[0, ∞]`. -/
theorem tendsto_volume_symmDiff_brockOpenFin (t₀ : ℝ≥0∞) {U : Set ℝ} (hU : IsFinUnionIoo U) :
  Tendsto (fun t ↦ volume (brockOpenFin t U ∆ brockOpenFin t₀ U)) (𝓝 t₀) (𝓝 0) := by
  obtain ⟨L, hL, hLU⟩ := finIoo_iff.1 hU; rcases eq_or_ne t₀ ∞ with rfl | ht₀_ne
  · have hfin : ∀ M, SDisjIoo M → ∃ T : E0, T ≠ ∞ ∧ (bList T M).length ≤ 1 := fun M hM ↦ by
      induction hn : M.length using Nat.strong_induction_on generalizing M with | ind n ih =>
        by_cases hlen : M.length ≤ 1
        · exact ⟨0, zero_ne_top, by rwa [bList_zero hM]⟩
        · obtain ⟨_, _, hmem, _, _, hmt_lt⟩ := mTime_ge_two hM (by omega); have hs := scIoo_spec hM
            fun _ h' ↦ le_maxFac h'; have hm := mTouch_spec hs.1.1; obtain ⟨T', hT'_ne, hT'_len⟩ :=
            ih _ (hn ▸ hs.2.2 hmem) _ hm.2.1 rfl; exact ⟨T' + mTime M, add_ne_top.2 ⟨hT'_ne,
            hmt_lt.ne⟩, by
              rwa [← bList_add T' (mTime M) hM, bList_ge hM hmt_lt.ne le_rfl, tsub_self, bList_zero
                hm.2.1]⟩
    obtain ⟨T, hT_ne, hT_len⟩ := hfin L hL; set M := bList T L; have htop_M : bList ∞ L = M.map
      (scIoo 0) := by
      rw [show bList ∞ L = bList ∞ M by rw [bList_add ∞ T hL, top_add], bList_top]; rcases M with
        _ | ⟨p, _ | _⟩ <;> [simp; skip; simp at hT_len]
      simp only [reduceCtorEq, ↓reduceIte, map_cons, map_nil, sumLen, sum_cons, sum_nil, add_zero,
        scIoo]; congr 1; ext <;> ring
    set C : ℝ := (M.map fun p ↦ |p.1 + p.2|).sum; have h1 : Tendsto (fun x : ℝ ↦ ofReal (|exp (-x) -
      0| * C)) atTop (𝓝 0) := (by
        simpa [Function.comp_def] using (continuous_ofReal.tendsto 0).comp (by
          simpa using tendsto_exp_neg_atTop_nhds_zero.mul_const C)); rw [tendsto_nhds_zero]; intro ε
      (hε : 0 < ε); obtain ⟨R, hR⟩ := eventually_atTop.1 (h1.eventually (Iio_mem_nhds hε));
      filter_upwards [Ioi_mem_nhds (add_lt_top.2 ⟨ofReal_lt_top, hT_ne.lt_top⟩ : ofReal (max 0 R) +
      T < ∞)] with t ht; rcases eq_or_ne t ∞ with rfl | htop
    · simp
    · rw [openFin_eq t hL hLU, openFin_eq ∞ hL hLU, show bList t L = bList (t - T) M by
        rw [bList_add (t - T) T hL, tsub_add_cancel_of_le (le_add_self.trans ht.le)], bList_lt (by
          rw [mTime_le_one hT_len]; exact (sub_ne_top htop).lt_top), htop_M]; refine ((vol_sd_sc M _
        0).trans_lt (hR _ ((le_max_right 0 R).trans ?_))).le; simpa only [toReal_ofReal (le_max_left
        0 R)] using (toReal_lt_toReal ofReal_ne_top (sub_ne_top htop)).2
        ((AddLECancellable.lt_tsub_iff_right (cancel_of_ne hT_ne)).2 ht) |>.le
  · set C := (L.map fun p ↦ |p.1 + p.2|).sum; have hL1 : uIoo L = uIoo (L.map (scIoo 1)) := congrArg
      uIoo (List.map_id'' (fun _ ↦ by ext <;> simp [scIoo] <;> ring) L).symm; have h2 : Tendsto (fun
      δ : E0 ↦ |exp (-δ.toReal) - 1| * C) (𝓝 0) (𝓝 0) := (by
        simpa using (((continuous_exp.comp continuous_neg).continuousAt.tendsto.comp (by
          simpa using (ENNReal.continuousAt_toReal zero_ne_top).tendsto : Tendsto ENNReal.toReal (𝓝
            0) (𝓝 0))).sub_const 1).abs.mul_const C); have h0_cont : Tendsto (fun δ : E0 ↦ μ₀ (uIoo
      (bList δ L) ∆ uIoo L)) (𝓝 0) (𝓝 0) := lim0_le (by
        simpa only [Function.comp_def, ofReal_zero] using (continuous_ofReal.tendsto 0).comp h2) <|
      by
        filter_upwards [Iio_mem_nhds (mTime_pos hL)] with δ hδ; rw [bList_lt hδ, hL1]; exact
          vol_sd_sc L _ 1
    have hdist : Tendsto (fun t : E0 ↦ max (t - t₀) (t₀ - t)) (𝓝 t₀) (𝓝 0) := by
      rw [tendsto_nhds_zero]; intro ε hε; rcases eq_or_ne t₀ 0 with rfl | ht₀_pos
      · filter_upwards [Iio_mem_nhds hε] with t ht; simpa using ht.le
      · filter_upwards [Ioo_mem_nhds (ENNReal.sub_lt_self ht₀_ne ht₀_pos hε.ne')
          (ENNReal.lt_add_right ht₀_ne hε.ne')] with t ⟨h1, h2⟩; exact max_le (tsub_le_iff_left.2
          h2.le) (tsub_le_iff_left.2 ((tsub_le_iff_left.1 h1.le).trans_eq (add_comm _ _)))
    refine lim0_le (h0_cont.comp hdist) (.of_forall fun t ↦ ?_); have hbound : ∀ {a b : E0}, a ≤ b →
      μ₀ (bOF b U ∆ bOF a U) ≤ μ₀ (uIoo (bList (b - a) L) ∆ uIoo L) := fun {a b} hab ↦ by
        rw [show bOF b U = bOF a (bOF (b - a) U) by
          rw [brockOpenFin_add a (b - a) hU, add_tsub_cancel_of_le hab]]; exact (vsym_bOF a
          (isFinUnionIoo_brockOpenFin _ _) hU).trans_eq <| by
          rw [openFin_eq (b - a) hL hLU]; exact measure_congr (EventuallyEqSet.symmDiff .rfl
            hLU.symm)
    rcases le_total t₀ t with hle | hle
    · simpa [tz_le hle, max_eq_left zero_le] using hbound hle
    · rw [symmDiff_comm]; simpa [tz_le hle, max_eq_right zero_le] using hbound hle
private lemma ex_sDisj {A : Set ℝ} (hA : NullMeasurableSet A μ₀) (hAfin : μ₀ A ≠ ∞) {ε : E0} (hε : 0
  < ε) : ∃ L : List R2, SDisjIoo L ∧ μ₀ (A ∆ uIoo L) < ε := by
  obtain ⟨A₀, -, hA₀m, hA₀eq⟩ := hA.exists_measurable_subset_ae_eq; have hε2 : ε / 2 ≠ 0 :=
    (ENNReal.half_pos hε.ne').ne'; obtain ⟨K, hKA, hKco, hKcl, hAK⟩ :=
    hA₀m.exists_isCompact_isClosed_sdiff_lt (by rwa [measure_congr hA₀eq]) hε2; obtain ⟨U, hKU, hUo,
    hUK⟩ := hKco.exists_isOpen_lt_add (μ := μ₀) hε2; have hcov : ∀ x : ℝ, ∃ r > (0 : ℝ), x ∈ K → Ioo
    (x - r) (x + r) ⊆ U := fun x ↦ by
    by_cases hx : x ∈ K
    · obtain ⟨r, hr, hb⟩ := isOpen_iff.1 hUo x (hKU hx); exact ⟨r, hr, fun _ ↦ ball_eq_Ioo x r ▸ hb⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hx⟩
  choose r hr_pos hr_sub using hcov
  obtain ⟨t, ht_mem, ht_cov⟩ := hKco.elim_nhds_subcover (fun x ↦ Ioo (x - r x) (x + r x)) fun x _ ↦
    Ioo_mem_nhds (sub_lt_self x (hr_pos x)) (lt_add_of_pos_right x (hr_pos x)); have ht_fin : FinU
    (⋃ x ∈ t, Ioo (x - r x) (x + r x)) := by
    classical refine Finset.induction_on t (by simp) fun _ _ _ ih ↦ ?_
    simpa only [Finset.set_biUnion_insert] using (isFinUnionIoo_Ioo _ _).union ih
  obtain ⟨L, hLs, hLae⟩ := finIoo_iff.1 ht_fin; refine ⟨L, hLs, ?_⟩; rw [measure_congr
    (EventuallyEqSet.symmDiff hA₀eq.symm hLae), symmDiff_def]; exact (measure_union_le _ _).trans_lt
    ((ENNReal.add_lt_add ((measure_mono (sdiff_subset_sdiff_right ht_cov)).trans_lt hAK)
    ((measure_mono (sdiff_subset_sdiff (iUnion₂_subset fun x hx ↦ hr_sub x (ht_mem x hx))
    hKA)).trans_lt (measure_sdiff_lt_of_lt_add hKcl.nullMeasurableSet hKU hKco.measure_lt_top.ne
    hUK))).trans_eq (ENNReal.add_halves ε))
private lemma halfPow_pos (n : ℕ) : (0 : E0) < (2⁻¹ : E0) ^ n := ENNReal.pow_pos (ENNReal.inv_pos.2
  ofNat_ne_top) n
/-- **Brock's continuous Steiner symmetrization on finite-measure subsets of `ℝ`.** -/
def brockSet1D (t : ℝ≥0∞) (A : Set ℝ) : Set ℝ := by
  classical exact if h : NullMeasurableSet A μ₀ ∧ μ₀ A ≠ ∞ then ⋂ N : ℕ, ⋃ n ≥ N, bOF t (uIoo
    (ex_sDisj h.1 h.2 (halfPow_pos n)).choose) else ∅
local notation "bS" => brockSet1D
/-- `brockSet1D t A` is always Borel measurable. -/
@[measurability] theorem measurableSet_brockSet1D (t : ℝ≥0∞) (A : Set ℝ) : MeasurableSet (brockSet1D
  t A) := by
  classical by_cases h : NullMeasurableSet A μ₀ ∧ μ₀ A ≠ ∞
  · rw [brockSet1D, dite_eq_left h]; exact .iInter fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦ mbo _ _
  · rw [brockSet1D, dite_eq_right h]; exact .empty
private lemma mbs (t : E0) (A : Set ℝ) : MeasurableSet (bS t A) := measurableSet_brockSet1D t A
private lemma bSet_apx {A : Set ℝ} (hA : NullMeasurableSet A μ₀) (hAfin : μ₀ A ≠ ∞) : ∃ V : ℕ → Set
  ℝ, (∀ n, FinU (V n)) ∧ (∀ n, MeasurableSet (V n)) ∧ Tendsto (fun n ↦ μ₀ (A ∆ V n)) atTop (𝓝 0) ∧ ∀
  t, Tendsto (fun n ↦ μ₀ (bS t A ∆ bOF t (V n))) atTop (𝓝 0) := by
  classical
  let V : ℕ → Set ℝ := fun n ↦ uIoo (ex_sDisj hA hAfin (halfPow_pos n)).choose; have hV : ∀ n, FinU
    (V n) ∧ μ₀ (A ∆ V n) < (2⁻¹ : E0) ^ n := fun n ↦ let hs := (ex_sDisj hA hAfin (halfPow_pos
    n)).choose_spec; ⟨finIoo_iff.2 ⟨_, hs.1, .rfl⟩, hs.2⟩; have hpow : Tendsto (fun n : ℕ ↦ (2⁻¹ :
    E0) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num); refine ⟨V, fun n ↦
    (hV n).1, fun _ ↦ mSet_uIoo _, lim0_le hpow (.of_forall fun n ↦ (hV n).2.le), fun t ↦ ?_⟩; let B
    : ℕ → Set ℝ := fun n ↦ bOF t (V n); have hB_c : ∀ n, μ₀ (B n ∆ B (n + 1)) ≤ 2 * (2⁻¹ : E0) ^ n
    := fun n ↦ by
      refine (vsym_bOF t (hV n).1 (hV (n + 1)).1).trans <| (measure_symmDiff_le (μ := μ₀) (V n) A (V
        (n + 1))).trans ?_; rw [symmDiff_comm (V n) A, two_mul]; exact add_le_add (hV n).2.le ((hV
        (n + 1)).2.le.trans (pow_le_pow_of_le_one zero_le (by norm_num) (Nat.le_succ n)))
  refine lim0_le (g := fun N ↦ 4 * (2⁻¹ : E0) ^ N) (by
    simpa using ENNReal.Tendsto.const_mul hpow (Or.inr (by simp))) (.of_forall fun N ↦ ?_); have
    hBeq : bS t A = ⋂ M : ℕ, ⋃ m ≥ M, B m := by rw [brockSet1D, dite_eq_left ⟨hA, hAfin⟩]
  have hinc : bS t A ∆ B N ⊆ ⋃ k : ℕ, B (N + k) ∆ B (N + k + 1) := fun x hx ↦ by
    rw [mem_symmDiff] at hx; by_contra hn; simp only [mem_iUnion, mem_symmDiff, not_exists] at hn;
      have hconst : ∀ k : ℕ, x ∈ B (N + k) ↔ x ∈ B N := fun k ↦ by
      induction k with | zero => simp | succ k ih => have := hn k; rw [← Nat.add_assoc] at *; tauto
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · rw [hBeq, mem_iInter] at hx1; obtain ⟨m, hm⟩ := mem_iUnion.1 (hx1 N); obtain ⟨hNm, hxm⟩ :=
        mem_iUnion.1 hm; exact hx2 ((hconst (m - N)).1 (by rwa [Nat.add_sub_cancel' hNm]))
    · exact hx2 (hBeq ▸ mem_iInter.2 fun M ↦ mem_iUnion.2 ⟨N + M, mem_iUnion.2 ⟨le_add_self, (hconst
        M).2 hx1⟩⟩)
  refine (measure_mono hinc).trans ((measure_iUnion_le _).trans ((tsum_le_tsum fun k ↦ hB_c (N +
    k)).trans_eq ?_)); simp_rw [pow_add, ← mul_assoc, ENNReal.tsum_mul_left]; simp; ring_nf
/-- On `IsFinUnionIoo` sets, `brockSet1D t U` agrees a.e. with `brockOpenFin t U`. -/
theorem brockSet1D_eq_brockOpenFin_ae (t : ℝ≥0∞) {U : Set ℝ} (hU : IsFinUnionIoo U) : brockSet1D t U
  =ᵐ[volume] brockOpenFin t U := by
    obtain ⟨V, hV, -, hUV, hBV⟩ := bSet_apx hU.nullMeasurableSet hU.volume_lt_top.ne; refine
      measure_symmDiff_eq_zero_iff.1 (eq0_lim (by simpa using (hBV t).add hUV) fun n ↦
      (measure_symmDiff_le (μ := μ₀) _ (bOF t (V n)) _).trans (add_le_add le_rfl ?_)); rw
      [symmDiff_comm (bOF t (V n))]; exact vsym_bOF t hU (hV n)
local notation "bS_bOF" => brockSet1D_eq_brockOpenFin_ae
private lemma bSet_empty (t : E0) : bS t ∅ =ᵐ[μ₀] (∅ : Set ℝ) := by
  simpa only [brockOpenFin_empty] using bS_bOF t isFinUnionIoo_empty
private lemma vol_lim_sd {S : Set ℝ} {V : ℕ → Set ℝ} (hSfin : μ₀ S ≠ ∞) (ht : Tendsto (fun n ↦ μ₀ (S
  ∆ V n)) atTop (𝓝 0)) : Tendsto (fun n ↦ μ₀ (V n)) atTop (𝓝 (μ₀ S)) := by
    have hvs : ∀ {S₁ S₂ : Set ℝ}, μ₀ S₁ ≤ μ₀ S₂ + μ₀ (S₁ ∆ S₂) := fun {S₁ S₂} ↦ (measure_mono fun x
      hx ↦ by by_cases h : x ∈ S₂ <;> [exact Or.inl h; exact Or.inr (Or.inl ⟨hx, h⟩)]).trans
      (measure_union_le _ _); exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
        simpa using ENNReal.Tendsto.sub tendsto_const_nhds ht (Or.inl hSfin)) (by
          simpa using tendsto_const_nhds.add ht) (.of_forall fun _ ↦ tsub_le_iff_left.2 (by
            rw [add_comm]; exact hvs)) (.of_forall fun _ ↦ by rw [symmDiff_comm]; exact hvs)
/-- **Measure preservation** of `brockSet1D`. -/
@[simp] theorem volume_brockSet1D (t : ℝ≥0∞) {A : Set ℝ} (hA : NullMeasurableSet A volume) (hAfin :
  volume A ≠ ∞) : volume (brockSet1D t A) = volume A := by
  obtain ⟨U, hU, -, hAU, hB⟩ := bSet_apx hA hAfin; obtain ⟨m, hm⟩ := ((hB t).eventually
    (Iio_mem_nhds zero_lt_one)).exists; have hBfin : μ₀ (bS t A) ≠ ∞ := ne_top_of_le_ne_top
    (add_ne_top.2 ⟨by
      rw [v_bOF t (hU m)]; exact (hU m).volume_lt_top.ne, (hm.trans one_lt_top).ne⟩) <|
    (measure_mono fun x hx ↦ by
      by_cases h : x ∈ bOF t (U m) <;> [exact .inl h; exact .inr (.inl ⟨hx, h⟩)]).trans
    (measure_union_le _ _)
  have hlim2 := vol_lim_sd hBfin (hB t); simp_rw [v_bOF t (hU _)] at hlim2
  exact tendsto_nhds_unique hlim2 (vol_lim_sd hAfin hAU)
/-- At `t = 0`, `brockSet1D 0 A` agrees with `A` almost everywhere. -/
theorem brockSet1D_zero {A : Set ℝ} (hA : NullMeasurableSet A volume) (hAfin : volume A ≠ ∞) :
  brockSet1D 0 A =ᵐ[volume] A := by
    obtain ⟨U, hU, -, hAU, hB⟩ := bSet_apx hA hAfin; refine measure_symmDiff_eq_zero_iff.1 (eq0_lim
      (by simpa using (hB 0).add hAU) fun n ↦ ?_); have h2 := measure_symmDiff_le (μ := μ₀) (bOF 0
      (U n)) (U n) A; rw [measure_symmDiff_eq_zero_iff.2 (brockOpenFin_zero (hU n)), zero_add,
      symmDiff_comm (U n) A] at h2; exact (measure_symmDiff_le (μ := μ₀) _ (bOF 0 (U n)) _).trans
      (add_le_add le_rfl h2)
/-- At `t = ∞`, `brockSet1D ∞ A` agrees a.e. with the centered open interval of equal measure. -/
theorem brockSet1D_top {A : Set ℝ} (hA : NullMeasurableSet A volume) (hAfin : volume A ≠ ∞) :
  brockSet1D ∞ A =ᵐ[volume] Ioo (-volume.real A / 2) (volume.real A / 2) := by
  obtain ⟨U, hU, -, hAU, hB⟩ := bSet_apx hA hAfin; have hlim_vol := (continuousAt_toReal
    hAfin).tendsto.comp (vol_lim_sd hAfin hAU); have htri : ∀ a b : ℝ, μ₀ (Ioo (-a / 2) (a / 2) ∆
    Ioo (-b / 2) (b / 2)) ≤ ofReal |a - b| := fun a b ↦ by
    wlog h : a ≤ b generalizing a b
    · rw [symmDiff_comm, abs_sub_comm]; exact this b a (le_of_not_ge h)
    have hsub : Ioo (-a / 2) (a / 2) ⊆ Ioo (-b / 2) (b / 2) := fun _ hx ↦ ⟨by
      linarith [hx.1], by linarith [hx.2]⟩; rw [symmDiff_def, sdiff_eq_empty.2 hsub, empty_union,
      measure_sdiff hsub mIoo.nullMeasurableSet (by rw [volume_Ioo]; exact ofReal_ne_top),
      volume_Ioo, volume_Ioo, show b / 2 - -b / 2 = b by
        ring, show a / 2 - -a / 2 = a by ring, abs_of_nonpos (sub_nonpos.2 h), neg_sub]; rcases
      le_or_gt 0 a with ha | ha
    · rw [← ofReal_sub _ ha]
    · rw [ofReal_eq_zero.2 ha.le, tsub_zero]; exact ofReal_le_ofReal (by linarith)
  have hg : Tendsto (fun n ↦ ofReal |volume.real (U n) - volume.real A|) atTop (𝓝 0) := (by
    simpa only [Function.comp_def, Measure.real, sub_self, abs_zero, ofReal_zero] using
      (continuous_ofReal.tendsto 0).comp (by
        simpa only [Function.comp_def, Measure.real, sub_self, abs_zero] using (hlim_vol.sub_const
          (μ₀ A).toReal).abs)); have hIoo := lim0_le (f := fun n ↦ μ₀ (bOF ∞ (U n) ∆ Ioo
    (-volume.real A / 2) (volume.real A / 2))) hg (.of_forall fun n ↦ by
      rw [bOF_top (hU n)]; exact htri _ _); exact measure_symmDiff_eq_zero_iff.1 (eq0_lim (by
        simpa using (hB ∞).add hIoo) fun n ↦ measure_symmDiff_le (μ := μ₀) _ (bOF ∞ (U n)) _)
/-- **One-sided `L¹`-nonexpansivity** of `brockSet1D`. -/
theorem volume_sdiff_brockSet1D_le (t : ℝ≥0∞) {A B : Set ℝ} (hA : NullMeasurableSet A volume) (hAfin
  : volume A ≠ ∞) (hB : NullMeasurableSet B volume) (hBfin : volume B ≠ ∞) : volume (brockSet1D t A
  \ brockSet1D t B) ≤ volume (A \ B) := by
  obtain ⟨U, hU, -, hAU, hBA⟩ := bSet_apx hA hAfin; obtain ⟨V, hV, -, hBV, hBB⟩ := bSet_apx hB
    hBfin; have hsub : ∀ {P Q P' Q' : Set ℝ}, μ₀ (P \ Q) ≤ μ₀ (P ∆ P') + μ₀ (P' \ Q') + μ₀ (Q' ∆ Q)
    := fun {P Q P' Q'} ↦ (measure_mono (s := P \ Q) (t := (P ∆ P') ∪ (P' \ Q') ∪ (Q' ∆ Q)) fun x
    ⟨hxP, hxQ⟩ ↦ by
      by_cases hP' : x ∈ P'
      · by_cases hQ : x ∈ Q' <;> [exact .inr (.inl ⟨hQ, hxQ⟩); exact .inl (.inr ⟨hP', hQ⟩)]
      · exact Or.inl (Or.inl (Or.inl ⟨hxP, hP'⟩))).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  have hlim : Tendsto (fun n ↦ μ₀ (bS t A ∆ bOF t (U n)) + (μ₀ (A ∆ U n) + μ₀ (A \ B) + μ₀ (B ∆ V
    n)) + μ₀ (bS t B ∆ bOF t (V n))) atTop (𝓝 (μ₀ (A \ B))) := (by
      simpa using ((hBA t).add ((hAU.add tendsto_const_nhds).add hBV)).add (hBB t)); refine
    ge_of_tendsto hlim (.of_forall fun n ↦ hsub.trans (add_le_add (add_le_add le_rfl
    ((volume_sdiff_brockOpenFin_le t (hU n) (hV n)).trans ?_)) (le_of_eq (congrArg (μ₀ : Set ℝ → E0)
    (symmDiff_comm _ _))))); rw [symmDiff_comm A (U n)]; exact hsub
/-- **Two-sided `L¹`-nonexpansivity** of `brockSet1D`. -/
theorem volume_symmDiff_brockSet1D_le (t : ℝ≥0∞) {A B : Set ℝ} (hA : NullMeasurableSet A volume)
  (hAfin : volume A ≠ ∞) (hB : NullMeasurableSet B volume) (hBfin : volume B ≠ ∞) : volume
  (brockSet1D t A ∆ brockSet1D t B) ≤ volume (A ∆ B) := by
    rw [symmDiff_def, measure_union disjoint_sdiff_sdiff ((mbs t B).diff (mbs t A)), symmDiff_def,
      measure_union₀ (hB.diff hA) disjoint_sdiff_sdiff.aedisjoint]; exact add_le_add
      (volume_sdiff_brockSet1D_le t hA hAfin hB hBfin) (volume_sdiff_brockSet1D_le t hB hBfin hA
      hAfin)
local notation "vsd_bS" => volume_sdiff_brockSet1D_le
local notation "vsym_bS" => volume_symmDiff_brockSet1D_le
/-- **Almost-everywhere inclusion monotonicity** of `brockSet1D`. -/
theorem brockSet1D_mono_ae (t : ℝ≥0∞) {A B : Set ℝ} (hA : NullMeasurableSet A volume) (hAfin :
  volume A ≠ ∞) (hB : NullMeasurableSet B volume) (hBfin : volume B ≠ ∞) (hAB : A ≤ᵐ[volume] B) :
  brockSet1D t A ≤ᵐ[volume] brockSet1D t B := ae_subset.2 (le_zero_iff.1 ((vsd_bS t hA hAfin hB
  hBfin).trans_eq (ae_subset.1 hAB)))
/-- **`brockSet1D` respects a.e. equality** of sets. -/
theorem brockSet1D_congr_ae (t : ℝ≥0∞) {A B : Set ℝ} (hA : NullMeasurableSet A volume) (hAfin :
  volume A ≠ ∞) (hAB : A =ᵐ[volume] B) : brockSet1D t A =ᵐ[volume] brockSet1D t B :=
  (brockSet1D_mono_ae t hA hAfin (hA.congr hAB) (by rwa [← measure_congr hAB]) hAB.subset).antisymm
    (brockSet1D_mono_ae t (hA.congr hAB) (by rwa [← measure_congr hAB]) hA hAfin hAB.symm.subset)
/-- **Semigroup property** of `brockSet1D`. -/
theorem brockSet1D_add (s t : ℝ≥0∞) {A : Set ℝ} (hA : NullMeasurableSet A volume) (hAfin : volume A
  ≠ ∞) : brockSet1D s (brockSet1D t A) =ᵐ[volume] brockSet1D (s + t) A := by
    obtain ⟨U, hU, -, -, hBA⟩ := bSet_apx hA hAfin; refine measure_symmDiff_eq_zero_iff.1 (eq0_lim
      (by simpa using (hBA t).add (hBA (s + t))) fun n ↦ ?_); have h0 : μ₀ (bS s (bOF t (U n)) ∆ bOF
      (s + t) (U n)) = 0 := (by
        rw [← brockOpenFin_add s t (hU n)]; exact measure_symmDiff_eq_zero_iff.2 (bS_bOF s
          (isFinUnionIoo_brockOpenFin t (U n)))); have h2 := measure_symmDiff_le (μ := μ₀) (bS s
      (bOF t (U n))) (bOF (s + t) (U n)) (bS (s + t) A); rw [h0, zero_add, symmDiff_comm (bOF (s +
      t) (U n))] at h2; exact (measure_symmDiff_le (μ := μ₀) _ (bS s (bOF t (U n))) _).trans <|
      add_le_add (vsym_bS s (mbs t A).nullMeasurableSet (by rwa [volume_brockSet1D t hA hAfin]) (mbo
      t (U n)).nullMeasurableSet (by rw [v_bOF t (hU n)]; exact (hU n).volume_lt_top.ne)) h2
/-- **`L¹`-continuity in time** of `brockSet1D` on `[0, ∞]`. -/
theorem tendsto_volume_symmDiff_brockSet1D (t₀ : ℝ≥0∞) {A : Set ℝ} (hA : NullMeasurableSet A volume)
  (hAfin : volume A ≠ ∞) : Tendsto (fun t ↦ volume (brockSet1D t A ∆ brockSet1D t₀ A)) (𝓝 t₀) (𝓝 0)
  := by
    rw [tendsto_nhds_zero]; intro ε hε; obtain ⟨U, hU, -, hAU, hBA⟩ := bSet_apx hA hAfin; have hε3 :
      0 < ε / 3 := ENNReal.div_pos hε.ne' ofNat_ne_top; obtain ⟨N, hN⟩ := ((hAU.eventually
      (Iio_mem_nhds hε3)).and ((hBA t₀).eventually (Iio_mem_nhds hε3))).exists; filter_upwards
      [(tendsto_volume_symmDiff_brockOpenFin t₀ (hU N)).eventually (Iio_mem_nhds hε3)] with t ht;
    have h1 : μ₀ (bS t A ∆ bOF t (U N)) ≤ μ₀ (A ∆ U N) := (by
      rw [← measure_congr (EventuallyEqSet.symmDiff .rfl (bS_bOF t (hU N)))]; exact vsym_bS t hA
        hAfin (hU N).nullMeasurableSet (hU N).volume_lt_top.ne); refine ((measure_symmDiff_le (μ :=
      μ₀) (bS t A) (bOF t (U N)) (bS t₀ A)).trans (add_le_add h1 (measure_symmDiff_le (μ := μ₀) (bOF
      t (U N)) (bOF t₀ (U N)) (bS t₀ A)))).trans ?_; rw [symmDiff_comm (bOF t₀ (U N)) (bS t₀ A)];
      exact ((ENNReal.add_lt_add hN.1 (ENNReal.add_lt_add ht hN.2)).trans_eq (by
        rw [← add_assoc]; exact add_thirds ε)).le
private abbrev rKer (A : Set ℝ) (K : ℝ → E0) (B : Set ℝ) : E0 := ∫⁻ x : ℝ, ∫⁻ y : ℝ, A.indicator 1 x
  * K (x - y) * B.indicator 1 y
private lemma ae_ind_one {S₁ S₂ : Set ℝ} (hS : S₁ =ᵐ[μ₀] S₂) : S₁.indicator (1 : ℝ → E0) =ᵐ[μ₀]
  S₂.indicator 1 := hS.mono fun z hz ↦ by by_cases h : z ∈ S₁ <;> simp [h, ← (hz : z ∈ S₁ ↔ z ∈ S₂)]
private lemma rKer_ae {A₁ A₂ B₁ B₂ : Set ℝ} {K₁ K₂ : ℝ → E0} (hA : A₁ =ᵐ[μ₀] A₂) (hK : K₁ =ᵐ[μ₀] K₂)
  (hB : B₁ =ᵐ[μ₀] B₂) : rKer A₁ K₁ B₁ = rKer A₂ K₂ B₂ := lintegral_congr_ae <| (ae_ind_one hA).mono
  fun x hAx ↦ lintegral_congr_ae <| by
    filter_upwards [(Measure.measurePreserving_sub_left (μ₀ : Measure ℝ)
      x).quasiMeasurePreserving.ae_eq_comp hK, ae_ind_one hB] with y hyK hyB; simp only
      [Function.comp_apply] at hyK; rw [hAx, hyK, hyB]
private abbrev ind1 (S : Set ℝ) : ℝ → E0 := S.indicator 1
private lemma inner_conv (x ρ r₃ : ℝ) : (∫⁻ y : ℝ, ind1 (Ioo (-ρ) ρ) (x - y) * ind1 (Ioo (-r₃) r₃)
  y) = ofReal (min (min (2 * ρ) (2 * r₃)) (ρ + r₃ - |x|)) := by
  have hfun : (fun y ↦ ind1 (Ioo (-ρ) ρ) (x - y) * ind1 (Ioo (-r₃) r₃) y) = ind1 (Ioo (x - ρ) (x +
    ρ) ∩ Ioo (-r₃) r₃) := funext fun y ↦ by
      have hm : (-ρ < x - y ∧ x - y < ρ) ↔ (x - ρ < y ∧ y < x + ρ) := ⟨fun ⟨a, b⟩ ↦ ⟨by
        linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩; simp only [ind1,
        indicator, Pi.one_apply, mem_inter_iff, mem_Ioo, hm]; split_ifs <;> simp_all
  rw [hfun, lintegral_indicator_one (mIoo.inter mIoo), Ioo_inter_Ioo, volume_Ioo]; congr 1; change
    min (x + ρ) r₃ - max (x - ρ) (-r₃) = min (min (2 * ρ) (2 * r₃)) (ρ + r₃ - |x|); rcases le_total
    0 x with hx | hx <;> [rw [abs_of_nonneg hx]; rw [abs_of_nonpos hx]] <;> simp only [min_def,
    max_def] <;> split_ifs <;> linarith
private lemma rKer_Ioo_sc_le {c₁ c₃ r₁ r₃ ρ α : ℝ} (hr₁ : 0 ≤ r₁) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : rKer
  (Ioo (c₁ - r₁) (c₁ + r₁)) (ind1 (Ioo (-ρ) ρ)) (Ioo (c₃ - r₃) (c₃ + r₃)) ≤ rKer (Ioo (α * c₁ - r₁)
  (α * c₁ + r₁)) (ind1 (Ioo (-ρ) ρ)) (Ioo (α * c₃ - r₃) (α * c₃ + r₃)) := by
  have hIoo : ∀ u d a b : ℝ, u + d ∈ Ioo a b ↔ u ∈ Ioo (a - d) (b - d) := fun _ _ _ _ ↦ by
    simp only [mem_Ioo]; constructor <;> intro ⟨p, q⟩ <;> constructor <;> linarith
  let g : ℝ → E0 := fun x ↦ ofReal (min (min (2 * ρ) (2 * r₃)) (ρ + r₃ - |x|)); have heval : ∀ a₁ a₃
    : ℝ, rKer (Ioo (a₁ - r₁) (a₁ + r₁)) (ind1 (Ioo (-ρ) ρ)) (Ioo (a₃ - r₃) (a₃ + r₃)) = ∫⁻ x in Ioo
    (|a₁ - a₃| - r₁) (|a₁ - a₃| + r₁), g x := fun a₁ a₃ ↦ by
    rw [rKer, ← lintegral_add_right_eq_self _ a₃, ← lintegral_indicator mIoo, show (∫⁻ x, ∫⁻ y, ind1
      (Ioo (a₁ - r₁) (a₁ + r₁)) (x + a₃) * ind1 (Ioo (-ρ) ρ) (x + a₃ - y) * ind1 (Ioo (a₃ - r₃) (a₃
      + r₃)) y) = ∫⁻ x, (Ioo (a₁ - a₃ - r₁) (a₁ - a₃ + r₁)).indicator g x from l_cgr fun x ↦ by
        rw [← lintegral_add_right_eq_self _ a₃]
        by_cases hx : x ∈ Ioo (a₁ - a₃ - r₁) (a₁ - a₃ + r₁)
        · have hx' : x + a₃ ∈ Ioo (a₁ - r₁) (a₁ + r₁) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          simp only [ind1, indicator_of_mem hx, indicator_of_mem hx', Pi.one_apply, one_mul, g, ←
            inner_conv]; exact l_cgr fun y ↦ by simp only [add_sub_add_right_eq_sub, indicator,
              Pi.one_apply, hIoo y a₃, sub_sub_cancel_left, add_sub_cancel_left]
        · simp [ind1, hx, show x + a₃ ∉ Ioo (a₁ - r₁) (a₁ + r₁) from fun h ↦ hx ⟨by
            linarith [h.1], by linarith [h.2]⟩]]
    rcases le_total 0 (a₁ - a₃) with h | h; · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, ← lintegral_neg_eq_self]; exact l_cgr fun x ↦ by
      simp only [indicator, g, abs_neg, mem_Ioo]; exact ite_congr (propext ⟨fun ⟨p, q⟩ ↦ ⟨by
        linarith, by linarith⟩, fun ⟨p, q⟩ ↦ ⟨by linarith, by linarith⟩⟩) (fun _ ↦ rfl) fun _ ↦ rfl
  have hcmp : ∀ a b L : ℝ, a ≤ b → 0 ≤ a + b → ∫⁻ x in Ioo b (b + L), g x ≤ ∫⁻ x in Ioo a (a + L), g
    x := fun a b L hab hsum ↦ by
      have htr : ∀ c : ℝ, ∫⁻ x in Ioo c (c + L), g x = ∫⁻ u in Ioo 0 L, g (c + u) := fun c ↦ by
        rw [← lintegral_indicator mIoo, ← lintegral_indicator mIoo, ← lintegral_add_left_eq_self
          (fun x ↦ (Ioo c (c + L)).indicator g x) c]; exact l_cgr fun u ↦ by
            simp only [indicator, add_comm c u, hIoo u c, sub_self, add_sub_cancel_left]
      rw [htr, htr]; refine setLIntegral_mono' mIoo fun u hu ↦ ofReal_le_ofReal (min_le_min_left _
        (sub_le_sub_left ?_ _)); rw [abs_of_nonneg (by linarith [hu.1] : 0 ≤ b + u), abs_le]; exact
        ⟨by linarith [hu.1], by linarith⟩
  rw [heval c₁ c₃, heval (α * c₁) (α * c₃)]; set z₁ := |α * c₁ - α * c₃|; set z₂ := |c₁ - c₃|; have
    hz : z₁ ≤ z₂ := (show z₁ = α * z₂ by simp [z₁, z₂, ← mul_sub, abs_mul, abs_of_nonneg hα0]) ▸
    mul_le_of_le_one_left (abs_nonneg _) hα1; have hd : ∀ {u v w : ℝ}, Disjoint (Ioo u v) (Ioo v w)
    := fun {_ _ _} ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ (h1.2.trans h2.1).false; rcases le_or_gt (z₂
    - r₁) (z₁ + r₁) with hlap | hdisj
  · rw [setLIntegral_congr (Ioo_ae_union (by linarith [abs_nonneg (α * c₁ - α * c₃)]) hlap),
      lintegral_union mIoo hd, setLIntegral_congr (Ioo_ae_union hlap (by linarith)), lintegral_union
      mIoo hd, add_comm (∫⁻ x in Ioo (z₂ - r₁) (z₁ + r₁), g x)]; have hc := hcmp (z₁ - r₁) (z₁ + r₁)
      (z₂ - z₁) (by linarith) (by linarith [abs_nonneg (α * c₁ - α * c₃)]); rw [show z₁ + r₁ + (z₂ -
      z₁) = z₂ + r₁ by ring, show z₁ - r₁ + (z₂ - z₁) = z₂ - r₁ by ring] at hc; exact
      add_le_add_left hc _
  · have hc := hcmp (z₁ - r₁) (z₂ - r₁) (2 * r₁) (by linarith) (by
      linarith [abs_nonneg (α * c₁ - α * c₃)]); rwa [show z₂ - r₁ + 2 * r₁ = z₂ + r₁ by
        ring, show z₁ - r₁ + 2 * r₁ = z₁ + r₁ by ring] at hc
private lemma rKer_union {A₁ A₂ B : Set ℝ} {K : ℝ → E0} (hA₁ : MeasurableSet A₁) (hA₂ :
  MeasurableSet A₂) (hd : Disjoint A₁ A₂) : rKer (A₁ ∪ A₂) K B = rKer A₁ K B + rKer A₂ K B := by
  have heq (S) (hS : MeasurableSet S) : rKer S K B = ∫⁻ x in S, ∫⁻ y, K (x - y) * ind1 B y := by
    rw [← lintegral_indicator hS]; exact l_cgr fun x ↦ by
      by_cases hx : x ∈ S <;> simp [hx]
  rw [heq _ (hA₁.union hA₂), heq _ hA₁, heq _ hA₂, lintegral_union hA₂ hd]
private lemma ind_Ioo_even (ρ z : ℝ) : ind1 (Ioo (-ρ) ρ) (-z) = ind1 (Ioo (-ρ) ρ) z := by
  simp only [ind1, indicator, Pi.one_apply, mem_Ioo, ← abs_lt, abs_neg]
private lemma rKer_swap {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) {K : ℝ → E0} (hK
  : Measurable K) (hKeven : ∀ z, K (-z) = K z) : rKer A K B = rKer B K A := by
    rw [rKer, lintegral_lintegral_swap (((mci hA).comp measurable_fst).mul (hK.comp
      (measurable_fst.sub measurable_snd)) |>.mul ((mci hB).comp measurable_snd)).aemeasurable,
      rKer]; exact l_cgr fun y ↦ l_cgr fun x ↦ by rw [← neg_sub y x, hKeven]; ac_rfl
private lemma eball_eq_Ioo {S : Set ℝ} (hS : μ₀ S ≠ ∞) : eball (0 : ℝ) (μ₀ S / 2) = Ioo
  (-volume.real S / 2) (volume.real S / 2) := by
    ext x; rw [Metric.mem_eball, edist_zero_right, eNorm_eq_ofReal_abs, Measure.real, show μ₀ S / 2
      = ofReal ((μ₀ S).toReal / 2) by
        rw [ofReal_div_of_pos two_pos, ofReal_ofNat, ofReal_toReal hS],
          ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg x), mem_Ioo, neg_div, abs_lt]
private lemma rKer_open_le {U V : Set ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hU : FinU U) (hV : FinU V) (t : E0) :
  rKer U (ind1 (Ioo (-ρ) ρ)) V ≤ rKer (bOF t U) (ind1 (Ioo (-ρ) ρ)) (bOF t V) := by
  rcases eq_or_ne t ∞ with rfl | ht_ne
  · have hK : eball (0 : ℝ) (μ₀ (Ioo (-ρ) ρ) / 2) = Ioo (-ρ) ρ := (by
      rw [eball_eq_Ioo (by rw [volume_Ioo]; exact ofReal_ne_top), Measure.real, volume_Ioo,
        sub_neg_eq_add, ← two_mul, toReal_ofReal (by linarith)]; ring_nf); rw [bOF_top hU, bOF_top
      hV, ← eball_eq_Ioo hU.volume_lt_top.ne, ← eball_eq_Ioo hV.volume_lt_top.ne]; simpa only [rKer,
      ind1, hK] using lintegral_indicator_riesz_1d hU.nullMeasurableSet (mIoo (a := -ρ) (b :=
      ρ)).nullMeasurableSet hV.nullMeasurableSet
  obtain ⟨LA, hA, hUae⟩ := finIoo_iff.1 hU; obtain ⟨LB, hB, hVae⟩ := finIoo_iff.1 hV; rw [openFin_eq
    t hA hUae, openFin_eq t hB hVae, ← rKer_ae hUae .rfl hVae]; refine bList_ind2 (fun M₁ M₂ ↦ rKer
    (uIoo LA) (ind1 (Ioo (-ρ) ρ)) (uIoo LB) ≤ rKer (uIoo M₁) (ind1 (Ioo (-ρ) ρ)) (uIoo M₂)) ?_ hA hB
    le_rfl ht_ne; intro M₁ M₂ α hM₁ hM₂ hα0 hα1 hMd₁ hMd₂ hle; refine hle.trans ((?_ : rKer (uIoo
    M₁) (ind1 (Ioo (-ρ) ρ)) (uIoo M₂) ≤ rKer (uIoo (M₁.map (scIoo α))) (ind1 (Ioo (-ρ) ρ)) (uIoo
    (M₂.map (scIoo α)))).trans_eq (rKer_ae (mTouch_spec hMd₁.1).2.2.symm .rfl (mTouch_spec
    hMd₂.1).2.2.symm)); have hK : Measurable (ind1 (Ioo (-ρ) ρ)) := mci mIoo; have hcr : ∀ u : R2,
    Ioo u.1 u.2 = Ioo ((u.1 + u.2) / 2 - (u.2 - u.1) / 2) ((u.1 + u.2) / 2 + (u.2 - u.1) / 2) := fun
    _ ↦ by ring_nf
  have h1 := hM₁.disj; have h2 := hM₂.disj; clear hM₁ hM₂ hle
  induction M₁ with
  | nil => simp [uIoo, rKer]
  | cons p M₁ ih₁ =>
    rw [map_cons, uIoo, uIoo, rKer_union mIoo (mSet_uIoo M₁) h1.disj_hd, rKer_union mIoo (mSet_uIoo
      _) hMd₁.disj_hd, rKer_swap mIoo (mSet_uIoo M₂) hK (ind_Ioo_even ρ), rKer_swap mIoo (mSet_uIoo
      _) hK (ind_Ioo_even ρ)]; refine add_le_add ?_ (ih₁ hMd₁.tl h1.tl); clear ih₁; induction M₂
      with
    | nil => simp [uIoo, rKer]
    | cons q M₂ ih₂ =>
      rw [map_cons, uIoo, uIoo, rKer_union mIoo (mSet_uIoo M₂) h2.disj_hd, rKer_union mIoo
        (mSet_uIoo _) hMd₂.disj_hd]; refine add_le_add ?_ (ih₂ hMd₂.tl h2.tl); rw [hcr q, hcr p];
        exact rKer_Ioo_sc_le (by linarith [h2.1 q mcs]) hα0 hα1
private lemma lt_even_ae {K : ℝ → E0} (hKeven : ∀ z, K (-z) = K z) (hKanti : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a
  ≤ b → K b ≤ K a) (c : E0) : {z : ℝ | c < K z} =ᵐ[μ₀] univ ∨ ∃ ρ : ℝ, 0 ≤ ρ ∧ {z : ℝ | c < K z}
  =ᵐ[μ₀] Ioo (-ρ) ρ := by
  have hKabs : ∀ z : ℝ, K z = K |z| := fun z ↦ by
    rcases le_total 0 z with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_nonpos h, hKeven]]
  have hdown : ∀ {z w : ℝ}, c < K z → |w| ≤ |z| → c < K w := fun {z w} hz hle ↦ hKabs w ▸
    hz.trans_le ((hKabs z).symm ▸ hKanti (abs_nonneg w) hle); by_cases hbdd : BddAbove {z : ℝ | c <
    K z}
  · rcases eq_empty_or_nonempty {z : ℝ | c < K z} with hempty | hne
    · exact Or.inr ⟨0, le_rfl, by rw [hempty]; simp⟩
    · set ρ := sSup {z : ℝ | c < K z}; refine Or.inr ⟨ρ, let ⟨z, hz⟩ := hne; (abs_nonneg z).trans
        (le_csSup hbdd (hdown hz (by simp))), ae_eq_set.2 ⟨?_, ?_⟩⟩
      · exact measure_mono_null (sdiff_subset_sdiff_left fun w hw ↦ abs_le.1 (le_csSup hbdd (hdown
          hw (by simp)))) (ae_subset.1 (Ioo_ae_eq_Icc (μ := μ₀) (a := -ρ) (b := ρ)).symm.subset)
      · rw [sdiff_eq_empty.2 fun w hw ↦ let ⟨z, hz, hlt⟩ := exists_lt_of_lt_csSup hne (abs_lt.2 hw)
          hdown hz (hlt.le.trans (le_abs_self z)), measure_empty]
  · refine Or.inl (EventuallyEqSet.of_eq (eq_univ_of_forall fun w ↦ ?_)); obtain ⟨z, hz, hlt⟩ :=
      not_bddAbove_iff.1 hbdd |w|; exact hdown hz (hlt.le.trans (le_abs_self z))
private lemma rKer_eq_prod {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) {K : ℝ → E0}
  (hK : Measurable K) : rKer A K B = ∫⁻ p : R2, K (p.1 - p.2) ∂((v_res A).prod (v_res B)) := by
  have hm : Measurable fun p : R2 ↦ K (p.1 - p.2) := hK.comp (measurable_fst.sub measurable_snd); rw
    [lintegral_prod _ hm.aemeasurable]; simp_rw [← lintegral_indicator hB, ← lintegral_indicator
    hA]; refine l_cgr fun x ↦ ?_; by_cases hx : x ∈ A
  · simp only [indicator_of_mem hx, Pi.one_apply, one_mul]; exact l_cgr fun y ↦ by
      by_cases hy : y ∈ B <;> simp [hy]
  · simp [hx]
private lemma rKer_sd_le (ρ : ℝ) {P Q P' Q' : Set ℝ} (hP : MeasurableSet P) (hQ : MeasurableSet Q)
  (hP' : MeasurableSet P') (hQ' : MeasurableSet Q') : rKer P (ind1 (Ioo (-ρ) ρ)) Q ≤ rKer P' (ind1
  (Ioo (-ρ) ρ)) Q' + μ₀ (P ∆ P') * ofReal (2 * ρ) + μ₀ (Q ∆ Q') * ofReal (2 * ρ) := by
  have hleft : ∀ {A A' B : Set ℝ}, MeasurableSet A → MeasurableSet A' → rKer A (ind1 (Ioo (-ρ) ρ)) B
    ≤ rKer A' (ind1 (Ioo (-ρ) ρ)) B + μ₀ (A ∆ A') * ofReal (2 * ρ) := fun {A A' B} hAm hA'm ↦ by
      have hub : (∫⁻ x : ℝ, ∫⁻ y : ℝ, ind1 (A ∆ A') x * ind1 (Ioo (-ρ) ρ) (x - y)) ≤ μ₀ (A ∆ A') *
        ofReal (2 * ρ) := by
        have hx : ∀ x : ℝ, (∫⁻ y : ℝ, ind1 (A ∆ A') x * ind1 (Ioo (-ρ) ρ) (x - y)) = (A ∆
          A').indicator (fun _ ↦ ofReal (2 * ρ)) x := fun x ↦ by
          by_cases hx : x ∈ A ∆ A' <;> simp [ind1, hx, lintegral_sub_left_eq_self,
            lintegral_indicator_one mIoo, volume_Ioo, sub_neg_eq_add, ← two_mul]
        simp_rw [hx, lintegral_indicator (hAm.symmDiff hA'm), setLIntegral_const, mul_comm]; rfl
      have hsub : A ⊆ A' ∪ (A \ A') := fun x hx ↦ by
        by_cases h : x ∈ A' <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]
      refine ((lintegral_mono fun x ↦ lintegral_mono fun y ↦ mul_le_mul' (mul_le_mul'
        (indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le) x) le_rfl) le_rfl).trans_eq
        (rKer_union hA'm (hAm.diff hA'm) disjoint_sdiff_self_right)).trans (add_le_add le_rfl
        ((lintegral_mono fun x ↦ lintegral_mono fun y ↦ (mul_le_mul' (mul_le_mul'
        (indicator_le_indicator_of_subset (by rw [symmDiff_def]; exact subset_union_left) (fun _ ↦
        zero_le) x) le_rfl) (indicator_le_self' (fun _ _ ↦ zero_le) y)).trans_eq (mul_one _)).trans
        hub))
  have hK : Measurable (ind1 (Ioo (-ρ) ρ)) := mci mIoo; have hright : rKer P' (ind1 (Ioo (-ρ) ρ)) Q
    ≤ rKer P' (ind1 (Ioo (-ρ) ρ)) Q' + μ₀ (Q ∆ Q') * ofReal (2 * ρ) := (by
      rw [rKer_swap hP' hQ hK (ind_Ioo_even ρ), rKer_swap hP' hQ' hK (ind_Ioo_even ρ)]; exact hleft
        hQ hQ'); exact ((hleft hP hP').trans (add_le_add hright le_rfl)).trans_eq (by ac_rfl)
/-- **Two-set symmetric-kernel Riesz monotonicity on `brockSet1D`.** -/
theorem lintegral_indicator_kernel_brockSet1D_ge (t : ℝ≥0∞) {A B : Set ℝ} (hA : NullMeasurableSet A
  volume) (hAfin : volume A ≠ ∞) (hB : NullMeasurableSet B volume) (hBfin : volume B ≠ ∞) {K : ℝ →
  ℝ≥0∞} (hK : Measurable K) (hKeven : ∀ z, K (-z) = K z) (hKanti : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → K b
  ≤ K a) : ∫⁻ x : ℝ, ∫⁻ y : ℝ, A.indicator 1 x * K (x - y) * B.indicator 1 y ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ,
  (brockSet1D t A).indicator 1 x * K (x - y) * (brockSet1D t B).indicator 1 y := by
  obtain ⟨A₀, -, hA₀m, hA₀eq⟩ := hA.exists_measurable_subset_ae_eq; obtain ⟨B₀, -, hB₀m, hB₀eq⟩ :=
    hB.exists_measurable_subset_ae_eq; set A'₀ := bS t A; set B'₀ := bS t B; have hA'₀m := mbs t A;
    have hB'₀m := mbs t B; change rKer A K B ≤ rKer A'₀ K B'₀; rw [← rKer_ae hA₀eq .rfl hB₀eq,
    rKer_eq_prod hA₀m hB₀m hK, rKer_eq_prod hA'₀m hB'₀m hK]; have hmK : Measurable fun p : R2 ↦ K
    (p.1 - p.2) := hK.comp (measurable_fst.sub measurable_snd); have hlc : ∀ {S T : Set ℝ},
    MeasurableSet S → MeasurableSet T → (∫⁻ p : R2, K (p.1 - p.2) ∂((v_res S).prod (v_res T))) = ∫⁻
    r in Ioi (0 : ℝ), rKer S ({z | ofReal r < K z}.indicator 1) T := fun {S T} hS hT ↦ by
    have h1 := l_rpow ((v_res S).prod (v_res T)) hmK.aemeasurable one_pos; simp only [rpow_one,
      ofReal_one, one_mul, sub_self, Real.rpow_zero, mul_one] at h1; rw [h1]; refine
      setLIntegral_congr_fun mIoi fun r _ ↦ ?_; rw [rKer_eq_prod (K := ({z | ofReal r < K
      z}).indicator 1) hS hT (mci (measurableSet_lt measurable_const hK)), ← lintegral_indicator_one
      (measurableSet_lt measurable_const hmK)]; exact l_cgr fun p : R2 ↦ by
        by_cases hp : ofReal r < K (p.1 - p.2) <;> simp [hp]
  rw [hlc hA₀m hB₀m, hlc hA'₀m hB'₀m]; refine setLIntegral_mono' mIoi fun r _ ↦ ?_; rcases
    lt_even_ae hKeven hKanti (ofReal r) with huniv | ⟨ρ, hρ, hIoo'⟩
  · rw [rKer_ae .rfl (ae_ind_one huniv) .rfl, rKer_ae .rfl (ae_ind_one huniv) .rfl, rKer_eq_prod (K
      := univ.indicator 1) hA₀m hB₀m (mci .univ), rKer_eq_prod (K := univ.indicator 1) hA'₀m hB'₀m
      (mci .univ)]; simp [Measure.prod_apply, measure_congr hA₀eq, measure_congr hB₀eq,
      volume_brockSet1D t hA hAfin, volume_brockSet1D t hB hBfin]
  · rw [rKer_ae .rfl (ae_ind_one hIoo') .rfl, rKer_ae .rfl (ae_ind_one hIoo') .rfl]; obtain ⟨U, hU,
      hUm, hAU, hBA⟩ := bSet_apx hA hAfin; obtain ⟨V, hV, hVm, hBV, hBB⟩ := bSet_apx hB hBfin; set R
      := rKer A'₀ ((Ioo (-ρ) ρ).indicator 1) B'₀; let err : ℕ → E0 := fun n ↦ (μ₀ (A ∆ U n) + μ₀ (B
      ∆ V n) + μ₀ (A'₀ ∆ bOF t (U n)) + μ₀ (B'₀ ∆ bOF t (V n))) * ofReal (2 * ρ); have herr :
      Tendsto err atTop (𝓝 0) := (by
        rw [← zero_mul (ofReal (2 * ρ))]; exact ENNReal.Tendsto.mul_const (by
          simpa using ((hAU.add hBV).add (hBA t)).add (hBB t)) (Or.inr ofReal_ne_top)); refine
      ge_of_tendsto (by
        simpa only [add_zero] using tendsto_const_nhds.add herr : Tendsto (fun n ↦ R + err n) atTop
          (𝓝 R)) (.of_forall fun n ↦ ?_); have h1 := rKer_sd_le ρ hA₀m hB₀m (hUm n) (hVm n); rw
      [measure_congr (EventuallyEqSet.symmDiff hA₀eq .rfl), measure_congr (EventuallyEqSet.symmDiff
      hB₀eq .rfl)] at h1; have h2 := rKer_open_le hρ (hU n) (hV n) t; have h3 := rKer_sd_le ρ (mbo t
      (U n)) (mbo t (V n)) hA'₀m hB'₀m; rw [symmDiff_comm (bOF t (U n)), symmDiff_comm (bOF t (V
      n))] at h3; exact ((h1.trans (add_le_add (add_le_add h2 le_rfl) le_rfl)).trans (add_le_add
      (add_le_add h3 le_rfl) le_rfl)).trans_eq (by dsimp [err, R]; ring)
/-- **Two-set symmetric-kernel Riesz monotonicity on `brockOpenFin`.** -/
theorem lintegral_indicator_kernel_brockOpenFin_ge (t : ℝ≥0∞) {U V : Set ℝ} (hU : IsFinUnionIoo U)
  (hV : IsFinUnionIoo V) {K : ℝ → ℝ≥0∞} (hK : Measurable K) (hKeven : ∀ z, K (-z) = K z) (hKanti : ∀
  ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → K b ≤ K a) : ∫⁻ x : ℝ, ∫⁻ y : ℝ, U.indicator 1 x * K (x - y) *
  V.indicator 1 y ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, (brockOpenFin t U).indicator 1 x * K (x - y) * (brockOpenFin
  t V).indicator 1 y := by
    change rKer U K V ≤ rKer (bOF t U) K (bOF t V); rw [← rKer_ae (bS_bOF t hU) .rfl (bS_bOF t hV)];
    exact lintegral_indicator_kernel_brockSet1D_ge t hU.nullMeasurableSet hU.volume_lt_top.ne
      hV.nullMeasurableSet hV.volume_lt_top.ne hK hKeven hKanti
/-- **Brock's continuous Steiner symmetrization of a nonnegative function on `ℝ`.** -/
def brockFun1D (t : ℝ≥0∞) (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ := by
  classical exact ⨆ (q : ℚ) (_ : 0 < q), if x ∈ bS t {y | ofReal ↑q < f y} then ofReal ↑q else 0
local notation "bF" => brockFun1D
/-- Definitional unfolding of `MeasureTheory.brockFun1D`. -/
@[grind =] theorem brockFun1D_def (t : ℝ≥0∞) (f : ℝ → ℝ≥0∞) (x : ℝ) : brockFun1D t f x = ⨆ (q : ℚ)
  (_ : 0 < q), (brockSet1D t {y | ofReal (q : ℝ) < f y}).indicator (fun _ ↦ ofReal (q : ℝ)) x := by
    classical simp only [brockFun1D, indicator]
/-- `brockFun1D t f` is Borel measurable for every `t` and `f`. -/
@[fun_prop] theorem measurable_brockFun1D (t : ℝ≥0∞) (f : ℝ → ℝ≥0∞) : Measurable (brockFun1D t f) :=
  by
    rw [funext (brockFun1D_def t f)]; exact .iSup fun _ ↦ .iSup fun _ ↦ mci (mbs _ _)
private lemma mbf (t : E0) (f : ℝ → E0) : AEMeasurable (bF t f) μ₀ := (measurable_brockFun1D t
  f).aemeasurable
private lemma lt_brockFun_iff {t c : E0} {f : ℝ → E0} {x : ℝ} : c < bF t f x ↔ ∃ q : ℚ, 0 < q ∧ c <
  ofReal ↑q ∧ x ∈ bS t {y | ofReal ↑q < f y} := by
    rw [brockFun1D_def]; simp only [lt_iSup_iff, indicator]; exact ⟨fun ⟨q, hq, h⟩ ↦ by
      split_ifs at h with hx <;> [exact ⟨q, hq, h, hx⟩; exact (ENNReal.not_lt_zero h).elim], fun ⟨q,
        hq, hc, hx⟩ ↦ ⟨q, hq, by rwa [ite_eq_left hx]⟩⟩
private lemma ae_eq_of_lt_ae {u v : ℝ → E0} (h : ∀ q : ℚ, 0 < q → {x | ofReal ↑q < u x} =ᵐ[μ₀] {x |
  ofReal ↑q < v x}) : u =ᵐ[μ₀] v := by
  have hae : ∀ᵐ x, ∀ q : ℚ, 0 < q → (ofReal ↑q < u x ↔ ofReal ↑q < v x) := ae_all_iff.2 fun q ↦
    if hq : 0 < q then (h q hq).mono fun _ hx _ ↦ hx else .of_forall fun _ h0 ↦ absurd h0 hq
  have hstep : ∀ {a b : E0}, (∀ q : ℚ, 0 < q → (ofReal ↑q < a → ofReal ↑q < b)) → a ≤ b := fun {a b}
    himp ↦ le_of_not_gt fun hlt ↦ by
      obtain ⟨q, _, h1, h2⟩ := lt_iff_exists_rat_btwn.1 hlt; exact h1.not_ge (himp q (Rat.cast_pos.1
        (toNNReal_pos.1 (zero_le.trans_lt (coe_lt_coe.1 (zero_le.trans_lt h1))))) (by
          rwa [ofReal])).le
  exact hae.mono fun _ h ↦ le_antisymm (hstep fun q hq ↦ (h q hq).1) (hstep fun q hq ↦ (h q hq).2)
private lemma nmSet_lt {f : ℝ → E0} (hf : AEMeasurable f μ₀) (c : E0) : NullMeasurableSet {y | c < f
  y} μ₀ := (measurableSet_lt measurable_const hf.measurable_mk).nullMeasurableSet.congr
  (hf.ae_eq_mk.symm.preimage (Ioi c))
/-- **Superlevel-set characterization** of `brockFun1D` (`0 < h`). -/
theorem setOf_lt_brockFun1D_ae (t : ℝ≥0∞) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀ c >
  0, volume {y | c < f y} ≠ ∞) {h : ℝ≥0∞} (hh : 0 < h) : {x | h < brockFun1D t f x} =ᵐ[volume]
  brockSet1D t {y | h < f y} := by
  rcases eq_or_ne h ∞ with rfl | htop
  · simpa [not_top_lt] using (bSet_empty t).symm
  have hnm := nmSet_lt hf; have hle1 : {x | h < bF t f x} ≤ᵐ[μ₀] bS t {y | h < f y} := by
    have hall : ∀ᵐ x ∂μ₀, ∀ q : ℚ, (0 < q ∧ h < ofReal ↑q) → x ∈ bS t {y | ofReal ↑q < f y} → x ∈ bS
      t {y | h < f y} := ae_all_iff.2 fun q ↦ by
        by_cases hq : 0 < q ∧ h < ofReal ↑q
        · exact (brockSet1D_mono_ae t (hnm _) (hfin _ (hh.trans hq.2)) (hnm h) (hfin h hh)
            (.of_forall fun _ hy ↦ hq.2.trans hy)).mono fun _ hx _ ↦ hx
        · exact .of_forall fun _ h0 ↦ (hq h0).elim
    exact hall.mono fun _ hx hm ↦ let ⟨q, hq, hhq, hxq⟩ := lt_brockFun_iff.1 hm; hx q ⟨hq, hhq⟩ hxq
  have hle2 : bS t {y | h < f y} ≤ᵐ[μ₀] {x | h < bF t f x} := by
    let s : ℕ → Set ℝ := fun n ↦ {y | h < f y} \ {y | ofReal (h.toReal + 1 / (n + 1 : ℝ)) < f y};
      have hanti : Antitone s := fun m n hmn y hy ↦ ⟨hy.1, fun hc ↦ hy.2 <| (ofReal_le_ofReal
      (add_le_add_right (one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.2
      hmn) 1)) h.toReal)).trans_lt hc⟩; have hempty : (⋂ n, s n) = ∅ := eq_empty_iff_forall_notMem.2
      fun y hy ↦ by
      rw [mem_iInter] at hy; rcases eq_or_ne (f y) ∞ with hfy | hfy
      · exact (hy 0).2 (by simp [hfy])
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ((toReal_lt_toReal htop hfy).2 (hy
          0).1)); exact (hy n).2 ((ofReal_lt_iff_lt_toReal (by positivity) hfy).2 (by linarith))
    have hlim := tendsto_measure_iInter_atTop (μ := μ₀) (fun n ↦ (hnm h).diff (hnm _)) hanti ⟨0,
      ne_top_of_le_ne_top (hfin h hh) (measure_mono sdiff_subset)⟩
    rw [hempty, measure_empty] at hlim; refine ae_subset.2 (eq0_lim hlim fun n ↦ ?_); obtain ⟨q,
      hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right h.toReal (by
        positivity : 0 < 1 / (n + 1 : ℝ))); have hq_pos : 0 < q :=
      Rat.cast_pos.1 (toReal_nonneg.trans_lt hq1); have hhq : h < ofReal ↑q := ofReal_toReal htop ▸
      (ofReal_lt_ofReal_iff_of_nonneg toReal_nonneg).2 hq1; exact ((measure_mono
      (sdiff_subset_sdiff_right fun _ hx ↦ lt_brockFun_iff.2 ⟨q, hq_pos, hhq, hx⟩)).trans (vsd_bS t
      (hnm h) (hfin h hh) (hnm _) (hfin _ (hh.trans hhq)))).trans (measure_mono
      (sdiff_subset_sdiff_right fun _ hy ↦ ((ofReal_lt_ofReal_iff_of_nonneg (Rat.cast_nonneg.2
      hq_pos.le)).2 hq2).trans hy))
  exact ae_eq_set.2 ⟨ae_subset.1 hle1, ae_subset.1 hle2⟩
local notation "lt_bF_ae" => setOf_lt_brockFun1D_ae
/-- **Equimeasurability** of `brockFun1D t f` with `f`. -/
theorem equimeasurable_brockFun1D (t : ℝ≥0∞) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀ c
  > 0, volume {y | c < f y} ≠ ∞) : Equimeasurable (brockFun1D t f) volume f volume := by
  have hpos : ∀ {c : E0}, 0 < c → μ₀ {x | c < bF t f x} = μ₀ {y | c < f y} := fun {c} hc ↦ by
    rw [measure_congr (lt_bF_ae t hf hfin hc)]; rcases eq_or_ne c ∞ with rfl | _
    · simp [measure_congr (bSet_empty t)]
    · exact volume_brockSet1D t (nmSet_lt hf c) (hfin c hc)
  rw [equimeasurable_iff]; intro c; rcases eq_or_ne c 0 with rfl | hc
  · have hu (g : ℝ → E0) : {x | 0 < g x} = ⋃ n : ℕ, {x | (n + 1 : E0)⁻¹ < g x} := ext fun x ↦ by
      simp only [mem_ofPred_eq, mem_iUnion]; refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ (ENNReal.inv_pos.2
        (by finiteness)).trans hn⟩
      rcases eq_or_ne (g x) ∞ with hgx | hgx
      · exact ⟨0, by simp [hgx]⟩
      · obtain ⟨n, hn⟩ := exists_inv_nat_lt hx.ne'; exact ⟨n, (inv_le_inv.2 (by
          exact_mod_cast Nat.le_succ n)).trans_lt hn⟩
    have hmono : ∀ g : ℝ → E0, Monotone fun n : ℕ ↦ {x | (n + 1 : E0)⁻¹ < g x} := fun _ _ _ hmn _ hx
      ↦ (inv_le_inv.2 (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans_lt hx; rw [hu, hu,
      (hmono _).measure_iUnion, (hmono _).measure_iUnion]; exact iSup_congr fun _ ↦ hpos
      (ENNReal.inv_pos.2 (by finiteness))
  · exact hpos hc.bot_lt
/-- **Preservation of `Lᵖ` seminorms** under `brockFun1D` for all `p ∈ [0, ∞]`. -/
@[simp] theorem eLpNorm_brockFun1D (t : ℝ≥0∞) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀
  c > 0, volume {y | c < f y} ≠ ∞) (p : ℝ≥0∞) : eLpNorm (brockFun1D t f) p volume = eLpNorm f p
  volume := (equimeasurable_brockFun1D t hf hfin).eLpNorm_eq (mbf t f) hf p
/-- `brockFun1D` preserves almost-everywhere equality for functions vanishing at infinity. -/
theorem brockFun1D_congr_ae (t : ℝ≥0∞) {f g : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀ c >
  0, volume {y | c < f y} ≠ ∞) (h : f =ᵐ[volume] g) : brockFun1D t f =ᵐ[volume] brockFun1D t g := by
    have heq : ∀ c : E0, {y | c < f y} =ᵐ[μ₀] {y | c < g y} := fun c ↦ h.preimage (Ioi c); refine
      ae_eq_of_lt_ae fun q hq ↦ ?_; have hqp : (0 : E0) < ofReal ↑q :=
      ofReal_pos.2 (Rat.cast_pos.2 hq); exact (lt_bF_ae t hf hfin hqp).trans <| (brockSet1D_congr_ae
      t (nmSet_lt hf _) (hfin _ hqp) (heq _)).trans (lt_bF_ae t (hf.congr h) (fun c hc ↦
      measure_congr (heq c) ▸ hfin c hc) hqp).symm
local notation "bF_cgr" => brockFun1D_congr_ae
/-- **Initial condition** of `brockFun1D`: `brockFun1D 0 f =ᵐ f`. -/
theorem brockFun1D_zero {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c <
  f y} ≠ ∞) : brockFun1D 0 f =ᵐ[volume] f := ae_eq_of_lt_ae fun q hq ↦ by
    have hqp : (0 : ℝ≥0∞) < ofReal ↑q := ofReal_pos.2 (Rat.cast_pos.2 hq); exact (lt_bF_ae 0 hf hfin
      hqp).trans (brockSet1D_zero (nmSet_lt hf _) (hfin _ hqp))
/-- **Terminal endpoint** of `brockFun1D`: at `t = ∞` it agrees a.e. with `schwarzRearrangement`. -/
theorem brockFun1D_top {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c <
  f y} ≠ ∞) : brockFun1D ∞ f =ᵐ[volume] TauCeti.schwarzRearrangement volume f := ae_eq_of_lt_ae fun
  q hq ↦ by
    have hqp : (0 : ℝ≥0∞) < ofReal ↑q := ofReal_pos.2 (Rat.cast_pos.2 hq); rw
      [setOf_lt_schwarzRearrangement_real, eball_eq_Ioo (hfin _ hqp)]; exact (lt_bF_ae ∞ hf hfin
      hqp).trans (brockSet1D_top (nmSet_lt hf _) (hfin _ hqp))
/-- **Semigroup property** of `brockFun1D`. -/
theorem brockFun1D_add (s t : ℝ≥0∞) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀ c > 0,
  volume {y | c < f y} ≠ ∞) : brockFun1D s (brockFun1D t f) =ᵐ[volume] brockFun1D (s + t) f := by
    have hfin' : ∀ c : E0, 0 < c → μ₀ {y | c < bF t f y} ≠ ∞ := fun c hc ↦
      (equimeasurable_brockFun1D t hf hfin).measure_setOf_lt_eq c ▸ hfin c hc; refine ae_eq_of_lt_ae
      fun q hq ↦ ?_; have hqp : (0 : E0) < ofReal ↑q := ofReal_pos.2 (Rat.cast_pos.2 hq); exact
      (lt_bF_ae s (mbf t f) hfin' hqp).trans <| (brockSet1D_congr_ae s (nmSet_lt (mbf t f) _) (hfin'
      _ hqp) (lt_bF_ae t hf hfin hqp)).trans <| (brockSet1D_add s t (nmSet_lt hf _) (hfin _
      hqp)).trans (lt_bF_ae (s + t) hf hfin hqp).symm
private abbrev FinLvl (f : ℝ → E0) : Prop := ∀ c : E0, 0 < c → μ₀ {y | c < f y} ≠ ∞
private lemma bFun_sub_ae (t : E0) {f : ℝ → E0} (hf : AEMeasurable f μ₀) (hfin : FinLvl f) {r : E0}
  (hr : r ≠ ∞) : bF t (fun y ↦ f y - r) =ᵐ[μ₀] fun x ↦ bF t f x - r := by
    have hlt : ∀ {a u : E0}, 0 < a → (a < u - r ↔ a + r < u) := fun {a u} ha ↦ ⟨fun h ↦
      (ENNReal.add_lt_add_right hr h).trans_eq (tsub_add_cancel_of_le (lt_of_not_ge fun hle : u ≤ r
      ↦ ha.not_ge (tz_le hle ▸ h.le)).le), fun h ↦ lt_tsub_iff_right.2 h⟩; refine ae_eq_of_lt_ae fun
      q hq ↦ ?_; have hqp : (0 : E0) < ofReal ↑q := ofReal_pos.2 (Rat.cast_pos.2 hq); have hfin_s :
      FinLvl (fun y ↦ f y - r) := fun c hc ↦ ne_top_of_le_ne_top (hfin c hc) (measure_mono fun y (hy
      : c < f y - r) ↦ hy.trans_le tsub_le_self); have hset : ∀ g : ℝ → E0, {x | ofReal ↑q < g x -
      r} = {x | ofReal ↑q + r < g x} := fun _ ↦ ext fun _ ↦ hlt hqp; rw [hset]; refine (lt_bF_ae t
      (hf.sub aemeasurable_const) hfin_s hqp).trans ?_; change bS t {y | ofReal ↑q < f y - r} =ᵐ[μ₀]
      _; rw [hset f]; exact (lt_bF_ae t hf hfin (hqp.trans_le le_self_add)).symm
private lemma vol_sdiff_ae {A₁ A₂ B₁ B₂ : Set ℝ} (hA : A₁ =ᵐ[μ₀] A₂) (hB : B₁ =ᵐ[μ₀] B₂) : μ₀ (A₁ \
  B₁) = μ₀ (A₂ \ B₂) := by
    rw [sdiff_eq, sdiff_eq]; exact measure_congr (hA.inter hB.compl)
private lemma lint_sub_le (t : E0) {f g : ℝ → E0} (hf : AEMeasurable f μ₀) (hfin : FinLvl f) (hg :
  AEMeasurable g μ₀) (hgfin : FinLvl g) : (∫⁻ x, (bF t f x - bF t g x)) ≤ ∫⁻ x, (f x - g x) := by
    rw [TauCeti.lintegral_sub_eq_lintegral_measure_sdiff μ₀ (mbf t f) (mbf t g),
      TauCeti.lintegral_sub_eq_lintegral_measure_sdiff μ₀ hf hg]; refine setLIntegral_mono' mIoi fun
      s hs ↦ ?_; have hsp : (0 : E0) < ofReal s := ofReal_pos.2 hs; rw [vol_sdiff_ae (lt_bF_ae t hf
      hfin hsp) (lt_bF_ae t hg hgfin hsp)]; exact vsd_bS t (nmSet_lt hf _) (hfin _ hsp) (nmSet_lt hg
      _) (hgfin _ hsp)
private lemma vol_lt_mk {u : ℝ → E0} (hu : AEMeasurable u μ₀) (huf : FinLvl u) : FinLvl (hu.mk u) :=
  fun c hc ↦ measure_congr (hu.ae_eq_mk.preimage (Ioi c)) ▸ huf c hc
private lemma lint_edist_le (t : E0) {f g : ℝ → E0} (hf : AEMeasurable f μ₀) (hfin : FinLvl f) (hg :
  AEMeasurable g μ₀) (hgfin : FinLvl g) {p : ℝ} (hp : 1 ≤ p) : (∫⁻ x, edist (bF t f x) (bF t g x) ^
  p) ≤ ∫⁻ x, edist (f x) (g x) ^ p := by
  rw [show (∫⁻ x, edist (f x) (g x) ^ p) = ∫⁻ x, edist (hf.mk f x) (hg.mk g x) ^ p from
    lintegral_congr_ae ((hf.ae_eq_mk.and hg.ae_eq_mk).mono fun _ ⟨hx, hy⟩ ↦ by dsimp; rw [hx, hy]),
    show (∫⁻ x, edist (bF t f x) (bF t g x) ^ p) = ∫⁻ x, edist (bF t (hf.mk f) x) (bF t (hg.mk g) x)
    ^ p from lintegral_congr_ae (((bF_cgr t hf hfin hf.ae_eq_mk).and (bF_cgr t hg hgfin
    hg.ae_eq_mk)).mono fun _ ⟨hx, hy⟩ ↦ by dsimp; rw [hx, hy])]; have hsub : ∀ {u v : ℝ → E0},
    Measurable u → FinLvl u → Measurable v → FinLvl v → (∫⁻ x, (bF t u x - bF t v x) ^ p) ≤ ∫⁻ x, (u
    x - v x) ^ p := fun {u v} hu huf hv hvf ↦ by
    rcases hp.eq_or_lt with rfl | hp1
    · simpa only [rpow_one] using lint_sub_le t hu.aemeasurable huf hv.aemeasurable hvf
    simp_rw [TauCeti.rpow_eq_lintegral_mul_sub hp1]; rw [lintegral_lintegral_swap (by fun_prop)];
      (conv_rhs => rw [lintegral_lintegral_swap (by fun_prop)]); refine lintegral_mono fun r ↦ ?_;
      rw [lintegral_const_mul' _ _ ofReal_ne_top, lintegral_const_mul' _ _ ofReal_ne_top]; refine
      mul_le_mul_right ?_ _; let c := ofReal r; rw [show (∫⁻ x, (bF t u x - bF t v x - c)) = ∫⁻ x,
      (bF t (fun y ↦ u y - c) x - bF t v x) from lintegral_congr_ae <| (bFun_sub_ae t
      hu.aemeasurable huf (r := c) ofReal_ne_top).symm.mono fun x hx ↦ by
        change bF t u x - bF t v x - c = _; dsimp at hx; rw [tsub_right_comm, hx]]; exact
      (lint_sub_le t (hu.aemeasurable.sub aemeasurable_const) (fun d hd ↦ ne_top_of_le_ne_top (huf d
      hd) (measure_mono fun y (hy : d < u y - c) ↦ hy.trans_le tsub_le_self)) hv.aemeasurable
      hvf).trans_eq (l_cgr fun _ ↦ tsub_right_comm)
  have hsplit (a b : E0) : edist a b ^ p = (a - b) ^ p + (b - a) ^ p := (by
    rw [edist_eq_max]; rcases le_total a b with h | h <;> simp [tz_le h, zero_rpow_of_pos
      (zero_lt_one.trans_le hp)])
  have hU := hf.measurable_mk; have hV := hg.measurable_mk; simp_rw [hsplit]; rw [lintegral_add_left
    (by fun_prop), lintegral_add_left (by fun_prop)]; exact add_le_add (hsub hU (vol_lt_mk hf hfin)
    hV (vol_lt_mk hg hgfin)) (hsub hV (vol_lt_mk hg hgfin) hU (vol_lt_mk hf hfin))
private lemma asm_edist {u v : ℝ → E0} (hu : AEMeasurable u μ₀) (hv : AEMeasurable v μ₀) :
  AEStronglyMeasurable (fun x ↦ edist (u x) (v x)) μ₀ := by
    simp_rw [edist_eq_max]; exact ((hu.sub hv).max (hv.sub hu)).aestronglyMeasurable
private lemma eLp_edist_eq {u v : ℝ → E0} (hu : AEMeasurable u μ₀) (hv : AEMeasurable v μ₀) {p : E0}
  (hp : 1 ≤ p) (hptop : p ≠ ∞) : eLpNorm (fun x ↦ edist (u x) (v x)) p μ₀ = (∫⁻ x, edist (u x) (v x)
  ^ p.toReal) ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hp).ne' hptop (asm_edist hu
      hv)]; simp only [eNorm_eq_self]
/-- **`Lᵖ`-nonexpansivity** of `brockFun1D` in extended distance (`1 ≤ p < ∞`). -/
theorem eLpNorm_edist_brockFun1D_le (t : ℝ≥0∞) {f g : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) (hfin :
  ∀ c > 0, volume {y | c < f y} ≠ ∞) (hg : AEMeasurable g volume) (hgfin : ∀ c > 0, volume {y | c <
  g y} ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) : eLpNorm (fun x ↦ edist (brockFun1D t f x)
  (brockFun1D t g x)) p volume ≤ eLpNorm (fun x ↦ edist (f x) (g x)) p volume := by
    rw [eLp_edist_eq (mbf t f) (mbf t g) hp hptop, eLp_edist_eq hf hg hp hptop]; exact rpow_le_rpow
      (lint_edist_le t hf hfin hg hgfin (by simpa using toReal_mono hptop hp)) (by positivity)
local notation "eLp_bF_le" => eLpNorm_edist_brockFun1D_le
private lemma edist_toR {a b} (ha : a ≠ ∞) (hb : b ≠ ∞) : ‖a.toReal - b.toReal‖ₑ = edist a b := by
  rw [eNorm_eq_ofReal_abs, edist_eq_max]; rcases le_total a b with h | h
  · rw [tz_le h, max_eq_right zero_le, abs_of_nonpos (sub_nonpos.2 ((toReal_le_toReal ha hb).2 h)),
      neg_sub, ofReal_sub _ toReal_nonneg, ofReal_toReal hb, ofReal_toReal ha]
  · rw [tz_le h, max_eq_left zero_le, abs_of_nonneg (sub_nonneg.2 ((toReal_le_toReal hb ha).2 h)),
      ofReal_sub _ toReal_nonneg, ofReal_toReal ha, ofReal_toReal hb]
private lemma eNorm_sub_le (a b : E0) : ‖a.toReal - b.toReal‖ₑ ≤ edist a b := by
  rcases eq_or_ne a ∞ with rfl | ha
  · rcases eq_or_ne b ∞ with rfl | hb <;> simp [edist_eq_max, top_sub, *]
  · rcases eq_or_ne b ∞ with rfl | hb
    · simp [edist_eq_max, top_sub, ha]
    · exact (edist_toR ha hb).le
/-- **`Lᵖ`-nonexpansivity** of `brockFun1D` for real-valued differences (`1 ≤ p < ∞`). -/
theorem eLpNorm_toReal_sub_brockFun1D_le (t : ℝ≥0∞) {f g : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume)
  (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) (hf_top : ∀ᵐ x ∂volume, f x ≠ ∞) (hg : AEMeasurable g
  volume) (hgfin : ∀ c > 0, volume {y | c < g y} ≠ ∞) (hg_top : ∀ᵐ x ∂volume, g x ≠ ∞) {p : ℝ≥0∞}
  (hp : 1 ≤ p) (hptop : p ≠ ∞) : eLpNorm (fun x ↦ (brockFun1D t f x).toReal - (brockFun1D t g
  x).toReal) p volume ≤ eLpNorm (fun x ↦ (f x).toReal - (g x).toReal) p volume :=
  (eLpNorm_mono_eNorm (((mbf t f).ennreal_toReal.sub (mbf t g).ennreal_toReal).aestronglyMeasurable)
  fun _ ↦ by simpa using eNorm_sub_le _ _).trans <| (eLpNorm_edist_brockFun1D_le t hf hfin hg hgfin
  hp hptop).trans_eq <| eLpNorm_congr_eNorm_ae (asm_edist hf hg) ((hf.ennreal_toReal.sub
  hg.ennreal_toReal).aestronglyMeasurable) <| (hf_top.and hg_top).mono fun _ ⟨hfx, hgx⟩ ↦ by
    simpa using (edist_toR hfx hgx).symm
private lemma memLp_props {f : ℝ → E0} {p : E0} (hf : MemLp f p μ₀) (hp : 1 ≤ p) (hptop : p ≠ ∞) :
  AEMeasurable f μ₀ ∧ FinLvl f ∧ (∀ᵐ x ∂μ₀, f x ≠ ∞) ∧ (∫⁻ x, f x ^ p.toReal) ≠ ∞ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'; have hpr : 0 < p.toReal := toReal_pos hp0
    hptop; have hf_asm := hf.aestronglyMeasurable; have h1 : eLpNorm f p μ₀ < ∞ := memLp_iff.1 hf;
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf_asm] at h1; have hint :=
    (rpow_lt_top_iff_of_pos (inv_pos.2 hpr)).1 (by simpa only [one_div, eNorm_eq_self] using h1);
    refine ⟨hf_asm.aemeasurable, fun c hc ↦ ?_, (ae_lt_top' (hf_asm.aemeasurable.pow_const p.toReal)
    hint.ne).mono fun _ hx htop ↦ hx.ne (by rw [htop, top_rpow_of_pos hpr]), hint.ne⟩
  rcases eq_or_ne c ∞ with rfl | hctop
  · simp
  · exact ne_top_of_le_ne_top (hf.meas_ge_lt_top'_eNorm hp0 hptop hc.ne' (fun h ↦ absurd h
      hctop)).ne (measure_mono fun y (hy : c < f y) ↦ by simp [eNorm_eq_self, hy.le])
private lemma eLp_edist_tri {u : ℝ → E0} (v : ℝ → E0) {w : ℝ → E0} (hu : AEMeasurable u μ₀) (hw :
  AEMeasurable w μ₀) {p : E0} (hp : 1 ≤ p) : eLpNorm (fun x ↦ edist (u x) (w x)) p μ₀ ≤ eLpNorm (fun
  x ↦ edist (u x) (v x)) p μ₀ + eLpNorm (fun x ↦ edist (v x) (w x)) p μ₀ := (eLpNorm_mono_eNorm
  (asm_edist hu hw) fun x ↦ by simpa using edist_triangle (u x) (v x) (w x)).trans (eLpNorm_add_le
  (f := fun x ↦ edist (u x) (v x)) (g := fun x ↦ edist (v x) (w x)) hp)
private lemma tendsto_rpow0 {α : Type*} {l : Filter α} {F : α → E0} {q : ℝ} (hq : 0 < q) (hF :
  Tendsto F l (𝓝 0)) : Tendsto (fun x ↦ F x ^ q) l (𝓝 0) := by
    have hc := ((continuous_rpow_const (y := q)).tendsto 0).comp hF; rw [zero_rpow_of_pos hq] at hc;
    exact hc.congr fun _ ↦ rfl
private lemma tendsto_eLp_bdd (t₀ : E0) {g : ℝ → E0} {M p : E0} (hg : Measurable g) (hfin : FinLvl
  g) (hL1 : (∫⁻ y, g y) ≠ ∞) (hM : M ≠ ∞) (hbdd : ∀ y, g y ≤ M) (hp : 1 ≤ p) (hpt : p ≠ ∞) : Tendsto
  (fun t ↦ eLpNorm (fun x ↦ edist (bF t g x) (bF t₀ g x)) p μ₀) (𝓝 t₀) (𝓝 0) := by
  have hpr : 1 ≤ p.toReal := by simpa using toReal_mono hpt hp
  have hdom : (∫⁻ s in Ioi (0 : ℝ), μ₀ {y | ofReal s < g y}) ≠ ∞ := (by
    have h := l_rpow μ₀ hg.aemeasurable one_pos; simp only [rpow_one, ofReal_one, one_mul, sub_self,
      Real.rpow_zero, mul_one] at h; exact h ▸ hL1); have hms (τ) : MeasurableSet {q : R2 | ofReal
    q.1 < bF τ g q.2} := measurableSet_lt (by fun_prop) (by fun_prop)
  have hlt : ∀ τ {s : ℝ}, 0 < s → {x | ofReal s < bF τ g x} =ᵐ[μ₀] bS τ
    {y | ofReal s < g y} := fun τ {_} hs ↦ lt_bF_ae τ hg.aemeasurable hfin (ofReal_pos.2 hs); have
    hsub : ∀ τ₁ τ₂ : E0 → E0, (∀ s : ℝ, 0 < s → Tendsto (fun t ↦ μ₀ (bS (τ₁ t) {y | ofReal s < g y}
    ∆ bS (τ₂ t) {y | ofReal s < g y})) (𝓝 t₀) (𝓝 0)) → Tendsto (fun t ↦ ∫⁻ x, (bF (τ₁ t) g x - bF
    (τ₂ t) g x)) (𝓝 t₀) (𝓝 0) := fun τ₁ τ₂ hlim ↦ by
      simp_rw [TauCeti.lintegral_sub_eq_lintegral_measure_sdiff μ₀ (mbf _ g) (mbf _ g)]; simpa only
        [lintegral_const, zero_mul] using tendsto_lintegral_filter_of_dominated_convergence (μ :=
        v_res (Ioi (0 : ℝ))) (F := fun t s ↦ μ₀ ({x | ofReal s < bF (τ₁ t) g x} \ {x | ofReal s < bF
        (τ₂ t) g x})) (f := fun _ ↦ 0) (fun s ↦ μ₀ {y | ofReal s < g y}) (.of_forall fun t ↦
        measurable_measure_prodMk_left (ν := μ₀) ((hms (τ₁ t)).diff (hms (τ₂ t)))) (.of_forall fun t
        ↦ ae_restrict_of_forall_mem mIoi fun s hs ↦ by
          rw [vol_sdiff_ae (hlt _ hs) (hlt _ hs)]; exact (measure_mono sdiff_subset).trans_eq
            (volume_brockSet1D _ (nmSet_lt hg.aemeasurable _) (hfin _ (ofReal_pos.2 hs)))) hdom
        (ae_restrict_of_forall_mem mIoi fun s hs ↦ lim0_le (hlim s hs) (.of_forall fun t ↦ by
          rw [vol_sdiff_ae (hlt _ hs) (hlt _ hs), symmDiff_def]; exact measure_mono
            subset_union_left))
  have hc0 : ∀ s : ℝ, 0 < s → Tendsto (fun t ↦ μ₀ (bS t {y | ofReal s < g y} ∆ bS t₀ {y | ofReal s <
    g y})) (𝓝 t₀) (𝓝 0) := fun s hs ↦ tendsto_volume_symmDiff_brockSet1D t₀ (nmSet_lt
    hg.aemeasurable _) (hfin _ (ofReal_pos.2 hs)); have hL1' : Tendsto (fun t ↦ ∫⁻ x, edist (bF t g
    x) (bF t₀ g x)) (𝓝 t₀) (𝓝 0) := (by
      have h0 := (hsub id (fun _ ↦ t₀) hc0).add (hsub (fun _ ↦ t₀) id fun s hs ↦ by
        simpa [symmDiff_comm] using hc0 s hs); rw [zero_add] at h0; refine h0.congr' (.of_forall fun
        t ↦ ?_); rw [← lintegral_add_left (by fun_prop)]; exact l_cgr fun x ↦ by
          rw [edist_eq_max]; rcases le_total (bF t g x) (bF t₀ g x) with h | h <;> simp [tz_le h])
  have hbg : ∀ τ, ∀ᵐ x ∂μ₀, bF τ g x ≤ M := fun τ ↦ by
    rw [ae_iff, show {x | ¬ bF τ g x ≤ M} = {x | M < bF τ g x} from ext fun _ ↦ not_le,
      (equimeasurable_brockFun1D τ hg.aemeasurable hfin).measure_setOf_lt_eq,
      (eq_empty_iff_forall_notMem.2 fun y hy ↦ not_lt.2 (hbdd y) hy : {y | M < g y} = ∅),
      measure_empty]
  have hMp : M ^ (p.toReal - 1) ≠ ∞ := rpow_ne_top_of_nonneg (sub_nonneg.2 hpr) hM; simp_rw
    [eLp_edist_eq (mbf _ g) (mbf t₀ g) hp hpt]; refine tendsto_rpow0 (one_div_pos.2
    (zero_lt_one.trans_le hpr)) (lim0_le (by
      simpa using ENNReal.Tendsto.const_mul hL1' (Or.inr hMp)) (.of_forall fun t ↦ ?_)); rw [←
    lintegral_const_mul' _ _ hMp]; refine lintegral_mono_ae (((hbg t).and (hbg t₀)).mono fun x ⟨h1,
    h2⟩ ↦ ?_)
  have hed : edist (bF t g x) (bF t₀ g x) ≤ M := (by
    rw [edist_eq_max]; exact max_le (tsub_le_self.trans h1) (tsub_le_self.trans h2)); have hrp :=
    rpow_add_of_nonneg (x := edist (bF t g x) (bF t₀ g x)) (p.toReal - 1) 1 (sub_nonneg.2 hpr)
    zero_le_one; rw [sub_add_cancel, rpow_one] at hrp; exact hrp.trans_le
    (mul_le_mul_of_nonneg_right (rpow_le_rpow hed (sub_nonneg.2 hpr)) zero_le)
/-- **`Lᵖ`-continuity in time** of `brockFun1D` (`1 ≤ p < ∞`) on `[0, ∞]`. -/
theorem tendsto_eLpNorm_edist_brockFun1D (t₀ : ℝ≥0∞) {f : ℝ → ℝ≥0∞} {p : ℝ≥0∞} (hf : MemLp f p
  volume) (hp : 1 ≤ p) (hptop : p ≠ ∞) : Tendsto (fun t ↦ eLpNorm (fun x ↦ edist (brockFun1D t f x)
  (brockFun1D t₀ f x)) p volume) (𝓝 t₀) (𝓝 0) := by
  obtain ⟨hf_ae, hfin, hf_top, hdom⟩ := memLp_props hf hp hptop; have hpr : 0 < p.toReal :=
    toReal_pos (zero_lt_one.trans_le hp).ne' hptop; set F := hf_ae.mk f; have hFm : Measurable F :=
    hf_ae.measurable_mk; have hFfin := vol_lt_mk hf_ae hfin; have hFtop : ∀ᵐ x ∂μ₀, F x ≠ ∞ :=
    (hf_top.and hf_ae.ae_eq_mk).mono fun _ ⟨h1, h2⟩ ↦ by dsimp [F]; rwa [← h2]
  have hFdom : (∫⁻ x, F x ^ p.toReal) ≠ ∞ := (by
    rwa [show (∫⁻ x, F x ^ p.toReal) = ∫⁻ x, f x ^ p.toReal from lintegral_congr_ae
      (hf_ae.ae_eq_mk.symm.mono fun _ hx ↦ by dsimp [F]; rw [hx])]); let g := eapprox F; have hg_le
    : ∀ n x, g n x ≤ F x := fun n x ↦ iSup_eapprox_apply hFm x ▸ le_iSup (fun k ↦ (g k : ℝ → E0) x)
    n; have hapx : Tendsto (fun n ↦ eLpNorm (fun x ↦ edist (F x) (g n x)) p μ₀) atTop (𝓝 0) := by
    simp_rw [eLp_edist_eq hFm.aemeasurable (g _).measurable.aemeasurable hp hptop]; refine
      tendsto_rpow0 (one_div_pos.2 hpr) ?_; simpa only [lintegral_const, zero_mul] using
      tendsto_lintegral_of_dominated_convergence' (f := fun _ ↦ 0) (fun x ↦ F x ^ p.toReal) (fun n ↦
      (asm_edist hFm.aemeasurable (g n).measurable.aemeasurable).aemeasurable.pow_const p.toReal)
      (fun n ↦ .of_forall fun x ↦ rpow_le_rpow (by
        rw [edist_eq_max, tz_le (hg_le n x), max_eq_left zero_le]; exact tsub_le_self) hpr.le) hFdom
      (hFtop.mono fun x hFx ↦ tendsto_rpow0 hpr <| by
        have hsub := ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_eapprox hFm x) (Or.inl hFx); rw
          [tsub_self] at hsub
        exact hsub.congr fun n ↦ by rw [edist_eq_max, tz_le (hg_le n x), max_eq_left zero_le])
  suffices hF_cont : Tendsto (fun t ↦ eLpNorm (fun x ↦ edist (bF t F x) (bF t₀ F x)) p μ₀) (𝓝 t₀) (𝓝
    0) from hF_cont.congr fun t ↦ eLpNorm_congr_eNorm_ae (asm_edist (mbf t F) (mbf t₀ F)) (asm_edist
    (mbf t f) (mbf t₀ f)) (((bF_cgr t hf_ae hfin hf_ae.ae_eq_mk).and (bF_cgr t₀ hf_ae hfin
    hf_ae.ae_eq_mk)).mono fun _ ⟨h1, h2⟩ ↦ by simp [F, h1, h2])
  refine tendsto_nhds_zero.2 fun ε hε ↦ ?_; have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne'
    ofNat_ne_top; obtain ⟨n, hn⟩ := (hapx.eventually (Iio_mem_nhds hε3)).exists; have hg_fin :
    FinLvl (g n) := fun c hc ↦ ne_top_of_le_ne_top (hFfin c hc) (measure_mono fun y hy ↦
    lt_of_lt_of_le hy (hg_le n y)); have hgn_ne : (g n).range.Nonempty := ⟨g n 0, mem_range_self _
    0⟩; let M := (g n).range.sup' hgn_ne id; have hM : M ≠ ∞ := (by
      obtain ⟨y, hy, hyeq⟩ := Finset.exists_mem_eq_sup' hgn_ne id; obtain ⟨x, rfl⟩ := (g
        n).mem_range.1 hy; dsimp [M]; rw [hyeq]; exact (eapprox_lt_top F n x).ne); have hg_L1 : (∫⁻
    y, g n y) ≠ ∞ := by
    rw [(g n).lintegral_eq_lintegral, SimpleFunc.lintegral]; refine (sum_lt_top.2 fun c hc ↦ ?_).ne;
      rcases eq_or_ne c 0 with rfl | hc0; · simp
    obtain ⟨x, rfl⟩ := (g n).mem_range.1 hc; exact mul_lt_top (eapprox_lt_top F n x) ((measure_mono
      (s := g n ⁻¹' {g n x}) (t := {y | g n x / 2 < g n y}) fun y (hy : g n y = g n x) ↦ by
        simpa [hy] using half_lt_self hc0 (eapprox_lt_top F n x).ne).trans_lt (hg_fin _ (half_pos
      hc0)).lt_top)
  filter_upwards [(tendsto_eLp_bdd t₀ (g n).measurable hg_fin hg_L1 hM (fun y ↦ Finset.le_sup' id
    (mem_range_self _ y)) hp hptop).eventually (Iio_mem_nhds hε3)] with t ht; have hsym : eLpNorm
    (fun x ↦ edist (g n x) (F x)) p μ₀ = eLpNorm (fun x ↦ edist (F x) (g n x)) p μ₀ :=
    eLpNorm_congr_eNorm_ae (asm_edist (g n).measurable.aemeasurable hFm.aemeasurable) (asm_edist
    hFm.aemeasurable (g n).measurable.aemeasurable) (.of_forall fun _ ↦ by simp [edist_comm]); exact
    (((eLp_edist_tri (bF t (g n)) (mbf t F) (mbf t₀ F) hp).trans (add_le_add le_rfl (eLp_edist_tri
    (bF t₀ (g n)) (mbf t (g n)) (mbf t₀ F) hp))).trans_lt ((ENNReal.add_lt_add ((eLp_bF_le t
    hFm.aemeasurable hFfin (g n).measurable.aemeasurable hg_fin hp hptop).trans_lt hn)
    (ENNReal.add_lt_add ht ((eLp_bF_le t₀ (g n).measurable.aemeasurable hg_fin hFm.aemeasurable
    hFfin hp hptop).trans_lt (hsym.symm ▸ hn)))).trans_eq (by
      rw [← add_assoc]; exact add_thirds ε))).le
/-- **`Lᵖ`-continuity in time** of `brockFun1D` for real-valued differences (`1 ≤ p < ∞`). -/
theorem tendsto_eLpNorm_toReal_sub_brockFun1D (t₀ : ℝ≥0∞) {f : ℝ → ℝ≥0∞} {p : ℝ≥0∞} (hf : MemLp f p
  volume) (hp : 1 ≤ p) (hptop : p ≠ ∞) : Tendsto (fun t ↦ eLpNorm (fun x ↦ (brockFun1D t f x).toReal
  - (brockFun1D t₀ f x).toReal) p volume) (𝓝 t₀) (𝓝 0) := lim0_le (tendsto_eLpNorm_edist_brockFun1D
  t₀ hf hp hptop) (.of_forall fun t ↦ eLpNorm_mono_eNorm (((mbf t f).ennreal_toReal.sub (mbf t₀
  f).ennreal_toReal).aestronglyMeasurable) fun _ ↦ by simpa using eNorm_sub_le _ _)
private lemma rKer_lc {F G K : ℝ → E0} (hF : Measurable F) (hG : Measurable G) (hK : Measurable K) :
  (∫⁻ x : ℝ, ∫⁻ y : ℝ, F x * K (x - y) * G y) = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ), rKer {x |
  ofReal r < F x} K {y | ofReal s < G y} := by
  have hm : Measurable fun p : R2 ↦ K (p.1 - p.2) := hK.comp (measurable_fst.sub measurable_snd);
    let μK : Measure R2 := (volume.prod μ₀).withDensity (fun p ↦ K (p.1 - p.2)); have hwd :=
    lintegral_withDensity_eq_lintegral_mul (volume.prod μ₀) hm ((hF.comp measurable_fst).mul
    (hG.comp measurable_snd)); simp only [Pi.mul_apply, Function.comp_apply] at hwd; rw [show (∫⁻ x
    : ℝ, ∫⁻ y : ℝ, F x * K (x - y) * G y) = ∫⁻ p : R2, F p.1 * G p.2 ∂μK by
      rw [hwd, lintegral_prod (μ := (μ₀ : Measure ℝ)) (ν := (μ₀ : Measure ℝ)) (fun a : R2 ↦ K (a.1 -
        a.2) * (F a.1 * G a.2)) (hm.mul ((hF.comp measurable_fst).mul (hG.comp
        measurable_snd))).aemeasurable]
      exact l_cgr fun _ ↦ l_cgr fun _ ↦ by dsimp; ac_rfl,
    TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter μK (f := fun p ↦ F p.1) (g := fun p ↦
      G p.2) (hF.comp measurable_fst).aemeasurable (hG.comp measurable_snd).aemeasurable]
  refine setLIntegral_congr_fun mIoi fun s _ ↦ setLIntegral_congr_fun mIoi fun r _ ↦ ?_; have hAr :
    MeasurableSet {x | ofReal r < F x} := measurableSet_lt measurable_const hF; have hBs :
    MeasurableSet {y | ofReal s < G y} := measurableSet_lt measurable_const hG; change μK ({x |
    ofReal r < F x} ×ˢ {y | ofReal s < G y}) = _; rw [withDensity_apply _ (hAr.prod hBs), ←
    Measure.prod_restrict _ _, ← rKer_eq_prod hAr hBs hK]
/-- **Functional symmetric-kernel Riesz rearrangement monotonicity along the 1D Brock flow.** -/
theorem lintegral_kernel_brockFun1D_ge (t : ℝ≥0∞) {f g : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume)
  (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) (hg : AEMeasurable g volume) (hgfin : ∀ c > 0, volume
  {y | c < g y} ≠ ∞) {K : ℝ → ℝ≥0∞} (hK : Measurable K) (hKeven : ∀ z, K (-z) = K z) (hKanti : ∀ ⦃a
  b : ℝ⦄, 0 ≤ a → a ≤ b → K b ≤ K a) : ∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * K (x - y) * g y ≤ ∫⁻ x : ℝ, ∫⁻ y :
  ℝ, brockFun1D t f x * K (x - y) * brockFun1D t g y := by
  have hcongr : ∀ {u₁ u₂ v₁ v₂ : ℝ → E0}, u₁ =ᵐ[μ₀] u₂ → v₁ =ᵐ[μ₀] v₂ → (∫⁻ x : ℝ, ∫⁻ y : ℝ, u₁ x *
      K (x - y) * v₁ y) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, u₂ x * K (x - y) * v₂ y := fun hu hv ↦
    lintegral_congr_ae <| hu.mono fun _ hx ↦ lintegral_congr_ae <| hv.mono fun _ hy ↦ by
      dsimp; rw [hx, hy]
  rw [hcongr hf.ae_eq_mk hg.ae_eq_mk, hcongr (bF_cgr t hf hfin hf.ae_eq_mk) (bF_cgr t hg hgfin
    hg.ae_eq_mk), rKer_lc hf.measurable_mk hg.measurable_mk hK, rKer_lc (measurable_brockFun1D t _)
    (measurable_brockFun1D t _) hK]; refine setLIntegral_mono' mIoi fun s hs ↦ setLIntegral_mono'
    mIoi fun r hr ↦ ?_; have hrp : (0 : E0) < ofReal r := ofReal_pos.2 hr; have hsp : (0 : E0) <
    ofReal s := ofReal_pos.2 hs; rw [rKer_ae (lt_bF_ae t hf.measurable_mk.aemeasurable (vol_lt_mk hf
    hfin) hrp) .rfl (lt_bF_ae t hg.measurable_mk.aemeasurable (vol_lt_mk hg hgfin) hsp)]; exact
    lintegral_indicator_kernel_brockSet1D_ge t (measurableSet_lt measurable_const
    hf.measurable_mk).nullMeasurableSet (vol_lt_mk hf hfin _ hrp) (measurableSet_lt measurable_const
    hg.measurable_mk).nullMeasurableSet (vol_lt_mk hg hgfin _ hsp) hK hKeven hKanti
/-- **Finite-time collision witness**: `(1, 2) ∪ (4, 5)` merges to `(0, 2)` at `ofReal (log 3)`. -/
theorem brockOpenFin_two_intervals_merge : let U : Set ℝ := Ioo 1 2 ∪ Ioo 4 5; IsFinUnionIoo U ∧
  brockOpenFin 0 U = U ∧ ofReal (log 3) < ∞ ∧ brockOpenFin (ofReal (log 3)) U = Ioo 0 2 ∧
  brockOpenFin ∞ U = Ioo (-1) 1 := by
  dsimp only; set U : Set ℝ := Ioo 1 2 ∪ Ioo 4 5; let L : List R2 := [(1, 2), (4, 5)]; have hL :
    SDisjIoo L := ⟨by simp [L]; norm_num, by simp [L]; norm_num⟩; have hUeq : uIoo L = U := (by
      simp [U, L, uIoo]); have hUae : uIoo L =ᵐ[μ₀] U := hUeq ▸ .rfl; have hU : FinU U :=
    finIoo_iff.2 ⟨L, hL, hUae⟩; have hα : maxFac (cFac L) = 1 / 3 := (by
      simp [L, cFac, maxFac]; norm_num); have htm : mTime L = ofReal (log 3) := (by
      rw [mTime, hα]; norm_num; rw [one_div, log_inv, neg_neg]); refine ⟨hU, by
      rw [openFin_eq 0 hL hUae, bList_zero hL, hUeq], ofReal_lt_top, ?_, ?_⟩
  · rw [openFin_eq _ hL hUae, ← htm, bList_ge hL (by rw [htm]; exact ofReal_ne_top) le_rfl,
      tsub_self, hα, show mTouch (L.map (scIoo (1 / 3))) = [(0, 2)] by
        rw [show L.map (scIoo (1 / 3)) = [(0, 1), (1, 2)] by
          simp [L, Prod.ext_iff, scIoo]; norm_num]; simp [mTouch, insIoo], bList_zero ⟨by
            simp, pairwise_singleton _ _⟩]; simp [uIoo]
  · rw [bOF_top hU, Measure.real, ← hUeq, vol_uIoo hL.disj, show sumLen L = 2 by
      simp [L, sumLen]; norm_num, toReal_ofReal (by norm_num)]; norm_num
/-- **Strictness witness** for symmetric-kernel Riesz monotonicity along `brockOpenFin`. -/
theorem exists_lintegral_indicator_kernel_brockOpenFin_strict : ∃ (U V : Set ℝ) (K : ℝ → ℝ≥0∞) (t :
  ℝ≥0∞), IsFinUnionIoo U ∧ IsFinUnionIoo V ∧ Measurable K ∧ (∀ z, K (-z) = K z) ∧ (∀ ⦃a b : ℝ⦄, 0 ≤
  a → a ≤ b → K b ≤ K a) ∧ ∫⁻ x : ℝ, ∫⁻ y : ℝ, U.indicator 1 x * K (x - y) * V.indicator 1 y < ∫⁻ x
  : ℝ, ∫⁻ y : ℝ, (brockOpenFin t U).indicator 1 x * K (x - y) * (brockOpenFin t V).indicator 1 y :=
  by
  have hmK : Measurable (ind1 (Ioo (-1) 1)) := mci mIoo; refine ⟨Ioo 2 3, Ioo 0 1, ind1 (Ioo (-1)
    1), ∞, isFinUnionIoo_Ioo 2 3, isFinUnionIoo_Ioo 0 1, hmK, ind_Ioo_even 1, fun a b ha hab ↦ by
      simp only [ind1, indicator, Pi.one_apply, mem_Ioo]; split_ifs with h1 h2 <;> [exact le_rfl;
      exact absurd ⟨by linarith, by linarith⟩ h2; exact zero_le; exact le_rfl], ?_⟩
  change rKer (Ioo 2 3) (ind1 (Ioo (-1) 1)) (Ioo 0 1) < rKer (bOF ∞ (Ioo 2 3)) (ind1 (Ioo (-1) 1))
    (bOF ∞ (Ioo 0 1)); rw [bOF_top (isFinUnionIoo_Ioo 2 3), bOF_top (isFinUnionIoo_Ioo 0 1), show
    Measure.real volume (Ioo (2 : ℝ) 3) = 1 by
      rw [Measure.real, volume_Ioo]; norm_num, show Measure.real volume (Ioo (0 : ℝ) 1) = 1 by
        rw [Measure.real, volume_Ioo]; norm_num, rKer_eq_prod mIoo mIoo hmK, rKer_eq_prod mIoo mIoo
          hmK, Measure.prod_restrict, Measure.prod_restrict, setLIntegral_congr_fun (s := Ioo 2 3 ×ˢ
          Ioo 0 1) (mIoo.prod mIoo) (g := fun _ ↦ 0) (fun p ⟨hx, hy⟩ ↦ indicator_of_notMem (fun h :
          p.1 - p.2 ∈ Ioo (-1 : ℝ) 1 ↦ by linarith [hx.1, hy.2, h.2]) 1), setLIntegral_congr_fun (s
          := Ioo (-1 / 2) (1 / 2) ×ˢ Ioo (-1 / 2) (1 / 2)) (mIoo.prod mIoo) (g := fun _ ↦ 1) (fun p
          ⟨hx, hy⟩ ↦ indicator_of_mem (⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩ : p.1 -
          p.2 ∈ Ioo (-1 : ℝ) 1) 1)]; simp [Measure.prod_prod, volume_Ioo]; norm_num
end MeasureTheory
