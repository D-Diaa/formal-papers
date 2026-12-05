module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Monotone

/-!
# Continuous $L^2((0, 1))$ Isotonic Projection and Flat-Interval Decomposition

Isotonic projection on $L^2((0, 1))$ (`volume.restrict (Set.Ioo (0 : ℝ) 1)`): left-continuous
representatives, $L^2$-closedness of `isotoneConeIoo`, Hilbert projection `isotoneProjIoo`,
pointwise `isotoneProjIooFun`, Borel orthogonality, and countable flat-interval decomposition.

## Main declarations

- `ProbabilityTheory.isotoneConeIoo`, `ProbabilityTheory.isoLeftContRep`,
  `ProbabilityTheory.isClosed_isotoneConeIoo`: monotone cone and left-continuous representative.
- `ProbabilityTheory.isotoneProjIoo`, `ProbabilityTheory.isotoneProjIooFun`: $L^2$ projection and
  pointwise left-continuous realization on `(0, 1)`.
- `ProbabilityTheory.integral_sub_isotoneProjIooFun_mul_comp_eq_zero`,
  `ProbabilityTheory.integral_sub_isotoneProjIooFun_mul_comp_eq_zero_of_memLp`,
  `ProbabilityTheory.integral_sub_isotoneProjIooFun_mul_sub_ge_zero`,
  `ProbabilityTheory.integral_sub_isotoneProjIooFun_mul_le_zero`: orthogonality and polar cone.
- `ProbabilityTheory.isotoneFlatLevels`, `ProbabilityTheory.isotoneFlatSet`,
  `ProbabilityTheory.isotoneProjIooFun_countable_flat_intervals`: flat-interval decomposition.
-/

public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal InnerProductSpace

namespace ProbabilityTheory
private noncomputable abbrev μIoo : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private lemma μIoo_null {s : Set ℝ} (hs : volume s = 0) : μIoo s = 0 :=
  nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ s).trans_eq hs)

/-! ### Continuous $L^2((0, 1))$ monotone cone and left-continuous canonical representative -/

/-- The continuous isotonic cone in `Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))`. -/
def isotoneConeIoo : Set (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :=
  {f | ∃ j : ℝ → ℝ, MonotoneOn j (Ioo (0 : ℝ) 1) ∧
    (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] j}

theorem isotoneConeIoo_def : isotoneConeIoo = {f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) |
    ∃ j : ℝ → ℝ, MonotoneOn j (Ioo (0 : ℝ) 1) ∧
      (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] j} := by unfold isotoneConeIoo; rfl
section Cone
variable {f g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
@[simp, grind =]
theorem mem_isotoneConeIoo_iff : f ∈ isotoneConeIoo ↔ ∃ j : ℝ → ℝ, MonotoneOn j (Ioo (0 : ℝ) 1) ∧
    (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] j := by rw [isotoneConeIoo_def]; rfl

private lemma const_mem_cone (c : ℝ) : (memLp_const c).toLp (fun _ ↦ c) ∈ isotoneConeIoo :=
  mem_isotoneConeIoo_iff.mpr ⟨fun _ ↦ c, monotoneOn_const, (memLp_const c).coeFn_toLp⟩

private lemma zero_mem_cone : (0 : Lp ℝ 2 μIoo) ∈ isotoneConeIoo :=
  mem_isotoneConeIoo_iff.mpr ⟨0, monotoneOn_const, Lp.coeFn_zero ℝ 2 μIoo⟩

private lemma add_mem_cone (hf : f ∈ isotoneConeIoo) (hg : g ∈ isotoneConeIoo) :
    f + g ∈ isotoneConeIoo := by
  obtain ⟨jf, hjf, hff⟩ := mem_isotoneConeIoo_iff.mp hf
  obtain ⟨jg, hjg, hgg⟩ := mem_isotoneConeIoo_iff.mp hg
  exact mem_isotoneConeIoo_iff.mpr ⟨jf + jg, hjf.add hjg, (Lp.coeFn_add f g).trans (hff.add hgg)⟩

/-- The continuous isotonic cone `isotoneConeIoo` is nonempty. -/
theorem nonempty_isotoneConeIoo : isotoneConeIoo.Nonempty := ⟨0, zero_mem_cone⟩

/-- Nonnegative scalar multiplication preserves membership in `isotoneConeIoo`. -/
theorem smul_mem_isotoneConeIoo {k : ℝ} (hk : 0 ≤ k) (hf : f ∈ isotoneConeIoo) :
    k • f ∈ isotoneConeIoo := by
  obtain ⟨j, hj, hfj⟩ := mem_isotoneConeIoo_iff.mp hf
  exact mem_isotoneConeIoo_iff.mpr ⟨k • j, fun _ hx _ hy hxy ↦
    mul_le_mul_of_nonneg_left (hj hx hy hxy) hk, (Lp.coeFn_smul k f).trans (hfj.const_smul k)⟩

/-- Adding a constant `L^2((0, 1))` class preserves membership in `isotoneConeIoo`. -/
theorem add_const_mem_isotoneConeIoo (hf : f ∈ isotoneConeIoo) (c : ℝ) :
    f + (memLp_const c).toLp (fun _ ↦ c) ∈ isotoneConeIoo := add_mem_cone hf (const_mem_cone c)

/-- The continuous isotonic cone `isotoneConeIoo` is convex over `ℝ`. -/
theorem convex_isotoneConeIoo : Convex ℝ isotoneConeIoo := fun _ hf _ hg _ _ ha hb _ ↦
  add_mem_cone (smul_mem_isotoneConeIoo ha hf) (smul_mem_isotoneConeIoo hb hg)

/-- Canonical left-continuous interval-average representative on `(0, 1)` of `f ∈ L^2((0, 1))`. -/
noncomputable def isoLeftContRep (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then
    sSup ((fun p : ℝ × ℝ ↦ (p.2 - p.1)⁻¹ * ∫ t in Ioo p.1 p.2, (f : ℝ → ℝ) t) ''
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < u}) else 0

theorem isoLeftContRep_def (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (u : ℝ) :
    isoLeftContRep f u = if u ∈ Ioo (0 : ℝ) 1 then
      sSup ((fun p : ℝ × ℝ ↦ (p.2 - p.1)⁻¹ * ∫ t in Ioo p.1 p.2, (f : ℝ → ℝ) t) ''
        {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < u}) else 0 := by unfold isoLeftContRep; rfl

private lemma isoLeftContRep_of_notMem_Ioo (f : Lp ℝ 2 μIoo) {u : ℝ} (hu : u ∉ Ioo (0 : ℝ) 1) :
    isoLeftContRep f u = 0 := by simp only [isoLeftContRep_def, hu, ↓reduceIte]

/-- On `(0, 1)`, `isoLeftContRep f u = sSup (j '' (0, u))` whenever `f =ᵐ j` with `j` monotone. -/
theorem isoLeftContRep_eq_sSup_of_monotoneOn {j : ℝ → ℝ} (hj : MonotoneOn j (Ioo (0 : ℝ) 1))
    (hfj : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] j) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    isoLeftContRep f u = sSup (j '' Ioo 0 u) := by
  simp only [isoLeftContRep_def, hu, ↓reduceIte]
  set P : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < u}
  set avg : ℝ × ℝ → ℝ := fun p ↦ (p.2 - p.1)⁻¹ * ∫ t in Ioo p.1 p.2, (f : ℝ → ℝ) t
  have hP : P.Nonempty := ⟨(u / 3, 2 * u / 3), by linarith [hu.1], by linarith [hu.1],
    by linarith [hu.1]⟩
  have hIoo : (Ioo 0 u).Nonempty := ⟨u / 2, by linarith [hu.1], by linarith [hu.1]⟩
  have hj_bdd : BddAbove (j '' Ioo 0 u) :=
    ⟨j u, by rintro _ ⟨x, hx, rfl⟩; exact hj ⟨hx.1, hx.2.trans hu.2⟩ hu hx.2.le⟩
  have hf_int : IntegrableOn (f : ℝ → ℝ) (Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp f).integrable one_le_two
  have h_bd : ∀ p ∈ P, j p.1 ≤ avg p ∧ avg p ≤ j p.2 := by
    rintro ⟨a, b⟩ ⟨ha, hab, hbu⟩; have hba : 0 < b - a := sub_pos.mpr hab
    have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := fun _ ht ↦ ⟨ha.trans ht.1, ht.2.trans (hbu.trans hu.2)⟩
    have hae := ae_restrict_of_ae_restrict_of_subset hsub hfj
    have hj_ab : IntegrableOn j (Ioo a b) volume := (hf_int.mono_set hsub).congr_fun_ae hae
    have hc : ∀ c : ℝ, IntegrableOn (fun _ ↦ c) (Ioo a b) volume :=
      fun _ ↦ integrableOn_const (by simp)
    have hlo := setIntegral_mono_on (hc (j a)) hj_ab measurableSet_Ioo fun _ ht ↦
      hj ⟨ha, hab.trans (hbu.trans hu.2)⟩ (hsub ht) ht.1.le
    have hhi := setIntegral_mono_on hj_ab (hc (j b)) measurableSet_Ioo fun _ ht ↦
      hj (hsub ht) ⟨ha.trans hab, hbu.trans hu.2⟩ ht.2.le
    have hvol : ∀ c : ℝ, (∫ _ in Ioo a b, c) = (b - a) * c := fun c ↦ by
      rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left hba.le, smul_eq_mul]
    rw [hvol] at hlo hhi; dsimp only [avg]; rw [integral_congr_ae hae]
    exact ⟨by simpa [inv_mul_cancel_left₀ hba.ne'] using
        mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hba.le),
      by simpa [inv_mul_cancel_left₀ hba.ne'] using
        mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hba.le)⟩
  have hle : ∀ p ∈ P, avg p ≤ sSup (j '' Ioo 0 u) := fun p hp ↦
    (h_bd p hp).2.trans (le_csSup hj_bdd ⟨p.2, ⟨hp.1.trans hp.2.1, hp.2.2⟩, rfl⟩)
  refine le_antisymm (csSup_le (hP.image avg) (by rintro _ ⟨p, hp, rfl⟩; exact hle p hp))
    (csSup_le (hIoo.image j) ?_); rintro _ ⟨x, hx, rfl⟩
  have hp : (x, (x + u) / 2) ∈ P := ⟨hx.1, by linarith [hx.2], by linarith [hx.2]⟩
  exact (h_bd _ hp).1.trans (le_csSup ⟨_, by rintro _ ⟨q, hq, rfl⟩; exact hle q hq⟩ ⟨_, hp, rfl⟩)

/-- For every `f ∈ isotoneConeIoo`, `isoLeftContRep f` is nondecreasing on `(0, 1)`. -/
theorem monotoneOn_isoLeftContRep (hf : f ∈ isotoneConeIoo) :
    MonotoneOn (isoLeftContRep f) (Ioo (0 : ℝ) 1) := by
  obtain ⟨j, hj, hfj⟩ := mem_isotoneConeIoo_iff.mp hf; intro u hu v hv huv
  rw [isoLeftContRep_eq_sSup_of_monotoneOn hj hfj hu,
    isoLeftContRep_eq_sSup_of_monotoneOn hj hfj hv]
  exact csSup_le_csSup ⟨j v, by rintro _ ⟨x, hx, rfl⟩; exact hj ⟨hx.1, hx.2.trans hv.2⟩ hv hx.2.le⟩
    ⟨j (u / 2), u / 2, ⟨by linarith [hu.1], by linarith [hu.1]⟩, rfl⟩
    (image_mono (Ioo_subset_Ioo_right huv))

/-- Left-continuity of `isoLeftContRep f` at every `u ∈ (0, 1)` for `f ∈ isotoneConeIoo`. -/
theorem continuousWithinAt_Iio_isoLeftContRep (hf : f ∈ isotoneConeIoo) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : ContinuousWithinAt (isoLeftContRep f) (Iio u) u := by
  have hmono := monotoneOn_isoLeftContRep hf; obtain ⟨j, hj, hfj⟩ := mem_isotoneConeIoo_iff.mp hf
  have hne : (Ioo (0 : ℝ) u).Nonempty := ⟨u / 2, by linarith [hu.1], by linarith [hu.1]⟩
  have hbdd : BddAbove (isoLeftContRep f '' Ioo (0 : ℝ) u) :=
    ⟨isoLeftContRep f u, by rintro _ ⟨w, hw, rfl⟩; exact hmono ⟨hw.1, hw.2.trans hu.2⟩ hu hw.2.le⟩
  have ht := (hmono.mono (Ioo_subset_Ioo_right hu.2.le)).tendsto_nhdsWithin_Ioo_left hne hbdd
  suffices h_eq : sSup (isoLeftContRep f '' Ioo (0 : ℝ) u) = isoLeftContRep f u by rwa [h_eq] at ht
  refine le_antisymm (csSup_le (hne.image _)
    (by rintro _ ⟨w, hw, rfl⟩; exact hmono ⟨hw.1, hw.2.trans hu.2⟩ hu hw.2.le)) ?_
  rw [isoLeftContRep_eq_sSup_of_monotoneOn hj hfj hu]; refine csSup_le (hne.image j) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hw : (x + u) / 2 ∈ Ioo (0 : ℝ) u := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  have hw1 : (x + u) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨hw.1, hw.2.trans hu.2⟩
  refine le_trans ?_ (le_csSup hbdd ⟨(x + u) / 2, hw, rfl⟩)
  rw [isoLeftContRep_eq_sSup_of_monotoneOn hj hfj hw1]
  have hw_bdd : BddAbove (j '' Ioo 0 ((x + u) / 2)) :=
    ⟨j ((x + u) / 2), by rintro _ ⟨y, hy, rfl⟩; exact hj ⟨hy.1, hy.2.trans hw1.2⟩ hw1 hy.2.le⟩
  exact le_csSup hw_bdd ⟨x, ⟨hx.1, by linarith [hx.2]⟩, rfl⟩

private lemma isoLeftContRep_eq_of_lc {j : ℝ → ℝ} (hj : MonotoneOn j (Ioo (0 : ℝ) 1))
    (hfj : (f : ℝ → ℝ) =ᵐ[μIoo] j) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hlc : ContinuousWithinAt j (Ioo (0 : ℝ) 1 ∩ Iio u) u) : isoLeftContRep f u = j u := by
  rw [isoLeftContRep_eq_sSup_of_monotoneOn hj hfj hu]
  have ht := (hj.mono (Ioo_subset_Ioo_right hu.2.le)).tendsto_nhdsWithin_Ioo_left
    ⟨u / 2, by linarith [hu.1], by linarith [hu.1]⟩
    ⟨j u, by rintro _ ⟨x, hx, rfl⟩; exact hj ⟨hx.1, hx.2.trans hu.2⟩ hu hx.2.le⟩
  have hnhds : 𝓝[Ioo (0 : ℝ) 1 ∩ Iio u] u = 𝓝[<] u :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hu.1 hu.2))
  exact tendsto_nhds_unique ht (by simpa only [ContinuousWithinAt, hnhds] using hlc)

/-- Every `f ∈ isotoneConeIoo` agrees a.e. on `(0, 1)` with `isoLeftContRep f`. -/
theorem ae_eq_isoLeftContRep (hf : f ∈ isotoneConeIoo) :
    (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] isoLeftContRep f := by
  obtain ⟨j, hj, hfj⟩ := mem_isotoneConeIoo_iff.mp hf; refine hfj.trans ?_
  have hD : μIoo {u ∈ Ioo (0 : ℝ) 1 | ¬ContinuousWithinAt j (Ioo (0 : ℝ) 1 ∩ Iio u) u} = 0 :=
    μIoo_null (hj.countable_not_continuousWithinAt_Iio.measure_zero volume)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hD] with u hu huD
  exact (isoLeftContRep_eq_of_lc hj hfj hu (by by_contra hnot; exact huD ⟨hu, hnot⟩)).symm

/-- The continuous isotonic cone `isotoneConeIoo` is closed in `L^2((0, 1))`. -/
theorem isClosed_isotoneConeIoo : IsClosed isotoneConeIoo := by
  rw [← isSeqClosed_iff_isClosed]; intro fn f₀ hfn hf_lim
  obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hf_lim).exists_seq_tendsto_ae
  set S : Set ℝ := {x ∈ Ioo (0 : ℝ) 1 | (∀ k, (fn (ns k) : ℝ → ℝ) x = isoLeftContRep (fn (ns k)) x)
    ∧ Tendsto (fun k ↦ (fn (ns k) : ℝ → ℝ) x) atTop (𝓝 ((f₀ : ℝ → ℝ) x))}
  have hS_ae : ∀ᵐ x ∂μIoo, x ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_all_iff.mpr fun k ↦ ae_eq_isoLeftContRep (hfn (ns k)), hns_ae] with _ hx h1 h2
    exact ⟨hx, h1, h2⟩
  have hmono_S : MonotoneOn (f₀ : ℝ → ℝ) S := fun _ hx _ hy hxy ↦
    le_of_tendsto_of_tendsto hx.2.2 hy.2.2 (Eventually.of_forall fun k ↦ by
      dsimp only; rw [hx.2.1 k, hy.2.1 k]
      exact monotoneOn_isoLeftContRep (hfn (ns k)) hx.1 hy.1 hxy)
  have hS_ne : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (S ∩ Ioo a b).Nonempty := by
    intro a b ha hab hb; by_contra he; rw [not_nonempty_iff_eq_empty] at he
    have hsub : Ioo a b ⊆ Sᶜ ∩ Ioo (0 : ℝ) 1 := fun x hx ↦
      ⟨fun hxS ↦ notMem_empty x (he ▸ ⟨hxS, hx⟩), ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩⟩
    have hc : μIoo Sᶜ = 0 := ae_iff.mp hS_ae; rw [Measure.restrict_apply' measurableSet_Ioo] at hc
    have hpos : (0 : ℝ≥0∞) < volume (Ioo a b) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact hpos.ne' (measure_mono_null hsub hc)
  let j : ℝ → ℝ := fun u ↦ if u ∈ Ioo (0 : ℝ) 1 then sSup ((f₀ : ℝ → ℝ) '' (S ∩ Ioo 0 u)) else 0
  have hj_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, BddAbove ((f₀ : ℝ → ℝ) '' (S ∩ Ioo 0 u)) := fun u hu ↦ by
    obtain ⟨z, hzS, hzu⟩ := hS_ne u 1 hu.1.le hu.2 le_rfl; exact ⟨(f₀ : ℝ → ℝ) z, by
      rintro _ ⟨x, ⟨hxS, hxu⟩, rfl⟩; exact hmono_S hxS hzS (hxu.2.trans hzu.1).le⟩
  have hj_mono : MonotoneOn j (Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦ by
    simp only [j, hu, hv, ↓reduceIte]
    exact csSup_le_csSup (hj_bdd v hv) ((hS_ne 0 u le_rfl hu.1 hu.2.le).image _)
      (image_mono (inter_subset_inter_right S (Ioo_subset_Ioo_right huv)))
  have hj_le : ∀ u ∈ S, j u ≤ (f₀ : ℝ → ℝ) u := fun u huS ↦ by
    simp only [j, huS.1, ↓reduceIte]
    exact csSup_le ((hS_ne 0 u le_rfl huS.1.1 huS.1.2.le).image _)
      (by rintro _ ⟨x, ⟨hxS, hxu⟩, rfl⟩; exact hmono_S hxS huS hxu.2.le)
  set B : Set ℝ := {u ∈ S | j u < (f₀ : ℝ → ℝ) u}; have hB_count : B.Countable := by
    choose q hq_gt hq_lt using fun u : B ↦ exists_rat_btwn u.2.2
    have hstep : ∀ a b : B, a.1 < b.1 → (q a : ℝ) < (q b : ℝ) := fun a b hab ↦ by
      refine ((hq_lt a).trans_le ?_).trans (hq_gt b); simp only [j, b.2.1.1, ↓reduceIte]
      exact le_csSup (hj_bdd b.1 b.2.1.1) ⟨a.1, ⟨a.2.1, a.2.1.1.1, hab⟩, rfl⟩
    have hinj : Function.Injective q := fun u₁ u₂ hq_eq ↦ by
      rcases lt_trichotomy u₁.1 u₂.1 with hlt | heq | hgt
      · exact absurd (Rat.cast_inj.mpr hq_eq) (hstep u₁ u₂ hlt).ne
      · exact Subtype.ext heq
      · exact absurd (Rat.cast_inj.mpr hq_eq.symm) (hstep u₂ u₁ hgt).ne
    have : Countable B := hinj.countable; exact to_countable B
  refine mem_isotoneConeIoo_iff.mpr ⟨j, hj_mono, ?_⟩; filter_upwards [hS_ae,
    compl_mem_ae_iff.mpr (μIoo_null (hB_count.measure_zero volume))] with u huS hB
  exact le_antisymm (not_lt.mp fun hlt ↦ hB ⟨huS, hlt⟩) (hj_le u huS)
end Cone

/-! ### Hilbert-space isotonic projection and pointwise left-continuous version -/

/-- The Hilbert-space isotonic metric projection of `f ∈ L^2((0, 1))` onto `isotoneConeIoo`. -/
noncomputable def isotoneProjIoo (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (exists_norm_eq_iInf_of_complete_convex nonempty_isotoneConeIoo
    isClosed_isotoneConeIoo.isComplete convex_isotoneConeIoo f).choose

theorem isotoneProjIoo_def (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    isotoneProjIoo f = (exists_norm_eq_iInf_of_complete_convex nonempty_isotoneConeIoo
      isClosed_isotoneConeIoo.isComplete convex_isotoneConeIoo f).choose := by
  unfold isotoneProjIoo; rfl

section ProjLp
variable (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
  {g w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
/-- The isotonic projection `isotoneProjIoo f` belongs to `isotoneConeIoo`. -/
theorem isotoneProjIoo_mem : isotoneProjIoo f ∈ isotoneConeIoo := by
  rw [isotoneProjIoo_def]; exact (exists_norm_eq_iInf_of_complete_convex nonempty_isotoneConeIoo
    isClosed_isotoneConeIoo.isComplete convex_isotoneConeIoo f).choose_spec.1

/-- Distance optimality of `isotoneProjIoo f` on `isotoneConeIoo`. -/
theorem isotoneProjIoo_norm_eq_iInf : ‖f - isotoneProjIoo f‖ = ⨅ u : isotoneConeIoo, ‖f - u‖ := by
  rw [isotoneProjIoo_def]; exact (exists_norm_eq_iInf_of_complete_convex nonempty_isotoneConeIoo
    isClosed_isotoneConeIoo.isComplete convex_isotoneConeIoo f).choose_spec.2

private lemma isotoneProjIoo_inner_le_zero_raw (hw : w ∈ isotoneConeIoo) :
    inner ℝ (f - isotoneProjIoo f) (w - isotoneProjIoo f) ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero convex_isotoneConeIoo (isotoneProjIoo_mem f)).mp
    (isotoneProjIoo_norm_eq_iInf f) w hw

/-- Squared-$L^2$ optimality of `isotoneProjIoo f` against any `g ∈ isotoneConeIoo`. -/
theorem isotoneProjIoo_min_sq (hg : g ∈ isotoneConeIoo) :
    ‖f - isotoneProjIoo f‖ ^ 2 ≤ ‖f - g‖ ^ 2 := by
  have hexp : ‖f - g‖ ^ 2 = ‖f - isotoneProjIoo f‖ ^ 2 -
      2 * inner ℝ (f - isotoneProjIoo f) (g - isotoneProjIoo f) + ‖g - isotoneProjIoo f‖ ^ 2 := by
    rw [← norm_sub_sq_real]; congr 2; abel
  linarith [isotoneProjIoo_inner_le_zero_raw f hg, sq_nonneg ‖g - isotoneProjIoo f‖]

private lemma inner_Lp_sub_eq_setIntegral (f₁ g₁ w₁ : Lp ℝ 2 μIoo) :
    inner ℝ (f₁ - g₁) (w₁ - g₁) = ∫ t in Ioo (0 : ℝ) 1, (f₁ t - g₁ t) * (w₁ t - g₁ t) := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f₁ g₁, Lp.coeFn_sub w₁ g₁] with _ hfg hwg
  simp only [hfg, hwg, Pi.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Variational inner-product characterization of `isotoneProjIoo f`. -/
theorem isotoneProjIoo_iff_inner_le_zero {f g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} :
    g = isotoneProjIoo f ↔ g ∈ isotoneConeIoo ∧ ∀ w ∈ isotoneConeIoo,
      ∫ t in Ioo (0 : ℝ) 1, (f t - g t) * (w t - g t) ≤ 0 := by
  refine ⟨fun h ↦ h ▸ ⟨isotoneProjIoo_mem f, fun w hw ↦
    inner_Lp_sub_eq_setIntegral f _ w ▸ isotoneProjIoo_inner_le_zero_raw f hw⟩, fun ⟨hg, hvar⟩ ↦ ?_⟩
  set p := isotoneProjIoo f; have h1 : inner ℝ (f - g) (p - g) ≤ 0 :=
    inner_Lp_sub_eq_setIntegral f g p ▸ hvar p (isotoneProjIoo_mem f)
  have hdiff : inner ℝ (p - g) (p - g) = inner ℝ (f - g) (p - g) + inner ℝ (f - p) (g - p) := by
    rw [show g - p = -(p - g) by abel, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
    congr 1; abel
  have hsq : ‖p - g‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, hdiff]; linarith [isotoneProjIoo_inner_le_zero_raw f hg]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))).symm

/-- Metric-minimizer uniqueness of `isotoneProjIoo f` on `isotoneConeIoo`. -/
theorem isotoneProjIoo_unique {f g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (hg : g ∈ isotoneConeIoo) (hmin : ∀ w ∈ isotoneConeIoo, ‖f - g‖ ≤ ‖f - w‖) :
    g = isotoneProjIoo f := by
  set p := isotoneProjIoo f
  have hle := pow_le_pow_left₀ (norm_nonneg _) (hmin p (isotoneProjIoo_mem f)) 2
  have hexp : ‖f - g‖ ^ 2 = ‖f - p‖ ^ 2 - 2 * inner ℝ (f - p) (g - p) + ‖g - p‖ ^ 2 := by
    rw [← norm_sub_sq_real]; congr 2; abel
  have hsq : ‖g - p‖ ^ 2 ≤ 0 := by linarith [isotoneProjIoo_inner_le_zero_raw f hg]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Fixed-point property: `isotoneProjIoo f = f` whenever `f ∈ isotoneConeIoo`. -/
@[simp] theorem isotoneProjIoo_eq_self_of_mem {f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (hf : f ∈ isotoneConeIoo) : isotoneProjIoo f = f :=
  (isotoneProjIoo_unique hf fun _ _ ↦ by rw [sub_self, norm_zero]; exact norm_nonneg _).symm

/-- Non-expansiveness (1-Lipschitz stability) of `isotoneProjIoo` in $L^2((0, 1))$. -/
theorem norm_isotoneProjIoo_sub_le (f₁ f₂ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖isotoneProjIoo f₁ - isotoneProjIoo f₂‖ ≤ ‖f₁ - f₂‖ := by
  set p₁ := isotoneProjIoo f₁; set p₂ := isotoneProjIoo f₂
  have hfirm : ‖p₁ - p₂‖ ^ 2 ≤ inner ℝ (f₁ - f₂) (p₁ - p₂) := by
    rw [← real_inner_self_eq_norm_sq]
    have halg : inner ℝ (f₁ - f₂) (p₁ - p₂) - inner ℝ (p₁ - p₂) (p₁ - p₂) =
        -(inner ℝ (f₁ - p₁) (p₂ - p₁) + inner ℝ (f₂ - p₂) (p₁ - p₂)) := by
      rw [show p₂ - p₁ = -(p₁ - p₂) by abel, inner_neg_right, ← inner_sub_left,
        show (f₁ - f₂) - (p₁ - p₂) = (f₁ - p₁) - (f₂ - p₂) by abel, inner_sub_left]; ring
    linarith [isotoneProjIoo_inner_le_zero_raw f₁ (isotoneProjIoo_mem f₂),
      isotoneProjIoo_inner_le_zero_raw f₂ (isotoneProjIoo_mem f₁)]
  by_cases hp : ‖p₁ - p₂‖ = 0
  · rw [hp]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hfirm.trans (real_inner_le_norm _ _))
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp))

/-- Nonnegative scalar equivariance of `isotoneProjIoo`. -/
theorem isotoneProjIoo_smul_nonneg {k : ℝ} (hk : 0 ≤ k) :
    isotoneProjIoo (k • f) = k • isotoneProjIoo f := by
  rcases hk.eq_or_lt with rfl | hk_pos
  · simp only [zero_smul, isotoneProjIoo_eq_self_of_mem zero_mem_cone]
  · symm; rw [isotoneProjIoo_iff_inner_le_zero]
    refine ⟨smul_mem_isotoneConeIoo hk_pos.le (isotoneProjIoo_mem f), fun u hu ↦ ?_⟩
    rw [← inner_Lp_sub_eq_setIntegral, ← smul_sub, show u - k • isotoneProjIoo f =
      k • (k⁻¹ • u - isotoneProjIoo f) by rw [smul_sub, smul_inv_smul₀ hk_pos.ne'],
      real_inner_smul_left, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hk_pos.le (mul_nonpos_of_nonneg_of_nonpos hk_pos.le
      (isotoneProjIoo_inner_le_zero_raw f (smul_mem_isotoneConeIoo (inv_nonneg.mpr hk_pos.le) hu)))

/-- Constant-shift equivariance of `isotoneProjIoo`. -/
theorem isotoneProjIoo_add_const (c : ℝ) : isotoneProjIoo (f + (memLp_const c).toLp (fun _ ↦ c)) =
    isotoneProjIoo f + (memLp_const c).toLp (fun _ ↦ c) := by
  set cLp : Lp ℝ 2 μIoo := (memLp_const c).toLp (fun _ ↦ c)
  symm; rw [isotoneProjIoo_iff_inner_le_zero]
  refine ⟨add_const_mem_isotoneConeIoo (isotoneProjIoo_mem f) c, fun u hu ↦ ?_⟩
  have hnc : (memLp_const (μ := μIoo) (-c)).toLp (fun _ ↦ -c) = -cLp := by
    rw [Lp.ext_iff]; filter_upwards [(memLp_const (-c)).coeFn_toLp, Lp.coeFn_neg cLp,
      (memLp_const c).coeFn_toLp] with _ h1 h2 h3; rw [h1, h2, Pi.neg_apply, h3]
  rw [← inner_Lp_sub_eq_setIntegral, show (f + cLp) - (isotoneProjIoo f + cLp) =
      f - isotoneProjIoo f by abel,
    show u - (isotoneProjIoo f + cLp) = (u - cLp) - isotoneProjIoo f by abel]
  exact isotoneProjIoo_inner_le_zero_raw f
    (sub_eq_add_neg u cLp ▸ hnc ▸ add_const_mem_isotoneConeIoo hu (-c))
end ProjLp

/-- Function-level canonical left-continuous isotonic projection on `(0, 1)` of `l : ℝ → ℝ`. -/
noncomputable def isotoneProjIooFun (l : ℝ → ℝ) (u : ℝ) : ℝ :=
  @dite ℝ (MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) (Classical.propDecidable _)
    (fun hl ↦ isoLeftContRep (isotoneProjIoo (hl.toLp l)) u) (fun _ ↦ 0)

theorem isotoneProjIooFun_def (l : ℝ → ℝ) (u : ℝ) : isotoneProjIooFun l u =
    @dite ℝ (MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) (Classical.propDecidable _)
      (fun hl ↦ isoLeftContRep (isotoneProjIoo (hl.toLp l)) u) (fun _ ↦ 0) := by
  unfold isotoneProjIooFun; rfl
section FunLevel
variable {l f ψ : ℝ → ℝ} {θ u : ℝ}
private lemma isotoneProjIooFun_of_memLp (hl : MemLp l 2 μIoo) (u : ℝ) :
    isotoneProjIooFun l u = isoLeftContRep (isotoneProjIoo (hl.toLp l)) u := by
  rw [isotoneProjIooFun_def]; exact dite_eq_left hl

private lemma isotoneProjIooFun_of_notMem_Ioo (l : ℝ → ℝ) (hu : u ∉ Ioo (0 : ℝ) 1) :
    isotoneProjIooFun l u = 0 := by
  by_cases hl : MemLp l 2 μIoo
  · rw [isotoneProjIooFun_of_memLp hl, isoLeftContRep_of_notMem_Ioo _ hu]
  · rw [isotoneProjIooFun_def]; exact dite_eq_right hl

/-- For every `l : ℝ → ℝ`, `isotoneProjIooFun l` is nondecreasing on `(0, 1)`. -/
theorem monotoneOn_isotoneProjIooFun (l : ℝ → ℝ) :
    MonotoneOn (isotoneProjIooFun l) (Ioo (0 : ℝ) 1) := by
  by_cases hl : MemLp l 2 μIoo
  · intro x hx y hy hxy; rw [isotoneProjIooFun_of_memLp hl, isotoneProjIooFun_of_memLp hl]
    exact monotoneOn_isoLeftContRep (isotoneProjIoo_mem (hl.toLp l)) hx hy hxy
  · intro _ _ _ _ _; simp only [isotoneProjIooFun_def, dite_eq_right hl, le_rfl]

/-- For every `l : ℝ → ℝ`, `isotoneProjIooFun l` is Borel measurable on `ℝ`. -/
theorem measurable_isotoneProjIooFun (l : ℝ → ℝ) : Measurable (isotoneProjIooFun l) :=
  measurable_of_restrict_of_restrict_compl (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (Monotone.measurable fun x y hxy ↦ monotoneOn_isotoneProjIooFun l x.2 y.2 hxy)
    ((funext fun x ↦ isotoneProjIooFun_of_notMem_Ioo l x.2 :
      (Ioo (0 : ℝ) 1)ᶜ.domRestrict (isotoneProjIooFun l) = fun _ ↦ 0) ▸ measurable_const)

/-- For every `l : ℝ → ℝ` and `u ∈ (0, 1)`, `isotoneProjIooFun l` is left-continuous at `u`. -/
theorem continuousWithinAt_Iio_isotoneProjIooFun (l : ℝ → ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContinuousWithinAt (isotoneProjIooFun l) (Iio u) u := by
  by_cases hl : MemLp l 2 μIoo
  · rw [funext (isotoneProjIooFun_of_memLp hl)]
    exact continuousWithinAt_Iio_isoLeftContRep (isotoneProjIoo_mem (hl.toLp l)) hu
  · rw [show isotoneProjIooFun l = fun _ ↦ 0 from
      funext fun _ ↦ by rw [isotoneProjIooFun_def]; exact dite_eq_right hl]
    exact continuousWithinAt_const

/-- When `l ∈ L^2((0, 1))`, `isotoneProjIooFun l =ᵐ isotoneProjIoo (hl.toLp l)` on `(0, 1)`. -/
theorem isotoneProjIooFun_ae_eq (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    isotoneProjIooFun l =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (isotoneProjIoo (hl.toLp l) : ℝ → ℝ) := by
  rw [funext (isotoneProjIooFun_of_memLp hl)]
  exact (ae_eq_isoLeftContRep (isotoneProjIoo_mem (hl.toLp l))).symm

/-- When `l ∈ L^2((0, 1))`, `isotoneProjIooFun l` belongs to `L^2((0, 1))`. -/
theorem memLp_isotoneProjIooFun (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (isotoneProjIooFun l) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (Lp.memLp (isotoneProjIoo (hl.toLp l))).ae_eq (isotoneProjIooFun_ae_eq hl).symm

/-- Monotone `l ∈ L^2((0, 1))` satisfy `isotoneProjIooFun l =ᵐ l` on `(0, 1)`. -/
theorem isotoneProjIooFun_ae_eq_self_of_monotoneOn
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) (hmono : MonotoneOn l (Ioo (0 : ℝ) 1)) :
    isotoneProjIooFun l =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] l := by
  refine (isotoneProjIooFun_ae_eq hl).trans ?_
  rw [isotoneProjIoo_eq_self_of_mem (mem_isotoneConeIoo_iff.mpr ⟨l, hmono, hl.coeFn_toLp⟩)]
  exact hl.coeFn_toLp

/-- Left-continuous monotone `l ∈ L^2((0, 1))` satisfy `isotoneProjIooFun l u = l u` on `(0, 1)`. -/
theorem isotoneProjIooFun_eq_self_of_monotoneOn (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hmono : MonotoneOn l (Ioo (0 : ℝ) 1))
    (hlc : ∀ v ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt l (Iio v) v) (hu : u ∈ Ioo (0 : ℝ) 1) :
    isotoneProjIooFun l u = l u := by
  rw [isotoneProjIooFun_of_memLp hl,
    isotoneProjIoo_eq_self_of_mem (mem_isotoneConeIoo_iff.mpr ⟨l, hmono, hl.coeFn_toLp⟩)]
  exact isoLeftContRep_eq_of_lc hmono hl.coeFn_toLp hu ((hlc u hu).mono inter_subset_right)

/-- Pointwise nonnegative-scale equivariance of `isotoneProjIooFun` for `l ∈ L^2((0, 1))`. -/
theorem isotoneProjIooFun_smul_nonneg (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    {k : ℝ} (hk : 0 ≤ k) (u : ℝ) : isotoneProjIooFun (k • l) u = k * isotoneProjIooFun l u := by
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · rw [isotoneProjIooFun_of_memLp (hl.const_smul k), MemLp.toLp_const_smul k hl,
      isotoneProjIoo_smul_nonneg _ hk]
    exact isoLeftContRep_eq_of_lc
      (fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (monotoneOn_isotoneProjIooFun l hx hy hxy) hk)
      ((Lp.coeFn_smul k _).trans ((isotoneProjIooFun_ae_eq hl).symm.const_smul k)) hu
      (((continuousWithinAt_Iio_isotoneProjIooFun l hu).const_smul k).mono inter_subset_right)
  · rw [isotoneProjIooFun_of_notMem_Ioo _ hu, isotoneProjIooFun_of_notMem_Ioo _ hu, mul_zero]

/-- Pointwise constant-shift equivariance of `isotoneProjIooFun` on `(0, 1)`. -/
theorem isotoneProjIooFun_add_const (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) (c : ℝ)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    isotoneProjIooFun (fun t ↦ l t + c) u = isotoneProjIooFun l u + c := by
  have hlc_lp : MemLp (fun t ↦ l t + c) 2 μIoo := hl.add (memLp_const c)
  rw [isotoneProjIooFun_of_memLp hlc_lp, show hlc_lp.toLp (fun t ↦ l t + c) =
    hl.toLp l + (memLp_const c).toLp (fun _ ↦ c) from hl.toLp_add (memLp_const c),
    isotoneProjIoo_add_const]
  refine isoLeftContRep_eq_of_lc ((monotoneOn_isotoneProjIooFun l).add monotoneOn_const) ?_ hu
    (((continuousWithinAt_Iio_isotoneProjIooFun l hu).add continuousWithinAt_const).mono
      inter_subset_right)
  filter_upwards [Lp.coeFn_add (isotoneProjIoo (hl.toLp l)) ((memLp_const c).toLp (fun _ ↦ c)),
    isotoneProjIooFun_ae_eq hl, (memLp_const c).coeFn_toLp] with _ h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]

/-! ### Orthogonality and variational inequalities -/

private lemma integrableOn_Ioo_mul_of_memLp {g₁ g₂ : ℝ → ℝ} (hf : MemLp g₁ 2 μIoo)
    (hg : MemLp g₂ 2 μIoo) : IntegrableOn (fun s ↦ g₁ s * g₂ s) (Ioo (0 : ℝ) 1) volume := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp g₁) (hg.toLp g₂)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with _ hfs hgs
  simp only [RCLike.inner_apply, conj_trivial, hfs, hgs, mul_comm]

/-- Variational inequality for `isotoneProjIooFun l` against any monotone `f ∈ L^2((0, 1))`. -/
theorem integral_sub_isotoneProjIooFun_mul_sub_ge_zero
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) (hmono : MonotoneOn f (Ioo (0 : ℝ) 1)) :
    0 ≤ ∫ s in Ioo (0 : ℝ) 1, (l s - isotoneProjIooFun l s) * (isotoneProjIooFun l s - f s) := by
  have hvar : ∫ s in Ioo (0 : ℝ) 1, (hl.toLp l s - isotoneProjIoo (hl.toLp l) s) *
      (hf.toLp f s - isotoneProjIoo (hl.toLp l) s) ≤ 0 :=
    inner_Lp_sub_eq_setIntegral (hl.toLp l) _ (hf.toLp f) ▸ isotoneProjIoo_inner_le_zero_raw
      (hl.toLp l) (mem_isotoneConeIoo_iff.mpr ⟨f, hmono, hf.coeFn_toLp⟩)
  have heq : (∫ s in Ioo (0 : ℝ) 1,
      (l s - isotoneProjIooFun l s) * (isotoneProjIooFun l s - f s)) =
      -∫ s in Ioo (0 : ℝ) 1, (hl.toLp l s - isotoneProjIoo (hl.toLp l) s) *
        (hf.toLp f s - isotoneProjIoo (hl.toLp l) s) := by
    rw [← integral_neg]; refine integral_congr_ae ?_
    filter_upwards [hl.coeFn_toLp, hf.coeFn_toLp, isotoneProjIooFun_ae_eq hl] with _ hls hfs hjs
    rw [hls, hfs, hjs]; ring
  linarith

/-- Total-mass conservation of `isotoneProjIooFun l` on `(0, 1)`. -/
theorem setIntegral_isotoneProjIooFun_eq (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∫ s in Ioo (0 : ℝ) 1, isotoneProjIooFun l s = ∫ s in Ioo (0 : ℝ) 1, l s := by
  set j := isotoneProjIooFun l; have hj_lp := memLp_isotoneProjIooFun hl
  have h1 := integral_sub_isotoneProjIooFun_mul_sub_ge_zero (f := fun s ↦ j s + 1) hl
    (hj_lp.add (memLp_const 1)) ((monotoneOn_isotoneProjIooFun l).add monotoneOn_const)
  have h2 := integral_sub_isotoneProjIooFun_mul_sub_ge_zero (f := fun s ↦ j s - 1) hl
    (hj_lp.sub (memLp_const 1)) ((monotoneOn_isotoneProjIooFun l).add monotoneOn_const)
  rw [show (fun s ↦ (l s - j s) * (j s - (j s + 1))) = fun s ↦ -(l s - j s) by ext; ring,
    integral_neg] at h1
  rw [show (fun s ↦ (l s - j s) * (j s - (j s - 1))) = fun s ↦ l s - j s by ext; ring] at h2
  have hzero : ∫ s in Ioo (0 : ℝ) 1, (l s - j s) = 0 := le_antisymm (by linarith) h2
  rw [integral_sub (hl.integrable one_le_two) (hj_lp.integrable one_le_two)] at hzero; linarith

private lemma integral_sub_isotoneProjIooFun_mul_lipschitz (hl : MemLp l 2 μIoo)
    {K : ℝ≥0} (hψ : LipschitzWith K ψ) :
    ∫ s in Ioo (0 : ℝ) 1, (l s - isotoneProjIooFun l s) * ψ (isotoneProjIooFun l s) = 0 := by
  set j := isotoneProjIooFun l; have hj_lp := memLp_isotoneProjIooFun hl
  have hK : LipschitzWith (K + 1) ψ := hψ.weaken le_self_add
  set M : ℝ := ((K + 1 : ℝ≥0) : ℝ); set ε : ℝ := (2 * M)⁻¹
  have hM_ne : M ≠ 0 := by positivity
  have hε_pos : 0 < ε := by positivity
  have hεM : ε * M = (2 : ℝ)⁻¹ := by dsimp only [ε]; field_simp
  have hψj_lp : MemLp (fun s ↦ ψ (j s)) 2 μIoo :=
    ((memLp_const |ψ 0|).add (hj_lp.norm.const_mul M)).mono'
      (hK.continuous.measurable.comp (measurable_isotoneProjIooFun l)).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by
        have hdist : |ψ (j s) - ψ 0| ≤ M * |j s| := by
          simpa only [Real.dist_eq, sub_zero] using hK.dist_le_mul (j s) 0
        simp only [Pi.add_apply, Real.norm_eq_abs]
        linarith [abs_sub_abs_le_abs_sub (ψ (j s)) (ψ 0)])
  have hmono_pm : MonotoneOn (fun s ↦ j s + ε * ψ (j s)) (Ioo (0 : ℝ) 1) ∧
      MonotoneOn (fun s ↦ j s - ε * ψ (j s)) (Ioo (0 : ℝ) 1) := by
    refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩ <;>
    · have hjxy := monotoneOn_isotoneProjIooFun l hx hy hxy; have hd := hK.dist_le_mul (j y) (j x)
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hjxy)] at hd
      have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hd).1 hε_pos.le
      have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hd).2 hε_pos.le
      rw [← mul_neg, ← mul_assoc, hεM] at h1; rw [← mul_assoc, hεM] at h2; linarith
  have hp := integral_sub_isotoneProjIooFun_mul_sub_ge_zero (f := fun s ↦ j s + ε * ψ (j s))
    hl (hj_lp.add (hψj_lp.const_mul ε)) hmono_pm.1
  have hm := integral_sub_isotoneProjIooFun_mul_sub_ge_zero (f := fun s ↦ j s - ε * ψ (j s))
    hl (hj_lp.sub (hψj_lp.const_mul ε)) hmono_pm.2
  rw [show (fun s ↦ (l s - j s) * (j s - (j s + ε * ψ (j s)))) =
      fun s ↦ (-ε) * ((l s - j s) * ψ (j s)) by ext; ring, integral_const_mul] at hp
  rw [show (fun s ↦ (l s - j s) * (j s - (j s - ε * ψ (j s)))) =
      fun s ↦ ε * ((l s - j s) * ψ (j s)) by ext; ring, integral_const_mul] at hm; nlinarith

private lemma setIntegral_preimage_eq_zero_of_Ioi {g h : ℝ → ℝ} (hg : Integrable g μIoo)
    (hh : Measurable h) (huniv : ∫ s, g s ∂μIoo = 0)
    (hIoi : ∀ a : ℝ, ∫ s in h ⁻¹' Ioi a, g s ∂μIoo = 0)
    {B : Set ℝ} (hB : MeasurableSet B) : ∫ s in h ⁻¹' B, g s ∂μIoo = 0 := by
  induction B, hB using MeasurableSpace.induction_on_inter
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi ℝ))
      (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact ⟨max a b, Ioi_inter_Ioi.symm⟩) with
  | empty => simp
  | basic _ hs => obtain ⟨a, rfl⟩ := hs; exact hIoi a
  | compl B hB ih =>
    have hc := integral_add_compl (hB.preimage hh) hg
    change (∫ s in h ⁻¹' B, g s ∂μIoo) + (∫ s in h ⁻¹' Bᶜ, g s ∂μIoo) = ∫ s, g s ∂μIoo at hc
    linarith
  | iUnion v hv_disj hv_meas ih =>
    rw [preimage_iUnion, integral_iUnion (fun n ↦ (hv_meas n).preimage hh)
      (fun m n hmn ↦ (hv_disj hmn).preimage h) hg.integrableOn]; simp [ih]

private lemma setIntegral_preimage_isotoneProjIooFun_eq_zero (hl : MemLp l 2 μIoo)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ s in isotoneProjIooFun l ⁻¹' B, (l s - isotoneProjIooFun l s) ∂μIoo = 0 := by
  set j := isotoneProjIooFun l; have hj_lp := memLp_isotoneProjIooFun hl
  have hj_meas := measurable_isotoneProjIooFun l
  have hlj_int : Integrable (fun s ↦ l s - j s) μIoo := (hl.sub hj_lp).integrable one_le_two
  refine setIntegral_preimage_eq_zero_of_Ioi hlj_int hj_meas
    (by rw [integral_sub (hl.integrable one_le_two) (hj_lp.integrable one_le_two),
      setIntegral_isotoneProjIooFun_eq hl, sub_self]) (fun a ↦ ?_) hB
  let φ : ℕ → ℝ → ℝ := fun n x ↦ max 0 (min 1 (((n : ℝ) + 1) * (x - a)))
  have hφ_lip : ∀ n : ℕ, LipschitzWith ((n : ℝ≥0) + 1) (φ n) := fun n ↦ by
    refine ((LipschitzWith.of_dist_le_mul fun x y ↦ ?_).const_min 1).const_max 0
    simp only [Real.dist_eq, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, ← mul_sub,
      abs_mul, abs_of_pos (show (0 : ℝ) < n + 1 by positivity), sub_sub_sub_cancel_right, le_rfl]
  have hφ_lim : ∀ x, Tendsto (fun n ↦ φ n x) atTop (𝓝 ((Ioi a).indicator 1 x)) := fun x ↦ by
    by_cases hx : x ∈ Ioi a
    · rw [indicator_of_mem hx, Pi.one_apply]
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈(x - a)⁻¹⌉₊) fun n hn ↦ ?_
      have hd : 0 < x - a := sub_pos.mpr hx; have hn' : (x - a)⁻¹ ≤ (n : ℝ) + 1 :=
        (Nat.le_ceil _).trans ((Nat.cast_le.mpr hn).trans (by linarith))
      have hge1 : 1 ≤ ((n : ℝ) + 1) * (x - a) := by
        simpa [inv_mul_cancel₀ hd.ne'] using mul_le_mul_of_nonneg_right hn' hd.le
      dsimp only [φ]; rw [min_eq_left hge1, max_eq_right zero_le_one]
    · rw [indicator_of_notMem hx]; refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
      have hle0 : ((n : ℝ) + 1) * (x - a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (not_lt.mp hx))
      dsimp only [φ]; rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
  have htend : Tendsto (fun n ↦ ∫ s, (l s - j s) * φ n (j s) ∂μIoo) atTop
      (𝓝 (∫ s, (l s - j s) * (Ioi a).indicator 1 (j s) ∂μIoo)) :=
    tendsto_integral_of_dominated_convergence (fun s ↦ ‖l s - j s‖)
      (fun n ↦ hlj_int.aestronglyMeasurable.mul
        (((hφ_lip n).continuous.measurable.comp hj_meas).aestronglyMeasurable))
      hlj_int.norm (fun n ↦ Eventually.of_forall fun s ↦ by
        rw [norm_mul, Real.norm_of_nonneg (le_max_left _ _)]
        exact mul_le_of_le_one_right (norm_nonneg _) (max_le zero_le_one (min_le_left _ _)))
      (Eventually.of_forall fun s ↦ tendsto_const_nhds.mul (hφ_lim (j s)))
  rw [show (fun n ↦ ∫ s, (l s - j s) * φ n (j s) ∂μIoo) = fun _ ↦ 0 from
    funext fun n ↦ integral_sub_isotoneProjIooFun_mul_lipschitz hl (hφ_lip n)] at htend
  rw [← integral_indicator (measurableSet_Ioi.preimage hj_meas),
    show (j ⁻¹' Ioi a).indicator (fun s ↦ l s - j s) =
      fun s ↦ (l s - j s) * (Ioi a).indicator 1 (j s) by
      ext s; by_cases hs : j s ∈ Ioi a <;> simp [hs]]
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Cone complementarity: `∫_{(0, 1)} (l - isotoneProjIooFun l) * isotoneProjIooFun l = 0`. -/
theorem integral_sub_isotoneProjIooFun_mul_self_eq_zero
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∫ s in Ioo (0 : ℝ) 1, (l s - isotoneProjIooFun l s) * isotoneProjIooFun l s = 0 :=
  integral_sub_isotoneProjIooFun_mul_lipschitz hl LipschitzWith.id

/-- Polar-cone inequality: `∫_{(0, 1)} (l - isotoneProjIooFun l) * f ≤ 0` for monotone `f ∈ L^2`. -/
theorem integral_sub_isotoneProjIooFun_mul_le_zero
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) (hmono : MonotoneOn f (Ioo (0 : ℝ) 1)) :
    ∫ s in Ioo (0 : ℝ) 1, (l s - isotoneProjIooFun l s) * f s ≤ 0 := by
  have hlj : MemLp (fun s ↦ l s - isotoneProjIooFun l s) 2 μIoo :=
    hl.sub (memLp_isotoneProjIooFun hl)
  have hsub := integral_sub (integrableOn_Ioo_mul_of_memLp hlj (memLp_isotoneProjIooFun hl))
    (integrableOn_Ioo_mul_of_memLp hlj hf)
  have heq : ∫ s in Ioo (0 : ℝ) 1, (l s - isotoneProjIooFun l s) * (isotoneProjIooFun l s - f s) =
      ∫ s in Ioo (0 : ℝ) 1, ((l s - isotoneProjIooFun l s) * isotoneProjIooFun l s -
        (l s - isotoneProjIooFun l s) * f s) :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  linarith [integral_sub_isotoneProjIooFun_mul_sub_ge_zero hl hf hmono,
    integral_sub_isotoneProjIooFun_mul_self_eq_zero hl]

/-! ### Countable disjoint flat-interval representation -/

/-- The set of nondegenerate flat values of `isotoneProjIooFun l` on `(0, 1)`. -/
def isotoneFlatLevels (l : ℝ → ℝ) : Set ℝ :=
  {θ : ℝ | ∃ x y, x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 ∧
    x < y ∧ isotoneProjIooFun l x = θ ∧ isotoneProjIooFun l y = θ}

theorem isotoneFlatLevels_def (l : ℝ → ℝ) : isotoneFlatLevels l =
    {θ : ℝ | ∃ x y, x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 ∧
      x < y ∧ isotoneProjIooFun l x = θ ∧ isotoneProjIooFun l y = θ} := by
  unfold isotoneFlatLevels; rfl

@[simp, grind =] theorem mem_isotoneFlatLevels_iff : θ ∈ isotoneFlatLevels l ↔
    ∃ x y, x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 ∧
      x < y ∧ isotoneProjIooFun l x = θ ∧ isotoneProjIooFun l y = θ := by
  rw [isotoneFlatLevels_def]; rfl

/-- The level set `{s ∈ (0, 1) | isotoneProjIooFun l s = θ}` of `isotoneProjIooFun l` at `θ`. -/
def isotoneFlatSet (l : ℝ → ℝ) (θ : ℝ) : Set ℝ := {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s = θ}

theorem isotoneFlatSet_def (l : ℝ → ℝ) (θ : ℝ) :
    isotoneFlatSet l θ = {s ∈ Ioo (0 : ℝ) 1 | isotoneProjIooFun l s = θ} := by
  unfold isotoneFlatSet; rfl

@[simp, grind =] theorem mem_isotoneFlatSet_iff {s : ℝ} :
    s ∈ isotoneFlatSet l θ ↔ s ∈ Ioo (0 : ℝ) 1 ∧ isotoneProjIooFun l s = θ := by
  rw [isotoneFlatSet_def]; rfl

/-- `isotoneProjIooFun l` has at most countably many nondegenerate flat levels. -/
theorem countable_isotoneFlatLevels (l : ℝ → ℝ) : (isotoneFlatLevels l).Countable :=
  isotoneFlatLevels_def l ▸ (monotoneOn_isotoneProjIooFun l).countable_setOfPred_two_preimages

/-- Every level set `isotoneFlatSet l θ` is order-connected. -/
theorem ordConnected_isotoneFlatSet (l : ℝ → ℝ) (θ : ℝ) : (isotoneFlatSet l θ).OrdConnected := by
  refine ordConnected_def.mpr fun x hx y hy z hz ↦ ?_; rw [mem_isotoneFlatSet_iff] at hx hy ⊢
  have hzIoo : z ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.1.trans_le hz.1, hz.2.trans_lt hy.1.2⟩
  exact ⟨hzIoo, le_antisymm (hy.2 ▸ monotoneOn_isotoneProjIooFun l hzIoo hy.1 hz.2)
    (hx.2 ▸ monotoneOn_isotoneProjIooFun l hx.1 hzIoo hz.1)⟩

/-- Distinct levels yield disjoint level sets `isotoneFlatSet l θ`. -/
theorem pairwise_disjoint_isotoneFlatSet (l : ℝ → ℝ) :
    Pairwise (Function.onFun Disjoint (isotoneFlatSet l)) := fun _ _ hne ↦
  disjoint_left.mpr fun _ h1 h2 ↦
    hne ((mem_isotoneFlatSet_iff.mp h1).2.symm.trans (mem_isotoneFlatSet_iff.mp h2).2)

private lemma isotoneFlatSet_ae_eq_Ioo
    (hab : sInf (isotoneFlatSet l θ) < sSup (isotoneFlatSet l θ))
    (hIoo : Ioo (sInf (isotoneFlatSet l θ)) (sSup (isotoneFlatSet l θ)) ⊆ isotoneFlatSet l θ)
    (hIcc : isotoneFlatSet l θ ⊆ Icc (sInf (isotoneFlatSet l θ)) (sSup (isotoneFlatSet l θ))) :
    isotoneFlatSet l θ =ᵐ[volume] Ioo (sInf (isotoneFlatSet l θ)) (sSup (isotoneFlatSet l θ)) := by
  refine ae_eq_set.mpr ⟨?_, measure_mono_null (fun _ ht ↦ (ht.2 (hIoo ht.1)).elim) measure_empty⟩
  refine measure_mono_null (fun _ ⟨ht1, ht2⟩ ↦ ?_)
    ((to_countable {sInf (isotoneFlatSet l θ), sSup (isotoneFlatSet l θ)}).measure_zero volume)
  rw [← Icc_sdiff_Ioo_same hab.le]; exact ⟨hIcc ht1, ht2⟩

/-- Endpoint bounds, interval sandwiching, and positive Lebesgue length `b_θ - a_θ > 0`. -/
theorem isotoneFlatSet_endpoints (hθ : θ ∈ isotoneFlatLevels l) :
    0 ≤ sInf (isotoneFlatSet l θ) ∧ sInf (isotoneFlatSet l θ) < sSup (isotoneFlatSet l θ) ∧
      sSup (isotoneFlatSet l θ) ≤ 1 ∧
      Ioo (sInf (isotoneFlatSet l θ)) (sSup (isotoneFlatSet l θ)) ⊆ isotoneFlatSet l θ ∧
      isotoneFlatSet l θ ⊆ Icc (sInf (isotoneFlatSet l θ)) (sSup (isotoneFlatSet l θ)) ∧
      volume.real (isotoneFlatSet l θ) = sSup (isotoneFlatSet l θ) - sInf (isotoneFlatSet l θ) ∧
      0 < volume.real (isotoneFlatSet l θ) := by
  obtain ⟨x, y, hx, hy, hxy, hfx, hfy⟩ := mem_isotoneFlatLevels_iff.mp hθ
  have hx_m : x ∈ isotoneFlatSet l θ := mem_isotoneFlatSet_iff.mpr ⟨hx, hfx⟩
  have hy_m : y ∈ isotoneFlatSet l θ := mem_isotoneFlatSet_iff.mpr ⟨hy, hfy⟩
  have hlo : BddBelow (isotoneFlatSet l θ) := ⟨0, fun _ ht ↦ (mem_isotoneFlatSet_iff.mp ht).1.1.le⟩
  have hhi : BddAbove (isotoneFlatSet l θ) := ⟨1, fun _ ht ↦ (mem_isotoneFlatSet_iff.mp ht).1.2.le⟩
  have hab := (csInf_le hlo hx_m).trans_lt (hxy.trans_le (le_csSup hhi hy_m))
  have hIoo : Ioo (sInf (isotoneFlatSet l θ)) (sSup (isotoneFlatSet l θ)) ⊆ isotoneFlatSet l θ :=
    fun t ht ↦ by obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt ⟨x, hx_m⟩ ht.1
                  obtain ⟨v, hv, htv⟩ := exists_lt_of_lt_csSup ⟨x, hx_m⟩ ht.2
                  exact (ordConnected_isotoneFlatSet l θ).out hu hv ⟨hut.le, htv.le⟩
  have hIcc : isotoneFlatSet l θ ⊆ Icc (sInf (isotoneFlatSet l θ)) (sSup (isotoneFlatSet l θ)) :=
    fun _ ht ↦ ⟨csInf_le hlo ht, le_csSup hhi ht⟩
  have hvol : volume.real (isotoneFlatSet l θ) =
      sSup (isotoneFlatSet l θ) - sInf (isotoneFlatSet l θ) := by
    rw [measureReal_congr (isotoneFlatSet_ae_eq_Ioo hab hIoo hIcc), Real.volume_real_Ioo,
      max_eq_left (sub_pos.mpr hab).le]
  exact ⟨le_csInf ⟨x, hx_m⟩ fun _ ht ↦ (mem_isotoneFlatSet_iff.mp ht).1.1.le, hab,
    csSup_le ⟨x, hx_m⟩ fun _ ht ↦ (mem_isotoneFlatSet_iff.mp ht).1.2.le, hIoo, hIcc, hvol,
    hvol ▸ sub_pos.mpr hab⟩

/-- Local Lebesgue-mean identity for every nondegenerate flat value `θ ∈ isotoneFlatLevels l`. -/
theorem isotoneFlatLevels_eq_average (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hθ : θ ∈ isotoneFlatLevels l) :
    θ = (volume.real (isotoneFlatSet l θ))⁻¹ * ∫ s in isotoneFlatSet l θ, l s ∧
      θ = (sSup (isotoneFlatSet l θ) - sInf (isotoneFlatSet l θ))⁻¹ *
        ∫ s in Ioo (sInf (isotoneFlatSet l θ)) (sSup (isotoneFlatSet l θ)), l s := by
  obtain ⟨_, hab, _, hIoo, hIcc, hvol, hpos⟩ := isotoneFlatSet_endpoints hθ
  have horth := setIntegral_preimage_isotoneProjIooFun_eq_zero hl (measurableSet_singleton θ)
  have hres :
      μIoo.restrict (isotoneProjIooFun l ⁻¹' {θ}) = volume.restrict (isotoneFlatSet l θ) := by
    rw [Measure.restrict_restrict ((measurableSet_singleton θ).preimage
      (measurable_isotoneProjIooFun l))]; congr 1; ext s; simp [mem_isotoneFlatSet_iff, and_comm]
  rw [hres, setIntegral_congr_fun (ordConnected_isotoneFlatSet l θ).measurableSet
    (fun s hs ↦ by rw [(mem_isotoneFlatSet_iff.mp hs).2])] at horth
  have hl_int : IntegrableOn l (isotoneFlatSet l θ) volume :=
    IntegrableOn.mono_set (hl.integrable one_le_two) (fun _ hs ↦ (mem_isotoneFlatSet_iff.mp hs).1)
  have hc_int : IntegrableOn (fun _ ↦ θ) (isotoneFlatSet l θ) volume := integrableOn_const
    ((measure_lt_top_of_subset (fun _ hs ↦ (mem_isotoneFlatSet_iff.mp hs).1) (by simp)).ne)
  rw [integral_sub hl_int hc_int, setIntegral_const, smul_eq_mul] at horth
  have heq : volume.real (isotoneFlatSet l θ) * θ = ∫ s in isotoneFlatSet l θ, l s := by linarith
  have h1 : θ = (volume.real (isotoneFlatSet l θ))⁻¹ * ∫ s in isotoneFlatSet l θ, l s := by
    rw [← heq, inv_mul_cancel_left₀ hpos.ne']
  exact ⟨h1, by
    nth_rw 1 [h1]; rw [hvol, setIntegral_congr_set (isotoneFlatSet_ae_eq_Ioo hab hIoo hIcc)]⟩

/-- Pointwise unconditional summability of the flat-level indicator series at every `s : ℝ`. -/
theorem summable_isotoneFlatLevels_indicator (l : ℝ → ℝ) (s : ℝ) :
    Summable fun θ : isotoneFlatLevels l ↦ (θ.1 - l s) * (isotoneFlatSet l θ.1).indicator 1 s := by
  by_cases hs : ∃ θ₀ : isotoneFlatLevels l, s ∈ isotoneFlatSet l θ₀.1
  · obtain ⟨θ₀, hθ₀⟩ := hs; refine summable_of_ne_finset_zero (s := {θ₀}) fun θ hθ ↦ ?_
    have hnot : s ∉ isotoneFlatSet l θ.1 := fun hs' ↦ disjoint_left.mp
      (pairwise_disjoint_isotoneFlatSet l (Subtype.coe_ne_coe.mpr (Finset.mem_singleton.not.mp hθ)))
      hs' hθ₀
    rw [indicator_of_notMem hnot, mul_zero]
  · push Not at hs; exact summable_of_ne_finset_zero (s := ∅) fun θ _ ↦ by
      rw [indicator_of_notMem (hs θ), mul_zero]

/-- Countable disjoint flat-interval representation of `isotoneProjIooFun l` on `(0, 1)`. -/
theorem isotoneProjIooFun_countable_flat_intervals
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    isotoneProjIooFun l =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun s ↦
      l s + ∑' θ : isotoneFlatLevels l, (θ.1 - l s) * (isotoneFlatSet l θ.1).indicator 1 s := by
  set j := isotoneProjIooFun l; set Θ := isotoneFlatLevels l
  have hj_mono := monotoneOn_isotoneProjIooFun l; have hj_meas := measurable_isotoneProjIooFun l
  have hΘ_meas : MeasurableSet Θ := (countable_isotoneFlatLevels l).measurableSet
  set E : Set ℝ := Ioo (0 : ℝ) 1 ∩ j ⁻¹' Θᶜ
  have hE_meas : MeasurableSet E := measurableSet_Ioo.inter (hΘ_meas.compl.preimage hj_meas)
  have hE_int : Integrable (E.indicator (fun s ↦ l s - j s)) μIoo :=
    ((hl.sub (memLp_isotoneProjIooFun hl)).integrable one_le_two).indicator hE_meas
  have h_orth : ∀ A : Set ℝ, MeasurableSet A →
      ∫ s in Ioo (0 : ℝ) 1 ∩ j ⁻¹' A, (l s - j s) ∂μIoo = 0 := fun A hA ↦ by
    have hres : μIoo.restrict (Ioo (0 : ℝ) 1 ∩ j ⁻¹' A) = μIoo.restrict (j ⁻¹' A) := by
      rw [Measure.restrict_restrict (measurableSet_Ioo.inter (hA.preimage hj_meas)),
        Measure.restrict_restrict (hA.preimage hj_meas)]
      congr 1; ext; simp only [mem_inter_iff]; tauto
    rw [hres]; exact setIntegral_preimage_isotoneProjIooFun_eq_zero hl hA
  have hE_Ioi : ∀ a : ℝ, ∫ s in Ioi a, E.indicator (fun t ↦ l t - j t) s ∂μIoo = 0 := fun a ↦ by
    let T : Set ℝ := Θᶜ ∩ if a ≤ 0 then univ else if a < 1 then Ioi (j a) else ∅
    have hT_meas : MeasurableSet T := hΘ_meas.compl.inter (by
      split_ifs <;> [exact MeasurableSet.univ; exact measurableSet_Ioi; exact MeasurableSet.empty])
    have hset_eq : E ∩ Ioi a = Ioo (0 : ℝ) 1 ∩ j ⁻¹' T := by
      ext s; refine ⟨fun ⟨⟨hsIoo, hsΘ⟩, has⟩ ↦ ⟨hsIoo, hsΘ, ?_⟩,
        fun ⟨hsIoo, hsΘ, hTa⟩ ↦ ⟨⟨hsIoo, hsΘ⟩, ?_⟩⟩
      · split_ifs with ha0 ha1
        · trivial
        · refine lt_of_le_of_ne (hj_mono ⟨not_le.mp ha0, ha1⟩ hsIoo has.le) fun heq ↦ hsΘ ?_
          exact mem_isotoneFlatLevels_iff.mpr ⟨a, s, ⟨not_le.mp ha0, ha1⟩, hsIoo, has, heq, rfl⟩
        · linarith [hsIoo.2, show a < s from has]
      · split_ifs at hTa with ha0 ha1
        · exact ha0.trans_lt hsIoo.1
        · by_contra hle; exact not_le.mpr hTa (hj_mono hsIoo ⟨not_le.mp ha0, ha1⟩ (not_lt.mp hle))
        · exact hTa.elim
    rw [← integral_indicator measurableSet_Ioi,
      show (Ioi a).indicator (E.indicator (fun t ↦ l t - j t)) =
        (E ∩ Ioi a).indicator (fun t ↦ l t - j t) by
        ext s; by_cases h1 : s ∈ Ioi a <;> by_cases h2 : s ∈ E <;> simp [h1, h2],
      hset_eq, integral_indicator (measurableSet_Ioo.inter (hT_meas.preimage hj_meas))]
    exact h_orth T hT_meas
  have hE_ae := hE_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun B hB _ ↦
    setIntegral_preimage_eq_zero_of_Ioi hE_int measurable_id
      (by rw [integral_indicator hE_meas]; exact h_orth Θᶜ hΘ_meas.compl) hE_Ioi hB
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hE_ae] with s hsIoo hsE0
  by_cases hsΘ : j s ∈ Θ
  · rw [tsum_eq_single ⟨j s, hsΘ⟩]
    · have hmem : s ∈ isotoneFlatSet l (j s) := mem_isotoneFlatSet_iff.mpr ⟨hsIoo, rfl⟩
      rw [indicator_of_mem hmem, Pi.one_apply, mul_one]; ring
    · intro θ hne; rw [indicator_of_notMem
        (fun h ↦ hne (Subtype.ext (mem_isotoneFlatSet_iff.mp h).2.symm)), mul_zero]
  · have hsE : s ∈ E := ⟨hsIoo, hsΘ⟩
    have hls : l s - j s = 0 := by rw [← indicator_of_mem hsE (f := fun t ↦ l t - j t)]; exact hsE0
    have hnot : ∀ θ : Θ, (isotoneFlatSet l θ.1).indicator (1 : ℝ → ℝ) s = 0 := fun θ ↦
      indicator_of_notMem (fun h ↦ hsΘ (by
        change isotoneProjIooFun l s ∈ Θ; rw [(mem_isotoneFlatSet_iff.mp h).2]; exact θ.2)) 1
    simp only [hnot, mul_zero, tsum_zero, add_zero]; linarith

/-- Orthogonality of `l - isotoneProjIooFun l` against any `ψ : ℝ → ℝ` for which
`(l - isotoneProjIooFun l) * (ψ ∘ isotoneProjIooFun l)` is integrable on `(0, 1)`. -/
theorem integral_sub_isotoneProjIooFun_mul_comp_eq_zero {l ψ : ℝ → ℝ}
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hint : IntegrableOn (fun s ↦ (l s - isotoneProjIooFun l s) * ψ (isotoneProjIooFun l s))
      (Ioo (0 : ℝ) 1)) :
    ∫ s in Ioo (0 : ℝ) 1, (l s - isotoneProjIooFun l s) * ψ (isotoneProjIooFun l s) = 0 := by
  set j := isotoneProjIooFun l; set Θ := isotoneFlatLevels l
  set f : ℝ → ℝ := fun s ↦ (l s - j s) * ψ (j s)
  have hj_meas := measurable_isotoneProjIooFun l
  have : Countable Θ := (countable_isotoneFlatLevels l).to_subtype
  let U : Set ℝ := ⋃ θ : Θ, isotoneFlatSet l θ.1
  have hS_meas : ∀ θ : Θ, MeasurableSet (isotoneFlatSet l θ.1) := fun θ ↦
    (ordConnected_isotoneFlatSet l θ.1).measurableSet
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hS_meas
  have hU_sub : U ⊆ Ioo (0 : ℝ) 1 := iUnion_subset fun θ _ hs ↦ (mem_isotoneFlatSet_iff.mp hs).1
  have hdisj_U : Disjoint U (Ioo (0 : ℝ) 1 \ U) := disjoint_sdiff_self_right
  have hunion : U ∪ (Ioo (0 : ℝ) 1 \ U) = Ioo (0 : ℝ) 1 := union_sdiff_cancel hU_sub
  have hE_ae : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1 \ U), f s = 0 := by
    have hae := ae_restrict_of_ae_restrict_of_subset
      (sdiff_subset : Ioo (0 : ℝ) 1 \ U ⊆ Ioo (0 : ℝ) 1)
      (isotoneProjIooFun_countable_flat_intervals hl)
    filter_upwards [hae, ae_restrict_mem (measurableSet_Ioo.diff hU_meas)] with s hs_eq hs_mem
    have hnot : ∀ θ : Θ, (isotoneFlatSet l θ.1).indicator (1 : ℝ → ℝ) s = 0 := fun θ ↦
      indicator_of_notMem (fun h ↦ hs_mem.2 (mem_iUnion.mpr ⟨θ, h⟩)) 1
    simp only [hnot, mul_zero, tsum_zero, add_zero] at hs_eq
    dsimp only [f]; rw [← hs_eq, sub_self, zero_mul]
  have hE_int : ∫ s in Ioo (0 : ℝ) 1 \ U, f s = 0 := setIntegral_eq_zero_of_ae_eq_zero
    ((ae_restrict_iff' (measurableSet_Ioo.diff hU_meas)).mp hE_ae)
  have hpair : Pairwise (Function.onFun Disjoint fun θ : Θ ↦ isotoneFlatSet l θ.1) :=
    fun θ₁ θ₂ hne ↦ pairwise_disjoint_isotoneFlatSet l (fun heq ↦ hne (Subtype.ext heq))
  have h_flat : ∀ θ : Θ, ∫ s in isotoneFlatSet l θ.1, f s = 0 := fun θ ↦ by
    have hres : μIoo.restrict (isotoneProjIooFun l ⁻¹' {θ.1}) =
        volume.restrict (isotoneFlatSet l θ.1) := by
      rw [Measure.restrict_restrict ((measurableSet_singleton θ.1).preimage hj_meas)]
      congr 1; ext s; simp [mem_isotoneFlatSet_iff, and_comm]
    have horth := setIntegral_preimage_isotoneProjIooFun_eq_zero hl (measurableSet_singleton θ.1)
    rw [hres] at horth
    rw [setIntegral_congr_fun (hS_meas θ) (fun s hs ↦ show f s = ψ θ.1 * (l s - j s) by
      dsimp only [f]; rw [show j s = θ.1 from (mem_isotoneFlatSet_iff.mp hs).2, mul_comm]),
      integral_const_mul, horth, mul_zero]
  rw [← hunion, setIntegral_union hdisj_U (measurableSet_Ioo.diff hU_meas)
    (hint.mono_set hU_sub) (hint.mono_set sdiff_subset), hE_int, add_zero,
    integral_iUnion hS_meas hpair (hint.mono_set hU_sub)]
  simp [h_flat]

/-- Orthogonality of `l - isotoneProjIooFun l` against `ψ ∘ isotoneProjIooFun l ∈ L^2((0, 1))`. -/
theorem integral_sub_isotoneProjIooFun_mul_comp_eq_zero_of_memLp {l ψ : ℝ → ℝ}
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hψ_lp : MemLp (fun s ↦ ψ (isotoneProjIooFun l s)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∫ s in Ioo (0 : ℝ) 1, (l s - isotoneProjIooFun l s) * ψ (isotoneProjIooFun l s) = 0 :=
  integral_sub_isotoneProjIooFun_mul_comp_eq_zero hl
    (integrableOn_Ioo_mul_of_memLp (hl.sub (memLp_isotoneProjIooFun hl)) hψ_lp)
end FunLevel
end ProbabilityTheory
