module

public import PaperLib.MeasureTheory.Function.PseudoRearrangement
public import Mathlib.Analysis.BoundedVariation

-- Proof-only: smooth compactly supported density in Lᵖ and Hölder's inequality.
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Equimeasurable Approximation of Alvino–Trombetti Pseudo-Rearrangements

Given an Alvino–Trombetti nested family `D : ℝ → Set α` on a finite measure space `(α, μ)` with
`M = μ.real Set.univ` and an auxiliary weight `f : α → ℝ`, the signed dyadic sequence
`dyadicEquimeasurableSeq μ D f k` places on each open dyadic subinterval
`(j * (M / 2 ^ k), (j + 1) * (M / 2 ^ k))` (`j < 2 ^ k`) the decreasing rearrangement of `f⁺` from
the left minus the reflected decreasing rearrangement of `f⁻` from the right on the corresponding
slice `D ((j + 1) * (M / 2 ^ k)) \ D (j * (M / 2 ^ k))`.

Because the strict positivity sets of `f⁺` and `f⁻` on each slice are disjoint, at every point in
each open dyadic subinterval at least one of the two rearrangement terms vanishes. Consequently each
`dyadicEquimeasurableSeq μ D f k` has the exact same distribution function, decreasing
rearrangement, and `Lᵖ` seminorms on `(0, M)` as `f` on `(α, μ)`, matches the cell integrals of
`pseudoRearrangement μ D f` on all coarser dyadic partitions, converges against every test function
of bounded variation on `(0, M)` whenever `f ∈ L¹(μ)`, and converges weakly in `Lᵖ(0, M)` whenever
`1 < p < ∞` and `f ∈ Lᵖ(μ)`.

## Main declarations

* `dyadicEquimeasurableSeq`, `measurable_dyadicEquimeasurableSeq`, `dyadicEquimeasurableSeq_nonneg`.
* `distributionFun_dyadicEquimeasurableSeq`, `decreasingRearrangementReal_dyadicEquimeasurableSeq`,
  `eLpNorm_dyadicEquimeasurableSeq`, `memLp_dyadicEquimeasurableSeq_iff`,
  `integrableOn_dyadicEquimeasurableSeq`.
* `setIntegral_dyadicEquimeasurableSeq_Ioo`, `setIntegral_pseudoRearrangement_Ioo_sdiff`,
  `setIntegral_dyadicEquimeasurableSeq_eq_pseudoRearrangement`.
* `tendsto_integral_dyadicEquimeasurableSeq_mul_of_boundedVariationOn`,
  `tendsto_integral_dyadicEquimeasurableSeq_mul_of_memLp`, `exists_equimeasurable_weak_approx`.
* `plateauExampleFun`, `isPseudoRearrangementFamily_plateauExampleFun`,
  `not_isPseudoRearrangementFamily_plateauExampleFun_empty`,
  `setIntegral_pseudoRearrangement_plateauExampleFun_id`.
-/

@[expose] public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

section DyadicSequence

variable {α : Type*} [MeasurableSpace α]

/-- The **Alvino–Trombetti signed dyadic equimeasurable sequence** associated to `D : ℝ → Set α` and
`f : α → ℝ` on `(α, μ)`. On each open dyadic subinterval `(j * δ, (j + 1) * δ)` (`j < 2 ^ k`,
`δ = μ.real Set.univ / 2 ^ k`), it evaluates the decreasing rearrangement of `max (f ·) 0` at
`s - j * δ` minus that of `max (-f ·) 0` at `δ - (s - j * δ)` on `D ((j + 1) * δ) \ D (j * δ)`. -/
def dyadicEquimeasurableSeq (μ : Measure α) (D : ℝ → Set α) (f : α → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ k),
    (Ioo ((j : ℝ) * (μ.real univ / (2 : ℝ) ^ k))
      (((j : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k))).indicator (fun u ↦
        decreasingRearrangementReal
          (μ.restrict (D (((j : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k)) \
            D ((j : ℝ) * (μ.real univ / (2 : ℝ) ^ k))))
          (fun x ↦ max (f x) 0) (u - (j : ℝ) * (μ.real univ / (2 : ℝ) ^ k)) -
        decreasingRearrangementReal
          (μ.restrict (D (((j : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k)) \
            D ((j : ℝ) * (μ.real univ / (2 : ℝ) ^ k))))
          (fun x ↦ max (-f x) 0)
          (μ.real univ / (2 : ℝ) ^ k - (u - (j : ℝ) * (μ.real univ / (2 : ℝ) ^ k)))) s

/-- Definitional unfolding of `MeasureTheory.dyadicEquimeasurableSeq`. -/
theorem dyadicEquimeasurableSeq_def
    (μ : Measure α) (D : ℝ → Set α) (f : α → ℝ) (k : ℕ) (s : ℝ) :
    dyadicEquimeasurableSeq μ D f k s = ∑ j ∈ Finset.range (2 ^ k),
      (Ioo ((j : ℝ) * (μ.real univ / (2 : ℝ) ^ k))
        (((j : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k))).indicator (fun u ↦
          decreasingRearrangementReal
            (μ.restrict (D (((j : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k)) \
              D ((j : ℝ) * (μ.real univ / (2 : ℝ) ^ k))))
            (fun x ↦ max (f x) 0) (u - (j : ℝ) * (μ.real univ / (2 : ℝ) ^ k)) -
          decreasingRearrangementReal
            (μ.restrict (D (((j : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k)) \
              D ((j : ℝ) * (μ.real univ / (2 : ℝ) ^ k))))
            (fun x ↦ max (-f x) 0)
            (μ.real univ / (2 : ℝ) ^ k - (u - (j : ℝ) * (μ.real univ / (2 : ℝ) ^ k)))) s := (rfl)

private lemma dyadicIoo_disjoint {δ : ℝ} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Ioo ((i : ℝ) * δ) (((i : ℝ) + 1) * δ))
      (Ioo ((j : ℝ) * δ) (((j : ℝ) + 1) * δ)) := by
  refine disjoint_left.2 fun s hs1 hs2 ↦ ?_
  have hδ : 0 ≤ δ := by linarith [hs1.1.trans hs1.2]
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hs1.2.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hδ)).not_gt hs2.1
  · exact (hs2.2.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hδ)).not_gt hs1.1

private lemma dyadicIoo_subset_Ioo {M : ℝ} {k j : ℕ} (hj : j < 2 ^ k) :
    Ioo ((j : ℝ) * (M / (2 : ℝ) ^ k)) (((j : ℝ) + 1) * (M / (2 : ℝ) ^ k)) ⊆ Ioo 0 M :=
  fun s hs ↦ by
    have hδ : 0 ≤ M / (2 : ℝ) ^ k := by linarith [hs.1.trans hs.2]
    have hj1 : (j : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.succ_le_of_lt hj
    exact ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg j) hδ) hs.1, hs.2.trans_le
      ((mul_le_mul_of_nonneg_right hj1 hδ).trans_eq (mul_div_cancel₀ M (by positivity)))⟩

/-- Evaluation of `dyadicEquimeasurableSeq` on the `j`-th open dyadic subinterval. -/
theorem dyadicEquimeasurableSeq_of_mem_Ioo (μ : Measure α) (D : ℝ → Set α) (f : α → ℝ)
    {k j : ℕ} (hj : j < 2 ^ k) {s : ℝ}
    (hs : s ∈ Ioo ((j : ℝ) * (μ.real univ / (2 : ℝ) ^ k))
      (((j : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k))) :
    dyadicEquimeasurableSeq μ D f k s =
      decreasingRearrangementReal
        (μ.restrict (D (((j : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k)) \
          D ((j : ℝ) * (μ.real univ / (2 : ℝ) ^ k))))
        (fun x ↦ max (f x) 0) (s - (j : ℝ) * (μ.real univ / (2 : ℝ) ^ k)) -
      decreasingRearrangementReal
        (μ.restrict (D (((j : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k)) \
          D ((j : ℝ) * (μ.real univ / (2 : ℝ) ^ k))))
        (fun x ↦ max (-f x) 0)
        (μ.real univ / (2 : ℝ) ^ k - (s - (j : ℝ) * (μ.real univ / (2 : ℝ) ^ k))) := by
  rw [dyadicEquimeasurableSeq_def, Finset.sum_eq_single j (fun _ _ hij ↦
    indicator_of_notMem (disjoint_left.1 (dyadicIoo_disjoint hij.symm) hs) _)
    (fun hnot ↦ (hnot (Finset.mem_range.2 hj)).elim), indicator_of_mem hs]

@[simp, grind =]
theorem dyadicEquimeasurableSeq_of_nonpos (μ : Measure α) (D : ℝ → Set α) (f : α → ℝ) (k : ℕ)
    {s : ℝ} (hs : s ≤ 0) : dyadicEquimeasurableSeq μ D f k s = 0 :=
  Finset.sum_eq_zero fun _ hj ↦ indicator_of_notMem
    (fun h ↦ (dyadicIoo_subset_Ioo (Finset.mem_range.1 hj) h).1.not_ge hs) _

@[simp, grind =]
theorem dyadicEquimeasurableSeq_of_measureReal_univ_le
    (μ : Measure α) (D : ℝ → Set α) (f : α → ℝ) (k : ℕ) {s : ℝ} (hs : μ.real univ ≤ s) :
    dyadicEquimeasurableSeq μ D f k s = 0 :=
  Finset.sum_eq_zero fun _ hj ↦ indicator_of_notMem
    (fun h ↦ (dyadicIoo_subset_Ioo (Finset.mem_range.1 hj) h).2.not_ge hs) _

private lemma decreasingRearrangementReal_zero (ν : Measure α) (s : ℝ) :
    decreasingRearrangementReal ν (fun _ ↦ (0 : ℝ)) s = 0 := by
  have h0 : essSup (fun _ : α ↦ ENNReal.ofReal |(0 : ℝ)|) ν = 0 :=
    le_antisymm (essSup_le_of_ae_le 0 (Eventually.of_forall fun _ ↦ by simp)) bot_le
  rw [decreasingRearrangementReal_def, nonpos_iff_eq_zero.1
    ((ν.decreasingRearrangement_le_essSup _ s).trans_eq h0), ENNReal.toReal_zero]

@[simp, grind =]
theorem dyadicEquimeasurableSeq_zero_fun (μ : Measure α) (D : ℝ → Set α) (k : ℕ) (s : ℝ) :
    dyadicEquimeasurableSeq μ D (fun _ ↦ 0) k s = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ by simp [decreasingRearrangementReal_zero]

/-- Each term of the signed dyadic equimeasurable sequence is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_dyadicEquimeasurableSeq (μ : Measure α) (D : ℝ → Set α) (f : α → ℝ) (k : ℕ) :
    Measurable (dyadicEquimeasurableSeq μ D f k) :=
  Finset.measurable_sum _ fun _ _ ↦ Measurable.indicator
    (((measurable_decreasingRearrangementReal _ _).comp (measurable_id.sub measurable_const)).sub
      ((measurable_decreasingRearrangementReal _ _).comp
        (measurable_const.sub (measurable_id.sub measurable_const)))) measurableSet_Ioo

/-- `dyadicEquimeasurableSeq` depends on `f` only up to `μ`-almost everywhere equality. -/
theorem dyadicEquimeasurableSeq_congr_ae {μ : Measure α} {D : ℝ → Set α} {f g : α → ℝ}
    (hfg : f =ᵐ[μ] g) (k : ℕ) :
    dyadicEquimeasurableSeq μ D f k = dyadicEquimeasurableSeq μ D g k := by
  ext s; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; ext u
  let ν := μ.restrict (D (((j : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k)) \
    D ((j : ℝ) * (μ.real univ / (2 : ℝ) ^ k)))
  have hp : (fun x ↦ max (f x) 0) =ᵐ[ν] (fun x ↦ max (g x) 0) :=
    (ae_restrict_of_ae hfg).mono fun _ hx ↦ by simp [hx]
  have hn : (fun x ↦ max (-f x) 0) =ᵐ[ν] (fun x ↦ max (-g x) 0) :=
    (ae_restrict_of_ae hfg).mono fun _ hx ↦ by simp [hx]
  rw [decreasingRearrangementReal_congr_ae _ hp, decreasingRearrangementReal_congr_ae _ hn]

/-- Nonnegativity preservation: if `0 ≤ᵐ[μ] f`, then `dyadicEquimeasurableSeq μ D f k s ≥ 0`. -/
theorem dyadicEquimeasurableSeq_nonneg {μ : Measure α} {D : ℝ → Set α} {f : α → ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (k : ℕ) (s : ℝ) : 0 ≤ dyadicEquimeasurableSeq μ D f k s :=
  Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ by
    rw [decreasingRearrangementReal_congr_ae _ ((ae_restrict_of_ae hf0).mono fun _ hx ↦
      max_eq_right (neg_nonpos.2 hx)), decreasingRearrangementReal_zero, sub_zero]
    exact decreasingRearrangementReal_nonneg _ _ _) s

end DyadicSequence

section Equimeasurability

variable {α : Type*} [MeasurableSpace α]

private lemma measure_eq_zero_of_measureReal_univ {μ : Measure α} [IsFiniteMeasure μ]
    (h0 : μ.real univ = 0) : μ = 0 := Measure.measure_univ_eq_zero.1 <| by
  have h := ENNReal.ofReal_toReal (measure_ne_top μ univ)
  rw [← Measure.real, h0, ENNReal.ofReal_zero] at h; exact h.symm

private lemma measurableSet_lt_abs {β : Type*} [MeasurableSpace β] {h : β → ℝ}
    (hh : Measurable h) (t : ℝ) : MeasurableSet {x | t < |h x|} :=
  measurableSet_lt measurable_const hh.norm

private def cellRearr (ν : Measure α) (f : α → ℝ) (δ u : ℝ) : ℝ :=
  decreasingRearrangementReal ν (fun x ↦ max (f x) 0) u -
    decreasingRearrangementReal ν (fun x ↦ max (-f x) 0) (δ - u)

omit [MeasurableSpace α] in
private lemma setOf_lt_abs_posPart (g : α → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    {x | t < |max (g x) 0|} = {x | t < g x} := ext fun x ↦ by
  simp only [mem_ofPred_eq, abs_of_nonneg (le_max_right (g x) 0)]
  exact ⟨fun h ↦ (lt_max_iff.1 h).resolve_right ht.not_gt, fun h ↦ lt_max_of_lt_left h⟩

private lemma distributionFun_posPart_add_negPart {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : Measurable f) {t : ℝ} (ht : 0 ≤ t) :
    distributionFun ν (fun x ↦ max (f x) 0) t +
      distributionFun ν (fun x ↦ max (-f x) 0) t = distributionFun ν f t := by
  have hdisj : Disjoint {x | t < f x} {x | t < -f x} :=
    disjoint_left.2 fun _ (h1 : t < _) (h2 : t < -_) ↦ by linarith
  rw [distributionFun_def, distributionFun_def, setOf_lt_abs_posPart f ht,
    setOf_lt_abs_posPart (fun x ↦ -f x) ht,
    ← measureReal_union hdisj (measurableSet_lt measurable_const hf.neg),
    distributionFun_def, show {x | t < f x} ∪ {x | t < -f x} = {x | t < |f x|} from
      ext fun _ ↦ by simp [lt_abs]]

private lemma cellRearr_orthog {ν : Measure α} [IsFiniteMeasure ν] {f : α → ℝ}
    (hf : Measurable f) {δ : ℝ} (hδ : ν.real univ = δ) {u : ℝ} (hu : u ∈ Ioo 0 δ) :
    decreasingRearrangementReal ν (fun x ↦ max (f x) 0) u = 0 ∨
      decreasingRearrangementReal ν (fun x ↦ max (-f x) 0) (δ - u) = 0 := by
  let fPos : α → ℝ := fun x ↦ max (f x) 0; let fNeg : α → ℝ := fun x ↦ max (-f x) 0
  have hmp : Measurable fPos := hf.max measurable_const
  have hmn : Measurable fNeg := hf.neg.max measurable_const
  have hab : distributionFun ν fPos 0 + distributionFun ν fNeg 0 ≤ δ :=
    (distributionFun_posPart_add_negPart hf le_rfl).trans_le
      ((distributionFun_le_measureReal_univ ν f 0).trans_eq hδ)
  rcases le_or_gt (distributionFun ν fPos 0) u with hau | hua
  · exact Or.inl (le_antisymm
      ((decreasingRearrangementReal_le_iff ν hmp.aemeasurable hu.1 le_rfl).2 hau)
      (decreasingRearrangementReal_nonneg ν fPos u))
  · exact Or.inr (le_antisymm
      ((decreasingRearrangementReal_le_iff ν hmn.aemeasurable (sub_pos.2 hu.2) le_rfl).2
        (by linarith))
      (decreasingRearrangementReal_nonneg ν fNeg (δ - u)))

private lemma measureReal_cellRearr_gt {ν : Measure α} [IsFiniteMeasure ν] {f : α → ℝ}
    (hf : Measurable f) {δ : ℝ} (hδ : ν.real univ = δ) {t : ℝ} (ht : 0 ≤ t) :
    (volume.restrict (Ioo 0 δ)).real {u | t < |cellRearr ν f δ u|} = distributionFun ν f t := by
  let fPos : α → ℝ := fun x ↦ max (f x) 0; let fNeg : α → ℝ := fun x ↦ max (-f x) 0
  have hmp : Measurable fPos := hf.max measurable_const
  have hmn : Measurable fNeg := hf.neg.max measurable_const
  let ap := distributionFun ν fPos t; let an := distributionFun ν fNeg t
  have hap0 := distributionFun_nonneg ν fPos t; have han0 := distributionFun_nonneg ν fNeg t
  have hapδ := (distributionFun_le_measureReal_univ ν fPos t).trans_eq hδ
  have hanδ := (distributionFun_le_measureReal_univ ν fNeg t).trans_eq hδ
  have hset : {u | t < |cellRearr ν f δ u|} ∩ Ioo 0 δ = Ioo 0 ap ∪ Ioo (δ - an) δ := by
    ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_union]
    refine ⟨fun ⟨hgt, hu0, huδ⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases cellRearr_orthog hf hδ ⟨hu0, huδ⟩ with hp0 | hn0
      · rw [cellRearr, hp0, zero_sub, abs_neg,
          abs_of_nonneg (decreasingRearrangementReal_nonneg _ _ _),
          lt_decreasingRearrangementReal_iff ν hmn.aemeasurable (sub_pos.2 huδ) ht] at hgt
        exact Or.inr ⟨by linarith, huδ⟩
      · rw [cellRearr, hn0, sub_zero,
          abs_of_nonneg (decreasingRearrangementReal_nonneg _ _ _),
          lt_decreasingRearrangementReal_iff ν hmp.aemeasurable hu0 ht] at hgt
        exact Or.inl ⟨hu0, hgt⟩
    · rcases h with ⟨hu0, huap⟩ | ⟨huan, huδ⟩
      · have huδ : u < δ := huap.trans_le hapδ
        have hpg := (lt_decreasingRearrangementReal_iff ν hmp.aemeasurable hu0 ht).2 huap
        rcases cellRearr_orthog hf hδ ⟨hu0, huδ⟩ with hp0 | hn0; · linarith
        refine ⟨?_, hu0, huδ⟩
        rw [cellRearr, hn0, sub_zero, abs_of_nonneg (ht.trans hpg.le)]; exact hpg
      · have hu0 : 0 < u := (sub_nonneg.2 hanδ).trans_lt huan
        have hng := (lt_decreasingRearrangementReal_iff ν hmn.aemeasurable
          (sub_pos.2 huδ) ht).2 (by linarith)
        rcases cellRearr_orthog hf hδ ⟨hu0, huδ⟩ with hp0 | hn0
        · refine ⟨?_, hu0, huδ⟩
          rw [cellRearr, hp0, zero_sub, abs_neg, abs_of_nonneg (ht.trans hng.le)]; exact hng
        · linarith
  have hap_an : ap + an = distributionFun ν f t := distributionFun_posPart_add_negPart hf ht
  have hap_le : ap ≤ δ - an := by linarith [(distributionFun_le_measureReal_univ ν f t).trans_eq hδ]
  have hdisj_u : Disjoint (Ioo 0 ap) (Ioo (δ - an) δ) :=
    disjoint_left.2 fun _ hu1 hu2 ↦ (hu1.2.trans_le hap_le).not_gt hu2.1
  have hm_cell : Measurable (cellRearr ν f δ) :=
    (measurable_decreasingRearrangementReal ν fPos).sub
      ((measurable_decreasingRearrangementReal ν fNeg).comp (measurable_const.sub measurable_id))
  rw [measureReal_restrict_apply (measurableSet_lt_abs hm_cell t), hset,
    measureReal_union hdisj_u measurableSet_Ioo (by simp [Real.volume_Ioo])
      (by simp [Real.volume_Ioo]), Real.volume_real_Ioo, Real.volume_real_Ioo, sub_zero,
    max_eq_left hap0, show δ - (δ - an) = an by ring, max_eq_left han0, hap_an]

omit [MeasurableSpace α] in
private lemma biUnion_range_sdiff_eq {E : ℕ → Set α} {a : ℕ} :
    ∀ N : ℕ, (∀ i ≤ N, ∀ j ≤ N, i ≤ j → E (a + i) ⊆ E (a + j)) →
      (⋃ r ∈ Finset.range N, (E (a + r + 1) \ E (a + r))) = E (a + N) \ E a
  | 0, _ => by simp
  | N + 1, hmono => by
    have hIH := biUnion_range_sdiff_eq N
      (fun i hi j hj hij ↦ hmono i (Nat.le_succ_of_le hi) j (Nat.le_succ_of_le hj) hij)
    have h1 : E a ⊆ E (a + N) := by
      simpa using hmono 0 (Nat.zero_le _) N (Nat.le_succ N) (Nat.zero_le N)
    have h2 : E (a + N) ⊆ E (a + N + 1) := hmono N (Nat.le_succ N) (N + 1) le_rfl (Nat.le_succ N)
    rw [Finset.range_add_one, Finset.set_biUnion_insert, hIH]
    ext x; simp only [mem_union, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun ⟨hx1, hx2⟩ ↦ ⟨hx1, fun hxa ↦ hx2 (h1 hxa)⟩)
        (fun ⟨hx1, hx2⟩ ↦ ⟨h2 hx1, hx2⟩),
      fun ⟨hx1, hx2⟩ ↦ by
        by_cases hxN : x ∈ E (a + N); exacts [Or.inr ⟨hxN, hx2⟩, Or.inl ⟨hx1, hxN⟩]⟩

omit [MeasurableSpace α] in
private lemma pairwiseDisjoint_sdiff {E : ℕ → Set α} {a N : ℕ}
    (hmono : ∀ i ≤ N, ∀ j ≤ N, i ≤ j → E (a + i) ⊆ E (a + j)) :
    (↑(Finset.range N) : Set ℕ).PairwiseDisjoint (fun r ↦ E (a + r + 1) \ E (a + r)) := by
  intro i hi j hj hij; rw [Finset.mem_coe, Finset.mem_range] at hi hj
  refine disjoint_left.2 fun _ hx1 hx2 ↦ ?_
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hx2.2 (hmono (i + 1) hi j hj.le hlt hx1.1)
  · exact hx1.2 (hmono (j + 1) hj i hi.le hgt hx2.1)

private lemma biUnion_range_Ioo_ae_eq {δ : ℝ} (hδ : 0 < δ) (a : ℕ) :
    ∀ N : ℕ, (⋃ r ∈ Finset.range N,
      Ioo (((a + r : ℕ) : ℝ) * δ) (((a + r + 1 : ℕ) : ℝ) * δ) : Set ℝ) =ᵐ[volume]
      Ioo ((a : ℝ) * δ) (((a + N : ℕ) : ℝ) * δ)
  | 0 => by simp
  | N + 1 => by
    rcases eq_or_ne N 0 with rfl | hN; · simp [Finset.range_one]
    have hIH := biUnion_range_Ioo_ae_eq hδ a N
    rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm, ← Nat.add_assoc]
    have h1 : ((a : ℝ) * δ) < (((a + N : ℕ) : ℝ) * δ) :=
      mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hN)) hδ
    have h2 : (((a + N : ℕ) : ℝ) * δ) < (((a + N + 1 : ℕ) : ℝ) * δ) :=
      mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self (a + N)) hδ
    exact (hIH.union EventuallyEqSet.rfl).trans <|
      (Ioo_ae_eq_Ioc.union EventuallyEqSet.rfl).trans (by rw [Ioc_union_Ioo_eq_Ioo h1.le h2])

private lemma biUnion_dyadicIoo_ae_eq {M : ℝ} (hM : 0 < M) (k : ℕ) :
    (⋃ j ∈ Finset.range (2 ^ k),
      Ioo ((j : ℝ) * (M / (2 : ℝ) ^ k)) (((j : ℝ) + 1) * (M / (2 : ℝ) ^ k)) : Set ℝ) =ᵐ[volume]
      Ioo 0 M := by
  have h := biUnion_range_Ioo_ae_eq (div_pos hM (by positivity) : 0 < M / (2 : ℝ) ^ k) 0 (2 ^ k)
  have htop : (((0 + 2 ^ k : ℕ) : ℝ) * (M / (2 : ℝ) ^ k)) = M := by
    rw [zero_add, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ M (by positivity)]
  rw [Nat.cast_zero, zero_mul, htop] at h
  exact (EventuallyEqSet.of_eq (by ext; simp [zero_add, Nat.cast_add, Nat.cast_one])).trans h

private lemma dyadicEndpoint_mem_Icc {M : ℝ} (hM : 0 ≤ M) {k j : ℕ} (hj : j ≤ 2 ^ k) :
    (j : ℝ) * (M / (2 : ℝ) ^ k) ∈ Icc 0 M :=
  ⟨mul_nonneg (Nat.cast_nonneg j) (div_nonneg hM (by positivity)),
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (div_nonneg hM (by positivity))).trans_eq
      (mul_div_cancel₀ M (by positivity))⟩

private lemma measureReal_dyadicSlice {μ : Measure α} [IsFiniteMeasure μ] {u₀ : α → ℝ}
    {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u₀ D) {k j : ℕ} (hj : j < 2 ^ k) :
    μ.real (D (((j : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k)) \
      D ((j : ℝ) * (μ.real univ / (2 : ℝ) ^ k))) = μ.real univ / (2 : ℝ) ^ k := by
  have hM : 0 ≤ μ.real univ := measureReal_nonneg; have ha := dyadicEndpoint_mem_Icc hM hj.le
  have hb : ((j : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k) ∈ Icc 0 (μ.real univ) := by
    simpa [Nat.cast_add, Nat.cast_one] using dyadicEndpoint_mem_Icc hM (Nat.succ_le_of_lt hj)
  have hab : (j : ℝ) * (μ.real univ / (2 : ℝ) ^ k) ≤
      ((j : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k) := by
    have : 0 ≤ μ.real univ / (2 : ℝ) ^ k := div_nonneg hM (by positivity)
    linarith
  rw [measureReal_sdiff (hD.mono ha hb hab) (hD.measurableSet ha),
    hD.measureReal_eq hb, hD.measureReal_eq ha]; ring

private lemma measurePreserving_restrict_Ioo {f : ℝ → ℝ} (hmp : MeasurePreserving f volume volume)
    {a b c d : ℝ} (hpre : f ⁻¹' Ioo c d = Ioo a b) :
    MeasurePreserving f (volume.restrict (Ioo a b)) (volume.restrict (Ioo c d)) :=
  ⟨hmp.measurable, by
    calc Measure.map f (volume.restrict (Ioo a b))
        = Measure.map f (volume.restrict (f ⁻¹' Ioo c d)) := by rw [hpre]
      _ = (Measure.map f volume).restrict (Ioo c d) :=
          (Measure.restrict_map hmp.measurable measurableSet_Ioo).symm
      _ = volume.restrict (Ioo c d) := by rw [hmp.map_eq]⟩

private lemma measurePreserving_sub_right_Ioo (c δ : ℝ) :
    MeasurePreserving (fun s ↦ s - c)
      (volume.restrict (Ioo c (c + δ))) (volume.restrict (Ioo 0 δ)) :=
  measurePreserving_restrict_Ioo
    (by simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-c))
    (ext fun _ ↦ by
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith)

/-- Every term `dyadicEquimeasurableSeq μ D f k` has the exact same distribution function on
`(0, μ.real Set.univ)` as `f` on `(α, μ)`. -/
theorem distributionFun_dyadicEquimeasurableSeq {μ : Measure α} [IsFiniteMeasure μ]
    {u₀ : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u₀ D)
    {f : α → ℝ} (hf : AEMeasurable f μ) (k : ℕ) :
    distributionFun (volume.restrict (Ioo 0 (μ.real univ)))
      (dyadicEquimeasurableSeq μ D f k) = distributionFun μ f := by
  rw [dyadicEquimeasurableSeq_congr_ae hf.ae_eq_mk k, distributionFun_congr_ae μ hf.ae_eq_mk]
  let g := hf.mk f; have hg : Measurable g := hf.measurable_mk
  let M := μ.real univ; let μI := volume.restrict (Ioo 0 M)
  ext t; rcases lt_or_ge t 0 with ht | ht
  · rw [distributionFun_of_neg μI _ ht, distributionFun_of_neg μ g ht,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter, Real.volume_real_Ioo,
      sub_zero, max_eq_left measureReal_nonneg]
  · rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := univ)) with hM0 | hMpos
    · simp [measure_eq_zero_of_measureReal_univ hM0.symm, distributionFun_def]
    · let δ := M / (2 : ℝ) ^ k; have hδpos : 0 < δ := div_pos hMpos (by positivity)
      let Fk := dyadicEquimeasurableSeq μ D g k
      have hFk_meas : Measurable Fk := measurable_dyadicEquimeasurableSeq μ D g k
      have hdecomp : {s | t < |Fk s|} ∩ Ioo 0 M = ⋃ j ∈ Finset.range (2 ^ k),
          ({s | t < |Fk s|} ∩ Ioo ((j : ℝ) * δ) (((j : ℝ) + 1) * δ)) := by
        ext s; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
        refine ⟨fun ⟨hgt, _⟩ ↦ ?_, fun ⟨j, hj, hgt, hsj⟩ ↦
          ⟨hgt, dyadicIoo_subset_Ioo (Finset.mem_range.1 hj) hsj⟩⟩
        by_contra hnot; push Not at hnot
        rw [show Fk s = 0 from Finset.sum_eq_zero fun j hj ↦
          indicator_of_notMem (hnot j hj hgt) _, abs_zero] at hgt
        exact hgt.not_ge ht
      have hdisj_lhs : (↑(Finset.range (2 ^ k)) : Set ℕ).PairwiseDisjoint
          (fun j ↦ {s | t < |Fk s|} ∩ Ioo ((j : ℝ) * δ) (((j : ℝ) + 1) * δ)) :=
        fun _ _ _ _ hij ↦ (dyadicIoo_disjoint hij).mono inter_subset_right inter_subset_right
      rw [distributionFun_def, measureReal_restrict_apply (measurableSet_lt_abs hFk_meas t),
        hdecomp, measureReal_biUnion_finset hdisj_lhs
          (fun _ _ ↦ (measurableSet_lt_abs hFk_meas t).inter measurableSet_Ioo)
          (fun _ _ ↦ ne_top_of_le_ne_top (by simp [Real.volume_Ioo])
            (measure_mono inter_subset_right))]
      have hcell : ∀ j ∈ Finset.range (2 ^ k),
          volume.real ({s | t < |Fk s|} ∩ Ioo ((j : ℝ) * δ) (((j : ℝ) + 1) * δ)) =
            μ.real ((D (((j : ℝ) + 1) * δ) \ D ((j : ℝ) * δ)) ∩ {x | t < |g x|}) := fun j hj ↦ by
        have hj' := Finset.mem_range.1 hj; let A := D (((j : ℝ) + 1) * δ) \ D ((j : ℝ) * δ)
        have hA_real : (μ.restrict A).real univ = δ := by
          rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter]
          exact measureReal_dyadicSlice hD hj'
        have hmp := measurePreserving_sub_right_Ioo ((j : ℝ) * δ) δ
        rw [show (j : ℝ) * δ + δ = ((j : ℝ) + 1) * δ by ring] at hmp
        have heq_set : {s | t < |Fk s|} ∩ Ioo ((j : ℝ) * δ) (((j : ℝ) + 1) * δ) =
            ((fun s ↦ s - (j : ℝ) * δ) ⁻¹' {u | t < |cellRearr (μ.restrict A) g δ u|}) ∩
              Ioo ((j : ℝ) * δ) (((j : ℝ) + 1) * δ) := ext fun s ↦ by
          simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
          exact and_congr_left fun hsj ↦ by
            dsimp only [Fk]; rw [dyadicEquimeasurableSeq_of_mem_Ioo μ D g hj' hsj]; rfl
        have hm_cell : Measurable (cellRearr (μ.restrict A) g δ) :=
          (measurable_decreasingRearrangementReal _ _).sub
            ((measurable_decreasingRearrangementReal _ _).comp (measurable_const.sub measurable_id))
        have hms_u := measurableSet_lt_abs hm_cell t
        rw [heq_set, ← measureReal_restrict_apply (hms_u.preimage hmp.measurable),
          Measure.real, hmp.measure_preimage hms_u.nullMeasurableSet, ← Measure.real,
          measureReal_cellRearr_gt hg hA_real ht, distributionFun_def,
          measureReal_restrict_apply (measurableSet_lt_abs hg t), inter_comm]
      rw [Finset.sum_congr rfl hcell]
      let E : ℕ → Set α := fun i ↦ D ((i : ℝ) * δ)
      have hE_mono : ∀ i ≤ 2 ^ k, ∀ j ≤ 2 ^ k, i ≤ j → E i ⊆ E j := fun i hi j hj hij ↦
        hD.mono (dyadicEndpoint_mem_Icc hMpos.le hi) (dyadicEndpoint_mem_Icc hMpos.le hj)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hδpos.le)
      have hdisj0 := pairwiseDisjoint_sdiff (E := E) (a := 0) (N := 2 ^ k) (by simpa using hE_mono)
      simp only [zero_add] at hdisj0
      have hdisj_A : (↑(Finset.range (2 ^ k)) : Set ℕ).PairwiseDisjoint
          (fun j ↦ (E (j + 1) \ E j) ∩ {x | t < |g x|}) :=
        fun _ hi _ hj hij ↦ (hdisj0 hi hj hij).mono inter_subset_left inter_subset_left
      rw [show ∑ j ∈ Finset.range (2 ^ k),
            μ.real ((D (((j : ℝ) + 1) * δ) \ D ((j : ℝ) * δ)) ∩ {x | t < |g x|}) =
          ∑ j ∈ Finset.range (2 ^ k), μ.real ((E (j + 1) \ E j) ∩ {x | t < |g x|}) from
          Finset.sum_congr rfl fun _ _ ↦ by simp [E, Nat.cast_add, Nat.cast_one],
        ← measureReal_biUnion_finset hdisj_A (fun j hj ↦ by
          have hj' := Finset.mem_range.1 hj
          exact ((hD.measurableSet (dyadicEndpoint_mem_Icc hMpos.le (Nat.succ_le_of_lt hj'))).diff
            (hD.measurableSet (dyadicEndpoint_mem_Icc hMpos.le hj'.le))).inter
            (measurableSet_lt_abs hg t))]
      have hbi := biUnion_range_sdiff_eq (E := E) (a := 0) (2 ^ k) (by simpa using hE_mono)
      simp only [E, δ, zero_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_mul,
        mul_div_cancel₀ M (by positivity : (2 : ℝ) ^ k ≠ 0)] at hbi
      have hunion_A : (⋃ j ∈ Finset.range (2 ^ k), ((E (j + 1) \ E j) ∩ {x | t < |g x|})) =
          (D M \ D 0) ∩ {x | t < |g x|} := by
        rw [← hbi]; ext x
        simp only [mem_iUnion, mem_inter_iff, Set.mem_sdiff, Finset.mem_range, E, δ]
        exact ⟨fun ⟨i, hi, hx1, hx2⟩ ↦ ⟨⟨i, hi, hx1⟩, hx2⟩,
          fun ⟨⟨i, hi, hx1⟩, hx2⟩ ↦ ⟨i, hi, hx1, hx2⟩⟩
      have hae_univ : (D M \ D 0 : Set α) =ᵐ[μ] univ :=
        (hD.ae_eq_univ_measureReal_univ.diff hD.ae_eq_empty_zero).trans (by simp)
      rw [hunion_A, distributionFun_def]
      exact measureReal_congr ((hae_univ.inter
        (EventuallyEqSet.rfl : ({x | t < |g x|} : Set α) =ᵐ[μ] {x | t < |g x|})).trans
        (by rw [univ_inter]))

private lemma decreasingRearrangement_ofReal_abs_dyadicEquimeasurableSeq
    {μ : Measure α} [IsFiniteMeasure μ] {u₀ : α → ℝ} {D : ℝ → Set α}
    (hD : IsPseudoRearrangementFamily μ u₀ D) {f : α → ℝ} (hf : AEMeasurable f μ) (k : ℕ) :
    (volume.restrict (Ioo 0 (μ.real univ))).decreasingRearrangement
      (fun s ↦ ENNReal.ofReal |dyadicEquimeasurableSeq μ D f k s|) =
      μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |f x|) := by
  let μI := volume.restrict (Ioo 0 (μ.real univ)); let Fk := dyadicEquimeasurableSeq μ D f k
  have hdist := distributionFun_dyadicEquimeasurableSeq hD hf k
  ext s; refine eq_of_forall_lt_iff fun c ↦ ?_
  rw [μI.lt_decreasingRearrangement_iff, μ.lt_decreasingRearrangement_iff]
  rcases eq_or_ne c ∞ with rfl | hctop; · simp
  have hc0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
  have hset1 : {u | c < ENNReal.ofReal |Fk u|} = {u | c.toReal < |Fk u|} := ext fun _ ↦ by
    rw [← ENNReal.ofReal_toReal hctop]; simp [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0]
  have hset2 : {x | c < ENNReal.ofReal |f x|} = {x | c.toReal < |f x|} := ext fun _ ↦ by
    rw [← ENNReal.ofReal_toReal hctop]; simp [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0]
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])
  have hc_eq := congrFun hdist c.toReal; rw [distributionFun_def, distributionFun_def] at hc_eq
  rw [hset1, hset2, ← ENNReal.ofReal_toReal (measure_ne_top μI _),
    ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← Measure.real, ← Measure.real, hc_eq]

/-- Every term `dyadicEquimeasurableSeq μ D f k` has the exact same real decreasing rearrangement on
`(0, μ.real Set.univ)` as `f` on `(α, μ)`. -/
theorem decreasingRearrangementReal_dyadicEquimeasurableSeq
    {μ : Measure α} [IsFiniteMeasure μ] {u₀ : α → ℝ} {D : ℝ → Set α}
    (hD : IsPseudoRearrangementFamily μ u₀ D) {f : α → ℝ} (hf : AEMeasurable f μ) (k : ℕ) :
    decreasingRearrangementReal (volume.restrict (Ioo 0 (μ.real univ)))
      (dyadicEquimeasurableSeq μ D f k) = decreasingRearrangementReal μ f := by
  ext s; rw [decreasingRearrangementReal_def, decreasingRearrangementReal_def,
    decreasingRearrangement_ofReal_abs_dyadicEquimeasurableSeq hD hf k]

/-- Every term `dyadicEquimeasurableSeq μ D f k` has the exact same `Lᵖ` seminorm on
`(0, μ.real Set.univ)` as `f` on `(α, μ)`, for all `p : ℝ≥0∞`. -/
theorem eLpNorm_dyadicEquimeasurableSeq {μ : Measure α} [IsFiniteMeasure μ]
    {u₀ : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u₀ D)
    {f : α → ℝ} (hf : AEMeasurable f μ) (k : ℕ) (p : ℝ≥0∞) :
    eLpNorm (dyadicEquimeasurableSeq μ D f k) p (volume.restrict (Ioo 0 (μ.real univ))) =
      eLpNorm f p μ := by
  let μI := volume.restrict (Ioo 0 (μ.real univ)); let Fk := dyadicEquimeasurableSeq μ D f k
  have hFk_ae : AEMeasurable (fun s ↦ ENNReal.ofReal |Fk s|) μI :=
    (ENNReal.measurable_ofReal.comp (measurable_dyadicEquimeasurableSeq μ D f k).norm).aemeasurable
  have hf_ae : AEMeasurable (fun x ↦ ENNReal.ofReal |f x|) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.norm
  have h1 : eLpNorm (fun s ↦ ENNReal.ofReal |Fk s|) p μI = eLpNorm Fk p μI := by
    simp_rw [← Real.eNorm_eq_ofReal_abs]
    exact eLpNorm_eNorm Fk (measurable_dyadicEquimeasurableSeq μ D f k).aestronglyMeasurable
  have h2 : eLpNorm (fun x ↦ ENNReal.ofReal |f x|) p μ = eLpNorm f p μ := by
    simp_rw [← Real.eNorm_eq_ofReal_abs]; exact eLpNorm_eNorm f hf.aestronglyMeasurable
  rw [← h1, ← h2, ← μI.eLpNorm_decreasingRearrangement hFk_ae p,
    decreasingRearrangement_ofReal_abs_dyadicEquimeasurableSeq hD hf k,
    μ.eLpNorm_decreasingRearrangement hf_ae p]

/-- `dyadicEquimeasurableSeq μ D f k` belongs to `Lᵖ(0, μ.real Set.univ)` iff `f ∈ Lᵖ(μ)`. -/
theorem memLp_dyadicEquimeasurableSeq_iff {μ : Measure α} [IsFiniteMeasure μ]
    {u₀ : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u₀ D)
    {f : α → ℝ} (hf : AEMeasurable f μ) (k : ℕ) {p : ℝ≥0∞} :
    MemLp (dyadicEquimeasurableSeq μ D f k) p (volume.restrict (Ioo 0 (μ.real univ))) ↔
      MemLp f p μ := by
  rw [memLp_iff, memLp_iff, eLpNorm_dyadicEquimeasurableSeq hD hf k p]

/-- When `f` is `μ`-integrable, `dyadicEquimeasurableSeq μ D f k` is integrable on `(0, M)`. -/
theorem integrableOn_dyadicEquimeasurableSeq {μ : Measure α} [IsFiniteMeasure μ]
    {u₀ : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u₀ D)
    {f : α → ℝ} (hf : Integrable f μ) (k : ℕ) :
    IntegrableOn (dyadicEquimeasurableSeq μ D f k) (Ioo 0 (μ.real univ)) volume := by
  rw [IntegrableOn, ← memLp_one_iff_integrable,
    memLp_dyadicEquimeasurableSeq_iff hD hf.aemeasurable k, memLp_one_iff_integrable]
  exact hf

end Equimeasurability

section CellIntegrals

variable {α : Type*} [MeasurableSpace α]

private lemma measurePreserving_sub_left_Ioo_zero (δ : ℝ) :
    MeasurePreserving (fun u ↦ δ - u) (volume.restrict (Ioo 0 δ)) (volume.restrict (Ioo 0 δ)) :=
  measurePreserving_restrict_Ioo (volume.measurePreserving_sub_left δ)
    (ext fun _ ↦ by
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith)

private lemma integral_cellRearr {ν : Measure α} [IsFiniteMeasure ν] {f : α → ℝ}
    (hf : Integrable f ν) {δ : ℝ} (hδ : ν.real univ = δ) :
    ∫ u in Ioo 0 δ, cellRearr ν f δ u = ∫ x, f x ∂ν := by
  subst hδ; let fPos : α → ℝ := fun x ↦ max (f x) 0; let fNeg : α → ℝ := fun x ↦ max (-f x) 0
  have hfp : Integrable fPos ν := hf.pos_part; have hfn : Integrable fNeg ν := hf.neg.pos_part
  have hmp_refl := measurePreserving_sub_left_Ioo_zero (ν.real univ)
  have hi_neg : IntegrableOn (fun u ↦ decreasingRearrangementReal ν fNeg (ν.real univ - u))
      (Ioo 0 (ν.real univ)) volume :=
    hmp_refl.integrable_comp_of_integrable (integrableOn_decreasingRearrangementReal ν hfn)
  change ∫ u in Ioo 0 (ν.real univ), (decreasingRearrangementReal ν fPos u -
    decreasingRearrangementReal ν fNeg (ν.real univ - u)) = ∫ x, f x ∂ν
  rw [integral_sub (integrableOn_decreasingRearrangementReal ν hfp) hi_neg,
    ← integral_abs_eq_integral_decreasingRearrangementReal ν hfp,
    hmp_refl.integral_comp (MeasurableEquiv.subLeft (ν.real univ)).measurableEmbedding _,
    ← integral_abs_eq_integral_decreasingRearrangementReal ν hfn,
    integral_congr_ae (Eventually.of_forall fun x ↦ abs_of_nonneg (le_max_right (f x) 0)),
    integral_congr_ae (Eventually.of_forall fun x ↦ abs_of_nonneg (le_max_right (-f x) 0)),
    ← integral_sub hfp hfn]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [fPos, fNeg]; rcases le_total 0 (f x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]

private lemma setIntegral_dyadicEquimeasurableSeq_fine {μ : Measure α} [IsFiniteMeasure μ]
    {u₀ : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u₀ D)
    {f : α → ℝ} (hf : Integrable f μ) {k j : ℕ} (hj : j < 2 ^ k) :
    ∫ s in Ioo ((j : ℝ) * (μ.real univ / (2 : ℝ) ^ k))
        (((j : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k)), dyadicEquimeasurableSeq μ D f k s =
      ∫ x in D (((j : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k)) \
        D ((j : ℝ) * (μ.real univ / (2 : ℝ) ^ k)), f x ∂μ := by
  let δ := μ.real univ / (2 : ℝ) ^ k
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := univ)) with hM0 | _
  · simp [measure_eq_zero_of_measureReal_univ hM0.symm]
  · let A := D (((j : ℝ) + 1) * δ) \ D ((j : ℝ) * δ)
    have hA_real : (μ.restrict A).real univ = δ := by
      rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter]
      exact measureReal_dyadicSlice hD hj
    have hmp := measurePreserving_sub_right_Ioo ((j : ℝ) * δ) δ
    rw [show (j : ℝ) * δ + δ = ((j : ℝ) + 1) * δ by ring] at hmp
    rw [show ∫ s in Ioo ((j : ℝ) * δ) (((j : ℝ) + 1) * δ), dyadicEquimeasurableSeq μ D f k s =
        ∫ s in Ioo ((j : ℝ) * δ) (((j : ℝ) + 1) * δ),
          cellRearr (μ.restrict A) f δ (s - (j : ℝ) * δ) from
        setIntegral_congr_fun measurableSet_Ioo
          fun _ hs ↦ dyadicEquimeasurableSeq_of_mem_Ioo μ D f hj hs,
      hmp.integral_comp (MeasurableEquiv.subRight ((j : ℝ) * δ)).measurableEmbedding _,
      integral_cellRearr hf.integrableOn hA_real]

/-- On any coarse dyadic cell `(m * δ₀, (m + 1) * δ₀)` (`m < 2 ^ k₀`), for every `k ≥ k₀`, the
integral of `dyadicEquimeasurableSeq μ D f k` equals the slice integral of `f`. -/
theorem setIntegral_dyadicEquimeasurableSeq_Ioo {μ : Measure α} [IsFiniteMeasure μ]
    {u₀ : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u₀ D)
    {f : α → ℝ} (hf : Integrable f μ) {k₀ k m : ℕ} (hk : k₀ ≤ k) (hm : m < 2 ^ k₀) :
    ∫ s in Ioo ((m : ℝ) * (μ.real univ / (2 : ℝ) ^ k₀))
        (((m : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k₀)), dyadicEquimeasurableSeq μ D f k s =
      ∫ x in D (((m : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k₀)) \
        D ((m : ℝ) * (μ.real univ / (2 : ℝ) ^ k₀)), f x ∂μ := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := univ)) with hM0 | hMpos
  · simp [measure_eq_zero_of_measureReal_univ hM0.symm]
  · have hδpos : 0 < μ.real univ / (2 : ℝ) ^ k := div_pos hMpos (by positivity)
    let N := 2 ^ (k - k₀); let a := m * N
    have haN_le : a + N ≤ 2 ^ k := by
      calc a + N = (m + 1) * N := by ring
        _ ≤ 2 ^ k₀ * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hm)
        _ = 2 ^ k := by dsimp only [N]; rw [← pow_add, Nat.add_sub_of_le hk]
    have hδ_scale : (N : ℝ) * (μ.real univ / (2 : ℝ) ^ k) = μ.real univ / (2 : ℝ) ^ k₀ := by
      dsimp only [N]; rw [Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) ^ k = (2 : ℝ) ^ k₀ * (2 : ℝ) ^ (k - k₀) by
          rw [← pow_add, Nat.add_sub_of_le hk]]
      field_simp
    have ha_eq : (a : ℝ) * (μ.real univ / (2 : ℝ) ^ k) =
        (m : ℝ) * (μ.real univ / (2 : ℝ) ^ k₀) := by
      dsimp only [a]; push_cast; rw [mul_assoc, hδ_scale]
    have hb_eq : ((a + N : ℕ) : ℝ) * (μ.real univ / (2 : ℝ) ^ k) =
        ((m : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k₀) := by
      dsimp only [a]; push_cast; rw [← add_one_mul (m : ℝ) (N : ℝ), mul_assoc, hδ_scale]
    have hFk_int := integrableOn_dyadicEquimeasurableSeq hD hf k
    rw [← ha_eq, ← hb_eq, ← setIntegral_congr_set (biUnion_range_Ioo_ae_eq hδpos a N),
      integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioo)
        (fun i _ j _ hij ↦ by
          have hd := dyadicIoo_disjoint (δ := μ.real univ / (2 : ℝ) ^ k)
            (i := a + i) (j := a + j) (by omega)
          rwa [← Nat.cast_add_one, ← Nat.cast_add_one] at hd)
        (fun r hr ↦ hFk_int.mono_set (by
          have hr' : a + r < 2 ^ k := by have := Finset.mem_range.1 hr; omega
          have hsub := dyadicIoo_subset_Ioo (M := μ.real univ) hr'
          rwa [← Nat.cast_add_one] at hsub))]
    have hterm : ∀ r ∈ Finset.range N,
        ∫ s in Ioo (((a + r : ℕ) : ℝ) * (μ.real univ / (2 : ℝ) ^ k))
          (((a + r + 1 : ℕ) : ℝ) * (μ.real univ / (2 : ℝ) ^ k)), dyadicEquimeasurableSeq μ D f k s =
        ∫ x in D (((a + r + 1 : ℕ) : ℝ) * (μ.real univ / (2 : ℝ) ^ k)) \
          D (((a + r : ℕ) : ℝ) * (μ.real univ / (2 : ℝ) ^ k)), f x ∂μ := fun r hr ↦ by
      have hr' : a + r < 2 ^ k := by have := Finset.mem_range.1 hr; omega
      simpa [Nat.cast_add, Nat.cast_one] using setIntegral_dyadicEquimeasurableSeq_fine hD hf hr'
    let E : ℕ → Set α := fun i ↦ D ((i : ℝ) * (μ.real univ / (2 : ℝ) ^ k))
    have hE_mono : ∀ i ≤ N, ∀ j ≤ N, i ≤ j → E (a + i) ⊆ E (a + j) := fun _ _ _ _ hij ↦
      hD.mono (dyadicEndpoint_mem_Icc hMpos.le (by omega))
        (dyadicEndpoint_mem_Icc hMpos.le (by omega))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hij a) hδpos.le)
    rw [Finset.sum_congr rfl hterm, ← integral_biUnion_finset (Finset.range N) (fun _ hr ↦ by
        have := Finset.mem_range.1 hr
        exact (hD.measurableSet (dyadicEndpoint_mem_Icc hMpos.le (by omega))).diff
          (hD.measurableSet (dyadicEndpoint_mem_Icc hMpos.le (by omega))))
      (pairwiseDisjoint_sdiff hE_mono) (fun _ _ ↦ hf.integrableOn),
      biUnion_range_sdiff_eq N hE_mono]

/-- For any `0 ≤ a ≤ b ≤ μ.real Set.univ`, `∫ s in (a, b), pseudoRearrangement μ D f s` equals
`∫ x in D b \ D a, f x ∂μ`. -/
theorem setIntegral_pseudoRearrangement_Ioo_sdiff {μ : Measure α} [IsFiniteMeasure μ]
    {u₀ : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u₀ D)
    {f : α → ℝ} (hf : Integrable f μ) {a b : ℝ}
    (ha : a ∈ Icc 0 (μ.real univ)) (hb : b ∈ Icc 0 (μ.real univ)) (hab : a ≤ b) :
    ∫ s in Ioo a b, pseudoRearrangement μ D f s = ∫ x in D b \ D a, f x ∂μ := by
  let F := pseudoRearrangement μ D f; have hF_int := integrableOn_pseudoRearrangement hD hf
  have hlhs : (∫ s in Ioo 0 a, F s) + (∫ s in Ioo a b, F s) = ∫ s in Ioo 0 b, F s := by
    rcases eq_or_lt_of_le ha.1 with rfl | ha0; · simp
    rcases eq_or_lt_of_le hab with rfl | hab_lt; · simp
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_union
      (disjoint_left.2 fun _ (h1 : _ ∈ Ioc _ _) (h2 : _ ∈ Ioo _ _) ↦ h2.1.not_ge h1.2)
      measurableSet_Ioo (hF_int.mono_set (Ioc_subset_Ioo_right (hab_lt.trans_le hb.2)))
      (hF_int.mono_set (Ioo_subset_Ioo ha.1 hb.2)), Ioc_union_Ioo_eq_Ioo ha0.le hab_lt]
  have hrhs : (∫ x in D a, f x ∂μ) + (∫ x in D b \ D a, f x ∂μ) = ∫ x in D b, f x ∂μ := by
    rw [← setIntegral_union disjoint_sdiff_self_right
      ((hD.measurableSet hb).diff (hD.measurableSet ha)) hf.integrableOn hf.integrableOn,
      Set.union_sdiff_self, union_eq_right.2 (hD.mono ha hb hab)]
  linarith [setIntegral_pseudoRearrangement_Ioo hD hf ha,
    setIntegral_pseudoRearrangement_Ioo hD hf hb]

/-- On every coarse dyadic cell `(m * δ₀, (m + 1) * δ₀)` (`m < 2 ^ k₀`), all refinements `k ≥ k₀` of
`dyadicEquimeasurableSeq μ D f k` have the exact same integral as `pseudoRearrangement μ D f`. -/
theorem setIntegral_dyadicEquimeasurableSeq_eq_pseudoRearrangement
    {μ : Measure α} [IsFiniteMeasure μ] {u₀ : α → ℝ} {D : ℝ → Set α}
    (hD : IsPseudoRearrangementFamily μ u₀ D) {f : α → ℝ} (hf : Integrable f μ)
    {k₀ k m : ℕ} (hk : k₀ ≤ k) (hm : m < 2 ^ k₀) :
    ∫ s in Ioo ((m : ℝ) * (μ.real univ / (2 : ℝ) ^ k₀))
        (((m : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k₀)), dyadicEquimeasurableSeq μ D f k s =
      ∫ s in Ioo ((m : ℝ) * (μ.real univ / (2 : ℝ) ^ k₀))
        (((m : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k₀)), pseudoRearrangement μ D f s := by
  have hM : 0 ≤ μ.real univ := measureReal_nonneg; have ha := dyadicEndpoint_mem_Icc hM hm.le
  have hb : ((m : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k₀) ∈ Icc 0 (μ.real univ) := by
    simpa [Nat.cast_add, Nat.cast_one] using dyadicEndpoint_mem_Icc hM (Nat.succ_le_of_lt hm)
  have hab : (m : ℝ) * (μ.real univ / (2 : ℝ) ^ k₀) ≤
      ((m : ℝ) + 1) * (μ.real univ / (2 : ℝ) ^ k₀) := by
    have : 0 ≤ μ.real univ / (2 : ℝ) ^ k₀ := div_nonneg hM (by positivity)
    linarith
  rw [setIntegral_dyadicEquimeasurableSeq_Ioo hD hf hk hm,
    setIntegral_pseudoRearrangement_Ioo_sdiff hD hf ha hb hab]

private def dyadicStep (M : ℝ) (k₀ : ℕ) (c : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (2 ^ k₀),
    (Ioo ((m : ℝ) * (M / (2 : ℝ) ^ k₀))
      (((m : ℝ) + 1) * (M / (2 : ℝ) ^ k₀))).indicator (fun _ ↦ c m) s

private lemma measurable_dyadicStep (M : ℝ) (k₀ : ℕ) (c : ℕ → ℝ) :
    Measurable (dyadicStep M k₀ c) :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioo

private lemma dyadicStep_of_mem_Ioo {M : ℝ} {k₀ m : ℕ} (hm : m < 2 ^ k₀) (c : ℕ → ℝ) {s : ℝ}
    (hs : s ∈ Ioo ((m : ℝ) * (M / (2 : ℝ) ^ k₀)) (((m : ℝ) + 1) * (M / (2 : ℝ) ^ k₀))) :
    dyadicStep M k₀ c s = c m := by
  rw [dyadicStep, Finset.sum_eq_single m (fun _ _ him ↦
    indicator_of_notMem (disjoint_left.1 (dyadicIoo_disjoint him.symm) hs) _)
    (fun hnot ↦ (hnot (Finset.mem_range.2 hm)).elim), indicator_of_mem hs]

private lemma integral_mul_dyadicStep {M : ℝ} {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioo 0 M) volume)
    (k₀ : ℕ) (c : ℕ → ℝ) :
    ∫ s in Ioo 0 M, φ s * dyadicStep M k₀ c s = ∑ m ∈ Finset.range (2 ^ k₀),
      c m * ∫ s in Ioo ((m : ℝ) * (M / (2 : ℝ) ^ k₀))
        (((m : ℝ) + 1) * (M / (2 : ℝ) ^ k₀)), φ s := by
  rcases le_or_gt M 0 with hM | hM
  · have hemp : ∀ m : ℕ,
        Ioo ((m : ℝ) * (M / (2 : ℝ) ^ k₀)) (((m : ℝ) + 1) * (M / (2 : ℝ) ^ k₀)) = ∅ := fun _ ↦
      Ioo_eq_empty_of_le (by
        have := div_nonpos_of_nonpos_of_nonneg hM (by positivity : 0 ≤ (2 : ℝ) ^ k₀); linarith)
    simp [Ioo_eq_empty_of_le hM, hemp]
  · rw [← setIntegral_congr_set (biUnion_dyadicIoo_ae_eq hM k₀),
      integral_biUnion_finset (Finset.range (2 ^ k₀)) (fun _ _ ↦ measurableSet_Ioo)
        (fun _ _ _ _ hij ↦ dyadicIoo_disjoint hij) (fun m hm ↦ by
          have hm' := Finset.mem_range.1 hm
          have hcm : IntegrableOn (fun s ↦ c m * φ s)
              (Ioo ((m : ℝ) * (M / (2 : ℝ) ^ k₀)) (((m : ℝ) + 1) * (M / (2 : ℝ) ^ k₀))) volume :=
            (hφ.mono_set (dyadicIoo_subset_Ioo hm')).const_mul (c m)
          exact hcm.congr_fun (fun s hs ↦ by
            dsimp only; rw [dyadicStep_of_mem_Ioo hm' c hs, mul_comm]) measurableSet_Ioo)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_; have hm' := Finset.mem_range.1 hm
    rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [dyadicStep_of_mem_Ioo hm' c hs, mul_comm], integral_const_mul]

private lemma integral_dyadicEquimeasurableSeq_mul_dyadicStep
    {μ : Measure α} [IsFiniteMeasure μ] {u₀ : α → ℝ} {D : ℝ → Set α}
    (hD : IsPseudoRearrangementFamily μ u₀ D) {f : α → ℝ} (hf : Integrable f μ)
    {k₀ k : ℕ} (hk : k₀ ≤ k) (c : ℕ → ℝ) :
    ∫ s in Ioo 0 (μ.real univ),
        dyadicEquimeasurableSeq μ D f k s * dyadicStep (μ.real univ) k₀ c s =
      ∫ s in Ioo 0 (μ.real univ),
        pseudoRearrangement μ D f s * dyadicStep (μ.real univ) k₀ c s := by
  rw [integral_mul_dyadicStep (integrableOn_dyadicEquimeasurableSeq hD hf k) k₀ c,
    integral_mul_dyadicStep (integrableOn_pseudoRearrangement hD hf) k₀ c]
  exact Finset.sum_congr rfl fun m hm ↦ congrArg (c m * ·) <|
    setIntegral_dyadicEquimeasurableSeq_eq_pseudoRearrangement hD hf hk (Finset.mem_range.1 hm)

end CellIntegrals

section Convergence

variable {α : Type*} [MeasurableSpace α]

private lemma integrable_max_abs_sub {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {h : β → ℝ} (hh : Integrable h ν) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun x ↦ max (|h x| - R) 0) ν :=
  hh.norm.mono' ((hh.aestronglyMeasurable.norm.sub aestronglyMeasurable_const).sup
    aestronglyMeasurable_const) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (|h x| - R) 0), Real.norm_eq_abs]
      exact max_le (sub_le_self _ hR) (abs_nonneg _))

private lemma integral_max_abs_dyadicEquimeasurableSeq_sub
    {μ : Measure α} [IsFiniteMeasure μ] {u₀ : α → ℝ} {D : ℝ → Set α}
    (hD : IsPseudoRearrangementFamily μ u₀ D) {f : α → ℝ} (hf : Integrable f μ)
    (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ s in Ioo 0 (μ.real univ), max (|dyadicEquimeasurableSeq μ D f k s| - R) 0 =
      ∫ x, max (|f x| - R) 0 ∂μ := by
  let μI := volume.restrict (Ioo 0 (μ.real univ)); let Fk := dyadicEquimeasurableSeq μ D f k
  have h1 := integrable_max_abs_sub (integrableOn_dyadicEquimeasurableSeq hD hf k) hR
  have h2 := integrable_max_abs_sub hf hR
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun s ↦ le_max_right (|Fk s| - R) 0)
      h1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ le_max_right (|f x| - R) 0)
      h2.aestronglyMeasurable]; congr 1
  have htsub : ∀ y : ℝ, ENNReal.ofReal (max (|y| - R) 0) = ENNReal.ofReal |y| - ENNReal.ofReal R :=
    fun y ↦ by
      rw [← ENNReal.ofReal_sub |y| hR]; rcases le_total (|y| - R) 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · rw [max_eq_left h]
  simp_rw [htsub]
  have hFk_ae : AEMeasurable (fun s ↦ ENNReal.ofReal |Fk s|) μI :=
    (ENNReal.measurable_ofReal.comp (measurable_dyadicEquimeasurableSeq μ D f k).norm).aemeasurable
  have hf_ae : AEMeasurable (fun x ↦ ENNReal.ofReal |f x|) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable.norm
  rw [← μI.lintegral_decreasingRearrangement (hFk_ae.sub_const (ENNReal.ofReal R)),
    ← μ.lintegral_decreasingRearrangement (hf_ae.sub_const (ENNReal.ofReal R))]; congr 1; ext s
  rw [Measure.decreasingRearrangement_sub_const, Measure.decreasingRearrangement_sub_const,
    decreasingRearrangement_ofReal_abs_dyadicEquimeasurableSeq hD hf.aemeasurable k]

private lemma tendsto_integral_max_abs_sub_atTop {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {h : β → ℝ} (hh : Integrable h ν) :
    Tendsto (fun N : ℕ ↦ ∫ x, max (|h x| - (N : ℝ)) 0 ∂ν) atTop (𝓝 0) := by
  have hlim := tendsto_integral_of_dominated_convergence (fun x ↦ |h x|)
    (fun N ↦ (integrable_max_abs_sub hh (Nat.cast_nonneg N)).aestronglyMeasurable) hh.abs
    (fun N ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (|h x| - (N : ℝ)) 0)]
      exact max_le (sub_le_self _ (Nat.cast_nonneg N)) (abs_nonneg _))
    (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge |h x|; filter_upwards [Ici_mem_atTop N₀] with N hN
      exact (max_eq_right (by linarith [show (N₀ : ℝ) ≤ N from Nat.cast_le.2 hN])).symm)
  rwa [integral_zero β ℝ] at hlim

private lemma integrable_mul_of_bdd_real {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {φ ψ : β → ℝ} {C : ℝ} (hφ : Integrable φ ν) (hψ : Measurable ψ) (hbdd : ∀ x, |ψ x| ≤ C) :
    Integrable (fun x ↦ φ x * ψ x) ν :=
  (hφ.norm.const_mul C).mono' (hφ.aestronglyMeasurable.mul hψ.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs, abs_mul, mul_comm] using
        mul_le_mul_of_nonneg_left (hbdd x) (abs_nonneg (φ x)))

private lemma integral_mul_diff_eq {ν : Measure ℝ} {F₁ F₂ g ψ : ℝ → ℝ}
    (h1g : Integrable (fun s ↦ F₁ s * g s) ν) (h1ψ : Integrable (fun s ↦ F₁ s * ψ s) ν)
    (h2g : Integrable (fun s ↦ F₂ s * g s) ν) (h2ψ : Integrable (fun s ↦ F₂ s * ψ s) ν)
    (hstep : ∫ s, F₁ s * ψ s ∂ν = ∫ s, F₂ s * ψ s ∂ν) :
    (∫ s, F₁ s * g s ∂ν) - (∫ s, F₂ s * g s ∂ν) =
      (∫ s, F₁ s * (g s - ψ s) ∂ν) - (∫ s, F₂ s * (g s - ψ s) ∂ν) := by
  have h1 : ∫ s, F₁ s * (g s - ψ s) ∂ν = (∫ s, F₁ s * g s ∂ν) - (∫ s, F₁ s * ψ s ∂ν) := by
    rw [← integral_sub h1g h1ψ]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_sub _ _ _)
  have h2 : ∫ s, F₂ s * (g s - ψ s) ∂ν = (∫ s, F₂ s * g s ∂ν) - (∫ s, F₂ s * ψ s ∂ν) := by
    rw [← integral_sub h2g h2ψ]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_sub _ _ _)
  linarith

private lemma tendsto_integral_mul_of_monotone_clamped
    {μ : Measure α} [IsFiniteMeasure μ] {u₀ : α → ℝ} {D : ℝ → Set α}
    (hD : IsPseudoRearrangementFamily μ u₀ D) {f : α → ℝ} (hf : Integrable f μ)
    (hM : 0 < μ.real univ) {p : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hp_mono : Monotone p) (hp0 : p 0 = -B) (hpM : p (μ.real univ) = B) (hp_bdd : ∀ s, |p s| ≤ B) :
    Tendsto (fun k ↦ ∫ s in Ioo 0 (μ.real univ), dyadicEquimeasurableSeq μ D f k s * p s) atTop
      (𝓝 (∫ s in Ioo 0 (μ.real univ), pseudoRearrangement μ D f s * p s)) := by
  let M := μ.real univ; let μI := volume.restrict (Ioo 0 M); let F := pseudoRearrangement μ D f
  have hF_int := integrableOn_pseudoRearrangement hD hf; refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have h_tf : Tendsto (fun N : ℕ ↦ 2 * B * ∫ x, max (|f x| - (N : ℝ)) 0 ∂μ) atTop (𝓝 0) := by
    simpa using (tendsto_integral_max_abs_sub_atTop hf).const_mul (2 * B)
  have h_tF : Tendsto (fun N : ℕ ↦ 2 * B * ∫ s, max (|F s| - (N : ℝ)) 0 ∂μI) atTop (𝓝 0) := by
    simpa using (tendsto_integral_max_abs_sub_atTop hF_int).const_mul (2 * B)
  obtain ⟨N, hNf, hNF⟩ := (((tendsto_order.1 h_tf).2 (ε / 4) (by positivity)).and
    ((tendsto_order.1 h_tF).2 (ε / 4) (by positivity))).exists
  have h_grid : Tendsto (fun k₀ : ℕ ↦ (N : ℝ) * (2 * B * (M / (2 : ℝ) ^ k₀))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))).const_mul
        (2 * B)).const_mul (N : ℝ)
  obtain ⟨k₀, hk₀⟩ := ((tendsto_order.1 h_grid).2 (ε / 4) (by positivity)).exists
  let δ₀ := M / (2 : ℝ) ^ k₀; have hδ₀_pos : 0 < δ₀ := div_pos hM (by positivity)
  let c : ℕ → ℝ := fun m ↦ p ((m : ℝ) * δ₀); let ψ := dyadicStep M k₀ c
  have hψ_meas : Measurable ψ := measurable_dyadicStep M k₀ c
  have hψ_bdd : ∀ s, |ψ s| ≤ B := fun s ↦ by
    by_cases hs : ∃ m : ℕ, m < 2 ^ k₀ ∧ s ∈ Ioo ((m : ℝ) * δ₀) (((m : ℝ) + 1) * δ₀)
    · obtain ⟨m, hm, hsm⟩ := hs; dsimp only [ψ]; rw [dyadicStep_of_mem_Ioo hm c hsm]; exact hp_bdd _
    · push Not at hs; rw [show ψ s = 0 from Finset.sum_eq_zero fun m hm ↦
        indicator_of_notMem (hs m (Finset.mem_range.1 hm)) _, abs_zero]; exact hB
  have hdiff_bdd : ∀ s, |p s - ψ s| ≤ 2 * B :=
    fun s ↦ (abs_sub _ _).trans (by linarith [hp_bdd s, hψ_bdd s])
  have hdiff_meas : Measurable (fun s ↦ |p s - ψ s|) := (hp_mono.measurable.sub hψ_meas).norm
  have hdiff_int : IntegrableOn (fun s ↦ |p s - ψ s|) (Ioo 0 M) volume :=
    (integrableOn_const (hs := by simp [Real.volume_Ioo]) (C := 2 * B)).mono'
      hdiff_meas.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hdiff_bdd s)
  have hL1_diff : ∫ s in Ioo 0 M, |p s - ψ s| ≤ 2 * B * δ₀ := by
    rw [← setIntegral_congr_set (biUnion_dyadicIoo_ae_eq hM k₀),
      integral_biUnion_finset (Finset.range (2 ^ k₀)) (fun _ _ ↦ measurableSet_Ioo)
        (fun _ _ _ _ hij ↦ dyadicIoo_disjoint hij)
        (fun m hm ↦ hdiff_int.mono_set (dyadicIoo_subset_Ioo (Finset.mem_range.1 hm)))]
    have hcell : ∀ m ∈ Finset.range (2 ^ k₀), ∫ s in Ioo ((m : ℝ) * δ₀) (((m : ℝ) + 1) * δ₀),
        |p s - ψ s| ≤ δ₀ * (p (((m : ℝ) + 1) * δ₀) - p ((m : ℝ) * δ₀)) := fun m hm ↦ by
      have hm' := Finset.mem_range.1 hm
      calc ∫ s in Ioo ((m : ℝ) * δ₀) (((m : ℝ) + 1) * δ₀), |p s - ψ s|
          ≤ ∫ _ in Ioo ((m : ℝ) * δ₀) (((m : ℝ) + 1) * δ₀),
              (p (((m : ℝ) + 1) * δ₀) - p ((m : ℝ) * δ₀)) :=
            setIntegral_mono_on (hdiff_int.mono_set (dyadicIoo_subset_Ioo hm'))
              (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo fun s hs ↦ by
              dsimp only [ψ]
              rw [dyadicStep_of_mem_Ioo hm' c hs, abs_of_nonneg (sub_nonneg.2 (hp_mono hs.1.le))]
              exact sub_le_sub_right (hp_mono hs.2.le) _
        _ = δ₀ * (p (((m : ℝ) + 1) * δ₀) - p ((m : ℝ) * δ₀)) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
              show ((m : ℝ) + 1) * δ₀ - (m : ℝ) * δ₀ = δ₀ by ring, max_eq_left hδ₀_pos.le]
    calc ∑ m ∈ Finset.range (2 ^ k₀), ∫ s in Ioo ((m : ℝ) * δ₀) (((m : ℝ) + 1) * δ₀), |p s - ψ s|
        ≤ δ₀ * ∑ m ∈ Finset.range (2 ^ k₀), (p (((m + 1 : ℕ) : ℝ) * δ₀) - p ((m : ℝ) * δ₀)) := by
          refine (Finset.sum_le_sum hcell).trans_eq ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Nat.cast_add]
      _ = δ₀ * (p (((2 ^ k₀ : ℕ) : ℝ) * δ₀) - p ((0 : ℕ) * δ₀)) := by
          rw [Finset.sum_range_sub (fun m ↦ p ((m : ℝ) * δ₀))]
      _ = 2 * B * δ₀ := by
          rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ M (by positivity),
            Nat.cast_zero, zero_mul, hpM, hp0]; ring
  have hbound_H : ∀ H : ℝ → ℝ, Integrable H μI → ∫ s, |H s| * |p s - ψ s| ∂μI ≤
      (N : ℝ) * (2 * B * δ₀) + 2 * B * ∫ s, max (|H s| - (N : ℝ)) 0 ∂μI := fun H hHi ↦ by
    have hlhs := integrable_mul_of_bdd_real hHi.abs hdiff_meas fun s ↦ by
      rw [abs_abs]; exact hdiff_bdd s
    have htail := integrable_max_abs_sub hHi (Nat.cast_nonneg N)
    calc ∫ s, |H s| * |p s - ψ s| ∂μI
        ≤ ∫ s, ((N : ℝ) * |p s - ψ s| + 2 * B * max (|H s| - (N : ℝ)) 0) ∂μI :=
          integral_mono hlhs ((hdiff_int.const_mul _).add (htail.const_mul _)) fun s ↦ by
            have hsp : |H s| ≤ (N : ℝ) + max (|H s| - (N : ℝ)) 0 := by
              rcases le_total (|H s| - (N : ℝ)) 0 with h | h
              · rw [max_eq_right h]; linarith
              · rw [max_eq_left h]; linarith
            have := mul_le_mul_of_nonneg_left (hdiff_bdd s) (le_max_right (|H s| - (N : ℝ)) 0)
            linarith [mul_le_mul_of_nonneg_right hsp (abs_nonneg (p s - ψ s)),
              add_mul (N : ℝ) (max (|H s| - (N : ℝ)) 0) |p s - ψ s|]
      _ ≤ (N : ℝ) * (2 * B * δ₀) + 2 * B * ∫ s, max (|H s| - (N : ℝ)) 0 ∂μI := by
          rw [integral_add (hdiff_int.const_mul _) (htail.const_mul _),
            integral_const_mul, integral_const_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hL1_diff (Nat.cast_nonneg N)) le_rfl
  refine ⟨k₀, fun k hk ↦ ?_⟩
  let Fk := dyadicEquimeasurableSeq μ D f k
  have hFk_int := integrableOn_dyadicEquimeasurableSeq hD hf k
  rw [Real.dist_eq, integral_mul_diff_eq
    (integrable_mul_of_bdd_real hFk_int hp_mono.measurable hp_bdd)
    (integrable_mul_of_bdd_real hFk_int hψ_meas hψ_bdd)
    (integrable_mul_of_bdd_real hF_int hp_mono.measurable hp_bdd)
    (integrable_mul_of_bdd_real hF_int hψ_meas hψ_bdd)
    (integral_dyadicEquimeasurableSeq_mul_dyadicStep hD hf hk c)]
  have hb1 : |∫ s, Fk s * (p s - ψ s) ∂μI| ≤ ∫ s, |Fk s| * |p s - ψ s| ∂μI := by
    simpa only [Real.norm_eq_abs, abs_mul] using
      norm_integral_le_integral_norm (fun s ↦ Fk s * (p s - ψ s))
  have hb2 : |∫ s, F s * (p s - ψ s) ∂μI| ≤ ∫ s, |F s| * |p s - ψ s| ∂μI := by
    simpa only [Real.norm_eq_abs, abs_mul] using
      norm_integral_le_integral_norm (fun s ↦ F s * (p s - ψ s))
  have hFk_tot := (hbound_H Fk hFk_int).trans_eq <| by
    rw [integral_max_abs_dyadicEquimeasurableSeq_sub hD hf k (Nat.cast_nonneg N)]
  linarith [hbound_H F hF_int, abs_sub (∫ s, Fk s * (p s - ψ s) ∂μI) (∫ s, F s * (p s - ψ s) ∂μI)]

private def clampMono (p : ℝ → ℝ) (M B s : ℝ) : ℝ := if s ≤ 0 then -B else if M ≤ s then B else p s

private lemma clampMono_props {p : ℝ → ℝ} {M B : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    (hp_mono : MonotoneOn p (Ioo 0 M)) (hp_bdd : ∀ s ∈ Ioo 0 M, |p s| ≤ B) :
    Monotone (clampMono p M B) ∧ clampMono p M B 0 = -B ∧ clampMono p M B M = B ∧
      (∀ s, |clampMono p M B s| ≤ B) ∧ EqOn (clampMono p M B) p (Ioo 0 M) := by
  have hb : ∀ s, |clampMono p M B s| ≤ B := fun s ↦ by
    unfold clampMono; by_cases hs0 : s ≤ 0; · simp [hs0, abs_of_nonneg hB]
    by_cases hsM : M ≤ s; · simp [hs0, hsM, abs_of_nonneg hB]
    simpa [hs0, hsM] using hp_bdd s ⟨not_le.1 hs0, not_le.1 hsM⟩
  refine ⟨fun x y hxy ↦ ?_, by simp [clampMono], by simp [clampMono, hM.not_ge], hb,
    fun s hs ↦ by simp [clampMono, hs.1.not_ge, hs.2.not_ge]⟩
  by_cases hx0 : x ≤ 0
  · rw [show clampMono p M B x = -B by simp [clampMono, hx0]]; exact (abs_le.1 (hb y)).1
  · by_cases hyM : M ≤ y
    · rw [show clampMono p M B y = B by simp [clampMono, hyM, (hM.trans_le hyM).not_ge]]
      exact (abs_le.1 (hb x)).2
    · have hy0 : ¬ y ≤ 0 := fun hy0 ↦ hx0 (hxy.trans hy0)
      have hxM : ¬ M ≤ x := fun hxM ↦ hyM (hxM.trans hxy)
      simp only [clampMono, hx0, hxM, hy0, hyM, ↓reduceIte]
      exact hp_mono ⟨not_le.1 hx0, not_le.1 hxM⟩ ⟨not_le.1 hy0, not_le.1 hyM⟩ hxy

/-- **Bounded-variation convergence of `dyadicEquimeasurableSeq`**: for any `f ∈ L¹(μ)` and any
function `g` of bounded variation on `(0, μ.real Set.univ)`, `∫ (F_k * g) → ∫ (F * g)`. -/
theorem tendsto_integral_dyadicEquimeasurableSeq_mul_of_boundedVariationOn
    {μ : Measure α} [IsFiniteMeasure μ] {u₀ : α → ℝ} {D : ℝ → Set α}
    (hD : IsPseudoRearrangementFamily μ u₀ D) {f : α → ℝ} (hf : Integrable f μ)
    {g : ℝ → ℝ} (hg : BoundedVariationOn g (Ioo 0 (μ.real univ))) :
    Tendsto (fun k ↦ ∫ s in Ioo 0 (μ.real univ), dyadicEquimeasurableSeq μ D f k s * g s) atTop
      (𝓝 (∫ s in Ioo 0 (μ.real univ), pseudoRearrangement μ D f s * g s)) := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := univ)) with hM0 | hMpos
  · rw [← hM0, Ioo_self, Measure.restrict_empty]; simp
  · let M := μ.real univ; let c₀ := M / 2
    have hc₀ : c₀ ∈ Ioo 0 M := ⟨by positivity, by dsimp only [c₀]; linarith⟩
    let V := (eVariationOn g (Ioo 0 M)).toReal; let B := |g c₀| + V
    have hB : 0 ≤ B := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
    let p : ℝ → ℝ := fun s ↦ (variationOnFromTo g (Ioo 0 M) c₀ s + g s) / 2
    let q : ℝ → ℝ := fun s ↦ (variationOnFromTo g (Ioo 0 M) c₀ s - g s) / 2
    have hp_mono : MonotoneOn p (Ioo 0 M) := fun _ hx _ hy hxy ↦ by
      have h := variationOnFromTo.add_self_monotoneOn hg.locallyBoundedVariationOn hc₀ hx hy hxy
      simp only [Pi.add_apply] at h; dsimp only [p]; linarith
    have hq_mono : MonotoneOn q (Ioo 0 M) := fun _ hx _ hy hxy ↦ by
      have h := variationOnFromTo.sub_self_monotoneOn hg.locallyBoundedVariationOn hc₀ hx hy hxy
      simp only [Pi.sub_apply] at h; dsimp only [q]; linarith
    have hpq_bdd : ∀ s ∈ Ioo 0 M, |p s| ≤ B ∧ |q s| ≤ B := fun s hs ↦ by
      have hdist := hg.dist_le hs hc₀; rw [Real.dist_eq] at hdist
      have hv := variationOnFromTo.abs_le_eVariationOn hg (a := c₀) (b := s)
      have hgs : |g s| ≤ B := by linarith [abs_sub_abs_le_abs_sub (g s) (g c₀)]
      have hVB : V ≤ B := le_add_of_nonneg_left (abs_nonneg _)
      have h1 := (abs_add_le (variationOnFromTo g (Ioo 0 M) c₀ s) (g s)).trans (add_le_add hv hgs)
      have h2 := (abs_sub (variationOnFromTo g (Ioo 0 M) c₀ s) (g s)).trans (add_le_add hv hgs)
      dsimp only [p, q]; rw [abs_div, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hp_m, hp0, hpM, hp_b, hp_eq⟩ :=
      clampMono_props hMpos hB hp_mono fun s hs ↦ (hpq_bdd s hs).1
    obtain ⟨hq_m, hq0, hqM, hq_b, hq_eq⟩ :=
      clampMono_props hMpos hB hq_mono fun s hs ↦ (hpq_bdd s hs).2
    have hrew : ∀ H : ℝ → ℝ, IntegrableOn H (Ioo 0 (μ.real univ)) volume →
        ∫ s in Ioo 0 (μ.real univ), H s * g s =
          (∫ s in Ioo 0 (μ.real univ), H s * clampMono p M B s) -
            (∫ s in Ioo 0 (μ.real univ), H s * clampMono q M B s) := fun H hHi ↦ by
      rw [← integral_sub (integrable_mul_of_bdd_real hHi hp_m.measurable hp_b)
        (integrable_mul_of_bdd_real hHi hq_m.measurable hq_b)]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [hp_eq hs, hq_eq hs]; dsimp only [p, q]; ring
    rw [show (fun k ↦ ∫ s in Ioo 0 (μ.real univ), dyadicEquimeasurableSeq μ D f k s * g s) =
        fun k ↦ (∫ s in Ioo 0 (μ.real univ),
            dyadicEquimeasurableSeq μ D f k s * clampMono p M B s) -
          (∫ s in Ioo 0 (μ.real univ),
            dyadicEquimeasurableSeq μ D f k s * clampMono q M B s) from
        funext fun k ↦ hrew _ (integrableOn_dyadicEquimeasurableSeq hD hf k),
      hrew _ (integrableOn_pseudoRearrangement hD hf)]
    exact (tendsto_integral_mul_of_monotone_clamped hD hf hMpos hB hp_m hp0 hpM hp_b).sub
      (tendsto_integral_mul_of_monotone_clamped hD hf hMpos hB hq_m hq0 hqM hq_b)

private lemma integrable_and_abs_integral_mul_le_eLpNorm {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {p q : ℝ} (hpq : p.HolderConjugate q) {φ ψ : β → ℝ}
    (hφ : MemLp φ (ENNReal.ofReal p) ν) (hψ : MemLp ψ (ENNReal.ofReal q) ν) :
    Integrable (fun x ↦ φ x * ψ x) ν ∧ |∫ x, φ x * ψ x ∂ν| ≤
      (eLpNorm φ (ENNReal.ofReal p) ν).toReal * (eLpNorm ψ (ENNReal.ofReal q) ν).toReal := by
  have hp_eq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hpq.pos).ne'
    ENNReal.ofReal_ne_top hφ.aestronglyMeasurable
  have hq_eq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hpq.symm.pos).ne'
    ENNReal.ofReal_ne_top hψ.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hpq.pos.le] at hp_eq
  rw [ENNReal.toReal_ofReal hpq.symm.pos.le] at hq_eq
  have hlin : ∫⁻ x, ‖φ x * ψ x‖ₑ ∂ν ≤
      eLpNorm φ (ENNReal.ofReal p) ν * eLpNorm ψ (ENNReal.ofReal q) ν := by
    rw [hp_eq, hq_eq]; simpa only [eNorm_mul, Pi.mul_apply] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq
        hφ.aestronglyMeasurable.eNorm hψ.aestronglyMeasurable.eNorm
  have hprod_lt := ENNReal.mul_lt_top hφ hψ
  refine ⟨⟨hφ.aestronglyMeasurable.mul hψ.aestronglyMeasurable, hlin.trans_lt hprod_lt⟩, ?_⟩
  calc |∫ x, φ x * ψ x ∂ν|
      ≤ (∫⁻ x, ‖φ x * ψ x‖ₑ ∂ν).toReal := by
        simpa only [Real.norm_eq_abs, ← Real.eNorm_eq_ofReal_abs] using
          norm_integral_le_lintegral_norm (fun x ↦ φ x * ψ x)
    _ ≤ (eLpNorm φ (ENNReal.ofReal p) ν).toReal * (eLpNorm ψ (ENNReal.ofReal q) ν).toReal :=
        (ENNReal.toReal_mono hprod_lt.ne hlin).trans_eq ENNReal.toReal_mul

/-- **Weak `Lᵖ(0, M)` convergence of `dyadicEquimeasurableSeq`**: for `1 < p < ∞` with Hölder
conjugate `q`, any `f ∈ Lᵖ(μ)`, and any `g ∈ Lᵍ(0, μ.real Set.univ)`, `∫ (F_k * g) → ∫ (F * g)`. -/
theorem tendsto_integral_dyadicEquimeasurableSeq_mul_of_memLp
    {μ : Measure α} [IsFiniteMeasure μ] {u₀ : α → ℝ} {D : ℝ → Set α}
    (hD : IsPseudoRearrangementFamily μ u₀ D) {p q : ℝ} (hpq : p.HolderConjugate q)
    {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ)
    {g : ℝ → ℝ} (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (Ioo 0 (μ.real univ)))) :
    Tendsto (fun k ↦ ∫ s in Ioo 0 (μ.real univ), dyadicEquimeasurableSeq μ D f k s * g s) atTop
      (𝓝 (∫ s in Ioo 0 (μ.real univ), pseudoRearrangement μ D f s * g s)) := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := univ)) with hM0 | hMpos
  · rw [← hM0, Ioo_self, Measure.restrict_empty]; simp
  · let M := μ.real univ; let μI := volume.restrict (Ioo 0 M)
    have : IsFiniteMeasure μI := isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])
    let pr := ENNReal.ofReal p; let qr := ENNReal.ofReal q
    have h1p : (1 : ℝ≥0∞) ≤ pr := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hpq.lt.le
    have h1q : (1 : ℝ≥0∞) ≤ qr := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hpq.symm.lt.le
    have hf_int : Integrable f μ := hf.integrable h1p; let F := pseudoRearrangement μ D f
    have hF_lp : MemLp F pr μI := (eLpNorm_pseudoRearrangement_le hD hpq.lt.le hf).trans_lt hf
    let Cf := (eLpNorm f pr μ).toReal; have hCf_nn : 0 ≤ Cf := ENNReal.toReal_nonneg
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    let δq := ε / (4 * (Cf + 1)); have hδq_pos : 0 < δq := by positivity
    obtain ⟨φ, hφ_supp, hφ_smooth, hφ_approx⟩ :=
      hg.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top h1q hδq_pos
    have hφ_lp : MemLp φ qr μI := hφ_smooth.continuous.memLp_of_hasCompactSupport hφ_supp
    have hgφ_lp : MemLp (g - φ) qr μI := hg.sub hφ_lp
    have hgφ_real : (eLpNorm (g - φ) qr μI).toReal ≤ δq :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ_approx).trans_eq
        (ENNReal.toReal_ofReal hδq_pos.le)
    obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφ_supp hφ_smooth (by simp)
    have hid_bv : BoundedVariationOn id (Ioo 0 M) :=
      (monotone_id.monotoneOn _).boundedVariationOn (C := M) fun s hs ↦ by
        rw [id_eq, abs_of_pos hs.1]; exact hs.2.le
    have hφ_bv : BoundedVariationOn φ (Ioo 0 M) := hC.comp_boundedVariationOn hid_bv
    obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.1
      (tendsto_integral_dyadicEquimeasurableSeq_mul_of_boundedVariationOn hD hf_int hφ_bv)
      (ε / 2) (half_pos hε)
    refine ⟨k₀, fun k hk ↦ ?_⟩; let Fk := dyadicEquimeasurableSeq μ D f k
    have hFk_lp : MemLp Fk pr μI := (memLp_dyadicEquimeasurableSeq_iff hD hf.aemeasurable k).2 hf
    obtain ⟨hFk_gφ, hFk_err⟩ := integrable_and_abs_integral_mul_le_eLpNorm hpq hFk_lp hgφ_lp
    obtain ⟨hF_gφ, hF_err⟩ := integrable_and_abs_integral_mul_le_eLpNorm hpq hF_lp hgφ_lp
    have hFk_φ := (integrable_and_abs_integral_mul_le_eLpNorm hpq hFk_lp hφ_lp).1
    have hF_φ := (integrable_and_abs_integral_mul_le_eLpNorm hpq hF_lp hφ_lp).1
    have hsp : ∀ {H : ℝ → ℝ}, Integrable (fun s ↦ H s * (g - φ) s) μI →
        Integrable (fun s ↦ H s * φ s) μI →
        ∫ s, H s * g s ∂μI = ∫ s, H s * (g - φ) s ∂μI + ∫ s, H s * φ s ∂μI := fun h1 h2 ↦ by
      rw [← integral_add h1 h2]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp only [Pi.sub_apply]; ring)
    have hmid := hk₀ k hk; rw [Real.dist_eq] at hmid
    have hFk_b : |∫ s, Fk s * (g - φ) s ∂μI| ≤ Cf * δq :=
      (hFk_err.trans_eq (by rw [eLpNorm_dyadicEquimeasurableSeq hD hf.aemeasurable k pr])).trans
        (mul_le_mul_of_nonneg_left hgφ_real hCf_nn)
    have hF_b : |∫ s, F s * (g - φ) s ∂μI| ≤ Cf * δq :=
      hF_err.trans (mul_le_mul
        (ENNReal.toReal_mono hf.ne (eLpNorm_pseudoRearrangement_le hD hpq.lt.le hf))
        hgφ_real ENNReal.toReal_nonneg hCf_nn)
    have h2Cf : 2 * (Cf * δq) ≤ ε / 2 := by
      calc 2 * (Cf * δq) = (ε / 2) * (Cf / (Cf + 1)) := by dsimp only [δq]; field_simp; ring
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left
            (div_le_one_of_le₀ (by linarith) (by positivity)) (by positivity)
        _ = ε / 2 := mul_one _
    rw [Real.dist_eq]
    change |(∫ s, Fk s * g s ∂μI) - (∫ s, F s * g s ∂μI)| < ε
    rw [hsp hFk_gφ hFk_φ, hsp hF_gφ hF_φ]
    have htri := (abs_add_le
      ((∫ s, Fk s * (g - φ) s ∂μI) - (∫ s, F s * (g - φ) s ∂μI))
      ((∫ s, Fk s * φ s ∂μI) - (∫ s, F s * φ s ∂μI))).trans_lt
      (add_lt_add_of_le_of_lt (abs_sub _ _) hmid)
    rw [show ((∫ s, Fk s * (g - φ) s ∂μI + ∫ s, Fk s * φ s ∂μI) -
        (∫ s, F s * (g - φ) s ∂μI + ∫ s, F s * φ s ∂μI)) =
      ((∫ s, Fk s * (g - φ) s ∂μI) - (∫ s, F s * (g - φ) s ∂μI)) +
        ((∫ s, Fk s * φ s ∂μI) - (∫ s, F s * φ s ∂μI)) by ring]
    linarith

/-- **Alvino–Trombetti equimeasurable approximation of pseudo-rearrangements**: for any integrable
`f : α → ℝ` on a finite measure space `(α, μ)` and any pseudo-rearrangement family `D`, there
exists a sequence `F : ℕ → ℝ → ℝ` of Borel measurable functions preserving nonnegativity, sharing
the real decreasing rearrangement and `Lᵖ` seminorms of `f`, converging against every
bounded-variation test function on `(0, μ.real Set.univ)` to `pseudoRearrangement μ D f`, and
converging weakly in `Lᵖ` whenever `1 < p < ∞` and `f ∈ Lᵖ(μ)`. -/
theorem exists_equimeasurable_weak_approx
    {μ : Measure α} [IsFiniteMeasure μ] {u₀ : α → ℝ} {D : ℝ → Set α}
    (hD : IsPseudoRearrangementFamily μ u₀ D) {f : α → ℝ} (hf : Integrable f μ) :
    ∃ F : ℕ → ℝ → ℝ, (∀ k, Measurable (F k)) ∧ (0 ≤ᵐ[μ] f → ∀ k s, 0 ≤ F k s) ∧
      (∀ k, decreasingRearrangementReal (volume.restrict (Ioo 0 (μ.real univ))) (F k) =
        decreasingRearrangementReal μ f) ∧
      (∀ k (p : ℝ≥0∞), eLpNorm (F k) p (volume.restrict (Ioo 0 (μ.real univ))) = eLpNorm f p μ) ∧
      (∀ g : ℝ → ℝ, BoundedVariationOn g (Ioo 0 (μ.real univ)) →
        Tendsto (fun k ↦ ∫ s in Ioo 0 (μ.real univ), F k s * g s) atTop
          (𝓝 (∫ s in Ioo 0 (μ.real univ), pseudoRearrangement μ D f s * g s))) ∧
      (∀ ⦃p q : ℝ⦄, p.HolderConjugate q → MemLp f (ENNReal.ofReal p) μ →
        ∀ g : ℝ → ℝ, MemLp g (ENNReal.ofReal q) (volume.restrict (Ioo 0 (μ.real univ))) →
          Tendsto (fun k ↦ ∫ s in Ioo 0 (μ.real univ), F k s * g s) atTop
            (𝓝 (∫ s in Ioo 0 (μ.real univ), pseudoRearrangement μ D f s * g s))) :=
  ⟨dyadicEquimeasurableSeq μ D f, fun k ↦ measurable_dyadicEquimeasurableSeq μ D f k,
    fun hf0 k s ↦ dyadicEquimeasurableSeq_nonneg hf0 k s,
    fun k ↦ decreasingRearrangementReal_dyadicEquimeasurableSeq hD hf.aemeasurable k,
    fun k p ↦ eLpNorm_dyadicEquimeasurableSeq hD hf.aemeasurable k p,
    fun _ hg ↦ tendsto_integral_dyadicEquimeasurableSeq_mul_of_boundedVariationOn hD hf hg,
    fun _ _ hpq hfp _ hg ↦ tendsto_integral_dyadicEquimeasurableSeq_mul_of_memLp hD hpq hfp hg⟩

end Convergence

section PlateauWitness

/-- Benchmark function on `[0, 2]` with a unit-height plateau on `[0, 1]` and linear decay `2 - x`
on `(1, 2]`. -/
def plateauExampleFun (x : ℝ) : ℝ := if x ≤ 1 then 1 else 2 - x

/-- Definitional unfolding of `MeasureTheory.plateauExampleFun`. -/
theorem plateauExampleFun_def (x : ℝ) : plateauExampleFun x = if x ≤ 1 then 1 else 2 - x := (rfl)

@[simp, grind =]
theorem plateauExampleFun_of_le_one {x : ℝ} (hx : x ≤ 1) :
    plateauExampleFun x = 1 := ite_eq_left hx

@[simp, grind =]
theorem plateauExampleFun_of_one_lt {x : ℝ} (hx : 1 < x) : plateauExampleFun x = 2 - x :=
  ite_eq_right hx.not_ge

/-- `plateauExampleFun` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_plateauExampleFun : Measurable plateauExampleFun :=
  measurable_const.ite measurableSet_Iic (measurable_const.sub measurable_id)

/-- On `([0, 2], volume.restrict (Icc 0 2))`, `s ↦ Icc 0 s` is an Alvino–Trombetti
pseudo-rearrangement family for `plateauExampleFun`. -/
theorem isPseudoRearrangementFamily_plateauExampleFun :
    IsPseudoRearrangementFamily (volume.restrict (Icc 0 2)) plateauExampleFun
      (fun s ↦ Icc 0 s) := by
  let μ := volume.restrict (Icc (0 : ℝ) 2)
  have hM : μ.real univ = 2 := by
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, Real.volume_real_Icc]; norm_num
  have hms := measurableSet_lt_abs measurable_plateauExampleFun
  rw [isPseudoRearrangementFamily_iff, hM]
  refine ⟨fun _ _ ↦ measurableSet_Icc, fun s hs ↦ ?_, fun _ _ _ _ hle ↦ Icc_subset_Icc_right hle,
    fun t _ ↦ ?_⟩
  · rw [measureReal_restrict_apply measurableSet_Icc,
      inter_eq_left.2 (Icc_subset_Icc_right hs.2), Real.volume_real_Icc, sub_zero, max_eq_left hs.1]
  · rcases le_or_gt 1 t with ht1 | ht1
    · have hset : {x | t < |plateauExampleFun x|} ∩ Icc 0 2 = ∅ := eq_empty_of_forall_notMem
        fun x ⟨hgt, _, hx2⟩ ↦ by
          simp only [mem_ofPred_eq] at hgt; by_cases hx1 : x ≤ 1
          · rw [plateauExampleFun_of_le_one hx1, abs_one] at hgt; linarith
          · rw [plateauExampleFun_of_one_lt (not_le.1 hx1), abs_of_nonneg (by linarith)] at hgt
            linarith
      rw [show distributionFun μ plateauExampleFun t = 0 by
        rw [distributionFun_def, measureReal_restrict_apply (hms t), hset, measureReal_empty],
        Icc_self]
      have h0 : μ {0} = 0 := le_antisymm
        ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) bot_le
      have hemp : μ {x | t < |plateauExampleFun x|} = 0 := by
        rw [Measure.restrict_apply (hms t), hset, measure_empty]
      exact (ae_eq_empty.2 h0).trans (ae_eq_empty.2 hemp).symm
    · have hset : {x | t < |plateauExampleFun x|} ∩ Icc 0 2 = Ico 0 (2 - t) := ext fun x ↦ by
        simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ico]
        refine ⟨fun ⟨hgt, hx0, hx2⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hxt⟩ ↦ ⟨?_, hx0, by linarith⟩⟩
        · by_cases hx1 : x ≤ 1; · linarith
          rw [plateauExampleFun_of_one_lt (not_le.1 hx1), abs_of_nonneg (by linarith)] at hgt
          linarith
        · by_cases hx1 : x ≤ 1; · rw [plateauExampleFun_of_le_one hx1, abs_one]; exact ht1
          rw [plateauExampleFun_of_one_lt (not_le.1 hx1), abs_of_nonneg (by linarith)]; linarith
      rw [show distributionFun μ plateauExampleFun t = 2 - t by
        rw [distributionFun_def, measureReal_restrict_apply (hms t), hset, Real.volume_real_Ico,
          sub_zero, max_eq_left (by linarith)]]
      refine ae_eq_set.2 ⟨?_, ?_⟩
      · rw [Measure.restrict_apply' measurableSet_Icc]
        refine measure_mono_null (t := {2 - t}) (fun x ⟨⟨hx1, hxnot⟩, _⟩ ↦ mem_singleton_iff.2 ?_)
          Real.volume_singleton
        have hnotIco : x ∉ Ico 0 (2 - t) := fun h ↦ hxnot ((hset.symm ▸ h).1)
        simp only [mem_Ico, not_and, not_lt] at hnotIco; exact le_antisymm hx1.2 (hnotIco hx1.1)
      · rw [Measure.restrict_apply' measurableSet_Icc, show
          ({x | t < |plateauExampleFun x|} \ Icc 0 (2 - t)) ∩ Icc 0 2 = ∅ from
          eq_empty_of_forall_notMem fun x ⟨⟨hx1, hxnot⟩, hxI⟩ ↦ by
            have hIco : x ∈ Ico 0 (2 - t) := hset ▸ ⟨hx1, hxI⟩
            exact hxnot ⟨hIco.1, hIco.2.le⟩, measure_empty]

/-- Hypothesis-sharpness witness: on `([0, 2], volume.restrict (Icc 0 2))`, the constant empty
family fails to be a pseudo-rearrangement family for `plateauExampleFun`. -/
theorem not_isPseudoRearrangementFamily_plateauExampleFun_empty :
    ¬ IsPseudoRearrangementFamily (volume.restrict (Icc 0 2)) plateauExampleFun (fun _ ↦ ∅) := by
  intro hD
  have hM : (volume.restrict (Icc (0 : ℝ) 2)).real univ = 2 := by
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, Real.volume_real_Icc]; norm_num
  have h2 := hD.measureReal_eq (s := 2) (by rw [hM]; exact ⟨by norm_num, le_rfl⟩); simp at h2

/-- On `([0, 2], volume.restrict (Icc 0 2))` with nested family `s ↦ Icc 0 s`, for every
`s ∈ [0, 2]` the integral of the pseudo-rearrangement of `id` over `(0, s)` equals
`∫ x in Icc 0 s, x`. -/
theorem setIntegral_pseudoRearrangement_plateauExampleFun_id {s : ℝ} (hs : s ∈ Icc 0 2) :
    ∫ t in Ioo 0 s,
      pseudoRearrangement (volume.restrict (Icc 0 2)) (fun r ↦ Icc 0 r) id t =
      ∫ x in Icc 0 s, x := by
  have hD := isPseudoRearrangementFamily_plateauExampleFun
  have hM : (volume.restrict (Icc (0 : ℝ) 2)).real univ = 2 := by
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, Real.volume_real_Icc]; norm_num
  have hid : Integrable (id : ℝ → ℝ) (volume.restrict (Icc 0 2)) :=
    (integrable_const (2 : ℝ)).mono' measurable_id.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ by
        rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  have hs' : s ∈ Icc 0 ((volume.restrict (Icc (0 : ℝ) 2)).real univ) := by rwa [hM]
  rw [setIntegral_pseudoRearrangement_Ioo hD hid hs', Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.2 (Icc_subset_Icc_right hs.2)]
  rfl

end PlateauWitness

end MeasureTheory
