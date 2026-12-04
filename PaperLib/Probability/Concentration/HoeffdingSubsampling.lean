module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Uniform Subsampling Without Replacement and Hoeffding's Convex Comparison

Defines the uniform probability measure `ProbabilityTheory.uniformInjSampleMeasure` on injective
coordinate selections `{ω : Fin m → Fin N // Function.Injective ω}`, proves its finite-sum
expectation formula, and establishes Hoeffding's convex expectation comparison theorem (Theorem 4
of Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist.
Assoc. 58 (1963), 13–30).

## Main declarations

- `ProbabilityTheory.uniformInjSampleMeasure`: uniform probability measure on injective tuples
  `{ω : Fin m → Fin N // Function.Injective ω}`.
- `ProbabilityTheory.isProbabilityMeasure_uniformInjSampleMeasure`: probability measure witness
  when `m ≤ N`.
- `ProbabilityTheory.integral_uniformInjSampleMeasure`: finite-sum expectation formula.
- `ProbabilityTheory.hoeffding_convex_sum_le`: Hoeffding's convex expectation comparison between
  uniform sampling without replacement and uniform sampling with replacement.
- `ProbabilityTheory.hoeffdingSubsampling_fin_two_witness`: explicit `m = 1, N = 2` witness.
-/

public section

open scoped ENNReal
open MeasureTheory

namespace ProbabilityTheory

section UniformInjMeasure

/-- Uniform probability measure on injective coordinate selections
`{ω : Fin m → Fin N // Function.Injective ω}` (sampling `m` indices from `N` without
replacement). -/
noncomputable def uniformInjSampleMeasure (m N : ℕ) :
    Measure {ω : Fin m → Fin N // Function.Injective ω} :=
  ((Nat.descFactorial N m : ℝ≥0∞))⁻¹ • Measure.count

private lemma card_injective_fin_fun (m N : ℕ) :
    Fintype.card {ω : Fin m → Fin N // Function.Injective ω} = Nat.descFactorial N m := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin m) (Fin N)),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

theorem isProbabilityMeasure_uniformInjSampleMeasure {m N : ℕ} (hmN : m ≤ N) :
    IsProbabilityMeasure (uniformInjSampleMeasure m N) := by
  refine ⟨?_⟩
  rw [uniformInjSampleMeasure, smul_apply, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, card_injective_fin_fun m N, smul_eq_mul]
  have hpos : 0 < Nat.descFactorial N m := Nat.descFactorial_pos.mpr hmN
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

theorem integral_uniformInjSampleMeasure {m N : ℕ}
    (f : {ω : Fin m → Fin N // Function.Injective ω} → ℝ) :
    ∫ ω, f ω ∂uniformInjSampleMeasure m N =
      ((Nat.descFactorial N m : ℝ))⁻¹ *
        ∑ ω : {ω : Fin m → Fin N // Function.Injective ω}, f ω := by
  rw [uniformInjSampleMeasure, integral_smul_measure, MeasureTheory.integral_count f,
    smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

end UniformInjMeasure

section HoeffdingComparison

private abbrev InjTuple (m N : ℕ) := {ω : Fin m → Fin N // Function.Injective ω}

private abbrev FiberElem {m N : ℕ} (y : Fin m → Fin N) :=
  {x : InjTuple m N // ∀ a : Fin m, ∃ j : Fin m, x.1 j = y a}

private lemma fiber_unique_preimage {m N : ℕ} (y : Fin m → Fin N) (x : FiberElem y)
    (s : ↥(Finset.univ.image y)) :
    ∃! j : Fin m, x.1.1 j = s.1 := by
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp s.2
  obtain ⟨j, hj⟩ := x.2 a
  exact ⟨j, hj.trans ha, fun j' hj' ↦ x.1.2 (hj'.trans (hj.trans ha).symm)⟩

private noncomputable def hoeffdingToAlpha {m N : ℕ} (y : Fin m → Fin N) (x : FiberElem y) :
    ↥(Finset.univ.image y) ↪ Fin m :=
  ⟨fun s ↦ (fiber_unique_preimage y x s).choose, fun s₁ s₂ h ↦ by
    dsimp only at h
    have h1 : x.1.1 (fiber_unique_preimage y x s₁).choose = s₁.1 :=
      (fiber_unique_preimage y x s₁).choose_spec.1
    have h2 : x.1.1 (fiber_unique_preimage y x s₂).choose = s₂.1 :=
      (fiber_unique_preimage y x s₂).choose_spec.1
    rw [h] at h1
    exact Subtype.ext (h1.symm.trans h2)⟩

private lemma card_sdiff_image_alpha {m N : ℕ} (y : Fin m → Fin N)
    (α : ↥(Finset.univ.image y) ↪ Fin m) :
    (Finset.univ \ Finset.univ.image α).card = m - (Finset.univ.image y).card := by
  classical
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ α.injective, Finset.card_univ, Fintype.card_coe]

private noncomputable def hoeffdingToBeta {m N : ℕ} (y : Fin m → Fin N) (x : FiberElem y) :
    Fin (m - (Finset.univ.image y).card) ↪
      ↥((Finset.univ : Finset (Fin N)) \ Finset.univ.image y) :=
  let α := hoeffdingToAlpha y x
  let iso := (Finset.univ \ Finset.univ.image α).orderIsoOfFin (card_sdiff_image_alpha y α)
  ⟨fun t ↦ ⟨x.1.1 (iso t).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ by
    have hnot := (Finset.mem_sdiff.mp (iso t).2).2
    apply hnot
    refine Finset.mem_image.mpr ⟨⟨x.1.1 (iso t).1, hmem⟩, Finset.mem_univ _, ?_⟩
    exact x.1.2 ((fiber_unique_preimage y x ⟨x.1.1 (iso t).1, hmem⟩).choose_spec.1)⟩⟩,
    fun t₁ t₂ h ↦ iso.injective (Subtype.ext (x.1.2 (congrArg Subtype.val h)))⟩

private noncomputable def hoeffdingFromPair {m N : ℕ} (y : Fin m → Fin N)
    (p : (↥(Finset.univ.image y) ↪ Fin m) ×
      (Fin (m - (Finset.univ.image y).card) ↪
        ↥((Finset.univ : Finset (Fin N)) \ Finset.univ.image y))) :
    FiberElem y :=
  let α := p.1
  let β := p.2
  let iso := (Finset.univ \ Finset.univ.image α).orderIsoOfFin (card_sdiff_image_alpha y α)
  ⟨⟨fun j ↦ if hj : j ∈ Finset.univ.image α then
      (Finset.mem_image.mp hj).choose.1
    else
      (β (iso.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩)).1,
    fun j₁ j₂ heq ↦ by
      dsimp only at heq
      split_ifs at heq with h1 h2 h2
      · have hc1 := (Finset.mem_image.mp h1).choose_spec.2
        have hc2 := (Finset.mem_image.mp h2).choose_spec.2
        rw [← hc1, ← hc2, Subtype.ext heq]
      · have hmem : (Finset.mem_image.mp h1).choose.1 ∈ Finset.univ.image y :=
          (Finset.mem_image.mp h1).choose.2
        rw [heq] at hmem
        exact absurd hmem
          (Finset.mem_sdiff.mp
            (β (iso.symm ⟨j₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩)).2).2
      · have hmem : (Finset.mem_image.mp h2).choose.1 ∈ Finset.univ.image y :=
          (Finset.mem_image.mp h2).choose.2
        rw [← heq] at hmem
        exact absurd hmem
          (Finset.mem_sdiff.mp
            (β (iso.symm ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩)).2).2
      · have hinj := iso.symm.injective (β.injective (Subtype.ext heq))
        exact congrArg Subtype.val hinj⟩,
    fun a ↦ by
      let s : ↥(Finset.univ.image y) := ⟨y a, Finset.mem_image_of_mem y (Finset.mem_univ a)⟩
      have hs_mem : α s ∈ Finset.univ.image α := Finset.mem_image_of_mem α (Finset.mem_univ s)
      refine ⟨α s, ?_⟩
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hs_mem)]
      exact congrArg Subtype.val (α.injective (Finset.mem_image.mp hs_mem).choose_spec.2)⟩

private lemma hoeffdingFromPair_left_inv {m N : ℕ} (y : Fin m → Fin N) (x : FiberElem y) :
    hoeffdingFromPair y (hoeffdingToAlpha y x, hoeffdingToBeta y x) = x := by
  refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
  dsimp only [hoeffdingFromPair]
  split_ifs with hj
  · have hch := (Finset.mem_image.mp hj).choose_spec.2
    have hx_eq := (fiber_unique_preimage y x (Finset.mem_image.mp hj).choose).choose_spec.1
    exact hx_eq.symm.trans (congrArg x.1.1 hch)
  · dsimp only [hoeffdingToBeta, Function.Embedding.coeFn_mk]
    have hsymm := ((Finset.univ \ Finset.univ.image (hoeffdingToAlpha y x)).orderIsoOfFin
      (card_sdiff_image_alpha y (hoeffdingToAlpha y x))).apply_symm_apply
      ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩
    exact congrArg (fun u : ↥(Finset.univ \ Finset.univ.image (hoeffdingToAlpha y x)) ↦ x.1.1 u.1)
      hsymm

private lemma hoeffdingToAlpha_fromPair {m N : ℕ} (y : Fin m → Fin N)
    (α : ↥(Finset.univ.image y) ↪ Fin m)
    (β : Fin (m - (Finset.univ.image y).card) ↪
      ↥((Finset.univ : Finset (Fin N)) \ Finset.univ.image y)) :
    hoeffdingToAlpha y (hoeffdingFromPair y (α, β)) = α := by
  refine Function.Embedding.ext fun s ↦ ?_
  have hs_mem : α s ∈ Finset.univ.image α := Finset.mem_image_of_mem α (Finset.mem_univ s)
  have hval : (hoeffdingFromPair y (α, β)).1.1 (α s) = s.1 := by
    dsimp only [hoeffdingFromPair]
    rw [dite_eq_left_of_eq_true (eq_true hs_mem)]
    exact congrArg Subtype.val (α.injective (Finset.mem_image.mp hs_mem).choose_spec.2)
  exact (fiber_unique_preimage y (hoeffdingFromPair y (α, β)) s).unique
    (fiber_unique_preimage y (hoeffdingFromPair y (α, β)) s).choose_spec.1 hval

private lemma hoeffdingToBeta_val {m N : ℕ} (y : Fin m → Fin N) (x : FiberElem y)
    (t : Fin (m - (Finset.univ.image y).card)) :
    (hoeffdingToBeta y x t).1 =
      x.1.1 (((Finset.univ \ Finset.univ.image (hoeffdingToAlpha y x)).orderIsoOfFin
        (card_sdiff_image_alpha y (hoeffdingToAlpha y x))) t).1 := rfl

private lemma hoeffdingFromPair_right_inv {m N : ℕ} (y : Fin m → Fin N)
    (p : (↥(Finset.univ.image y) ↪ Fin m) ×
      (Fin (m - (Finset.univ.image y).card) ↪
        ↥((Finset.univ : Finset (Fin N)) \ Finset.univ.image y))) :
    (hoeffdingToAlpha y (hoeffdingFromPair y p),
      hoeffdingToBeta y (hoeffdingFromPair y p)) = p := by
  rcases p with ⟨α, β⟩
  have hα := hoeffdingToAlpha_fromPair y α β
  refine Prod.ext hα (Function.Embedding.ext fun t ↦ Subtype.ext ?_)
  rw [hoeffdingToBeta_val]
  generalize hoeffdingToAlpha y (hoeffdingFromPair y (α, β)) = α' at hα ⊢
  subst hα
  have hmem_sdiff :
      ((Finset.univ \ Finset.univ.image α').orderIsoOfFin (card_sdiff_image_alpha y α') t).1 ∉
        Finset.univ.image α' :=
    (Finset.mem_sdiff.mp
      ((Finset.univ \ Finset.univ.image α').orderIsoOfFin (card_sdiff_image_alpha y α') t).2).2
  dsimp only [hoeffdingFromPair]
  rw [dite_eq_right_of_eq_false (eq_false hmem_sdiff)]
  have heq_idx :
      (⟨((Finset.univ \ Finset.univ.image α').orderIsoOfFin (card_sdiff_image_alpha y α') t).1,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem_sdiff⟩⟩ :
          ↥(Finset.univ \ Finset.univ.image α')) =
        (Finset.univ \ Finset.univ.image α').orderIsoOfFin (card_sdiff_image_alpha y α') t :=
    Subtype.ext rfl
  rw [heq_idx, OrderIso.symm_apply_apply]

private noncomputable def hoeffdingFiberEquiv {m N : ℕ} (y : Fin m → Fin N) :
    FiberElem y ≃
      (↥(Finset.univ.image y) ↪ Fin m) ×
        (Fin (m - (Finset.univ.image y).card) ↪
          ↥((Finset.univ : Finset (Fin N)) \ Finset.univ.image y)) where
  toFun x := (hoeffdingToAlpha y x, hoeffdingToBeta y x)
  invFun := hoeffdingFromPair y
  left_inv := hoeffdingFromPair_left_inv y
  right_inv := hoeffdingFromPair_right_inv y

private lemma card_injective_range_contains {m N : ℕ} (y : Fin m → Fin N) :
    (Finset.univ.filter fun x : InjTuple m N ↦
        ∀ a : Fin m, ∃ j : Fin m, x.1 j = y a).card =
      m.descFactorial (Finset.univ.image y).card *
        (N - (Finset.univ.image y).card).descFactorial (m - (Finset.univ.image y).card) := by
  classical
  have hcard1 : (Finset.univ.filter fun x : InjTuple m N ↦
      ∀ a : Fin m, ∃ j : Fin m, x.1 j = y a).card =
      Fintype.card (FiberElem y) := by
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr (hoeffdingFiberEquiv y), Fintype.card_prod,
    Fintype.card_embedding_eq, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin]

private lemma hoeffding_weight_fiber_sum {m N : ℕ} [NeZero N]
    (w : (Fin m → Fin m) → ℝ)
    (hw : ∀ g : Fin m → Fin m,
      w g = (Nat.descFactorial N (Finset.univ.image g).card : ℝ) /
        ((N : ℝ) ^ m * (Nat.descFactorial m (Finset.univ.image g).card : ℝ)))
    (y : Fin m → Fin N) :
    ∑ x : InjTuple m N,
      ∑ g ∈ Finset.univ.filter (fun g : Fin m → Fin m ↦ (fun i ↦ x.1 (g i)) = y), w g =
      (Nat.descFactorial N m : ℝ) / (N : ℝ) ^ m := by
  classical
  let k := (Finset.univ.image y).card
  have hkm : k ≤ m := (Finset.card_image_le).trans_eq (Fintype.card_fin m)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hmk_pos : 0 < m.descFactorial k := Nat.descFactorial_pos.mpr hkm
  let F := Finset.univ.filter fun x : InjTuple m N ↦ ∀ a : Fin m, ∃ j : Fin m, x.1 j = y a
  have hterm : ∀ x : InjTuple m N,
      ∑ g ∈ Finset.univ.filter (fun g : Fin m → Fin m ↦ (fun i ↦ x.1 (g i)) = y), w g =
        if x ∈ F then
          (Nat.descFactorial N k : ℝ) / ((N : ℝ) ^ m * (Nat.descFactorial m k : ℝ))
        else 0 := by
    intro x
    split_ifs with hx
    · have hex : ∃! g : Fin m → Fin m, (fun i ↦ x.1 (g i)) = y := by
        have hch : ∀ a : Fin m, ∃ j : Fin m, x.1 j = y a := (Finset.mem_filter.mp hx).2
        refine ⟨fun a ↦ (hch a).choose, funext fun a ↦ (hch a).choose_spec, fun g' hg' ↦ ?_⟩
        exact funext fun a ↦ x.2 ((congrFun hg' a).trans (hch a).choose_spec.symm)
      obtain ⟨g₀, hg₀, hg₀_uniq⟩ := hex
      have hfilt : Finset.univ.filter (fun g : Fin m → Fin m ↦ (fun i ↦ x.1 (g i)) = y) = {g₀} := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ hg₀_uniq g h, fun h ↦ h ▸ hg₀⟩
      rw [hfilt, Finset.sum_singleton, hw g₀]
      have himg_eq : (Finset.univ.image g₀).card = k := by
        have himg_y : Finset.univ.image y = (Finset.univ.image g₀).image x.1 := by
          ext n
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, rfl⟩
            exact ⟨g₀ a, ⟨a, rfl⟩, congrFun hg₀ a⟩
          · rintro ⟨j, ⟨a, rfl⟩, rfl⟩
            exact ⟨a, (congrFun hg₀ a).symm⟩
        rw [show k = (Finset.univ.image y).card from rfl, himg_y,
          Finset.card_image_of_injective _ x.2]
      rw [himg_eq]
    · have hzero : Finset.univ.filter (fun g : Fin m → Fin m ↦ (fun i ↦ x.1 (g i)) = y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro g _ hg
        apply hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun a ↦ ⟨g a, congrFun hg a⟩⟩
      rw [hzero, Finset.sum_empty]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_const, nsmul_eq_mul, card_injective_range_contains y]
  have hdesc := Nat.descFactorial_mul_descFactorial hkm (n := N)
  have hdesc_cast : ((N - k).descFactorial (m - k) : ℝ) * (N.descFactorial k : ℝ) =
      (N.descFactorial m : ℝ) := by exact_mod_cast hdesc
  have hm_ne : (m.descFactorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmk_pos.ne'
  have hNm_ne : (N : ℝ) ^ m ≠ 0 := pow_ne_zero m hN_pos.ne'
  calc ((m.descFactorial k * (N - k).descFactorial (m - k) : ℕ) : ℝ) *
        ((N.descFactorial k : ℝ) / ((N : ℝ) ^ m * (m.descFactorial k : ℝ)))
      = ((m.descFactorial k : ℝ) *
          (((N - k).descFactorial (m - k) : ℝ) * (N.descFactorial k : ℝ))) /
          ((N : ℝ) ^ m * (m.descFactorial k : ℝ)) := by push_cast; ring
    _ = ((m.descFactorial k : ℝ) * (N.descFactorial m : ℝ)) /
          ((N : ℝ) ^ m * (m.descFactorial k : ℝ)) := by rw [hdesc_cast]
    _ = (N.descFactorial m : ℝ) / (N : ℝ) ^ m := by field_simp [hm_ne, hNm_ne]

private lemma hoeffding_weight_sum_eq_one {m N : ℕ} (hmN : m ≤ N) [NeZero N]
    (w : (Fin m → Fin m) → ℝ)
    (hw : ∀ g : Fin m → Fin m,
      w g = (Nat.descFactorial N (Finset.univ.image g).card : ℝ) /
        ((N : ℝ) ^ m * (Nat.descFactorial m (Finset.univ.image g).card : ℝ))) :
    ∑ g : Fin m → Fin m, w g = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hNm_pos : 0 < Nat.descFactorial N m := Nat.descFactorial_pos.mpr hmN
  have htot :
      ∑ y : Fin m → Fin N, ∑ x : InjTuple m N,
        ∑ g ∈ Finset.univ.filter (fun g : Fin m → Fin m ↦ (fun i ↦ x.1 (g i)) = y), w g =
      ∑ y : Fin m → Fin N, (Nat.descFactorial N m : ℝ) / (N : ℝ) ^ m :=
    Finset.sum_congr rfl fun y _ ↦ hoeffding_weight_fiber_sum w hw y
  have hrhs : ∑ _y : Fin m → Fin N, (Nat.descFactorial N m : ℝ) / (N : ℝ) ^ m =
      (Nat.descFactorial N m : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp [pow_ne_zero m hN_pos.ne']
  have hlhs :
      ∑ y : Fin m → Fin N, ∑ x : InjTuple m N,
        ∑ g ∈ Finset.univ.filter (fun g : Fin m → Fin m ↦ (fun i ↦ x.1 (g i)) = y), w g =
      (Nat.descFactorial N m : ℝ) * ∑ g : Fin m → Fin m, w g := by
    rw [Finset.sum_comm]
    calc ∑ x : InjTuple m N, ∑ y : Fin m → Fin N,
          ∑ g ∈ Finset.univ.filter (fun g : Fin m → Fin m ↦ (fun i ↦ x.1 (g i)) = y), w g
        = ∑ _x : InjTuple m N, ∑ g : Fin m → Fin m, w g := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin m → Fin m))
            (fun g i ↦ x.1 (g i)) w]
      _ = (Nat.descFactorial N m : ℝ) * ∑ g : Fin m → Fin m, w g := by
          simp only [Finset.sum_const, Finset.card_univ, card_injective_fin_fun, nsmul_eq_mul]
  rw [hlhs, hrhs] at htot
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hNm_pos.ne') (htot.trans (mul_one _).symm)

private lemma hoeffding_barycenter {m N : ℕ} (hmN : m ≤ N) [NeZero N]
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (w : (Fin m → Fin m) → ℝ)
    (hw : ∀ g : Fin m → Fin m,
      w g = (Nat.descFactorial N (Finset.univ.image g).card : ℝ) /
        ((N : ℝ) ^ m * (Nat.descFactorial m (Finset.univ.image g).card : ℝ)))
    (v : Fin N → V) (x : InjTuple m N) :
    ∑ g : Fin m → Fin m, w g • (∑ i : Fin m, v (x.1 (g i))) = ∑ i : Fin m, v (x.1 i) := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    exact Finset.sum_eq_zero fun g _ ↦ by
      have : (∑ i : Fin 0, v (x.1 (g i))) = 0 := Finset.sum_empty
      rw [this, smul_zero]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hinner : ∀ g : Fin m → Fin m,
      ∑ i : Fin m, v (x.1 (g i)) =
        ∑ j : Fin m, ((Finset.univ.filter fun i : Fin m ↦ g i = j).card : ℝ) • v (x.1 j) := by
    intro g
    calc ∑ i : Fin m, v (x.1 (g i))
        = ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g i = j), v (x.1 (g i)) := by
          rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin m)) g (fun i ↦ v (x.1 (g i)))]
      _ = ∑ j : Fin m, ((Finset.univ.filter fun i : Fin m ↦ g i = j).card : ℝ) • v (x.1 j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
            Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  simp_rw [hinner, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  have hcoeff : ∀ j : Fin m,
      ∑ g : Fin m → Fin m, w g * ((Finset.univ.filter fun i : Fin m ↦ g i = j).card : ℝ) =
        ∑ g : Fin m → Fin m, w g * ((Finset.univ.filter fun i : Fin m ↦ g i = j₀).card : ℝ) := by
    intro j
    let σ : Equiv.Perm (Fin m) := Equiv.swap j j₀
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ σ) _ _ ?_
    intro g
    have hcomp : (Equiv.piCongrRight fun _ ↦ σ) g = σ ∘ g := by
      ext i; rfl
    have hcard_img : (Finset.univ.image (σ ∘ g)).card = (Finset.univ.image g).card := by
      rw [show Finset.univ.image (σ ∘ g) = (Finset.univ.image g).image σ by
        ext a; simp [Function.comp_apply]]
      exact Finset.card_image_of_injective _ σ.injective
    have hw_eq : w ((Equiv.piCongrRight fun _ ↦ σ) g) = w g := by
      rw [hcomp, hw, hw, hcard_img]
    have hcnt_eq :
        Finset.univ.filter (fun i : Fin m ↦ (Equiv.piCongrRight fun _ ↦ σ) g i = j₀) =
          Finset.univ.filter (fun i : Fin m ↦ g i = j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcomp, Function.comp_apply, σ]
      exact ⟨fun h ↦ by
        have h' := congrArg (Equiv.swap j j₀) h
        simp only [Equiv.swap_apply_self, Equiv.swap_apply_right] at h'
        exact h', fun h ↦ by simp [h]⟩
    rw [hw_eq, hcnt_eq]
  have hsum_j :
      ∑ j : Fin m, ∑ g : Fin m → Fin m,
          w g * ((Finset.univ.filter fun i : Fin m ↦ g i = j).card : ℝ) =
        (m : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ g : Fin m → Fin m, ∑ j : Fin m,
          w g * ((Finset.univ.filter fun i : Fin m ↦ g i = j).card : ℝ)
        = ∑ g : Fin m → Fin m,
            w g * ∑ j : Fin m, ((Finset.univ.filter fun i : Fin m ↦ g i = j).card : ℝ) := by
          refine Finset.sum_congr rfl fun g _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ g : Fin m → Fin m, w g * (m : ℝ) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          congr 1
          norm_cast
          rw [← Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ by
            rw [Function.onFun, Finset.disjoint_filter]
            intro i _ h1 h2
            exact hne (h1.symm.trans h2))]
          have huni : (Finset.univ.biUnion fun j : Fin m ↦
              Finset.univ.filter fun i : Fin m ↦ g i = j) = Finset.univ := by
            ext i
            simp
          rw [huni, Finset.card_univ, Fintype.card_fin]
      _ = (∑ g : Fin m → Fin m, w g) * (m : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (m : ℝ) := by rw [hoeffding_weight_sum_eq_one hmN w hw, one_mul]
  have hconst_sum :
      ∑ _j : Fin m, ∑ g : Fin m → Fin m,
          w g * ((Finset.univ.filter fun i : Fin m ↦ g i = j₀).card : ℝ) = (m : ℝ) := by
    calc ∑ _j : Fin m, ∑ g : Fin m → Fin m,
            w g * ((Finset.univ.filter fun i : Fin m ↦ g i = j₀).card : ℝ)
        = ∑ j : Fin m, ∑ g : Fin m → Fin m,
            w g * ((Finset.univ.filter fun i : Fin m ↦ g i = j).card : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ (hcoeff j).symm
      _ = (m : ℝ) := hsum_j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hconst_sum
  have hc1 :
      ∑ g : Fin m → Fin m, w g * ((Finset.univ.filter fun i : Fin m ↦ g i = j₀).card : ℝ) = 1 :=
    mul_left_cancel₀ hm_pos.ne' (hconst_sum.trans (mul_one _).symm)
  have hsum_smul :
      (∑ g : Fin m → Fin m,
          w g • (((Finset.univ.filter fun i : Fin m ↦ g i = j₀).card : ℝ) • v (x.1 j₀))) =
        (∑ g : Fin m → Fin m, w g * ((Finset.univ.filter fun i : Fin m ↦ g i = j₀).card : ℝ)) •
          v (x.1 j₀) := by
    simp_rw [smul_smul]
    exact Finset.sum_smul.symm
  rw [hsum_smul, hc1, one_smul]
  simp [Finset.filter_eq']

/-- **Hoeffding's convex expectation comparison** (Hoeffding 1963, Theorem 4): sampling `m`
elements from `v : Fin N → V` uniformly without replacement gives a smaller expected value under
any globally convex functional `f : V → ℝ` than sampling with replacement. -/
theorem hoeffding_convex_sum_le {m N : ℕ} (hmN : m ≤ N) [NeZero N]
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : V → ℝ} (hf : ConvexOn ℝ Set.univ f) (v : Fin N → V) :
    ((Nat.descFactorial N m : ℝ))⁻¹ *
        ∑ x : {ω : Fin m → Fin N // Function.Injective ω}, f (∑ i : Fin m, v (x.1 i)) ≤
      ((N ^ m : ℝ))⁻¹ * ∑ y : Fin m → Fin N, f (∑ i : Fin m, v (y i)) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hNm_pos : 0 < Nat.descFactorial N m := Nat.descFactorial_pos.mpr hmN
  let w : (Fin m → Fin m) → ℝ := fun g ↦
    (Nat.descFactorial N (Finset.univ.image g).card : ℝ) /
      ((N : ℝ) ^ m * (Nat.descFactorial m (Finset.univ.image g).card : ℝ))
  have hw_nn : ∀ g ∈ (Finset.univ : Finset (Fin m → Fin m)), 0 ≤ w g := fun _ _ ↦ by
    dsimp [w]
    positivity
  have hw_sum : ∑ g ∈ (Finset.univ : Finset (Fin m → Fin m)), w g = 1 :=
    hoeffding_weight_sum_eq_one hmN w (fun _ ↦ rfl)
  have hjensen : ∀ x : InjTuple m N,
      f (∑ i : Fin m, v (x.1 i)) ≤
        ∑ g : Fin m → Fin m, w g * f (∑ i : Fin m, v (x.1 (g i))) := fun x ↦ by
    have hle := hf.map_sum_le hw_nn hw_sum (fun g _ ↦ Set.mem_univ (∑ i : Fin m, v (x.1 (g i))))
    simpa only [smul_eq_mul, hoeffding_barycenter hmN w (fun _ ↦ rfl) v x] using hle
  have hsum_x :
      ∑ x : InjTuple m N, f (∑ i : Fin m, v (x.1 i)) ≤
        ((Nat.descFactorial N m : ℝ) / (N : ℝ) ^ m) *
          ∑ y : Fin m → Fin N, f (∑ i : Fin m, v (y i)) := by
    calc ∑ x : InjTuple m N, f (∑ i : Fin m, v (x.1 i))
        ≤ ∑ x : InjTuple m N,
            ∑ g : Fin m → Fin m, w g * f (∑ i : Fin m, v (x.1 (g i))) :=
          Finset.sum_le_sum fun x _ ↦ hjensen x
      _ = ∑ x : InjTuple m N,
            ∑ y : Fin m → Fin N,
              ∑ g ∈ Finset.univ.filter (fun g : Fin m → Fin m ↦ (fun i ↦ x.1 (g i)) = y),
                w g * f (∑ i : Fin m, v (x.1 (g i))) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin m → Fin m))
            (fun g i ↦ x.1 (g i)) (fun g ↦ w g * f (∑ i : Fin m, v (x.1 (g i))))]
      _ = ∑ y : Fin m → Fin N,
            (∑ x : InjTuple m N,
              ∑ g ∈ Finset.univ.filter (fun g : Fin m → Fin m ↦ (fun i ↦ x.1 (g i)) = y), w g) *
              f (∑ i : Fin m, v (y i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          have heq := (Finset.mem_filter.mp hg).2
          have hvec : (∑ i : Fin m, v (x.1 (g i))) = ∑ i : Fin m, v (y i) :=
            Finset.sum_congr rfl fun i _ ↦ congrArg v (congrFun heq i)
          rw [hvec]
      _ = ((Nat.descFactorial N m : ℝ) / (N : ℝ) ^ m) *
            ∑ y : Fin m → Fin N, f (∑ i : Fin m, v (y i)) := by
          simp_rw [hoeffding_weight_fiber_sum w (fun _ ↦ rfl), ← Finset.mul_sum]
  calc ((Nat.descFactorial N m : ℝ))⁻¹ *
        ∑ x : {ω : Fin m → Fin N // Function.Injective ω}, f (∑ i : Fin m, v (x.1 i))
      ≤ ((Nat.descFactorial N m : ℝ))⁻¹ *
          (((Nat.descFactorial N m : ℝ) / (N : ℝ) ^ m) *
            ∑ y : Fin m → Fin N, f (∑ i : Fin m, v (y i))) :=
        mul_le_mul_of_nonneg_left hsum_x (by positivity)
    _ = ((N ^ m : ℝ))⁻¹ * ∑ y : Fin m → Fin N, f (∑ i : Fin m, v (y i)) := by
        have hdesc_ne : (Nat.descFactorial N m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNm_pos.ne'
        field_simp [hdesc_ne, hN_pos.ne']

/-- Non-vacuity witness on `m = 1, N = 2` for `hoeffding_convex_sum_le` applied to `|·|` on
`![1, -1]`. -/
theorem hoeffdingSubsampling_fin_two_witness :
    ((Nat.descFactorial 2 1 : ℝ))⁻¹ *
        ∑ x : {ω : Fin 1 → Fin 2 // Function.Injective ω},
          |∑ i : Fin 1, (![(1 : ℝ), -1] : Fin 2 → ℝ) (x.1 i)| ≤
      ((2 ^ 1 : ℝ))⁻¹ *
        ∑ y : Fin 1 → Fin 2,
          |∑ i : Fin 1, (![(1 : ℝ), -1] : Fin 2 → ℝ) (y i)| :=
  hoeffding_convex_sum_le (m := 1) (N := 2) (by decide) convexOn_univ_norm (![(1 : ℝ), -1])

end HoeffdingComparison

end ProbabilityTheory
