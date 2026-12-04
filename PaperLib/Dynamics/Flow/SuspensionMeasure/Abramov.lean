module

public import PaperLib.Dynamics.Flow.SuspensionMeasure.Ergodicity
public import PaperLib.Dynamics.Flow.SuspensionMeasure.UnboundedSkyscraper
public import PaperLib.Dynamics.HyperbolicMarkovCoding.AbramovEntropy

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Invariant-Measure Classification and Abramov's Entropy Formula for Integrable Roofs

Extends positive-roof special semiflow and Kakutani skyscraper theory from bounded roofs to
arbitrary positive measurable roofs with finite integral (`∃ ε > 0, ∀ x, ε ≤ f x`,
`Integrable f μ`):

1. **Invariant-measure bijection and ergodicity equivalence**:
   `MeasureTheory.suspensionMeasure_injective`,
   `Dynamics.existsUnique_baseMeasure_of_measurePreserving_specialSemiflow`, and
   `Dynamics.ergodic_iff_isErgodicSemigroupAction_specialSemiflow`.
2. **Unbounded-height Kakutani skyscraper Abramov formula**:
   `Dynamics.isProbabilityMeasure_skyscraperMeasure_of_integrable`,
   `Dynamics.measurePreserving_skyscraperMap_of_integrable`, and
   `Dynamics.kolmogorovSinaiEntropy_skyscraperMap_of_integrable`.
3. **Unbounded integrable positive-roof Abramov's formula**:
   `Dynamics.kolmogorovSinaiEntropy_specialSemiflow_one_of_integrable` and
   `Dynamics.kolmogorovSinaiEntropy_specialSemiflow_one_eq_zero_iff`.
4. **Non-vacuity witnesses**:
   `Dynamics.geometricHalfMeasure`, `Dynamics.unboundedNatRoof`, and
   `Dynamics.boolUniformMeasure`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology symmDiff

/-! ### Invariant-Measure Injectivity, Disintegration, and Ergodicity Equivalence -/

namespace MeasureTheory

section SuspensionInjectivity

variable {X : Type*} [MeasurableSpace X]

private lemma integral_pos_of_le_roof (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ x, ε ≤ f x) (hf_int : Integrable f μ) :
    0 < ∫ x, f x ∂μ :=
  hε.trans_le <| (by simp : ε = ∫ _x, ε ∂μ).trans_le
    (integral_mono (integrable_const ε) hf_int hf_lo)

private lemma suspensionMeasure_prod_Ico_of_le (μ : Measure X) {f : X → ℝ} (hf : Measurable f)
    {ε : ℝ} (hf_lo : ∀ x, ε ≤ f x) (A : Set X) :
    suspensionMeasure μ f (A ×ˢ Ico 0 ε) =
      ENNReal.ofReal (∫ x, f x ∂μ)⁻¹ * (μ A * ENNReal.ofReal ε) := by
  have hsub : A ×ˢ Ico 0 ε ⊆ Dynamics.specialPhaseSpace f :=
    fun p ⟨_, hs₀, hsε⟩ ↦ ⟨hs₀, hsε.trans_le (hf_lo p.1)⟩
  rw [suspensionMeasure_apply μ hf, Set.inter_eq_left.mpr hsub, Measure.prod_prod,
    Real.volume_Ico, sub_zero]

/-- **Injectivity of normalized suspension measures**: for a measurable roof `f ≥ ε > 0`, the map
`μ ↦ suspensionMeasure μ f` is injective on probability measures for which `f` is integrable. -/
theorem suspensionMeasure_injective {μ₁ μ₂ : Measure X}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : X → ℝ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ x, ε ≤ f x)
    (hf₁ : Integrable f μ₁)
    (heq : suspensionMeasure μ₁ f = suspensionMeasure μ₂ f) :
    μ₁ = μ₂ := by
  have hpos₁ : 0 < ∫ x, f x ∂μ₁ := integral_pos_of_le_roof μ₁ hε hf_lo hf₁
  have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hc₁0 : ENNReal.ofReal (∫ x, f x ∂μ₁)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hpos₁)).ne'
  have h_univ : ENNReal.ofReal (∫ x, f x ∂μ₁)⁻¹ = ENNReal.ofReal (∫ x, f x ∂μ₂)⁻¹ := by
    have h1 := congrArg (fun m : Measure (X × ℝ) ↦ m (univ ×ˢ Ico 0 ε)) heq
    rw [suspensionMeasure_prod_Ico_of_le μ₁ hf hf_lo univ,
      suspensionMeasure_prod_Ico_of_le μ₂ hf hf_lo univ] at h1
    simp only [measure_univ, one_mul] at h1
    exact (ENNReal.mul_left_inj hε0 ENNReal.ofReal_ne_top).mp h1
  ext A _
  have hA := congrArg (fun m : Measure (X × ℝ) ↦ m (A ×ˢ Ico 0 ε)) heq
  rw [suspensionMeasure_prod_Ico_of_le μ₁ hf hf_lo A,
    suspensionMeasure_prod_Ico_of_le μ₂ hf hf_lo A, ← h_univ] at hA
  exact (ENNReal.mul_left_inj hε0 ENNReal.ofReal_ne_top).mp
    ((ENNReal.mul_right_inj hc₁0 ENNReal.ofReal_ne_top).mp hA)

end SuspensionInjectivity

end MeasureTheory

namespace Dynamics

section DisintegrationAndErgodicity

variable {X : Type*}

private lemma measure_inter_of_compl_null {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {S E : Set Ω} (hS : ν Sᶜ = 0) : ν (S ∩ E) = ν E :=
  le_antisymm (measure_mono inter_subset_right) <|
    ((measure_mono (show E ⊆ S ∩ E ∪ Sᶜ from fun x hx ↦ by
      by_cases h : x ∈ S; exacts [Or.inl ⟨h, hx⟩, Or.inr h])).trans
      (measure_union_le _ _)).trans_eq (by rw [hS, add_zero])

private lemma specialSemiflow_of_lt_sub {T : X → X} {f : X → ℝ} (hf₀ : ∀ y, 0 ≤ f y)
    {x : X} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hlt : s + t < f x) :
    specialSemiflow T f t (x, s) = (x, s + t) := by
  simpa [birkhoffSum_zero_apply] using specialSemiflow_eq_of_birkhoffSum_bounds T hf₀
    (x := x) (s := s) (t := t) (m := 0) (by rw [birkhoffSum_zero_apply]; linarith)
    (by rw [birkhoffSum_one_apply]; exact hlt)

private lemma specialSemiflow_of_ge_sub {T : X → X} {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf_lo : ∀ y, ε ≤ f y) {x : X} {s t : ℝ} (htε : t ≤ ε) (hge : f x ≤ s + t) (hsf : s < f x) :
    specialSemiflow T f t (x, s) = (T x, s + t - f x) := by
  simpa [birkhoffSum_one_apply] using specialSemiflow_eq_of_birkhoffSum_bounds T
    (fun y ↦ hε.le.trans (hf_lo y)) (x := x) (s := s) (t := t) (m := 1)
    (by rw [birkhoffSum_one_apply]; exact hge)
    (by rw [birkhoffSum_succ_apply, birkhoffSum_one_apply, Function.iterate_one]
        linarith [hf_lo (T x)])

private lemma specialPhaseSpace_inter_preimage_shift_of_le {T : X → X} {f : X → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ y, ε ≤ f y) {t : ℝ} (ht₀ : 0 ≤ t) (htε : t ≤ ε)
    {A : Set X} {c d : ℝ} (hc : 0 ≤ c) (hd : ∀ x ∈ A, d + t ≤ f x) :
    specialPhaseSpace f ∩ specialSemiflow T f t ⁻¹' (A ×ˢ Ico (c + t) (d + t)) =
      A ×ˢ Ico c d := by
  have hf₀ : ∀ y, 0 ≤ f y := fun y ↦ hε.le.trans (hf_lo y)
  ext ⟨x, s⟩
  simp only [mem_inter_iff, mem_specialPhaseSpace_iff, mem_preimage, mem_prod, mem_Ico]
  constructor
  · rintro ⟨⟨hs₀, hsf⟩, hA, hlo, hhi⟩
    by_cases hst : s + t < f x
    · rw [specialSemiflow_of_lt_sub hf₀ hs₀ ht₀ hst] at hA hlo hhi
      exact ⟨hA, by linarith, by linarith⟩
    · rw [specialSemiflow_of_ge_sub hε hf_lo htε (not_lt.mp hst) hsf] at hlo; linarith
  · rintro ⟨hxA, hcs, hsd⟩
    rw [specialSemiflow_of_lt_sub hf₀ (hc.trans hcs) ht₀ (lt_of_lt_of_le (by linarith) (hd x hxA))]
    exact ⟨⟨by linarith, lt_of_lt_of_le (by linarith) (hd x hxA)⟩, hxA, by linarith, by linarith⟩

variable [MeasurableSpace X]

private lemma measure_prod_Ico_shift {T : X → X} {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf_lo : ∀ y, ε ≤ f y) {ν : Measure (X × ℝ)} (hν_supp : ν (specialPhaseSpace f)ᶜ = 0)
    (hν_inv : ∀ t : ℝ, 0 ≤ t → MeasurePreserving (specialSemiflow T f t) ν ν)
    {A : Set X} (hA : MeasurableSet A) {c d t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hd : ∀ x ∈ A, d + t ≤ f x) :
    ν (A ×ˢ Ico (c + t) (d + t)) = ν (A ×ˢ Ico c d) := by
  have hstep {c' d' δ : ℝ} (hc' : 0 ≤ c') (hδ₀ : 0 ≤ δ) (hδε : δ ≤ ε)
      (hd' : ∀ x ∈ A, d' + δ ≤ f x) :
      ν (A ×ˢ Ico (c' + δ) (d' + δ)) = ν (A ×ˢ Ico c' d') := by
    rw [← (hν_inv δ hδ₀).measure_preimage (hA.prod measurableSet_Ico).nullMeasurableSet,
      ← measure_inter_of_compl_null hν_supp,
      specialPhaseSpace_inter_preimage_shift_of_le hε hf_lo hδ₀ hδε hc' hd']
  obtain ⟨k, hk⟩ := exists_nat_gt (t / ε)
  have hk_rpos : (0 : ℝ) < k := (div_nonneg ht hε.le).trans_lt hk
  let δ : ℝ := t / k
  have hδ₀ : 0 ≤ δ := div_nonneg ht hk_rpos.le
  have hδε : δ ≤ ε :=
    (div_le_iff₀ hk_rpos).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hk).le)
  have hkt : (k : ℝ) * δ = t := mul_div_cancel₀ t hk_rpos.ne'
  have hind : ∀ j ≤ k, ν (A ×ˢ Ico (c + j * δ) (d + j * δ)) = ν (A ×ˢ Ico c d) := by
    intro j hj; induction j with
    | zero => simp
    | succ j ih =>
      rw [show c + ((j + 1 : ℕ) : ℝ) * δ = (c + (j : ℝ) * δ) + δ by push_cast; ring,
        show d + ((j + 1 : ℕ) : ℝ) * δ = (d + (j : ℝ) * δ) + δ by push_cast; ring,
        hstep (by positivity) hδ₀ hδε fun x hx ↦ ?_, ih (Nat.le_of_succ_le hj)]
      have hle : ((j + 1 : ℕ) : ℝ) * δ ≤ (k : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hδ₀
      push_cast at hle; linarith [hd x hx]
  simpa [hkt] using hind k le_rfl

private lemma measure_prod_Ico_rat_eq {T : X → X} {f : X → ℝ} {M : ℕ} (hM : 0 < M)
    (hf_lo : ∀ y, (M : ℝ)⁻¹ ≤ f y) {ν : Measure (X × ℝ)}
    (hν_supp : ν (specialPhaseSpace f)ᶜ = 0)
    (hν_inv : ∀ t : ℝ, 0 ≤ t → MeasurePreserving (specialSemiflow T f t) ν ν)
    {A : Set X} (hA : MeasurableSet A) {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : ∀ x ∈ A, (b : ℝ) ≤ f x) :
    ν (A ×ˢ Ico (a : ℝ) (b : ℝ)) =
      ENNReal.ofReal (((b : ℝ) - (a : ℝ)) * (M : ℝ)) * ν (A ×ˢ Ico 0 (M : ℝ)⁻¹) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hε : 0 < (M : ℝ)⁻¹ := inv_pos.mpr hMpos
  have hsum : ∀ (n m : ℕ) (c : ℝ), 0 ≤ c →
      (∀ x ∈ A, c + (m : ℝ) * ((M * n : ℕ) : ℝ)⁻¹ ≤ f x) →
      ν (A ×ˢ Ico c (c + (m : ℝ) * ((M * n : ℕ) : ℝ)⁻¹)) =
        (m : ℝ≥0∞) * ν (A ×ˢ Ico 0 ((M * n : ℕ) : ℝ)⁻¹) := by
    intro n m c hc hm
    set δ := ((M * n : ℕ) : ℝ)⁻¹
    have hδ_nn : 0 ≤ δ := by positivity
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : c ≤ c + (m : ℝ) * δ := by linarith [mul_nonneg (Nat.cast_nonneg m) hδ_nn]
      have h2 : c + (m : ℝ) * δ ≤ c + ((m + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
      have hsplit : A ×ˢ Ico c (c + ((m + 1 : ℕ) : ℝ) * δ) =
          (A ×ˢ Ico c (c + (m : ℝ) * δ)) ∪
            (A ×ˢ Ico (c + (m : ℝ) * δ) (c + ((m + 1 : ℕ) : ℝ) * δ)) := by
        ext ⟨x, s⟩; simp only [mem_prod, mem_Ico, mem_union]
        exact ⟨fun ⟨hx, hs1, hs2⟩ ↦ if h : s < c + (m : ℝ) * δ then Or.inl ⟨hx, hs1, h⟩
            else Or.inr ⟨hx, not_lt.mp h, hs2⟩,
          fun h ↦ h.elim (fun ⟨hx, h1', h2'⟩ ↦ ⟨hx, h1', h2'.trans_le h2⟩)
            (fun ⟨hx, h1', h2'⟩ ↦ ⟨hx, h1.trans h1', h2'⟩)⟩
      have hdisj : Disjoint (A ×ˢ Ico c (c + (m : ℝ) * δ))
          (A ×ˢ Ico (c + (m : ℝ) * δ) (c + ((m + 1 : ℕ) : ℝ) * δ)) :=
        Set.disjoint_left.mpr fun _ h1' h2' ↦ not_le.mpr h1'.2.2 h2'.2.1
      have hsh : ν (A ×ˢ Ico (c + (m : ℝ) * δ) (c + ((m + 1 : ℕ) : ℝ) * δ)) =
          ν (A ×ˢ Ico 0 δ) := by
        rw [show c + (m : ℝ) * δ = 0 + (c + (m : ℝ) * δ) by ring,
          show c + ((m + 1 : ℕ) : ℝ) * δ = δ + (c + (m : ℝ) * δ) by push_cast; ring]
        exact measure_prod_Ico_shift hε hf_lo hν_supp hν_inv hA le_rfl (by positivity)
          fun x hx ↦ by have := hm x hx; push_cast at this; linarith
      rw [hsplit, measure_union hdisj (hA.prod measurableSet_Ico), hsh,
        ih fun x hx ↦ by have := hm x hx; push_cast at this; linarith,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  let n : ℕ := (b - a).den
  have hn : 0 < n := (b - a).pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let k : ℕ := ((b - a).num.toNat) * M
  have hk_eq : (k : ℝ) * ((M * n : ℕ) : ℝ)⁻¹ = (b : ℝ) - (a : ℝ) := by
    have hnum : (((b - a).num.toNat : ℕ) : ℝ) = ((b - a).num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (sub_nonneg.mpr hab))
    have hq : ((b - a : ℚ) : ℝ) = ((b - a).num : ℝ) / (n : ℝ) := Rat.cast_def (b - a)
    dsimp only [k]
    rw [Nat.cast_mul, hnum, Nat.cast_mul, mul_inv, ← Rat.cast_sub, hq]
    field_simp [hMpos.ne', hn_pos.ne']
  have hbase : ν (A ×ˢ Ico 0 (M : ℝ)⁻¹) = (n : ℝ≥0∞) * ν (A ×ˢ Ico 0 ((M * n : ℕ) : ℝ)⁻¹) := by
    have hne : (n : ℝ) * ((M * n : ℕ) : ℝ)⁻¹ = (M : ℝ)⁻¹ := by
      rw [Nat.cast_mul]; field_simp [hMpos.ne', hn_pos.ne']
    have h := hsum n n 0 le_rfl (fun x _ ↦ by rw [zero_add, hne]; exact hf_lo x)
    rwa [zero_add, hne] at h
  have hstep1 := hsum n k (a : ℝ) (by exact_mod_cast ha)
    (fun x hx ↦ by rw [hk_eq, add_sub_cancel]; exact hb x hx)
  rw [hk_eq, add_sub_cancel] at hstep1
  have hcoeff : ((b : ℝ) - (a : ℝ)) * (M : ℝ) = (k : ℝ) / (n : ℝ) := by
    rw [← hk_eq]; push_cast; field_simp [hMpos.ne', hn_pos.ne']
  rw [hstep1, hbase, hcoeff, ENNReal.ofReal_div_of_pos hn_pos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, div_eq_mul_inv, mul_assoc, ← mul_assoc (n : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n), one_mul]

private lemma ext_of_Ico_rat (m₁ m₂ : Measure ℝ) [IsFiniteMeasure m₁]
    (h : ∀ a b : ℚ, a < b → m₁ (Ico (a : ℝ) (b : ℝ)) = m₂ (Ico (a : ℝ) (b : ℝ))) :
    m₁ = m₂ := by
  let C : Set (Set ℝ) := {s | ∃ a b : ℚ, a < b ∧ s = Ico (a : ℝ) (b : ℝ)}
  have hpi : IsPiSystem C := by
    rintro _ ⟨a₁, b₁, _, rfl⟩ _ ⟨a₂, b₂, _, rfl⟩ hne
    rw [Ico_inter_Ico] at hne ⊢
    obtain ⟨x, hx1, hx2⟩ := hne
    have hlt : max a₁ a₂ < min b₁ b₂ := by
      exact_mod_cast (hx1.trans_lt hx2 : max (a₁ : ℝ) (a₂ : ℝ) < min (b₁ : ℝ) (b₂ : ℝ))
    exact ⟨max a₁ a₂, min b₁ b₂, hlt, by push_cast; rfl⟩
  have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_
      (MeasurableSpace.generateFrom_le fun _ ⟨_, _, _, hs⟩ ↦ hs ▸ measurableSet_Ico)
    rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iio ℝ]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨b, rfl⟩
    have heq : Iio b = ⋃ (a : ℚ) (c : ℚ) (_ : a < c) (_ : (c : ℝ) < b), Ico (a : ℝ) (c : ℝ) := by
      ext x; simp only [mem_Iio, mem_iUnion, mem_Ico, exists_prop]
      refine ⟨fun hxb ↦ ?_, fun ⟨_, _, _, hcb, _, hxc⟩ ↦ hxc.trans hcb⟩
      obtain ⟨a, hax⟩ := exists_rat_lt x; obtain ⟨c, hxc, hcb⟩ := exists_rat_btwn hxb
      exact ⟨a, c, by exact_mod_cast hax.trans hxc, hcb, hax.le, hxc⟩
    rw [heq]
    exact .iUnion fun a ↦ .iUnion fun c ↦ .iUnion fun hac ↦ .iUnion fun _ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨a, c, hac, rfl⟩
  refine Measure.ext_of_generateFrom_of_iUnion C (fun n : ℕ ↦ Ico (-(n + 1 : ℕ) : ℝ) (n + 1 : ℕ))
    hgen hpi ?_ (fun n ↦ ⟨-(n + 1 : ℕ), (n + 1 : ℕ), by norm_cast; omega, by push_cast; rfl⟩)
    (fun _ ↦ measure_ne_top _ _) (fun _ ⟨a, b, hab, hs⟩ ↦ hs ▸ h a b hab)
  ext x; simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  have h1 : |x| < (n + 1 : ℕ) := by push_cast; linarith
  exact ⟨n, by linarith [(abs_lt.mp h1).1], (abs_lt.mp h1).2⟩

private lemma measure_base_strip_pos {T : X → X} {f : X → ℝ} (hf : Measurable f)
    {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ y, ε ≤ f y) {ν : Measure (X × ℝ)} [IsProbabilityMeasure ν]
    (hν_supp : ν (specialPhaseSpace f)ᶜ = 0)
    (hν_inv : ∀ t : ℝ, 0 ≤ t → MeasurePreserving (specialSemiflow T f t) ν ν) :
    0 < ν (univ ×ˢ Ico 0 ε) := by
  have hf₀ : ∀ y, 0 ≤ f y := fun y ↦ hε.le.trans (hf_lo y)
  let E : ℕ → Set (X × ℝ) := fun n ↦
    specialPhaseSpace f ∩ (univ ×ˢ Ico ((n : ℝ) * ε) (((n + 1 : ℕ) : ℝ) * ε))
  have hE_le (n : ℕ) : ν (E n) ≤ ν (univ ×ˢ Ico 0 ε) := by
    induction n with
    | zero => exact measure_mono (by simp [E])
    | succ n ih =>
      refine le_trans ?_ ih
      have hmeas : MeasurableSet (E (n + 1)) :=
        (measurableSet_specialPhaseSpace hf).inter (MeasurableSet.univ.prod measurableSet_Ico)
      rw [← (hν_inv ε hε.le).measure_preimage hmeas.nullMeasurableSet,
        ← measure_inter_of_compl_null hν_supp]
      refine measure_mono fun ⟨x, s⟩ ⟨hsf, hpre⟩ ↦ ?_
      have hst : s + ε < f x := by
        by_contra hge
        have hlo : ((n + 1 : ℕ) : ℝ) * ε ≤ (specialSemiflow T f ε (x, s)).2 := hpre.2.2.1
        rw [specialSemiflow_of_ge_sub hε hf_lo le_rfl (not_lt.mp hge) hsf.2] at hlo
        have : ε ≤ ((n + 1 : ℕ) : ℝ) * ε := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [hsf.2]
      have hmem : (x, s + ε) ∈ E (n + 1) := specialSemiflow_of_lt_sub hf₀ hsf.1 hε.le hst ▸ hpre
      refine ⟨hsf, trivial, ?_, ?_⟩
      · have := hmem.2.2.1; push_cast at this ⊢; linarith
      · have := hmem.2.2.2; push_cast at this ⊢; linarith
  have hunion : (⋃ n : ℕ, E n) = specialPhaseSpace f := by
    ext ⟨x, s⟩; simp only [mem_iUnion, E, mem_inter_iff, mem_prod, mem_univ, true_and, mem_Ico]
    exact ⟨fun ⟨_, hsf, _⟩ ↦ hsf, fun hsf ↦ ⟨⌊s / ε⌋₊, hsf,
      (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg hsf.1 hε.le)),
      by push_cast; exact (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one (s / ε))⟩⟩
  by_contra hnot
  have hsp0 : ν (specialPhaseSpace f) = 0 := hunion ▸ measure_iUnion_null fun n ↦
    le_antisymm ((hE_le n).trans_eq (nonpos_iff_eq_zero.mp (not_lt.mp hnot))) bot_le
  have h1 := measure_add_measure_compl (μ := ν) (measurableSet_specialPhaseSpace hf)
  rw [hsp0, hν_supp, add_zero, measure_univ] at h1; exact zero_ne_one h1

/-- **Disintegration and classification of invariant measures**: for a measurable map `T : X → X`
and measurable roof `f ≥ ε > 0`, every `specialSemiflow T f`-invariant probability measure `ν`
supported on `specialPhaseSpace f` equals `suspensionMeasure μ f` for a unique `T`-invariant
probability measure `μ` with `Integrable f μ`. -/
theorem existsUnique_baseMeasure_of_measurePreserving_specialSemiflow
    {T : X → X} (hT : Measurable T) {f : X → ℝ} (hf : Measurable f)
    {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ y, ε ≤ f y)
    {ν : Measure (X × ℝ)} [IsProbabilityMeasure ν]
    (hν_supp : ν (specialPhaseSpace f)ᶜ = 0)
    (hν_inv : ∀ t : ℝ, 0 ≤ t → MeasurePreserving (specialSemiflow T f t) ν ν) :
    ∃! μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧
      Integrable f μ ∧ ν = suspensionMeasure μ f := by
  let M : ℕ := ⌊ε⁻¹⌋₊ + 1
  have hM : 0 < M := Nat.succ_pos _
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hδ : 0 < (M : ℝ)⁻¹ := inv_pos.mpr hMpos
  have hf_lo' : ∀ y, (M : ℝ)⁻¹ ≤ f y := fun y ↦
    ((inv_lt_comm₀ hMpos hε).mpr
      (by dsimp only [M]; push_cast; exact Nat.lt_floor_add_one _)).le.trans (hf_lo y)
  let c : ℝ≥0∞ := ν (univ ×ˢ Ico 0 (M : ℝ)⁻¹)
  have hc_ne0 : c ≠ 0 := (measure_base_strip_pos hf hδ hf_lo' hν_supp hν_inv).ne'
  have hc_top : c ≠ ⊤ := measure_ne_top _ _
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let μ : Measure X := c⁻¹ • (ν.restrict (univ ×ˢ Ico 0 (M : ℝ)⁻¹)).map Prod.fst
  have hμ_apply (A : Set X) (hA : MeasurableSet A) : μ A = c⁻¹ * ν (A ×ˢ Ico 0 (M : ℝ)⁻¹) := by
    have hpre : Prod.fst ⁻¹' A ∩ (univ ×ˢ Ico 0 (M : ℝ)⁻¹) = A ×ˢ Ico 0 (M : ℝ)⁻¹ := by
      ext ⟨x, s⟩; simp
    simp only [μ, smul_apply, smul_eq_mul, Measure.map_apply measurable_fst hA,
      Measure.restrict_apply (measurable_fst hA), hpre]
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [hμ_apply univ .univ, ENNReal.inv_mul_cancel hc_ne0 hc_top]⟩
  let ν₂ : Measure (X × ℝ) := (c * (M : ℝ≥0∞)) • (μ.prod volume).restrict (specialPhaseSpace f)
  have hν_eq_ν₂ : ν = ν₂ := by
    let cov : Option {q : ℚ // 0 < q} → Set (X × ℝ)
      | none => (specialPhaseSpace f)ᶜ
      | some q => {x : X | (q.1 : ℝ) ≤ f x} ×ˢ Ico (0 : ℝ) (q.1 : ℝ)
    have hcov_univ : (⋃ o, cov o) = univ := by
      ext ⟨x, s⟩; simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hsf : (x, s) ∈ specialPhaseSpace f
      · obtain ⟨q, hsq, hqf⟩ := exists_rat_btwn hsf.2
        exact ⟨some ⟨q, by exact_mod_cast hsf.1.trans_lt hsq⟩, hqf.le, hsf.1, hsq⟩
      · exact ⟨none, hsf⟩
    refine Measure.ext_of_iUnion_eq_univ hcov_univ fun o ↦ ?_
    cases o with
    | none =>
      have hν₂_c : ν₂ (specialPhaseSpace f)ᶜ = 0 := by
        simp [ν₂, Measure.restrict_apply (measurableSet_specialPhaseSpace hf).compl]
      rw [Measure.restrict_eq_zero.mpr hν_supp, Measure.restrict_eq_zero.mpr hν₂_c]
    | some q =>
      set W := {x : X | (q.1 : ℝ) ≤ f x} ×ˢ Ico (0 : ℝ) (q.1 : ℝ)
      have : IsFiniteMeasure (ν.restrict W) := inferInstance
      refine Measure.ext_prod fun {A B} hA hB ↦ ?_
      have heval (m : Measure (X × ℝ)) (S : Set ℝ) (hS : MeasurableSet S) :
          (((m.restrict W).restrict (A ×ˢ univ)).map Prod.snd) S =
            m (Prod.snd ⁻¹' S ∩ (A ×ˢ univ) ∩ W) := by
        rw [Measure.map_apply measurable_snd hS, Measure.restrict_apply (measurable_snd hS),
          Measure.restrict_apply ((measurable_snd hS).inter (hA.prod .univ))]
      have hm_eq : ((ν.restrict W).restrict (A ×ˢ univ)).map Prod.snd =
          ((ν₂.restrict W).restrict (A ×ˢ univ)).map Prod.snd := by
        refine ext_of_Ico_rat _ _ fun a b _ ↦ ?_
        have hset : Prod.snd ⁻¹' Ico (a : ℝ) (b : ℝ) ∩ (A ×ˢ univ) ∩ W =
            (A ∩ {x : X | (q.1 : ℝ) ≤ f x}) ×ˢ Ico ((max a 0 : ℚ) : ℝ) ((min b q.1 : ℚ) : ℝ) := by
          ext ⟨x, s⟩; simp [W, max_le_iff, lt_min_iff, and_assoc, and_left_comm, and_comm]
        rw [heval ν _ measurableSet_Ico, heval ν₂ _ measurableSet_Ico, hset]
        by_cases hle : max a 0 ≤ min b q.1
        · have hAq : MeasurableSet (A ∩ {x : X | (q.1 : ℝ) ≤ f x}) :=
            hA.inter (measurableSet_le measurable_const hf)
          have hsub : (A ∩ {x : X | (q.1 : ℝ) ≤ f x}) ×ˢ
              Ico ((max a 0 : ℚ) : ℝ) ((min b q.1 : ℚ) : ℝ) ⊆ specialPhaseSpace f :=
            fun p ⟨⟨_, hqf⟩, h1, h2⟩ ↦
              ⟨(by exact_mod_cast le_max_right a 0 : (0 : ℝ) ≤ _).trans h1,
                h2.trans_le ((by exact_mod_cast min_le_right b q.1 : _ ≤ (q.1 : ℝ)).trans hqf)⟩
          rw [measure_prod_Ico_rat_eq hM hf_lo' hν_supp hν_inv hAq (le_max_right a 0) hle
            (fun x hx ↦ (by exact_mod_cast min_le_right b q.1 : _ ≤ (q.1 : ℝ)).trans hx.2)]
          simp only [ν₂, smul_apply, smul_eq_mul,
            Measure.restrict_apply (hAq.prod measurableSet_Ico),
            Set.inter_eq_left.mpr hsub, Measure.prod_prod, Real.volume_Ico, hμ_apply _ hAq]
          rw [ENNReal.ofReal_mul (sub_nonneg.mpr (by exact_mod_cast hle)), ENNReal.ofReal_natCast,
            show c * (M : ℝ≥0∞) * (c⁻¹ * ν ((A ∩ {x | (q.1 : ℝ) ≤ f x}) ×ˢ Ico 0 (M : ℝ)⁻¹) *
                ENNReal.ofReal (((min b q.1 : ℚ) : ℝ) - ((max a 0 : ℚ) : ℝ))) =
              (c * c⁻¹) * (ENNReal.ofReal (((min b q.1 : ℚ) : ℝ) - ((max a 0 : ℚ) : ℝ)) *
                (M : ℝ≥0∞) * ν ((A ∩ {x | (q.1 : ℝ) ≤ f x}) ×ˢ Ico 0 (M : ℝ)⁻¹)) by ring,
            ENNReal.mul_inv_cancel hc_ne0 hc_top, one_mul]
        · rw [Set.Ico_eq_empty_of_le (by exact_mod_cast (not_le.mp hle).le)]; simp
      have hsetB : Prod.snd ⁻¹' B ∩ (A ×ˢ univ) ∩ W = (A ×ˢ B) ∩ W := by
        ext ⟨x, s⟩; simp [and_assoc, and_comm]
      have hB' := congrArg (fun m : Measure ℝ ↦ m B) hm_eq
      rw [heval ν B hB, heval ν₂ B hB, hsetB, ← Measure.restrict_apply (hA.prod hB),
        ← Measure.restrict_apply (hA.prod hB)] at hB'
      exact hB'
  have hprod_eq : (μ.prod volume) (specialPhaseSpace f) = (c * (M : ℝ≥0∞))⁻¹ := by
    have h1 := congrArg (fun m : Measure (X × ℝ) ↦ (c * (M : ℝ≥0∞))⁻¹ * m univ) hν_eq_ν₂
    simp only [ν₂, measure_univ, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, mul_one,
      ← mul_assoc, ENNReal.inv_mul_cancel (mul_ne_zero hc_ne0 hM0)
        (ENNReal.mul_ne_top hc_top (ENNReal.natCast_ne_top M)), one_mul] at h1
    exact h1.symm
  have hf_int : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      show (∫⁻ x, ‖f x‖ₑ ∂μ) = (μ.prod volume) (specialPhaseSpace f) by
        rw [prod_volume_specialPhaseSpace μ hf]
        exact lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hε.le.trans (hf_lo x)),
      hprod_eq]
    exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (mul_ne_zero hc_ne0 hM0))
  have hf_pos : 0 < ∫ x, f x ∂μ := integral_pos_of_le_roof μ hε hf_lo hf_int
  have hν_susp : ν = suspensionMeasure μ f := by
    rw [hν_eq_ν₂, suspensionMeasure_of_integrable_pos μ hf_int hf_pos,
      ENNReal.ofReal_inv_of_pos hf_pos,
      ofReal_integral_eq_lintegral_ofReal hf_int
        (Eventually.of_forall fun x ↦ hε.le.trans (hf_lo x)),
      ← prod_volume_specialPhaseSpace μ hf, hprod_eq, inv_inv]
  have hT_mp : MeasurePreserving T μ μ := by
    have hf₀ : ∀ y, 0 ≤ f y := fun y ↦ hε.le.trans (hf_lo y)
    refine ⟨hT, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply hT hA]
    let TopA : Set (X × ℝ) := {p : X × ℝ | p.1 ∈ T ⁻¹' A ∧ p.2 ∈ Ico (f p.1 - (M : ℝ)⁻¹) (f p.1)}
    have hpre_eq : specialPhaseSpace f ∩ specialSemiflow T f (M : ℝ)⁻¹ ⁻¹'
        (A ×ˢ Ico 0 (M : ℝ)⁻¹) = TopA := by
      ext ⟨x, s⟩
      simp only [mem_inter_iff, mem_specialPhaseSpace_iff, mem_preimage, mem_prod, mem_Ico,
        TopA, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hs₀, hsf⟩, hTxA, _, hhi⟩
        by_cases hst : s + (M : ℝ)⁻¹ < f x
        · rw [specialSemiflow_of_lt_sub hf₀ hs₀ hδ.le hst] at hhi; linarith
        · rw [specialSemiflow_of_ge_sub hδ hf_lo' le_rfl (not_lt.mp hst) hsf] at hTxA
          exact ⟨hTxA, by linarith [not_lt.mp hst], hsf⟩
      · rintro ⟨hTxA, hsge, hsf⟩
        rw [specialSemiflow_of_ge_sub hδ hf_lo' le_rfl (by linarith) hsf]
        exact ⟨⟨by linarith [hf_lo' x], hsf⟩, hTxA, by linarith, by linarith⟩
    have hTopA_meas : MeasurableSet TopA :=
      (measurable_fst (hT hA)).inter
        ((measurableSet_le ((hf.comp measurable_fst).sub measurable_const) measurable_snd).inter
          (measurableSet_lt measurable_snd (hf.comp measurable_fst)))
    have hprod_TopA : (μ.prod volume) TopA = μ (T ⁻¹' A) * ENNReal.ofReal (M : ℝ)⁻¹ := by
      rw [Measure.prod_apply hTopA_meas]
      have hsec (x : X) : volume (Prod.mk x ⁻¹' TopA) =
          (T ⁻¹' A).indicator (fun _ ↦ ENNReal.ofReal (M : ℝ)⁻¹) x := by
        by_cases hx : x ∈ T ⁻¹' A
        · have hx' : T x ∈ A := hx
          rw [show Prod.mk x ⁻¹' TopA = Ico (f x - (M : ℝ)⁻¹) (f x) by ext s; simp [TopA, hx'],
            Set.indicator_of_mem hx, Real.volume_Ico, sub_sub_cancel]
        · have hx' : T x ∉ A := hx
          rw [show Prod.mk x ⁻¹' TopA = ∅ by ext s; simp [TopA, hx'],
            Set.indicator_of_notMem hx, measure_empty]
      simp_rw [hsec]; rw [lintegral_indicator_const (hT hA), mul_comm]
    have hinvA : ν TopA = ν (A ×ˢ Ico 0 (M : ℝ)⁻¹) := by
      rw [← hpre_eq, measure_inter_of_compl_null hν_supp,
        (hν_inv _ hδ.le).measure_preimage (hA.prod measurableSet_Ico).nullMeasurableSet]
    have hTopA_sub : TopA ⊆ specialPhaseSpace f :=
      fun p ⟨_, _, h2⟩ ↦ ⟨by linarith [hf_lo' p.1], h2⟩
    have hTopA_ν : ν TopA = c * μ (T ⁻¹' A) := by
      rw [hν_eq_ν₂]
      simp only [ν₂, smul_apply, smul_eq_mul, Measure.restrict_apply hTopA_meas,
        Set.inter_eq_left.mpr hTopA_sub, hprod_TopA,
        ENNReal.ofReal_inv_of_pos hMpos, ENNReal.ofReal_natCast]
      rw [show c * (M : ℝ≥0∞) * (μ (T ⁻¹' A) * (M : ℝ≥0∞)⁻¹) =
          c * μ (T ⁻¹' A) * ((M : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹) by ring,
        ENNReal.mul_inv_cancel hM0 (ENNReal.natCast_ne_top M), mul_one]
    have hBaseA_ν : ν (A ×ˢ Ico 0 (M : ℝ)⁻¹) = c * μ A := by
      rw [hμ_apply A hA, ← mul_assoc, ENNReal.mul_inv_cancel hc_ne0 hc_top, one_mul]
    rw [hTopA_ν, hBaseA_ν] at hinvA
    exact (ENNReal.mul_right_inj hc_ne0 hc_top).mp hinvA
  refine ⟨μ, ⟨hμ_prob, hT_mp, hf_int, hν_susp⟩, fun μ' ⟨hμ'_prob, _, hf'_int, hν_susp'⟩ ↦ ?_⟩
  exact suspensionMeasure_injective hf hε hf_lo hf'_int (hν_susp'.symm.trans hν_susp)

/-- **Ambrose–Kakutani ergodicity equivalence**: for a probability-preserving map `T : X → X` and
an integrable measurable roof `f ≥ ε > 0`, `T` is ergodic with respect to `μ` if and only if the
`ℝ≥0`-semigroup action `t ↦ specialSemiflow T f t` is ergodic with respect to
`suspensionMeasure μ f`. -/
theorem ergodic_iff_isErgodicSemigroupAction_specialSemiflow
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ y, ε ≤ f y)
    (hf_int : Integrable f μ) :
    Ergodic T μ ↔
      IsErgodicSemigroupAction NNReal (suspensionMeasure μ f)
        (fun t : NNReal ↦ specialSemiflow T f (t : ℝ)) := by
  refine ⟨fun hErg ↦ isErgodicSemigroupAction_specialSemiflow_suspensionMeasure hErg hf hε hf_lo,
    fun hFlow ↦ Ergodic.of_preimage_eq hT fun A hA hA_inv ↦ ?_⟩
  have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hc0 : ENNReal.ofReal (∫ x, f x ∂μ)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (integral_pos_of_le_roof μ hε hf_lo hf_int))).ne'
  let E : Set (X × ℝ) := (A ×ˢ univ) ∩ specialPhaseSpace f
  have hA_iter : ∀ n : ℕ, ∀ x : X, T^[n] x ∈ A ↔ x ∈ A := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ Iff.rfl
    | succ n ih => intro x; rw [Function.iterate_succ_apply', ← mem_preimage (f := T), hA_inv, ih]
  have hE_inv : IsAlmostInvariantSemigroupSet NNReal (suspensionMeasure μ f)
      (fun t : NNReal ↦ specialSemiflow T f (t : ℝ)) E := by
    rw [isAlmostInvariantSemigroupSet_iff]; intro t; rw [suspensionMeasure_apply μ hf]
    have hemp : ((specialSemiflow T f (t : ℝ) ⁻¹' E) ∆ E) ∩ specialPhaseSpace f = ∅ := by
      ext p; simp only [mem_inter_iff, mem_symmDiff, mem_preimage, mem_empty_iff_false, iff_false,
        not_and]
      intro hsd hp
      have hpt := specialSemiflow_mem_specialPhaseSpace T hε hf_lo (NNReal.coe_nonneg t) hp
      have hiff : specialSemiflow T f (t : ℝ) p ∈ E ↔ p ∈ E := by
        simp only [E, mem_inter_iff, mem_prod, mem_univ, and_true, hpt, hp, specialSemiflow_fst]
        exact hA_iter _ p.1
      exact hsd.elim (fun ⟨h1, h2⟩ ↦ h2 (hiff.mp h1)) fun ⟨h1, h2⟩ ↦ h2 (hiff.mpr h1)
    rw [hemp, measure_empty, mul_zero]
  have hstrip_zero {B : Set X} (h : suspensionMeasure μ f (B ×ˢ Ico 0 ε) = 0) : μ B = 0 := by
    rw [suspensionMeasure_prod_Ico_of_le μ hf hf_lo B, mul_eq_zero, mul_eq_zero] at h
    exact (h.resolve_left hc0).resolve_right hε0
  rw [eventuallyEmptyOrUniv_iff']
  rcases (isErgodicSemigroupAction_iff.mp hFlow) E
      ((hA.prod .univ).inter (measurableSet_specialPhaseSpace hf)) hE_inv with h0 | h0c
  · exact Or.inl <| ae_eq_empty.mpr <| hstrip_zero <| le_antisymm
      ((measure_mono (show A ×ˢ Ico 0 ε ⊆ E from fun p ⟨hx, hs₀, hsε⟩ ↦
        ⟨⟨hx, trivial⟩, hs₀, hsε.trans_le (hf_lo p.1)⟩)).trans_eq h0) bot_le
  · exact Or.inr <| ae_eq_univ.mpr <| hstrip_zero <| le_antisymm
      ((measure_mono (show Aᶜ ×ˢ Ico 0 ε ⊆ Eᶜ from fun p ⟨hx, _, _⟩ hE ↦ hx hE.1.1)).trans_eq h0c)
      bot_le

end DisintegrationAndErgodicity

/-! ### Unbounded Integrable Positive-Roof Abramov Formula -/

section SpecialSemiflowAbramovIntegrable

private lemma integral_ceil_sub_unitIco_int {y : ℝ} (hy : 1 ≤ y) :
    ∫ θ : UnitIco, (⌈y - θ.1⌉₊ : ℝ) ∂unitIcoMeasure = y := by
  have _ : IsProbabilityMeasure unitIcoMeasure := isProbabilityMeasure_unitIco
  set n : ℕ := ⌊y⌋₊
  have hn_pos : 1 ≤ n := (Nat.one_le_floor_iff y).mpr hy
  have hn_le : (n : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hn_lt : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
  set r : ℝ := y - (n : ℝ)
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  let S : Set UnitIco := Subtype.val ⁻¹' Set.Ico 0 r
  have hS_meas : MeasurableSet S := measurable_subtype_coe measurableSet_Ico
  have hfun (θ : UnitIco) :
      (⌈y - θ.1⌉₊ : ℝ) = (n : ℝ) + S.indicator (fun _ ↦ (1 : ℝ)) θ := by
    by_cases hθ : θ ∈ S
    · have hθr : θ.1 < r := hθ.2
      have hceil : ⌈y - θ.1⌉₊ = n + 1 := le_antisymm
        (Nat.ceil_le.mpr (by push_cast; linarith [θ.2.1]))
        (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by linarith)))
      rw [Set.indicator_of_mem hθ, hceil, Nat.cast_add, Nat.cast_one]
    · have hθr : r ≤ θ.1 := by by_contra hlt; push Not at hlt; exact hθ ⟨θ.2.1, hlt⟩
      have hceil : ⌈y - θ.1⌉₊ = n := le_antisymm (Nat.ceil_le.mpr (by linarith)) <| by
        have hlt := Nat.lt_ceil.mpr (show ((n - 1 : ℕ) : ℝ) < y - θ.1 by
          rw [Nat.cast_sub hn_pos, Nat.cast_one]; linarith [θ.2.2])
        omega
      rw [Set.indicator_of_notMem hθ, hceil, add_zero]
  simp_rw [hfun]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hS_meas),
    integral_const, probReal_univ, one_smul, integral_indicator_const _ hS_meas, smul_eq_mul,
    mul_one]
  have hS_real : unitIcoMeasure.real S = r := by
    have hemb : MeasurableEmbedding (Subtype.val : UnitIco → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ico
    have himg : Subtype.val '' S = Set.Ico 0 r := by
      ext t; simp only [Set.mem_image, S, Set.mem_preimage, Set.mem_Ico]
      exact ⟨fun ⟨_, hθ, ht⟩ ↦ ht ▸ hθ, fun ⟨h0, htr⟩ ↦ ⟨⟨t, h0, htr.trans hr1⟩, ⟨h0, htr⟩, rfl⟩⟩
    rw [Measure.real, unitIcoMeasure_def, hemb.comap_apply, himg, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal hr0]
  rw [hS_real]; dsimp only [r]; ring

private noncomputable def skyHeightInt {X : Type*} (f : X → ℝ) (N : ℕ) (p : X × UnitIco) : ℕ :=
  ⌈f p.1 * (N : ℝ) - p.2.1⌉₊

private lemma measurable_skyHeightInt {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) (N : ℕ) : Measurable (skyHeightInt f N) :=
  ((hf.comp measurable_fst).mul measurable_const |>.sub
    (measurable_subtype_coe.comp measurable_snd)).nat_ceil

private lemma lt_skyHeightInt_iff {X : Type*} {f : X → ℝ} {N : ℕ} (hN : 0 < N)
    (x : X) (θ : UnitIco) (j : ℕ) :
    j < skyHeightInt f N (x, θ) ↔ ((j : ℝ) + θ.1) * (N : ℝ)⁻¹ < f x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  dsimp only [skyHeightInt]
  rw [Nat.lt_ceil, lt_sub_iff_add_lt, ← div_lt_iff₀ hNpos, div_eq_mul_inv]

private lemma skyHeightInt_pos {X : Type*} {f : X → ℝ} {ε : ℝ}
    (hf_lo : ∀ x, ε ≤ f x) {N : ℕ} (hN : 0 < N) (hε_lt : (N : ℝ)⁻¹ < ε)
    (p : X × UnitIco) : 1 ≤ skyHeightInt f N p := by
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, lt_skyHeightInt_iff hN, Nat.cast_zero,
    zero_add]
  have h1 : p.2.1 * (N : ℝ)⁻¹ < (N : ℝ)⁻¹ := by
    simpa [one_mul] using mul_lt_mul_of_pos_right p.2.2.2 (inv_pos.mpr (Nat.cast_pos.mpr hN))
  exact h1.trans (hε_lt.trans_le (hf_lo p.1))

private lemma integrable_skyHeightInt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {ε : ℝ} (hf_lo : ∀ x, ε ≤ f x) (hf_int : Integrable f μ)
    {N : ℕ} (hN : 0 < N) (hε_lt : (N : ℝ)⁻¹ < ε) :
    Integrable (fun p : X × UnitIco ↦ (skyHeightInt f N p : ℝ)) (μ.prod unitIcoMeasure) := by
  have _ : IsProbabilityMeasure unitIcoMeasure := isProbabilityMeasure_unitIco
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdom : Integrable (fun p : X × UnitIco ↦ f p.1 * (N : ℝ) + 1) (μ.prod unitIcoMeasure) := by
    have hdom_m : AEStronglyMeasurable (fun p : X × UnitIco ↦ f p.1 * (N : ℝ) + 1)
        (μ.prod unitIcoMeasure) :=
      (((hf.comp measurable_fst).mul measurable_const).add measurable_const).aestronglyMeasurable
    rw [integrable_prod_iff hdom_m]
    refine ⟨Eventually.of_forall fun _ ↦ by dsimp only; exact integrable_const _, ?_⟩
    simpa [integral_const, probReal_univ] using
      ((hf_int.mul_const (N : ℝ)).add (integrable_const (1 : ℝ))).norm
  refine hdom.mono' ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
    (measurable_skyHeightInt hf N)).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have h1 : (1 : ℝ) < f p.1 * (N : ℝ) := by
    have hinv : (1 : ℝ) < ε * (N : ℝ) := by
      have := (inv_lt_iff_one_lt_mul₀ hNpos).mp hε_lt; linarith
    exact hinv.trans_le (mul_le_mul_of_nonneg_right (hf_lo p.1) hNpos.le)
  have hnn : 0 ≤ f p.1 * (N : ℝ) - p.2.1 := by linarith [p.2.2.2]
  exact (Nat.ceil_lt_add_one hnn).le.trans (by linarith [p.2.2.1])

private lemma integral_skyHeightInt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {ε : ℝ} (hf_lo : ∀ x, ε ≤ f x) (hf_int : Integrable f μ)
    {N : ℕ} (hN : 0 < N) (hε_lt : (N : ℝ)⁻¹ < ε) :
    ∫ p, (skyHeightInt f N p : ℝ) ∂(μ.prod unitIcoMeasure) = (N : ℝ) * ∫ x, f x ∂μ := by
  have _ : IsProbabilityMeasure unitIcoMeasure := isProbabilityMeasure_unitIco
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [integral_prod _ (integrable_skyHeightInt hf hf_lo hf_int hN hε_lt)]
  have hinner (x : X) :
      ∫ θ : UnitIco, (skyHeightInt f N (x, θ) : ℝ) ∂unitIcoMeasure = f x * (N : ℝ) := by
    dsimp only [skyHeightInt]
    refine integral_ceil_sub_unitIco_int ?_
    have h1 : (1 : ℝ) < ε * (N : ℝ) := by
      have := (inv_lt_iff_one_lt_mul₀ hNpos).mp hε_lt; linarith
    exact (h1.trans_le (mul_le_mul_of_nonneg_right (hf_lo x) hNpos.le)).le
  simp_rw [hinner, integral_mul_const, mul_comm]

private lemma skyscraperMap_mem_skyscraperSpace_int {A : Type*} {S : A → A} {m : A → ℕ}
    (hm_pos : ∀ a, 1 ≤ m a) {p : A × ℕ} : skyscraperMap S m p ∈ skyscraperSpace m := by
  rw [skyscraperMap_apply, mem_skyscraperSpace_iff]; split_ifs with h; exacts [h, hm_pos _]

private noncomputable def skyToSpecialEquivInt {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) {N : ℕ} (hN : 0 < N) :
    skyscraperSpace (skyHeightInt f N) ≃ᵐ SpecialPhaseSubtype f where
  toFun p :=
    ⟨(p.1.1.1, ((p.1.2 : ℝ) + p.1.1.2.1) * (N : ℝ)⁻¹),
      ⟨mul_nonneg (add_nonneg (Nat.cast_nonneg _) p.1.1.2.2.1) (inv_nonneg.mpr (Nat.cast_nonneg N)),
        (lt_skyHeightInt_iff hN p.1.1.1 p.1.1.2 p.1.2).mp p.2⟩⟩
  invFun q :=
    ⟨((q.1.1, ⟨Int.fract (q.1.2 * (N : ℝ)), Int.fract_nonneg _, Int.fract_lt_one _⟩),
      ⌊q.1.2 * (N : ℝ)⌋₊), by
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hnn : 0 ≤ q.1.2 * (N : ℝ) := mul_nonneg q.2.1 hNpos.le
        rw [mem_skyscraperSpace_iff, lt_skyHeightInt_iff hN]
        have hdecomp :
            (⌊q.1.2 * (N : ℝ)⌋₊ : ℝ) + Int.fract (q.1.2 * (N : ℝ)) = q.1.2 * (N : ℝ) := by
          rw [Int.fract, ← Int.natCast_floor_eq_floor hnn]; push_cast; ring
        rw [hdecomp, mul_inv_cancel_right₀ hNpos.ne']; exact q.2.2⟩
  left_inv p := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    apply Subtype.ext
    have hmul : (((p.1.2 : ℝ) + p.1.1.2.1) * (N : ℝ)⁻¹) * (N : ℝ) = (p.1.2 : ℝ) + p.1.1.2.1 :=
      inv_mul_cancel_right₀ hNpos.ne' _
    refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) ?_
    · dsimp only; rw [hmul, add_comm, Int.fract_add_natCast, Int.fract_eq_self.mpr p.1.1.2.2]
    · dsimp only
      rw [hmul, add_comm, Nat.floor_add_natCast p.1.1.2.2.1, Nat.floor_eq_zero.mpr p.1.1.2.2.2,
        zero_add]
  right_inv q := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hnn : 0 ≤ q.1.2 * (N : ℝ) := mul_nonneg q.2.1 hNpos.le
    apply Subtype.ext; refine Prod.ext rfl ?_; dsimp only
    have hdecomp : (⌊q.1.2 * (N : ℝ)⌋₊ : ℝ) + Int.fract (q.1.2 * (N : ℝ)) = q.1.2 * (N : ℝ) := by
      rw [Int.fract, ← Int.natCast_floor_eq_floor hnn]; push_cast; ring
    rw [hdecomp, mul_inv_cancel_right₀ hNpos.ne']
  measurable_toFun := by
    refine ((measurable_fst.comp (measurable_fst.comp measurable_subtype_coe)).prodMk ?_).subtype_mk
    exact (((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_snd.comp measurable_subtype_coe)).add
      (measurable_subtype_coe.comp (measurable_snd.comp (measurable_fst.comp
        measurable_subtype_coe)))).mul measurable_const
  measurable_invFun := by
    have hmul : Measurable (fun q : SpecialPhaseSubtype f ↦ q.1.2 * (N : ℝ)) :=
      (measurable_snd.comp measurable_subtype_coe).mul measurable_const
    exact (((measurable_fst.comp measurable_subtype_coe).prodMk
      (measurable_fract.comp hmul).subtype_mk).prodMk hmul.nat_floor).subtype_mk

private lemma skyToSpecialEquivInt_semiconj {X : Type*} [MeasurableSpace X]
    (T : X → X) (f : X → ℝ) {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ x, ε ≤ f x)
    {N : ℕ} (hN : 0 < N) (hε_lt : (N : ℝ)⁻¹ < ε) :
    let R := rotSkew T (fun x ↦ -(N : ℝ) * f x)
    let m := skyHeightInt f N
    let hm_pos := skyHeightInt_pos hf_lo hN hε_lt
    let FS : skyscraperSpace m → skyscraperSpace m := fun p ↦
      ⟨skyscraperMap R m p.1, skyscraperMap_mem_skyscraperSpace_int hm_pos⟩
    Function.Semiconj (skyToSpecialEquivInt f hN) FS
      (specialSemiflowRestrict T hε hf_lo (inv_nonneg.mpr (Nat.cast_nonneg N))) := by
  intro R m hm_pos FS p
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hNpos
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ hε.le.trans (hf_lo x)
  rcases p with ⟨⟨⟨x, θ⟩, j⟩, hp⟩
  set u := ((j : ℝ) + θ.1) * (N : ℝ)⁻¹
  apply Subtype.ext
  change (skyToSpecialEquivInt f hN (FS ⟨((x, θ), j), hp⟩)).1 = specialSemiflow T f (N : ℝ)⁻¹ (x, u)
  by_cases hlt : j + 1 < m (x, θ)
  · have hFS : (FS ⟨((x, θ), j), hp⟩).1 = ((x, θ), j + 1) := by
      dsimp only [FS]; simp [skyscraperMap_apply, hlt]
    have hu_lt : u + (N : ℝ)⁻¹ < f x := by
      have h1 := (lt_skyHeightInt_iff hN x θ (j + 1)).mp hlt; dsimp only [u]; push_cast at h1
      linarith
    have hsp : specialSemiflow T f (N : ℝ)⁻¹ (x, u) = (x, u + (N : ℝ)⁻¹) := by
      simpa [birkhoffSum_zero] using specialSemiflow_eq_of_birkhoffSum_bounds T hf_nn (x := x)
        (s := u) (t := (N : ℝ)⁻¹) (m := 0) (by
          rw [birkhoffSum_zero]; exact add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _)
            θ.2.1) hε_pos.le) hε_pos.le) (by rw [birkhoffSum_one]; exact hu_lt)
    rw [hsp]
    change ((FS ⟨((x, θ), j), hp⟩).1.1.1,
      (((FS ⟨((x, θ), j), hp⟩).1.2 : ℝ) + (FS ⟨((x, θ), j), hp⟩).1.1.2.1) * (N : ℝ)⁻¹) = _
    rw [hFS]; refine Prod.ext rfl ?_; dsimp only [u]; push_cast; ring
  · have hFS : (FS ⟨((x, θ), j), hp⟩).1 = (R (x, θ), 0) := by
      dsimp only [FS]; simp [skyscraperMap_apply, hlt]
    have hu_ge : f x ≤ u + (N : ℝ)⁻¹ := by
      have h1 := (lt_skyHeightInt_iff hN x θ (j + 1)).not.mp hlt; push Not at h1
      dsimp only [u]; push_cast at h1; linarith
    have hu_lt_self : u < f x := (lt_skyHeightInt_iff hN x θ j).mp hp
    have hu_lt2 : u + (N : ℝ)⁻¹ < birkhoffSum T f 2 x := by
      rw [birkhoffSum_succ_apply, birkhoffSum_one, Function.iterate_one]; linarith [hf_lo (T x)]
    have hsp : specialSemiflow T f (N : ℝ)⁻¹ (x, u) = (T x, u + (N : ℝ)⁻¹ - f x) := by
      simpa [birkhoffSum_one] using specialSemiflow_eq_of_birkhoffSum_bounds T hf_nn (x := x)
        (s := u) (t := (N : ℝ)⁻¹) (m := 1) (by rw [birkhoffSum_one]; exact hu_ge) hu_lt2
    rw [hsp]
    change ((FS ⟨((x, θ), j), hp⟩).1.1.1,
      (((FS ⟨((x, θ), j), hp⟩).1.2 : ℝ) + (FS ⟨((x, θ), j), hp⟩).1.1.2.1) * (N : ℝ)⁻¹) = _
    rw [hFS]; refine Prod.ext rfl ?_
    dsimp only [R, rotSkew_apply, rotAdd_val]; rw [Nat.cast_zero, zero_add]
    have hval_Ico : (u + (N : ℝ)⁻¹ - f x) * (N : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨mul_nonneg (by linarith) hNpos.le,
        (mul_lt_mul_of_pos_right (by linarith) hNpos).trans_eq (inv_mul_cancel₀ hNpos.ne')⟩
    have hshift : θ.1 + -(N : ℝ) * f x =
        (u + (N : ℝ)⁻¹ - f x) * (N : ℝ) + (-((j + 1 : ℕ) : ℤ) : ℤ) := by
      dsimp only [u]; push_cast; field_simp [hNpos.ne']; ring
    rw [hshift, Int.fract_add_intCast, Int.fract_eq_self.mpr hval_Ico,
      mul_inv_cancel_right₀ hNpos.ne']

private lemma measurePreserving_skyToSpecialEquivInt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ x, ε ≤ f x) (hf_int : Integrable f μ)
    {N : ℕ} (hN : 0 < N) (hε_lt : (N : ℝ)⁻¹ < ε) :
    MeasurePreserving (skyToSpecialEquivInt f hN)
      ((skyscraperMeasure (μ.prod unitIcoMeasure) (skyHeightInt f N)).comap Subtype.val)
      ((suspensionMeasure μ f).comap Subtype.val) := by
  have _ : IsProbabilityMeasure unitIcoMeasure := isProbabilityMeasure_unitIco
  let ψ := skyToSpecialEquivInt f hN
  let m := skyHeightInt f N
  let μA := μ.prod unitIcoMeasure
  have hm_meas : Measurable m := measurable_skyHeightInt hf N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hNpos
  have hI_pos : 0 < ∫ x, f x ∂μ := integral_pos_of_le_roof μ hε hf_lo hf_int
  have hIm_eq : ∫ p, (m p : ℝ) ∂μA = (N : ℝ) * ∫ x, f x ∂μ :=
    integral_skyHeightInt hf hf_lo hf_int hN hε_lt
  have hemb_sky : MeasurableEmbedding (Subtype.val : skyscraperSpace m → (X × UnitIco) × ℕ) :=
    MeasurableEmbedding.subtype_coe (measurableSet_lt measurable_snd (hm_meas.comp measurable_fst))
  have hemb_sp : MeasurableEmbedding (Subtype.val : SpecialPhaseSubtype f → X × ℝ) :=
    MeasurableEmbedding.subtype_coe (measurableSet_specialPhaseSpace hf)
  refine ⟨ψ.measurable, ?_⟩
  ext E hE
  rw [Measure.map_apply ψ.measurable hE, hemb_sky.comap_apply, hemb_sp.comap_apply]
  set S : Set (X × ℝ) := Subtype.val '' E
  have hS_meas : MeasurableSet S := hemb_sp.measurableSet_image.mpr hE
  have hS_sub : S ⊆ specialPhaseSpace f := by rintro _ ⟨q', _, rfl⟩; exact q'.2
  set Tset : Set ((X × UnitIco) × ℕ) := Subtype.val '' (ψ ⁻¹' E)
  have hT_meas : MeasurableSet Tset := hemb_sky.measurableSet_image.mpr (ψ.measurable hE)
  have hT_sub : Tset ⊆ skyscraperSpace m := by rintro _ ⟨p', _, rfl⟩; exact p'.2
  rw [skyscraperMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply hT_meas, Set.inter_eq_left.mpr hT_sub,
    suspensionMeasure_apply μ hf S, Set.inter_eq_left.mpr hS_sub, hIm_eq,
    ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr
      hNpos).ne') (Or.inl ENNReal.ofReal_ne_top),
    mul_comm (ENNReal.ofReal (N : ℝ))⁻¹, mul_assoc, ← ENNReal.ofReal_inv_of_pos hI_pos]
  congr 1
  rw [← ENNReal.ofReal_inv_of_pos hNpos, Measure.prod_apply hS_meas,
    Measure.prod_apply_symm hT_meas, lintegral_count, ← ENNReal.tsum_mul_left]
  have hterm (j : ℕ) :
      ENNReal.ofReal (N : ℝ)⁻¹ * μA ((fun p : X × UnitIco ↦ (p, j)) ⁻¹' Tset) =
        ∫⁻ x : X, ENNReal.ofReal (N : ℝ)⁻¹ *
          unitIcoMeasure {θ : UnitIco | (x, ((j : ℝ) + θ.1) * (N : ℝ)⁻¹) ∈ S} ∂μ := by
    have hUj_meas : MeasurableSet ((fun p : X × UnitIco ↦ (p, j)) ⁻¹' Tset) :=
      (measurable_id.prodMk measurable_const) hT_meas
    rw [Measure.prod_apply hUj_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_; congr 2; ext θ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Tset, S, Set.mem_image]
    constructor
    · rintro ⟨p, hpE, hpeq⟩
      refine ⟨ψ p, hpE, ?_⟩
      change (p.1.1.1, ((p.1.2 : ℝ) + p.1.1.2.1) * (N : ℝ)⁻¹) = _
      rw [congrArg Prod.fst hpeq, congrArg Prod.snd hpeq]
    · rintro ⟨q, hqE, hqeq⟩
      have hj_mem : ((x, θ), j) ∈ skyscraperSpace m := by
        rw [mem_skyscraperSpace_iff, lt_skyHeightInt_iff hN]
        have hq2 := q.2.2; rwa [congrArg Prod.fst hqeq, congrArg Prod.snd hqeq] at hq2
      refine ⟨⟨((x, θ), j), hj_mem⟩, ?_, rfl⟩
      rwa [show ψ ⟨((x, θ), j), hj_mem⟩ = q from Subtype.ext hqeq.symm]
  rw [tsum_congr hterm, ← lintegral_tsum fun j ↦ ?_]
  · refine lintegral_congr fun x ↦ ?_
    set Sx : Set ℝ := Prod.mk x ⁻¹' S
    have hSx_meas : MeasurableSet Sx := (measurable_const.prodMk measurable_id) hS_meas
    have hSx_nn : Sx ⊆ Set.Ici 0 := fun u hu ↦ (hS_sub hu).1
    have hslice (j : ℕ) :
        ENNReal.ofReal (N : ℝ)⁻¹ *
            unitIcoMeasure {θ : UnitIco | (x, ((j : ℝ) + θ.1) * (N : ℝ)⁻¹) ∈ S} =
          volume (Sx ∩ Set.Ico ((j : ℝ) * (N : ℝ)⁻¹) (((j + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹)) := by
      have hembU : MeasurableEmbedding (Subtype.val : UnitIco → ℝ) :=
        MeasurableEmbedding.subtype_coe measurableSet_Ico
      have himg : Subtype.val '' {θ : UnitIco | (x, ((j : ℝ) + θ.1) * (N : ℝ)⁻¹) ∈ S} =
          (fun t : ℝ ↦ (j : ℝ) + t) ⁻¹' ((fun v : ℝ ↦ (N : ℝ)⁻¹ * v) ⁻¹'
            (Sx ∩ Set.Ico ((j : ℝ) * (N : ℝ)⁻¹) (((j + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹))) := by
        ext t
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff,
          Set.mem_Ico, Sx, mul_comm (N : ℝ)⁻¹]
        constructor
        · rintro ⟨θ, hθS, rfl⟩
          exact ⟨hθS, mul_le_mul_of_nonneg_right (by linarith [θ.2.1]) hε_pos.le,
            by push_cast; exact mul_lt_mul_of_pos_right (by linarith [θ.2.2]) hε_pos⟩
        · rintro ⟨htS, hlo, hhi⟩
          have ht0 : 0 ≤ t := by have := (mul_le_mul_iff_left₀ hε_pos).mp hlo; linarith
          have ht1 : t < 1 := by
            push_cast at hhi; have := (mul_lt_mul_iff_left₀ hε_pos).mp hhi; linarith
          exact ⟨⟨t, ht0, ht1⟩, htS, rfl⟩
      rw [unitIcoMeasure_def, hembU.comap_apply, himg, measure_preimage_add,
        Real.volume_preimage_mul_left hε_pos.ne', inv_inv, abs_of_pos hNpos, ← mul_assoc,
        ← ENNReal.ofReal_mul hε_pos.le, inv_mul_cancel₀ hNpos.ne', ENNReal.ofReal_one, one_mul]
    simp_rw [hslice]
    have hdisj_j : Pairwise (Function.onFun Disjoint fun j : ℕ ↦
        Sx ∩ Set.Ico ((j : ℝ) * (N : ℝ)⁻¹) (((j + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹)) := by
      intro j₁ j₂ hne
      refine Set.disjoint_left.mpr fun u h1 h2 ↦ ?_
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((j₁ + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ ≤ (j₂ : ℝ) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hε_pos.le
        linarith [h1.2.2, h2.2.1]
      · have hle : ((j₂ + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ ≤ (j₁ : ℝ) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hε_pos.le
        linarith [h2.2.2, h1.2.1]
    rw [← measure_iUnion hdisj_j fun j ↦ hSx_meas.inter measurableSet_Ico]
    congr 1; ext u; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ico]
    refine ⟨fun ⟨_, hu, _⟩ ↦ hu, fun hu ↦ ⟨⌊u * (N : ℝ)⌋₊, hu, ?_, ?_⟩⟩
    · calc (⌊u * (N : ℝ)⌋₊ : ℝ) * (N : ℝ)⁻¹ ≤ (u * (N : ℝ)) * (N : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (hSx_nn hu) hNpos.le)) hε_pos.le
        _ = u := mul_inv_cancel_right₀ hNpos.ne' u
    · push_cast
      calc u = (u * (N : ℝ)) * (N : ℝ)⁻¹ := (mul_inv_cancel_right₀ hNpos.ne' u).symm
        _ < ((⌊u * (N : ℝ)⌋₊ : ℝ) + 1) * (N : ℝ)⁻¹ :=
            mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hε_pos
  · exact (measurable_measure_prodMk_left ((measurable_fst.prodMk
      ((measurable_const.add (measurable_subtype_coe.comp measurable_snd)).mul
        measurable_const)) hS_meas)).const_mul _ |>.aemeasurable

/-- **Abramov's Entropy Formula for Unbounded Integrable Positive-Roof Special Semiflows**: for any
probability-preserving map `T` on `(X, μ)` and measurable roof `f ≥ ε > 0` with `Integrable f μ`,
the time-`1` special semiflow has Kolmogorov–Sinai entropy equal to
`kolmogorovSinaiEntropy T μ / ENNReal.ofReal (∫ x, f x ∂μ)`. -/
theorem kolmogorovSinaiEntropy_specialSemiflow_one_of_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ x, ε ≤ f x)
    (hf_int : Integrable f μ) :
    kolmogorovSinaiEntropy (specialSemiflow T f 1) (suspensionMeasure μ f) =
      kolmogorovSinaiEntropy T μ / ENNReal.ofReal (∫ x, f x ∂μ) := by
  have _ : IsProbabilityMeasure unitIcoMeasure := isProbabilityMeasure_unitIco
  let N : ℕ := ⌊ε⁻¹⌋₊ + 1
  have hN : 0 < N := Nat.succ_pos _
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_lt : (N : ℝ)⁻¹ < ε := (inv_lt_comm₀ hNpos hε).mpr <| by
    dsimp only [N]; push_cast; exact Nat.lt_floor_add_one ε⁻¹
  have hε_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hNpos
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ hε.le.trans (hf_lo x)
  have hI_pos : 0 < ∫ x, f x ∂μ := integral_pos_of_le_roof μ hε hf_lo hf_int
  have _ : IsProbabilityMeasure (suspensionMeasure μ f) :=
    isProbabilityMeasure_suspensionMeasure μ hf hf_int hI_pos hf_nn
  have hsp_meas : MeasurableSet (specialPhaseSpace f) := measurableSet_specialPhaseSpace hf
  have hsp_full : suspensionMeasure μ f (specialPhaseSpace f)ᶜ = 0 := by
    rw [suspensionMeasure_apply μ hf, Set.compl_inter_self, measure_empty, mul_zero]
  have hΦε_mp : MeasurePreserving (specialSemiflow T f (N : ℝ)⁻¹)
      (suspensionMeasure μ f) (suspensionMeasure μ f) :=
    measurePreserving_specialSemiflow_suspensionMeasure hT hf hε hf_lo hε_pos.le
  have hae_iter : (specialSemiflow T f (N : ℝ)⁻¹)^[N] =ᵐ[suspensionMeasure μ f]
      specialSemiflow T f 1 :=
    (ae_iff.mpr hsp_full).mono fun p hp ↦ by
      rw [specialSemiflow_iterate_mul T hε hf_lo hp hε_pos.le N, mul_inv_cancel₀ hNpos.ne']
  have hstep1 : kolmogorovSinaiEntropy (specialSemiflow T f 1) (suspensionMeasure μ f) =
      (N : ℝ≥0∞) * kolmogorovSinaiEntropy (specialSemiflow T f (N : ℝ)⁻¹)
        (suspensionMeasure μ f) := by
    rw [← kolmogorovSinaiEntropy_congr_ae (hΦε_mp.iterate N) hae_iter,
      hΦε_mp.kolmogorovSinaiEntropy_iterate N, nsmul_eq_mul]
  let α : X → ℝ := fun x ↦ -(N : ℝ) * f x
  have hα : Measurable α := measurable_const.mul hf
  let R := rotSkew T α
  let μA := μ.prod unitIcoMeasure
  let m := skyHeightInt f N
  have hm_meas : Measurable m := measurable_skyHeightInt hf N
  have hm_pos : ∀ a, 1 ≤ m a := skyHeightInt_pos hf_lo hN hε_lt
  have hm_int : Integrable (fun a ↦ (m a : ℝ)) μA :=
    integrable_skyHeightInt hf hf_lo hf_int hN hε_lt
  have hR_mp : MeasurePreserving R μA μA := measurePreserving_rotSkew hT hα
  have hF_mp : MeasurePreserving (skyscraperMap R m) (skyscraperMeasure μA m)
      (skyscraperMeasure μA m) := measurePreserving_skyscraperMap_of_integrable hR_mp hm_meas hm_pos
  have _ : IsProbabilityMeasure (skyscraperMeasure μA m) :=
    isProbabilityMeasure_skyscraperMeasure_of_integrable hm_meas hm_pos hm_int
  have hS_meas : MeasurableSet (skyscraperSpace m) :=
    measurableSet_lt measurable_snd (hm_meas.comp measurable_fst)
  have hS_full : skyscraperMeasure μA m (skyscraperSpace m)ᶜ = 0 := by
    rw [skyscraperMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply hS_meas.compl, Set.compl_inter_self, measure_empty, mul_zero]
  let FS : skyscraperSpace m → skyscraperSpace m := fun p ↦
    ⟨skyscraperMap R m p.1, skyscraperMap_mem_skyscraperSpace_int hm_pos⟩
  let ΦS := specialSemiflowRestrict T hε hf_lo hε_pos.le
  let μSkyS := (skyscraperMeasure μA m).comap (Subtype.val : skyscraperSpace m → (X × UnitIco) × ℕ)
  let μSpS := (suspensionMeasure μ f).comap (Subtype.val : SpecialPhaseSubtype f → X × ℝ)
  have hemb_sky := MeasurableEmbedding.subtype_coe hS_meas
  have hemb_sp := MeasurableEmbedding.subtype_coe hsp_meas
  have hFS_mp : MeasurePreserving FS μSkyS μSkyS := by
    have hFS_meas : Measurable FS := (hF_mp.measurable.comp measurable_subtype_coe).subtype_mk
    refine ⟨hFS_meas, hemb_sky.map_injective ?_⟩
    rw [Measure.map_map measurable_subtype_coe hFS_meas,
      show Subtype.val ∘ FS = skyscraperMap R m ∘ Subtype.val from rfl,
      ← Measure.map_map hF_mp.measurable measurable_subtype_coe, hemb_sky.map_comap,
      Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hS_full), hF_mp.map_eq]
  have hΦS_mp : MeasurePreserving ΦS μSpS μSpS := by
    have hΦS_meas : Measurable ΦS :=
      measurable_specialSemiflowRestrict hT.measurable hf hε hf_lo hε_pos.le
    refine ⟨hΦS_meas, hemb_sp.map_injective ?_⟩
    rw [Measure.map_map measurable_subtype_coe hΦS_meas,
      show Subtype.val ∘ ΦS = specialSemiflow T f (N : ℝ)⁻¹ ∘ Subtype.val from rfl,
      ← Measure.map_map hΦε_mp.measurable measurable_subtype_coe, hemb_sp.map_comap,
      Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsp_full), hΦε_mp.map_eq]
  have hconj_ent :
      kolmogorovSinaiEntropy (specialSemiflow T f (N : ℝ)⁻¹) (suspensionMeasure μ f) =
        kolmogorovSinaiEntropy (skyscraperMap R m) (skyscraperMeasure μA m) := by
    rw [← kolmogorovSinaiEntropy_restrict_subtype hsp_meas hsp_full hΦε_mp
          (fun _ hp ↦ specialSemiflow_mem_specialPhaseSpace T hε hf_lo hε_pos.le hp),
        ← kolmogorovSinaiEntropy_restrict_subtype hS_meas hS_full hF_mp
          (fun _ _ ↦ skyscraperMap_mem_skyscraperSpace_int hm_pos)]
    exact (hFS_mp.kolmogorovSinaiEntropy_congr_equiv hΦS_mp
      (measurePreserving_skyToSpecialEquivInt hf hε hf_lo hf_int hN hε_lt)
      (skyToSpecialEquivInt_semiconj T f hε hf_lo hN hε_lt)).symm
  rw [hstep1, hconj_ent, kolmogorovSinaiEntropy_skyscraperMap_of_integrable hR_mp hm_meas hm_pos
      hm_int, kolmogorovSinaiEntropy_rotSkew hT hα, integral_skyHeightInt hf hf_lo hf_int hN hε_lt,
    ENNReal.ofReal_mul hNpos.le, ENNReal.ofReal_natCast, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hN.ne')) (Or.inl (ENNReal.natCast_ne_top N)),
    ← mul_assoc, mul_comm (N : ℝ≥0∞) (kolmogorovSinaiEntropy T μ), mul_assoc,
    ← mul_assoc (N : ℝ≥0∞), ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN.ne')
      (ENNReal.natCast_ne_top N), one_mul, div_eq_mul_inv]

/-- **Zero-entropy equivalence for integrable positive-roof suspensions**: the time-`1` special
semiflow has zero Kolmogorov–Sinai entropy with respect to `suspensionMeasure μ f` if and only if
the base transformation `T` has zero Kolmogorov–Sinai entropy with respect to `μ`. -/
theorem kolmogorovSinaiEntropy_specialSemiflow_one_eq_zero_iff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ x, ε ≤ f x)
    (hf_int : Integrable f μ) :
    kolmogorovSinaiEntropy (specialSemiflow T f 1) (suspensionMeasure μ f) = 0 ↔
      kolmogorovSinaiEntropy T μ = 0 := by
  have hc_pos : 0 < ∫ x, f x ∂μ := integral_pos_of_le_roof μ hε hf_lo hf_int
  have hinv_ne0 : (ENNReal.ofReal (∫ x, f x ∂μ))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  rw [kolmogorovSinaiEntropy_specialSemiflow_one_of_integrable hT hf hε hf_lo hf_int,
    div_eq_mul_inv, mul_eq_zero, or_iff_left hinv_ne0]

end SpecialSemiflowAbramovIntegrable

/-! ### Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The geometric probability measure on `ℕ` assigning mass `2^{-(n + 1)}` to each `n : ℕ`. -/
noncomputable def geometricHalfMeasure : Measure ℕ :=
  Measure.count.withDensity fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1)

/-- Explicit defining formula for `geometricHalfMeasure`. -/
lemma geometricHalfMeasure_def :
    geometricHalfMeasure = Measure.count.withDensity fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) := rfl

/-- Singleton mass of `geometricHalfMeasure`. -/
@[simp] lemma geometricHalfMeasure_singleton (n : ℕ) :
    geometricHalfMeasure {n} = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
  rw [geometricHalfMeasure_def, withDensity_apply _ (measurableSet_singleton n),
    Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac]

/-- `geometricHalfMeasure` is a probability measure on `ℕ`. -/
lemma isProbabilityMeasure_geometricHalfMeasure : IsProbabilityMeasure geometricHalfMeasure := by
  constructor
  rw [geometricHalfMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count]
  simp_rw [pow_succ']
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ from ENNReal.sub_eq_of_eq_add (by simp)
      (by rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]),
    ENNReal.mul_inv_cancel (by simp) (by simp)]

/-- The unbounded linear roof `n ↦ n + 1` on `ℕ`. -/
def unboundedNatRoof (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Explicit defining formula for `unboundedNatRoof`. -/
@[simp] lemma unboundedNatRoof_def (n : ℕ) : unboundedNatRoof n = (n : ℝ) + 1 := rfl

/-- **Unbounded integrable roof witness**: `unboundedNatRoof` is unbounded above on `ℕ`, integrable
against `geometricHalfMeasure`, and its suspension over `id` has zero Kolmogorov–Sinai entropy. -/
theorem unboundedNatRoof_witness :
    (∀ M : ℝ, ∃ n : ℕ, M < unboundedNatRoof n) ∧
    Integrable unboundedNatRoof geometricHalfMeasure ∧
    kolmogorovSinaiEntropy (specialSemiflow id unboundedNatRoof 1)
      (suspensionMeasure geometricHalfMeasure unboundedNatRoof) = 0 := by
  have _ : IsProbabilityMeasure geometricHalfMeasure := isProbabilityMeasure_geometricHalfMeasure
  have h_unb : ∀ M : ℝ, ∃ n : ℕ, M < unboundedNatRoof n := fun M ↦
    ⟨⌊max M 0⌋₊ + 1, by
      rw [unboundedNatRoof_def]; push_cast
      linarith [Nat.lt_floor_add_one (max M 0), le_max_left M 0]⟩
  have h_int : Integrable unboundedNatRoof geometricHalfMeasure := by
    refine ⟨(measurable_from_top : Measurable unboundedNatRoof).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, geometricHalfMeasure_def, lintegral_withDensity_eq_lintegral_mul _
      measurable_from_top measurable_from_top, lintegral_count]
    have hsum1 : Summable fun n : ℕ ↦ (n : ℝ) ^ 1 * (2⁻¹ : ℝ) ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(2⁻¹ : ℝ)‖ < 1)
    have hsum0 : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    have hsum : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * ((n : ℝ) + 1) := by
      have h := ((hsum1.add hsum0).mul_left (2⁻¹ : ℝ))
      refine h.congr fun n ↦ ?_; rw [pow_succ']; ring
    have hEq : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * ‖unboundedNatRoof n‖ₑ) =
        ENNReal.ofReal (∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum]
      refine tsum_congr fun n ↦ ?_
      rw [unboundedNatRoof_def, Real.eNorm_eq_ofReal (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    simp only [Pi.mul_apply]; rw [hEq]; exact ENNReal.ofReal_lt_top
  refine ⟨h_unb, h_int, ?_⟩
  rw [kolmogorovSinaiEntropy_specialSemiflow_one_eq_zero_iff (MeasurePreserving.id _)
      measurable_from_top zero_lt_one (fun n ↦ by rw [unboundedNatRoof_def]; linarith) h_int,
    kolmogorovSinaiEntropy_id]

/-- The uniform probability measure on `Bool` assigning mass `1 / 2` to each point. -/
noncomputable def boolUniformMeasure : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count

/-- Explicit defining formula for `boolUniformMeasure`. -/
lemma boolUniformMeasure_def : boolUniformMeasure = (2⁻¹ : ℝ≥0∞) • Measure.count := rfl

/-- Singleton mass of `boolUniformMeasure`. -/
@[simp] lemma boolUniformMeasure_singleton (b : Bool) : boolUniformMeasure {b} = 2⁻¹ := by
  rw [boolUniformMeasure_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

/-- `boolUniformMeasure` is a probability measure on `Bool`. -/
lemma isProbabilityMeasure_boolUniformMeasure : IsProbabilityMeasure boolUniformMeasure := by
  constructor
  rw [boolUniformMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    show (ENat.card Bool : ℝ≥0∞) = 2 by simp, ENNReal.inv_mul_cancel (by simp) (by simp)]

/-- **Ergodic `Bool.not` suspension witness**: the uniform `Bool` swap is ergodic, its constant-`2`
roof suspension semiflow is ergodic as an `ℝ≥0`-action, and the time-`1` suspension map has zero
Kolmogorov–Sinai entropy. -/
theorem boolSwap_suspension_witness :
    Ergodic Bool.not boolUniformMeasure ∧
    IsErgodicSemigroupAction NNReal (suspensionMeasure boolUniformMeasure (fun _ ↦ (2 : ℝ)))
      (fun t : NNReal ↦ specialSemiflow Bool.not (fun _ ↦ (2 : ℝ)) (t : ℝ)) ∧
    kolmogorovSinaiEntropy (specialSemiflow Bool.not (fun _ ↦ (2 : ℝ)) 1)
      (suspensionMeasure boolUniformMeasure (fun _ ↦ (2 : ℝ))) = 0 := by
  have _ : IsProbabilityMeasure boolUniformMeasure := isProbabilityMeasure_boolUniformMeasure
  have hmp : MeasurePreserving Bool.not boolUniformMeasure boolUniformMeasure := by
    refine ⟨measurable_from_top, Measure.ext fun s _ ↦ ?_⟩
    rw [Measure.map_apply measurable_from_top .of_discrete, boolUniformMeasure_def, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul]; congr 1
    rw [← lintegral_indicator_one .of_discrete, ← lintegral_indicator_one .of_discrete,
      lintegral_count, lintegral_count, tsum_fintype, tsum_fintype, Fintype.sum_bool,
      Fintype.sum_bool, add_comm]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [Set.indicator, ht, hf]
  have herg : Ergodic Bool.not boolUniformMeasure := by
    refine Ergodic.of_preimage_eq hmp fun s _ hs ↦ ?_
    rw [eventuallyEmptyOrUniv_iff']
    by_cases ht : true ∈ s
    · refine Or.inr <| ae_eq_univ.mpr <| by
        rw [show s = Set.univ from Set.eq_univ_iff_forall.mpr fun b ↦ by
          cases b
          · exact (Set.ext_iff.mp hs false).mp ht
          · exact ht, Set.compl_univ, measure_empty]
    · refine Or.inl <| ae_eq_empty.mpr <| by
        rw [show s = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
          cases b
          · exact ht ((Set.ext_iff.mp hs true).mp hb)
          · exact ht hb, measure_empty]
  have hf_int : Integrable (fun _ : Bool ↦ (2 : ℝ)) boolUniformMeasure := integrable_const (2 : ℝ)
  have hflow : IsErgodicSemigroupAction NNReal
      (suspensionMeasure boolUniformMeasure (fun _ ↦ (2 : ℝ)))
      (fun t : NNReal ↦ specialSemiflow Bool.not (fun _ ↦ (2 : ℝ)) (t : ℝ)) :=
    (ergodic_iff_isErgodicSemigroupAction_specialSemiflow hmp measurable_const
      (by norm_num : (0 : ℝ) < 2) (fun _ ↦ le_rfl) hf_int).mp herg
  have hent0 : kolmogorovSinaiEntropy (specialSemiflow Bool.not (fun _ ↦ (2 : ℝ)) 1)
      (suspensionMeasure boolUniformMeasure (fun _ ↦ (2 : ℝ))) = 0 := by
    rw [kolmogorovSinaiEntropy_specialSemiflow_one_eq_zero_iff hmp measurable_const
      (by norm_num : (0 : ℝ) < 2) (fun _ ↦ le_rfl) hf_int]
    exact hmp.kolmogorovSinaiEntropy_eq_zero_of_iterate_eq_id (p := 2) (by norm_num)
      (funext fun b ↦ by cases b <;> rfl)
  exact ⟨herg, hflow, hent0⟩

end NonVacuityWitnesses

end Dynamics
