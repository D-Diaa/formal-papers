module

public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PaperLib.Dynamics.Ergodic.RokhlinAlpern.InducedMap
import PaperLib.Dynamics.Ergodic.RokhlinAlpern.SetwiseFrobenius

/-!
# Tower Painting, Kac Column-Volume Accounting, and Alpern Multitower Lifting

This module provides the reusable tower-construction primitives shared by the cut-cell replacement
and good-piece upgrade stages in the proof of Hansel's strictly uniform model theorem:

1. **Exact Tower Painting & Kac Volume** (`exists_base_tower_painting`,
   `measure_columns_eq_lintegral`): constructs measurable column-wise codings over any exact
   first-return tower base and identifies the measure of a family of columns with the Lebesgue
   integral of their return times.
2. **Iterated Return Sums** (`retSum`, `measurable_retSum`, `itineraryWord_retSum_isConcatOf`):
   defines measurable `m`-fold return-time sums and verifies that itineraries along `m`-fold
   returns are concatenations of single-step return words.
3. **Alpern `(M, M + 1)` Tower Lifting** (`exists_alpern_lifted_cell_of_induced`): lifts a
   pigeonhole-shifted Alpern `(M, M + 1)` multitower on an induced return base back to an exact
   first-return base on a co-null two-sided invariant subset, preserving the bad-column integral
   bound.
4. **High-Base Initial Stage** (`exists_hStageZero_minHeight`): builds an initial `0`-level
   `HTowerStage` whose minimum tower height is at least any prescribed `hMin₀ ≥ 1`.

## References

* G. Hansel, *Strict uniformity in ergodic theory*, Mathematische Zeitschrift 135 (1974),
  221–248. DOI: `10.1007/BF01215027`.
* S. Alpern, *Return times and conjugates of an antiperiodic transformation*, Ergodic Theory and
  Dynamical Systems 1 (1981), 135–143. DOI: `10.1017/S0143385700001206`.
-/

public section

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerLift

open Filter Function MeasureTheory Set
open scoped ENNReal
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
  (itineraryWord subwordFreq)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.BlockConcatenation
  (IsConcatOf)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerCore

section Helpers

variable {X : Type*} [MeasurableSpace X]

private lemma measurable_iterate_eqv (e : X ≃ᵐ X) : ∀ k : ℕ, Measurable (e^[k])
  | 0 => measurable_id
  | k + 1 => by rw [Function.iterate_succ]; exact (measurable_iterate_eqv e k).comp e.measurable

private lemma iterate_image_eq_symm_preimage (e : X ≃ᵐ X) (k : ℕ) (A : Set X) :
    (e : X → X)^[k] '' A = (e.symm : X → X)^[k] ⁻¹' A := by
  have hc1 : ∀ m : ℕ, ∀ x : X, (e.symm : X → X)^[m] ((e : X → X)^[m] x) = x := fun m => by
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, e.symm_apply_apply]
  have hc2 : ∀ m : ℕ, ∀ x : X, (e : X → X)^[m] ((e.symm : X → X)^[m] x) = x := fun m => by
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, e.apply_symm_apply]
  ext x; simp only [mem_image, mem_preimage]
  exact ⟨fun ⟨v, hv, hxv⟩ => hxv ▸ by rwa [hc1],
    fun hx => ⟨(e.symm : X → X)^[k] x, hx, hc2 k x⟩⟩

private lemma measurableSet_iterate_image (e : X ≃ᵐ X) (k : ℕ) {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet ((e : X → X)^[k] '' A) := by
  rw [iterate_image_eq_symm_preimage]
  exact measurable_iterate_eqv e.symm k hA

omit [MeasurableSpace X] in
private lemma mapsTo_iterate_of_mapsTo {f : X → X} {A : Set X} (hf : MapsTo f A A) :
    ∀ k : ℕ, MapsTo (f^[k]) A A
  | 0 => mapsTo_id A
  | k + 1 => by rw [Function.iterate_succ]; exact (mapsTo_iterate_of_mapsTo hf k).comp hf

/-- Uniqueness of tower coordinates `(b, k)` for an exact first-return base `B`. -/
theorem tower_coord_unique (e : X ≃ᵐ X) {B : Set X} {ret : X → ℕ}
    (hspec : ∀ b ∈ B, e^[ret b] b ∈ B ∧ ∀ k, 0 < k → k < ret b → e^[k] b ∉ B)
    {b₁ b₂ : X} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < ret b₁) (hk₂ : k₂ < ret b₂)
    (heq : e^[k₁] b₁ = e^[k₂] b₂) : b₁ = b₂ ∧ k₁ = k₂ := by
  have hle_eq : ∀ {a₁ a₂ : X} {j₁ j₂ : ℕ}, a₁ ∈ B → a₂ ∈ B → j₁ < ret a₁ → j₂ < ret a₂ →
      j₁ ≤ j₂ → e^[j₁] a₁ = e^[j₂] a₂ → a₁ = a₂ ∧ j₁ = j₂ := by
    intro a₁ a₂ j₁ j₂ ha₁ ha₂ hj₁ hj₂ hle hEq
    have hdiff : e^[j₂ - j₁] a₂ = a₁ := by
      apply e.injective.iterate j₁
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle, hEq]
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      have hpos : 0 < j₂ - j₁ := by omega
      have hlt : j₂ - j₁ < ret a₂ := by omega
      exact (hspec a₂ ha₂).2 (j₂ - j₁) hpos hlt (hdiff.symm ▸ ha₁)
    subst hj_eq
    exact ⟨e.injective.iterate j₁ hEq, rfl⟩
  rcases le_total k₁ k₂ with hle | hle
  · exact hle_eq hb₁ hb₂ hk₁ hk₂ hle heq
  · obtain ⟨hb, hk⟩ := hle_eq hb₂ hb₁ hk₂ hk₁ hle heq.symm
    exact ⟨hb.symm, hk.symm⟩

/-- **Exact Tower Painting**: given a measurable forward-invariant set `E`, an exact first-return
base `B ⊆ E` with measurable return time `ret`, a countable discrete alphabet `α` with default
symbol `d0`, and a measurable column painter `paint : X → ℕ → α`, there exists a measurable map
`π : X → α` realizing `paint b k` at `e^[k] b` (`b ∈ B, k < ret b`) and `d0` outside `E`. -/
theorem exists_base_tower_painting {α : Type*} [MeasurableSpace α] [Countable α]
    [DiscreteMeasurableSpace α]
    (e : X ≃ᵐ X) {E B : Set X} {ret : X → ℕ}
    (hE_m : MeasurableSet E) (hE_fwd : MapsTo e E E)
    (hB_m : MeasurableSet B) (hB_sub : B ⊆ E) (hret_m : Measurable ret)
    (hspec : ∀ b ∈ B, e^[ret b] b ∈ B ∧ ∀ k, 0 < k → k < ret b → e^[k] b ∉ B)
    (hcov : ∀ x ∈ E, ∃ b ∈ B, ∃ k < ret b, e^[k] b = x)
    (d0 : α) (paint : X → ℕ → α) (hpaint_m : ∀ k : ℕ, Measurable fun b => paint b k) :
    ∃ π : X → α, Measurable π ∧
      (∀ b ∈ B, ∀ k < ret b, π (e^[k] b) = paint b k) ∧
      (∀ x ∉ E, π x = d0) := by
  classical
  let π : X → α := fun x =>
    if hx : x ∈ E then
      let b := (hcov x hx).choose
      let k := (hcov x hx).choose_spec.2.choose
      paint b k
    else d0
  have hπ_on : ∀ b ∈ B, ∀ k < ret b, π (e^[k] b) = paint b k := by
    intro b hb k hk
    have hxE : e^[k] b ∈ E := mapsTo_iterate_of_mapsTo hE_fwd k (hB_sub hb)
    simp only [π, hxE, ↓reduceDIte]
    let b' := (hcov (e^[k] b) hxE).choose
    have hb'_mem : b' ∈ B := (hcov (e^[k] b) hxE).choose_spec.1
    let k' := (hcov (e^[k] b) hxE).choose_spec.2.choose
    have hk'_lt : k' < ret b' := (hcov (e^[k] b) hxE).choose_spec.2.choose_spec.1
    have hk'_eq : e^[k'] b' = e^[k] b := (hcov (e^[k] b) hxE).choose_spec.2.choose_spec.2
    obtain ⟨hb_eq, hk_eq⟩ := tower_coord_unique e hspec hb'_mem hb hk'_lt hk hk'_eq
    exact congrArg₂ paint hb_eq hk_eq
  have hπ_out : ∀ x ∉ E, π x = d0 := fun x hx => by simp [π, hx]
  have hπ_meas : Measurable π := by
    refine measurable_to_countable' fun a => ?_
    have hpre : π ⁻¹' {a} =
        (⋃ r : ℕ, ⋃ k ∈ Finset.range r,
          (e : X → X)^[k] '' {b : X | b ∈ B ∧ ret b = r ∧ paint b k = a}) ∪
        (if a = d0 then Eᶜ else ∅) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iUnion, mem_image, mem_ofPred_eq,
        Finset.mem_range]
      by_cases hx : x ∈ E
      · rcases hcov x hx with ⟨b, hb, k, hk, rfl⟩
        rw [hπ_on b hb k hk]
        constructor
        · intro ha
          left
          exact ⟨ret b, k, hk, b, ⟨hb, rfl, ha⟩, rfl⟩
        · rintro (⟨r, k', hk', b', ⟨hb', hr', hp'⟩, heq⟩ | hif)
          · obtain ⟨hbb, hkk⟩ :=
              tower_coord_unique e hspec hb' hb (hr' ▸ hk') hk heq
            rw [← hbb, ← hkk]; exact hp'
          · split_ifs at hif with had
            · exact absurd hx hif
            · exact hif.elim
      · rw [hπ_out x hx]
        constructor
        · intro ha
          right; rw [← ha]; simp [hx]
        · rintro (⟨r, k, hk, b, ⟨hb, hr, _⟩, rfl⟩ | hif)
          · exact absurd (mapsTo_iterate_of_mapsTo hE_fwd k (hB_sub hb)) hx
          · split_ifs at hif with had
            · exact had.symm
            · exact hif.elim
    rw [hpre]
    refine (MeasurableSet.iUnion fun r => Finset.measurableSet_biUnion (Finset.range r) fun k _ =>
      measurableSet_iterate_image e k ?_).union ?_
    · have h1 : {b : X | b ∈ B ∧ ret b = r ∧ paint b k = a} =
          B ∩ (ret ⁻¹' {r}) ∩ ((fun b => paint b k) ⁻¹' {a}) := by
        ext b
        simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, and_assoc]
      rw [h1]
      exact (hB_m.inter (hret_m (measurableSet_singleton r))).inter
        (hpaint_m k (measurableSet_singleton a))
    · split_ifs
      · exact hE_m.compl
      · exact MeasurableSet.empty
  exact ⟨π, hπ_meas, hπ_on, hπ_out⟩

/-- **Kac Column-Volume Identity**: for any measurable subset `B_sub` of an exact first-return
base `B`, the measure of the columns over `B_sub` equals `∫⁻ b in B_sub, (ret b : ℝ≥0∞) ∂μ`. -/
theorem measure_columns_eq_lintegral (e : X ≃ᵐ X) (μ : Measure X)
    (hmp : MeasurePreserving e μ μ)
    {B B_sub : Set X} {ret : X → ℕ}
    (hB_sub_m : MeasurableSet B_sub) (hsub : B_sub ⊆ B) (hret_m : Measurable ret)
    (hspec : ∀ b ∈ B, e^[ret b] b ∈ B ∧ ∀ k, 0 < k → k < ret b → e^[k] b ∉ B) :
    MeasurableSet (⋃ b ∈ B_sub, ⋃ k ∈ Finset.range (ret b), {(e : X → X)^[k] b}) ∧
    μ (⋃ b ∈ B_sub, ⋃ k ∈ Finset.range (ret b), {(e : X → X)^[k] b}) =
      ∫⁻ b in B_sub, (ret b : ℝ≥0∞) ∂μ := by
  let S : ℕ → Set X := fun r => ⋃ k ∈ Finset.range r,
    (e : X → X)^[k] '' (B_sub ∩ (ret ⁻¹' {r}))
  have hcol_eq : (⋃ b ∈ B_sub, ⋃ k ∈ Finset.range (ret b), {(e : X → X)^[k] b}) =
      ⋃ r : ℕ, S r := by
    ext x
    simp only [S, mem_iUnion, mem_singleton_iff, mem_image, mem_inter_iff, mem_preimage,
      Finset.mem_range]
    constructor
    · rintro ⟨b, hb, k, hk, rfl⟩
      exact ⟨ret b, k, hk, b, ⟨hb, rfl⟩, rfl⟩
    · rintro ⟨r, k, hk, b, ⟨hb, rfl⟩, rfl⟩
      exact ⟨b, hb, k, hk, rfl⟩
  have hS_m : ∀ r : ℕ, MeasurableSet (S r) := fun r =>
    Finset.measurableSet_biUnion (Finset.range r) fun k _ =>
      measurableSet_iterate_image e k (hB_sub_m.inter (hret_m (measurableSet_singleton r)))
  have hS_disj : Pairwise fun r₁ r₂ => Disjoint (S r₁) (S r₂) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [S, mem_iUnion, mem_image, mem_inter_iff, mem_preimage, mem_singleton_iff,
      Finset.mem_range] at hx₁ hx₂
    rcases hx₁ with ⟨k₁, hk₁, b₁, ⟨hb₁, hr₁⟩, hEq₁⟩
    rcases hx₂ with ⟨k₂, hk₂, b₂, ⟨hb₂, hr₂⟩, hEq₂⟩
    obtain ⟨hbb, _⟩ := tower_coord_unique e hspec (hsub hb₁) (hsub hb₂)
      (hr₁ ▸ hk₁) (hr₂ ▸ hk₂) (hEq₁.trans hEq₂.symm)
    exact hne (hr₁.symm.trans (congrArg ret hbb |>.trans hr₂))
  have hS_meas : ∀ r : ℕ, μ (S r) = (r : ℝ≥0∞) * μ (B_sub ∩ (ret ⁻¹' {r})) := fun r => by
    have hdisj_k : ((Finset.range r : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun k => (e : X → X)^[k] '' (B_sub ∩ (ret ⁻¹' {r}))) := by
      intro k₁ hk₁ k₂ hk₂ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rcases hx₁ with ⟨b₁, ⟨hb₁, hr₁⟩, hEq₁⟩
      rcases hx₂ with ⟨b₂, ⟨hb₂, hr₂⟩, hEq₂⟩
      simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      simp only [mem_preimage, mem_singleton_iff] at hr₁ hr₂
      obtain ⟨_, hkk⟩ := tower_coord_unique e hspec (hsub hb₁) (hsub hb₂)
        (hr₁ ▸ hk₁) (hr₂ ▸ hk₂) (hEq₁.trans hEq₂.symm)
      exact hne hkk
    rw [measure_biUnion_finset hdisj_k (fun k _ =>
      measurableSet_iterate_image e k (hB_sub_m.inter (hret_m (measurableSet_singleton r))))]
    have hterm : ∀ k ∈ Finset.range r,
        μ ((e : X → X)^[k] '' (B_sub ∩ (ret ⁻¹' {r}))) = μ (B_sub ∩ (ret ⁻¹' {r})) := fun k _ => by
      rw [iterate_image_eq_symm_preimage]
      exact ((hmp.symm e).iterate k).measure_preimage
        (hB_sub_m.inter (hret_m (measurableSet_singleton r))).nullMeasurableSet
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine ⟨hcol_eq ▸ MeasurableSet.iUnion hS_m, ?_⟩
  rw [hcol_eq, measure_iUnion hS_disj hS_m]
  simp_rw [hS_meas]
  -- Identify `∑' r, r * μ (B_sub ∩ ret ⁻¹' {r})` with `∫⁻ b in B_sub, ret b ∂μ`
  have hpart : (Set.univ : Set X) = ⋃ r : ℕ, ret ⁻¹' {r} := by
    ext b; simp
  have hdisj_r : Pairwise fun r₁ r₂ : ℕ => Disjoint (ret ⁻¹' {r₁}) (ret ⁻¹' {r₂}) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro b h1 h2
    exact hne ((mem_singleton_iff.mp h1).symm.trans (mem_singleton_iff.mp h2))
  have hrest_eq : μ.restrict B_sub =
      Measure.sum fun r : ℕ => (μ.restrict B_sub).restrict (ret ⁻¹' {r}) := by
    ext s hs
    rw [Measure.sum_apply _ hs]
    have hs_eq : s = ⋃ r : ℕ, s ∩ (ret ⁻¹' {r}) := by
      ext b; simp
    have hdisj_s : Pairwise fun r₁ r₂ : ℕ => Disjoint (s ∩ (ret ⁻¹' {r₁})) (s ∩ (ret ⁻¹' {r₂})) :=
      fun r₁ r₂ hne => (hdisj_r hne).mono inter_subset_right inter_subset_right
    conv_lhs => rw [hs_eq]
    rw [measure_iUnion hdisj_s (fun r => hs.inter (hret_m (measurableSet_singleton r)))]
    refine tsum_congr fun r => ?_
    rw [Measure.restrict_apply hs]
  conv_rhs => rw [hrest_eq]
  rw [lintegral_sum_measure]
  refine tsum_congr fun r => ?_
  have hr_m : MeasurableSet (ret ⁻¹' {r}) := hret_m (measurableSet_singleton r)
  have hconst_ae : (fun b : X => (ret b : ℝ≥0∞)) =ᵐ[(μ.restrict B_sub).restrict (ret ⁻¹' {r})]
      fun _ => (r : ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem hr_m] with b hb
    have hbr : ret b = r := mem_singleton_iff.mp hb
    simp [hbr]
  rw [lintegral_congr_ae hconst_ae, lintegral_const, Measure.restrict_apply_univ,
    Measure.restrict_apply hr_m, Set.inter_comm]

end Helpers

/-! ### 2. Iterated Return Sums -/

section RetSum

variable {X : Type*} [MeasurableSpace X]

/-- `m`-fold iterated return-time sum along `(e, R)`. -/
def retSum (e : X ≃ᵐ X) (R : X → ℕ) : ℕ → X → ℕ
  | 0, _ => 0
  | m + 1, x => R x + retSum e R m (e^[R x] x)

lemma retSum_zero (e : X ≃ᵐ X) (R : X → ℕ) (x : X) : retSum e R 0 x = 0 := by
  unfold retSum; rfl

lemma retSum_succ (e : X ≃ᵐ X) (R : X → ℕ) (m : ℕ) (x : X) :
    retSum e R (m + 1) x = R x + retSum e R m (e^[R x] x) := by
  rw [retSum]

lemma measurable_iterate_nat (e : X ≃ᵐ X) {R : X → ℕ} (hR : Measurable R) :
    Measurable fun x : X => (e : X → X)^[R x] x := by
  intro s hs
  have hpre : (fun x : X => (e : X → X)^[R x] x) ⁻¹' s =
      ⋃ r : ℕ, (R ⁻¹' {r}) ∩ ((e : X → X)^[r] ⁻¹' s) := by
    ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨R x, rfl, h⟩, fun ⟨r, hr, h⟩ => hr ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun r =>
    (hR (measurableSet_singleton r)).inter (measurable_iterate_eqv e r hs)

lemma measurable_retSum (e : X ≃ᵐ X) {R : X → ℕ} (hR : Measurable R) :
    ∀ m : ℕ, Measurable (retSum e R m)
  | 0 => measurable_const
  | m + 1 => hR.add ((measurable_retSum e hR m).comp (measurable_iterate_nat e hR))

lemma retSum_add (e : X ≃ᵐ X) (R : X → ℕ) :
    ∀ (m₁ m₂ : ℕ) (x : X),
      retSum e R (m₁ + m₂) x = retSum e R m₁ x + retSum e R m₂ (e^[retSum e R m₁ x] x)
  | 0, m₂, x => by simp [retSum_zero]
  | m₁ + 1, m₂, x => by
    rw [Nat.succ_add, retSum_succ, retSum_succ, retSum_add e R m₁ m₂ (e^[R x] x), add_assoc]
    congr 2
    rw [← Function.iterate_add_apply, add_comm]

lemma iterate_retSum_eq (e : X ≃ᵐ X) {B : Set X} {R : X → ℕ}
    {T : B → B} (hT : ∀ u : B, (T u).1 = e^[R u.1] u.1) :
    ∀ (m : ℕ) (u : B), e^[retSum e R m u.1] u.1 = (T^[m] u).1
  | 0, _ => by simp [retSum_zero]
  | m + 1, u => by
    rw [retSum_succ, add_comm, Function.iterate_add_apply, ← hT u,
      iterate_retSum_eq e hT m (T u), ← Function.iterate_succ_apply]

lemma retSum_eq_finset_sum (e : X ≃ᵐ X) {B : Set X} {R : X → ℕ}
    {T : B → B} (hT : ∀ u : B, (T u).1 = e^[R u.1] u.1) :
    ∀ (m : ℕ) (u : B), retSum e R m u.1 = ∑ i ∈ Finset.range m, R (T^[i] u).1
  | 0, _ => by simp [retSum_zero]
  | m + 1, u => by
    rw [retSum_succ, ← hT u, retSum_eq_finset_sum e hT m (T u), Finset.sum_range_succ']
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply, add_comm]

lemma dvd_retSum (e : X ≃ᵐ X) {B : Set X} {R : X → ℕ} {d : ℕ}
    (hstep : ∀ b ∈ B, e^[R b] b ∈ B) (hdvd : ∀ b ∈ B, d ∣ R b) :
    ∀ (m : ℕ) (b : X), b ∈ B → d ∣ retSum e R m b
  | 0, _, _ => by rw [retSum_zero]; exact dvd_zero d
  | m + 1, b, hb => by
    rw [retSum_succ]
    exact dvd_add (hdvd b hb) (dvd_retSum e hstep hdvd m (e^[R b] b) (hstep b hb))

lemma retSum_bounds (e : X ≃ᵐ X) {B : Set X} {R : X → ℕ} {hMin hMax : ℕ}
    (hstep : ∀ b ∈ B, e^[R b] b ∈ B) (hbnd : ∀ b ∈ B, hMin ≤ R b ∧ R b ≤ hMax) :
    ∀ (m : ℕ) (b : X), b ∈ B → m * hMin ≤ retSum e R m b ∧ retSum e R m b ≤ m * hMax
  | 0, _, _ => by simp [retSum_zero]
  | m + 1, b, hb => by
    obtain ⟨h1, h2⟩ := hbnd b hb
    obtain ⟨ih1, ih2⟩ := retSum_bounds e hstep hbnd m (e^[R b] b) (hstep b hb)
    rw [retSum_succ]
    constructor <;> nlinarith

lemma itineraryWord_retSum_isConcatOf {α : Type*} (e : X ≃ᵐ X) (π : X → α)
    {B : Set X} {R : X → ℕ} {𝒲 : Set (Σ d : ℕ, Fin d → α)}
    (hstep : ∀ b ∈ B, e^[R b] b ∈ B)
    (hmem : ∀ b ∈ B, (⟨R b, itineraryWord e π (R b) b⟩ : Σ d : ℕ, Fin d → α) ∈ 𝒲) :
    ∀ (m : ℕ) (b : X), b ∈ B → IsConcatOf 𝒲 (itineraryWord e π (retSum e R m b) b) := by
  intro m
  induction m with
  | zero =>
    intro b _
    exact ⟨[], (fun _ h => by cases h), by simp [retSum_zero, BlockConcatenation.totalLen_nil],
      fun i => absurd i.2 (by simp [retSum_zero])⟩
  | succ m ih =>
    intro b hb
    have hrest := ih (e^[R b] b) (hstep b hb)
    have hfirst : IsConcatOf 𝒲 (itineraryWord e π (R b) b) := IsConcatOf.single (hmem b hb)
    have happ := hfirst.append hrest
    rcases happ with ⟨ws, hws_mem, hlen, hEq⟩
    refine ⟨ws, hws_mem, by rw [hlen, retSum_succ], fun i => ?_⟩
    have hi_lt : i.1 < R b + retSum e R m (e^[R b] b) := by
      simpa [retSum_succ] using i.2
    have hEq' := hEq ⟨i.1, hi_lt⟩
    rw [← hEq']
    change π (e^[i.1] b) =
      if hlt : i.1 < R b then π (e^[i.1] b) else π (e^[i.1 - R b] (e^[R b] b))
    split_ifs with hlt
    · rfl
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel (not_lt.mp hlt)]

end RetSum

/-! ### 3. Alpern `(M, M + 1)` Tower Lifting -/

section AlpernLift

variable {X : Type*} [MeasurableSpace X]

/-- **Alpern `(M, M + 1)` Tower Lifting**: given a purely aperiodic probability-preserving system
`(X, μ, e)` on a countably separated space, a positive-measure two-sided invariant set `E`, an
almost-exhaustive exact first-return base `B ⊆ E` with return time `R`, a tower height `M ≥ 1`,
a bad base subset `Bad`, and a truncation threshold `N_cut`, produces a co-null two-sided invariant
`E_new ⊆ E` with an exact first-return base `B_new ⊆ B ∩ E_new` whose columns consist of `M` or
`M + 1` consecutive `R`-steps and satisfy the pigeonhole bad-column integral bound. -/
theorem exists_alpern_lifted_cell_of_induced [MeasurableSpace.CountablySeparated X]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    (haper : ∀ x : X, ∀ k : ℕ, 1 ≤ k → e^[k] x ≠ x)
    {E B : Set X} {R : X → ℕ}
    (hE_m : MeasurableSet E) (hE_fwd : MapsTo e E E) (hE_bwd : MapsTo e.symm E E)
    (hE_pos : 0 < μ E)
    (hB_m : MeasurableSet B) (hB_sub : B ⊆ E) (hR_m : Measurable R)
    (hR_pos : ∀ b ∈ B, 1 ≤ R b)
    (hR_spec : ∀ b ∈ B, e^[R b] b ∈ B ∧ ∀ k, 0 < k → k < R b → e^[k] b ∉ B)
    (hB_cov : μ (E \ ⋃ b ∈ B, ⋃ k ∈ Finset.range (R b), {(e : X → X)^[k] b}) = 0)
    (M : ℕ) (hM : 1 ≤ M)
    (Bad : Set X) (hBad_m : MeasurableSet Bad) (N_cut : ℕ) :
    ∃ (E_new B_new : Set X) (hStep ret_new : X → ℕ),
      E_new ⊆ E ∧ MeasurableSet E_new ∧ MapsTo e E_new E_new ∧ MapsTo e.symm E_new E_new ∧
      μ (E \ E_new) = 0 ∧ 0 < μ E_new ∧
      B_new ⊆ B ∩ E_new ∧ MeasurableSet B_new ∧ 0 < μ B_new ∧
      Measurable hStep ∧ Measurable ret_new ∧
      (∀ b ∈ B_new, (hStep b = M ∨ hStep b = M + 1) ∧ ret_new b = retSum e R (hStep b) b) ∧
      (∀ b ∈ B_new, e^[ret_new b] b ∈ B_new ∧ ∀ k, 0 < k → k < ret_new b → e^[k] b ∉ B_new) ∧
      (∀ x ∈ E_new, ∃ b ∈ B_new, ∃ k < ret_new b, e^[k] b = x) ∧
      (M : ℝ≥0∞) * ∫⁻ b in B_new ∩ Bad, (ret_new b : ℝ≥0∞) ∂μ ≤
        ((M + 1 : ℕ) : ℝ≥0∞) * ((N_cut : ℝ≥0∞) * μ (B ∩ Bad) +
          ∫⁻ u in B ∩ {u : X | N_cut < R u}, (R u : ℝ≥0∞) ∂μ) := by
  classical
  let eE : E ≃ᵐ E :=
    { toFun := hE_fwd.restrict e E E
      invFun := hE_bwd.restrict e.symm E E
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
      measurable_toFun := (e.measurable.comp measurable_subtype_coe).subtype_mk
      measurable_invFun := (e.symm.measurable.comp measurable_subtype_coe).subtype_mk }
  have heE_iter : ∀ (k : ℕ) (x : E), ((eE : E → E)^[k] x).1 = e^[k] x.1 := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congrArg e ih
  let μE : Measure E := μ.comap (Subtype.val : E → X)
  have _ : IsFiniteMeasure μE := ⟨by
    rw [comap_subtype_coe_apply hE_m, image_univ, Subtype.range_coe]
    exact measure_lt_top μ E⟩
  have heE_mp : MeasurePreserving eE μE μE := ⟨eE.measurable, by
    ext s hs
    rw [Measure.map_apply eE.measurable hs, comap_subtype_coe_apply hE_m,
      comap_subtype_coe_apply hE_m]
    have himg : (Subtype.val : E → X) '' (eE ⁻¹' s) = e ⁻¹' ((Subtype.val : E → X) '' s) := by
      ext x; simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨⟨e u.1, hE_fwd u.2⟩, hu, rfl⟩
      · rintro ⟨v, hv, hvx⟩
        have hxE : x ∈ E := by have := hE_bwd v.2; rwa [hvx, e.symm_apply_apply] at this
        refine ⟨⟨x, hxE⟩, ?_, rfl⟩
        have heq : eE ⟨x, hxE⟩ = v := Subtype.ext hvx.symm
        rwa [heq]
    rw [himg, hmp.measure_preimage
      ((MeasurableEmbedding.subtype_coe hE_m).measurableSet_image.mpr hs).nullMeasurableSet]⟩
  have _ : IsAperiodic eE μE := ⟨by
    have hemp : {x : E | ∃ n, 1 ≤ n ∧ (eE : E → E)^[n] x = x} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨k, hk, hEq⟩
      exact haper x.1 k hk (by rw [← heE_iter k x]; exact congrArg Subtype.val hEq)
    rw [hemp, measure_empty]⟩
  let BE : Set E := (Subtype.val : E → X) ⁻¹' B
  have hBE_m : MeasurableSet BE := measurable_subtype_coe hB_m
  have hBE_exh : IsExhaustiveSet eE μE BE := by
    refine ⟨hBE_m, ?_⟩
    have hsub : Set.univ \ (⋃ n : ℕ, (eE : E → E)^[n + 1] ⁻¹' BE) ⊆
        (Subtype.val : E → X) ⁻¹'
          (E \ ⋃ b ∈ B, ⋃ k ∈ Finset.range (R b), {(e : X → X)^[k] b}) := by
      intro x hx
      refine ⟨x.2, fun hmem => hx.2 ?_⟩
      simp only [mem_iUnion, mem_singleton_iff, Finset.mem_range] at hmem
      rcases hmem with ⟨b, hb, k, hk, hkb⟩
      refine mem_iUnion.mpr ⟨R b - k - 1, ?_⟩
      change ((eE : E → E)^[R b - k - 1 + 1] x).1 ∈ B
      rw [heE_iter, Nat.sub_add_cancel (by omega), hkb, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (le_of_lt hk)]
      exact (hR_spec b hb).1
    refine measure_mono_null hsub ?_
    rw [comap_subtype_coe_apply hE_m]
    refine measure_mono_null (image_preimage_subset _ _) hB_cov
  have _ : MeasurableSpace.CountablySeparated E := MeasurableSpace.Subtype.countablySeparated
  -- Apply Kakutani induced equivalence theorem on `(E, μE, eE)` with base `BE`
  obtain ⟨B₀E, hB₀E_m, T, hB₀E_sub, _, hB₀E_diff, _, hT_mp, hT_aper, hT_spec⟩ :=
    exists_inducedMeasurableEquiv_of_exhaustive heE_mp hBE_m hBE_exh MeasurableSet.empty
      measure_empty
  have _ : IsAperiodic T (μE.comap (Subtype.val : B₀E → E)) := hT_aper
  let ν : Measure B₀E := μE.comap (Subtype.val : B₀E → E)
  have _ : IsFiniteMeasure ν := ⟨by
    rw [comap_subtype_coe_apply hB₀E_m]; exact measure_lt_top μE _⟩
  -- Verify `T u` equals `e^[R u.1.1] u.1.1`
  have hT_ret : ∀ u : B₀E, (firstReturnTime eE BE u.1).toNat = R u.1.1 := fun u => by
    have hspec := hT_spec u
    have huB : u.1.1 ∈ B := hB₀E_sub u.2
    have hret_mem : (eE : E → E)^[R u.1.1] u.1 ∈ BE := by
      change ((eE : E → E)^[R u.1.1] u.1).1 ∈ B
      rw [heE_iter]; exact (hR_spec u.1.1 huB).1
    have hT_mem : (eE : E → E)^[(firstReturnTime eE BE u.1).toNat] u.1 ∈ BE := by
      rw [← hspec.2.2.1]; exact hB₀E_sub (T u).2
    have hle1 : (firstReturnTime eE BE u.1).toNat ≤ R u.1.1 := by
      by_contra hgt
      push Not at hgt
      have := hspec.2.2.2 (R u.1.1) (hR_pos u.1.1 huB) hgt
      exact this hret_mem
    have hle2 : R u.1.1 ≤ (firstReturnTime eE BE u.1).toNat := by
      by_contra hgt
      push Not at hgt
      have hmem : e^[(firstReturnTime eE BE u.1).toNat] u.1.1 ∈ B := by
        rw [← heE_iter]; exact hT_mem
      exact (hR_spec u.1.1 huB).2 _ hspec.1 hgt hmem
    omega
  have hT_step : ∀ u : B₀E, (T u).1.1 = e^[R u.1.1] u.1.1 := fun u => by
    have h1 := (hT_spec u).2.2.1
    rw [hT_ret u] at h1
    rw [← heE_iter (R u.1.1) u.1]
    exact congrArg Subtype.val h1
  -- Build `(M, M + 1)` Alpern multitower on `(B₀E, ν, T)`
  let s2 : Finset (Fin 2) := Finset.univ
  have hs2 : s2.Nonempty := ⟨0, Finset.mem_univ 0⟩
  let h2 : Fin 2 → ℕ := fun i => if i = 0 then M else M + 1
  have hh2 : ∀ i ∈ s2, 1 ≤ h2 i := fun i _ => by
    dsimp only [h2]; split_ifs <;> omega
  have hgcd2 : s2.gcd h2 = 1 := by
    have hpair : s2 = {0, 1} := by decide
    rw [hpair, Finset.gcd_insert, Finset.gcd_singleton]
    have h0 : h2 0 = M := rfl
    have h1 : h2 1 = M + 1 := rfl
    rw [h0, h1]
    simp only [normalize_eq]
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right M)).gcd_eq_one
  let b2 : Fin 2 → ℝ := fun _ => 1 / 2
  have hb2_pos : ∀ i ∈ s2, 0 < b2 i := fun _ _ => by norm_num [b2]
  have hb2_sum : ∑ i ∈ s2, b2 i = 1 := by norm_num [s2, b2]
  have _ : MeasurableSpace.CountablySeparated B₀E := MeasurableSpace.Subtype.countablySeparated
  obtain ⟨B2, hB2_m, _, hB2_disj, hB2_cov, _⟩ :=
    exists_finset_alpern_tower hT_mp s2 hs2 h2 hh2 hgcd2 b2 hb2_pos hb2_sum
  have hcov_eq2 : (⋃ i ∈ s2, ⋃ k ∈ Finset.range (h2 i), (T : B₀E → B₀E)^[k] '' B2 i) =
      (⋃ k ∈ Finset.range M, (T : B₀E → B₀E)^[k] '' B2 0) ∪
      (⋃ k ∈ Finset.range (M + 1), (T : B₀E → B₀E)^[k] '' B2 1) := by
    have hpair : s2 = {0, 1} := by decide
    rw [hpair, Finset.set_biUnion_insert, Finset.set_biUnion_singleton]
    rfl
  rw [hcov_eq2] at hB2_cov
  -- Shift `(B2 0, B2 1)` via pigeonhole integral bound
  let R_sub : B₀E → ℕ := fun u => R u.1.1
  have hR_sub_m : Measurable R_sub :=
    hR_m.comp (measurable_subtype_coe.comp measurable_subtype_coe)
  let Bad_sub : Set B₀E := (fun u : B₀E => u.1.1) ⁻¹' Bad
  have hBad_sub_m : MeasurableSet Bad_sub :=
    (measurable_subtype_coe.comp measurable_subtype_coe) hBad_m
  obtain ⟨j, hC₀_m, hC₁_m, hdisj₀₀, hdisj₁₁, hdisj₀₁, hcov_sh, hbound_sh⟩ :=
    exists_shifted_alpern_tower_lintegral_bound T ν hT_mp R_sub hR_sub_m Bad_sub hBad_sub_m
      M hM N_cut (B2 0) (B2 1) (hB2_m 0) (hB2_m 1)
      (fun k₁ hk₁ k₂ hk₂ hne => hB2_disj 0 (Finset.mem_univ 0) 0 (Finset.mem_univ 0)
        k₁ hk₁ k₂ hk₂ (Or.inr hne))
      (fun k₁ hk₁ k₂ hk₂ hne => hB2_disj 1 (Finset.mem_univ 1) 1 (Finset.mem_univ 1)
        k₁ hk₁ k₂ hk₂ (Or.inr hne))
      (fun k₁ hk₁ k₂ hk₂ => hB2_disj 0 (Finset.mem_univ 0) 1 (Finset.mem_univ 1)
        k₁ hk₁ k₂ hk₂ (Or.inl (by decide)))
      hB2_cov
  let C₀ : Set B₀E := (T : B₀E → B₀E)^[j.1] '' B2 0
  let C₁ : Set B₀E := (T : B₀E → B₀E)^[j.1] '' B2 1
  let Ucov : Set B₀E :=
    (⋃ k ∈ Finset.range M, (T : B₀E → B₀E)^[k] '' C₀) ∪
    (⋃ k ∈ Finset.range (M + 1), (T : B₀E → B₀E)^[k] '' C₁)
  have hUcov_m : MeasurableSet Ucov :=
    (Finset.measurableSet_biUnion (Finset.range M) fun k _ =>
      measurableSet_iterate_image T k hC₀_m).union
    (Finset.measurableSet_biUnion (Finset.range (M + 1)) fun k _ =>
      measurableSet_iterate_image T k hC₁_m)
  let Nmiss : Set B₀E := orbitSaturation T (Set.univ \ Ucov)
  have hNmiss_m : MeasurableSet Nmiss :=
    measurableSet_orbitSaturation T (MeasurableSet.univ.diff hUcov_m)
  have hNmiss_zero : ν Nmiss = 0 := by
    dsimp only [Nmiss]
    rw [orbitSaturation_def]
    refine measure_union_null
      (measure_iUnion_null fun k => by
        have hdiff_m := (MeasurableSet.univ.diff hUcov_m).nullMeasurableSet (μ := ν)
        rw [iterate_image_eq_symm_preimage, ((hT_mp.symm T).iterate k).measure_preimage hdiff_m]
        exact hcov_sh)
      (measure_iUnion_null fun k => by
        rw [iterate_image_eq_symm_preimage, MeasurableEquiv.symm_symm,
          (hT_mp.iterate k).measure_preimage (MeasurableSet.univ.diff hUcov_m).nullMeasurableSet]
        exact hcov_sh)
  let C₀' : Set B₀E := C₀ \ Nmiss
  let C₁' : Set B₀E := C₁ \ Nmiss
  have hC₀'_m : MeasurableSet C₀' := hC₀_m.diff hNmiss_m
  have hC₁'_m : MeasurableSet C₁' := hC₁_m.diff hNmiss_m
  let Ugood : Set B₀E := Nmissᶜ
  have hUgood_m : MeasurableSet Ugood := hNmiss_m.compl
  have hUgood_fwd : MapsTo T Ugood Ugood := fun u hu hTmem => by
    have hpre : u ∈ T ⁻¹' Nmiss := hTmem
    rw [preimage_orbitSaturation] at hpre
    exact hu hpre
  have hUgood_bwd : MapsTo T.symm Ugood Ugood := fun u hu hTmem => by
    have himg : T (T.symm u) ∈ T '' Nmiss := ⟨T.symm u, hTmem, rfl⟩
    rw [T.apply_symm_apply, image_orbitSaturation] at himg
    exact hu himg
  have hUgood_eq : Ugood =
      (⋃ k ∈ Finset.range M, (T : B₀E → B₀E)^[k] '' C₀') ∪
      (⋃ k ∈ Finset.range (M + 1), (T : B₀E → B₀E)^[k] '' C₁') := by
    ext u
    constructor
    · intro hu
      have hu_cov : u ∈ Ucov := by
        by_contra hnot
        exact hu (subset_orbitSaturation T _ ⟨mem_univ u, hnot⟩)
      rcases hu_cov with h0 | h1
      · left
        simp only [mem_iUnion, mem_image, Finset.mem_range] at h0 ⊢
        rcases h0 with ⟨k, hk, c, hc, rfl⟩
        refine ⟨k, hk, c, ⟨hc, fun hcN => hu ?_⟩, rfl⟩
        exact mapsTo_iterate_of_mapsTo (fun x hx => by
          have : T x ∈ T '' Nmiss := ⟨x, hx, rfl⟩
          rwa [image_orbitSaturation] at this) k hcN
      · right
        simp only [mem_iUnion, mem_image, Finset.mem_range] at h1 ⊢
        rcases h1 with ⟨k, hk, c, hc, rfl⟩
        refine ⟨k, hk, c, ⟨hc, fun hcN => hu ?_⟩, rfl⟩
        exact mapsTo_iterate_of_mapsTo (fun x hx => by
          have : T x ∈ T '' Nmiss := ⟨x, hx, rfl⟩
          rwa [image_orbitSaturation] at this) k hcN
    · rintro (h0 | h1)
      · simp only [mem_iUnion, mem_image, Finset.mem_range] at h0
        rcases h0 with ⟨k, _, c, ⟨_, hcN⟩, rfl⟩
        exact mapsTo_iterate_of_mapsTo hUgood_fwd k hcN
      · simp only [mem_iUnion, mem_image, Finset.mem_range] at h1
        rcases h1 with ⟨k, _, c, ⟨_, hcN⟩, rfl⟩
        exact mapsTo_iterate_of_mapsTo hUgood_fwd k hcN
  -- Exact return of `T^[M]` on `C₀'` and `T^[M + 1]` on `C₁'` to `C₀' ∪ C₁'`
  have hT_ret_C₀ : ∀ c ∈ C₀', (T : B₀E → B₀E)^[M] c ∈ C₀' ∪ C₁' := by
    intro c hc
    have hmem : (T : B₀E → B₀E)^[M] c ∈ Ugood := mapsTo_iterate_of_mapsTo hUgood_fwd M hc.2
    rw [hUgood_eq] at hmem
    rcases hmem with h0 | h1
    · simp only [mem_iUnion, mem_image, Finset.mem_range] at h0
      rcases h0 with ⟨k, hk, d, hd, hEq⟩
      cases k with
      | zero => exact Or.inl (hEq ▸ hd)
      | succ k' =>
        exfalso
        have hprev : (T : B₀E → B₀E)^[M - 1] c = (T : B₀E → B₀E)^[k'] d := by
          apply T.injective
          rw [← Function.iterate_succ_apply' (T : B₀E → B₀E) (M - 1) c,
            ← Function.iterate_succ_apply' (T : B₀E → B₀E) k' d,
            Nat.succ_eq_add_one, Nat.sub_add_cancel hM]
          exact hEq.symm
        exact Set.disjoint_left.mp (hdisj₀₀ (M - 1) (by omega) k' (by omega) (by omega))
          ⟨c, hc.1, rfl⟩ ⟨d, hd.1, hprev.symm⟩
    · simp only [mem_iUnion, mem_image, Finset.mem_range] at h1
      rcases h1 with ⟨k, hk, d, hd, hEq⟩
      cases k with
      | zero => exact Or.inr (hEq ▸ hd)
      | succ k' =>
        exfalso
        have hprev : (T : B₀E → B₀E)^[M - 1] c = (T : B₀E → B₀E)^[k'] d := by
          apply T.injective
          rw [← Function.iterate_succ_apply' (T : B₀E → B₀E) (M - 1) c,
            ← Function.iterate_succ_apply' (T : B₀E → B₀E) k' d,
            Nat.succ_eq_add_one, Nat.sub_add_cancel hM]
          exact hEq.symm
        exact Set.disjoint_left.mp (hdisj₀₁ (M - 1) (by omega) k' (by omega))
          ⟨c, hc.1, rfl⟩ ⟨d, hd.1, hprev.symm⟩
  have hT_ret_C₁ : ∀ c ∈ C₁', (T : B₀E → B₀E)^[M + 1] c ∈ C₀' ∪ C₁' := by
    intro c hc
    have hmem : (T : B₀E → B₀E)^[M + 1] c ∈ Ugood :=
      mapsTo_iterate_of_mapsTo hUgood_fwd (M + 1) hc.2
    rw [hUgood_eq] at hmem
    rcases hmem with h0 | h1
    · simp only [mem_iUnion, mem_image, Finset.mem_range] at h0
      rcases h0 with ⟨k, hk, d, hd, hEq⟩
      cases k with
      | zero => exact Or.inl (hEq ▸ hd)
      | succ k' =>
        exfalso
        have hprev : (T : B₀E → B₀E)^[M] c = (T : B₀E → B₀E)^[k'] d := by
          apply T.injective
          rw [← Function.iterate_succ_apply' (T : B₀E → B₀E) M c,
            ← Function.iterate_succ_apply' (T : B₀E → B₀E) k' d]
          exact hEq.symm
        exact Set.disjoint_left.mp (hdisj₀₁ k' (by omega) M (by omega))
          ⟨d, hd.1, rfl⟩ ⟨c, hc.1, hprev⟩
    · simp only [mem_iUnion, mem_image, Finset.mem_range] at h1
      rcases h1 with ⟨k, hk, d, hd, hEq⟩
      cases k with
      | zero => exact Or.inr (hEq ▸ hd)
      | succ k' =>
        exfalso
        have hprev : (T : B₀E → B₀E)^[M] c = (T : B₀E → B₀E)^[k'] d := by
          apply T.injective
          rw [← Function.iterate_succ_apply' (T : B₀E → B₀E) M c,
            ← Function.iterate_succ_apply' (T : B₀E → B₀E) k' d]
          exact hEq.symm
        exact Set.disjoint_left.mp (hdisj₁₁ M (by omega) k' (by omega) (by omega))
          ⟨c, hc.1, rfl⟩ ⟨d, hd.1, hprev.symm⟩
  -- Pull back to `X`
  have hT_iter_retSum : ∀ (m : ℕ) (u : B₀E),
      e^[retSum e R m u.1.1] u.1.1 = ((T : B₀E → B₀E)^[m] u).1.1 := fun m => by
    induction m with
    | zero => intro u; simp [retSum_zero]
    | succ m ih =>
      intro u
      rw [retSum_succ, add_comm, Function.iterate_add_apply, ← hT_step u, ih (T u),
        ← Function.iterate_succ_apply]
  have hT_retSum_eq_sum : ∀ (m : ℕ) (u : B₀E),
      retSum e R m u.1.1 = ∑ i ∈ Finset.range m, R_sub ((T : B₀E → B₀E)^[i] u) := fun m => by
    induction m with
    | zero => intro u; simp [retSum_zero]
    | succ m ih =>
      intro u
      rw [retSum_succ, ← hT_step u, ih (T u), Finset.sum_range_succ']
      simp only [R_sub, Function.iterate_zero_apply, Function.iterate_succ_apply, add_comm]
  have hretSum_pos : ∀ (m : ℕ) (b : X), 1 ≤ m → b ∈ B → 0 < retSum e R m b := by
    intro m b hm hb
    cases m with
    | zero => omega
    | succ m' => rw [retSum_succ]; have := hR_pos b hb; omega
  let ι : B₀E → X := fun u => u.1.1
  have hι_emb : MeasurableEmbedding ι :=
    (MeasurableEmbedding.subtype_coe hE_m).comp (MeasurableEmbedding.subtype_coe hB₀E_m)
  let B0_X : Set X := ι '' C₀'
  let B1_X : Set X := ι '' C₁'
  let B_new : Set X := B0_X ∪ B1_X
  let Ugood_X : Set X := ι '' Ugood
  have hB0_m : MeasurableSet B0_X := hι_emb.measurableSet_image.mpr hC₀'_m
  have hB1_m : MeasurableSet B1_X := hι_emb.measurableSet_image.mpr hC₁'_m
  have hB_new_m : MeasurableSet B_new := hB0_m.union hB1_m
  have hUgood_X_m : MeasurableSet Ugood_X := hι_emb.measurableSet_image.mpr hUgood_m
  have hB0_B1_disj : Disjoint B0_X B1_X := by
    refine Set.disjoint_image_of_injective hι_emb.injective ?_
    have h00 : Disjoint C₀ C₁ := by
      simpa only [Function.iterate_zero, Set.image_id] using hdisj₀₁ 0 (by omega) 0 (by omega)
    exact h00.mono Set.sdiff_subset Set.sdiff_subset
  let hStep : X → ℕ := fun x => if x ∈ B0_X then M else M + 1
  have hhStep_m : Measurable hStep := Measurable.ite hB0_m measurable_const measurable_const
  let ret_new : X → ℕ := fun x => retSum e R (hStep x) x
  have hret_new_m : Measurable ret_new := by
    have heq : ret_new = fun x => if x ∈ B0_X then retSum e R M x else retSum e R (M + 1) x := by
      funext x; dsimp only [ret_new, hStep]; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite hB0_m (measurable_retSum e hR_m M) (measurable_retSum e hR_m (M + 1))
  have hB_new_sub_B : B_new ⊆ B := by
    rintro x (⟨u, _, rfl⟩ | ⟨u, _, rfl⟩) <;> exact hB₀E_sub u.2
  have hUgood_sub_B : Ugood_X ⊆ B := by rintro _ ⟨u, _, rfl⟩; exact hB₀E_sub u.2
  -- First-return specification of `B_new` with `ret_new`
  have hret_new_spec : ∀ b ∈ B_new,
      e^[ret_new b] b ∈ B_new ∧ ∀ k, 0 < k → k < ret_new b → e^[k] b ∉ B_new := by
    intro b hb
    have hstep_b : ∀ (u : B₀E) (m : ℕ),
        (m = M ∧ u ∈ C₀' ∨ m = M + 1 ∧ u ∈ C₁') →
        e^[retSum e R m u.1.1] u.1.1 ∈ B_new ∧
        ∀ k, 0 < k → k < retSum e R m u.1.1 → e^[k] u.1.1 ∉ B_new := by
      intro u m hm
      constructor
      · rw [hT_iter_retSum m u]
        rcases hm with ⟨rfl, hu0⟩ | ⟨rfl, hu1⟩
        · rcases hT_ret_C₀ u hu0 with h0 | h1
          · exact Or.inl ⟨_, h0, rfl⟩
          · exact Or.inr ⟨_, h1, rfl⟩
        · rcases hT_ret_C₁ u hu1 with h0 | h1
          · exact Or.inl ⟨_, h0, rfl⟩
          · exact Or.inr ⟨_, h1, rfl⟩
      · intro k hk0 hklt hmemB
        have hex_i : ∃ i < m, retSum e R i u.1.1 ≤ k ∧ k < retSum e R (i + 1) u.1.1 := by
          have hall : ∀ n ≤ m, k < retSum e R n u.1.1 →
              ∃ i < n, retSum e R i u.1.1 ≤ k ∧ k < retSum e R (i + 1) u.1.1 := fun n => by
            induction n with
            | zero => intro _ h; simp [retSum_zero] at h
            | succ n ih =>
              intro hn hlt
              by_cases hle : retSum e R n u.1.1 ≤ k
              · exact ⟨n, Nat.lt_succ_self n, hle, hlt⟩
              · push Not at hle
                rcases ih (by omega) hle with ⟨i, hi, h1, h2⟩
                exact ⟨i, by omega, h1, h2⟩
          exact hall m le_rfl hklt
        rcases hex_i with ⟨i, hi, hle_i, hlt_i⟩
        have hsum_succ : retSum e R (i + 1) u.1.1 =
            retSum e R i u.1.1 + R ((T : B₀E → B₀E)^[i] u).1.1 := by
          rw [retSum_add, retSum_succ, retSum_zero, add_zero, hT_iter_retSum i u]
        let r : ℕ := k - retSum e R i u.1.1
        have hr_lt : r < R ((T : B₀E → B₀E)^[i] u).1.1 := by omega
        have heq_k : e^[k] u.1.1 = e^[r] ((T : B₀E → B₀E)^[i] u).1.1 := by
          rw [← hT_iter_retSum i u, ← Function.iterate_add_apply, Nat.sub_add_cancel hle_i]
        have hTi_B : ((T : B₀E → B₀E)^[i] u).1.1 ∈ B := hB₀E_sub ((T : B₀E → B₀E)^[i] u).2
        have hr0 : r = 0 := by
          by_contra hrne
          exact (hR_spec _ hTi_B).2 r (by omega) hr_lt (heq_k ▸ hB_new_sub_B hmemB)
        have hi0 : 0 < i := by
          by_contra hi_not
          have hi_z : i = 0 := by omega
          subst hi_z
          dsimp only [r] at hr0
          simp only [retSum_zero, Nat.sub_zero] at hr0
          omega
        have hTi_eq : e^[k] u.1.1 = ((T : B₀E → B₀E)^[i] u).1.1 := by
          rw [heq_k, hr0]; rfl
        rw [hTi_eq] at hmemB
        rcases hmemB with ⟨v, hv, hvu⟩ | ⟨v, hv, hvu⟩
        · have hv_eq : (T : B₀E → B₀E)^[i] u = v := hι_emb.injective hvu.symm
          rcases hm with ⟨rfl, hu0⟩ | ⟨rfl, hu1⟩
          · exact Set.disjoint_left.mp (hdisj₀₀ i hi 0 (by omega) (by omega))
              ⟨u, hu0.1, rfl⟩ ⟨v, hv.1, hv_eq.symm⟩
          · exact Set.disjoint_left.mp (hdisj₀₁ 0 (by omega) i hi)
              ⟨v, hv.1, rfl⟩ ⟨u, hu1.1, hv_eq⟩
        · have hv_eq : (T : B₀E → B₀E)^[i] u = v := hι_emb.injective hvu.symm
          rcases hm with ⟨rfl, hu0⟩ | ⟨rfl, hu1⟩
          · exact Set.disjoint_left.mp (hdisj₀₁ i hi 0 (by omega))
              ⟨u, hu0.1, rfl⟩ ⟨v, hv.1, hv_eq.symm⟩
          · exact Set.disjoint_left.mp (hdisj₁₁ i hi 0 (by omega) (by omega))
              ⟨u, hu1.1, rfl⟩ ⟨v, hv.1, hv_eq.symm⟩
    rcases hb with ⟨u, hu0, rfl⟩ | ⟨u, hu1, rfl⟩
    · have hmem0 : ι u ∈ B0_X := ⟨u, hu0, rfl⟩
      have hret_eq : ret_new (ι u) = retSum e R M u.1.1 := by
        simp only [ret_new, hStep, hmem0, ↓reduceIte, ι]
      rw [hret_eq]; exact hstep_b u M (Or.inl ⟨rfl, hu0⟩)
    · have hn0 : ι u ∉ B0_X := Set.disjoint_right.mp hB0_B1_disj ⟨u, hu1, rfl⟩
      have hret_eq : ret_new (ι u) = retSum e R (M + 1) u.1.1 := by
        simp only [ret_new, hStep, hn0, ↓reduceIte, ι]
      rw [hret_eq]; exact hstep_b u (M + 1) (Or.inr ⟨rfl, hu1⟩)
  -- Define `E_new` as the union of `B_new`-columns, which equals the union of `Ugood_X`-columns!
  let E_new : Set X := ⋃ b ∈ B_new, ⋃ k ∈ Finset.range (ret_new b), {(e : X → X)^[k] b}
  have hE_new_eq_Ugood : E_new =
      ⋃ u ∈ Ugood_X, ⋃ k ∈ Finset.range (R u), {(e : X → X)^[k] u} := by
    ext x
    simp only [E_new, mem_iUnion, mem_singleton_iff, Finset.mem_range]
    constructor
    · rintro ⟨b, hb, k, hk, rfl⟩
      have haux : ∀ (u : B₀E) (m : ℕ), u ∈ Ugood → k < retSum e R m u.1.1 →
          ∃ v ∈ Ugood_X, ∃ j < R v, e^[k] u.1.1 = e^[j] v := by
        intro u m hu hkm
        have hex_i : ∃ i < m, retSum e R i u.1.1 ≤ k ∧ k < retSum e R (i + 1) u.1.1 := by
          have hall : ∀ n ≤ m, k < retSum e R n u.1.1 →
              ∃ i < n, retSum e R i u.1.1 ≤ k ∧ k < retSum e R (i + 1) u.1.1 := fun n => by
            induction n with
            | zero => intro _ h; simp [retSum_zero] at h
            | succ n ih =>
              intro hn hlt
              by_cases hle : retSum e R n u.1.1 ≤ k
              · exact ⟨n, Nat.lt_succ_self n, hle, hlt⟩
              · push Not at hle
                rcases ih (by omega) hle with ⟨i, hi, h1, h2⟩
                exact ⟨i, by omega, h1, h2⟩
          exact hall m le_rfl hkm
        rcases hex_i with ⟨i, _, hle_i, hlt_i⟩
        have hsum_succ : retSum e R (i + 1) u.1.1 =
            retSum e R i u.1.1 + R ((T : B₀E → B₀E)^[i] u).1.1 := by
          rw [retSum_add, retSum_succ, retSum_zero, add_zero, hT_iter_retSum i u]
        refine ⟨((T : B₀E → B₀E)^[i] u).1.1,
          ⟨(T : B₀E → B₀E)^[i] u, mapsTo_iterate_of_mapsTo hUgood_fwd i hu, rfl⟩,
          k - retSum e R i u.1.1, by omega, ?_⟩
        rw [← hT_iter_retSum i u, ← Function.iterate_add_apply, Nat.sub_add_cancel hle_i]
      rcases hb with ⟨u, hu0, rfl⟩ | ⟨u, hu1, rfl⟩
      · have hmem0 : ι u ∈ B0_X := ⟨u, hu0, rfl⟩
        have hret_u : ret_new (ι u) = retSum e R M u.1.1 := by
          simp only [ret_new, hStep, hmem0, ↓reduceIte, ι]
        rw [hret_u] at hk
        rcases haux u M hu0.2 hk with ⟨v, hv, j, hj, heq⟩
        exact ⟨v, hv, j, hj, heq⟩
      · have hn0 : ι u ∉ B0_X := Set.disjoint_right.mp hB0_B1_disj ⟨u, hu1, rfl⟩
        have hret_u : ret_new (ι u) = retSum e R (M + 1) u.1.1 := by
          simp only [ret_new, hStep, hn0, ↓reduceIte, ι]
        rw [hret_u] at hk
        rcases haux u (M + 1) hu1.2 hk with ⟨v, hv, j, hj, heq⟩
        exact ⟨v, hv, j, hj, heq⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, j, hj, rfl⟩
      rw [hUgood_eq] at hu
      rcases hu with h0 | h1
      · simp only [mem_iUnion, mem_image, Finset.mem_range] at h0
        rcases h0 with ⟨i, hi, c, hc, rfl⟩
        have hmem0 : ι c ∈ B0_X := ⟨c, hc, rfl⟩
        have hret_c : ret_new (ι c) = retSum e R M c.1.1 := by
          simp only [ret_new, hStep, hmem0, ↓reduceIte, ι]
        refine ⟨ι c, Or.inl hmem0, retSum e R i c.1.1 + j, ?_, ?_⟩
        · rw [hret_c]
          have h1 : retSum e R (i + 1) c.1.1 =
              retSum e R i c.1.1 + R ((T : B₀E → B₀E)^[i] c).1.1 := by
            rw [retSum_add, retSum_succ, retSum_zero, add_zero, hT_iter_retSum i c]
          have h2 : retSum e R (i + 1) c.1.1 ≤ retSum e R M c.1.1 := by
            have hM_eq : M = (i + 1) + (M - (i + 1)) := by omega
            conv_rhs => rw [hM_eq, retSum_add]
            exact Nat.le_add_right _ _
          dsimp only [ι] at hj
          omega
        · rw [add_comm, Function.iterate_add_apply, hT_iter_retSum i c]
      · simp only [mem_iUnion, mem_image, Finset.mem_range] at h1
        rcases h1 with ⟨i, hi, c, hc, rfl⟩
        have hn0 : ι c ∉ B0_X := Set.disjoint_right.mp hB0_B1_disj ⟨c, hc, rfl⟩
        have hret_c : ret_new (ι c) = retSum e R (M + 1) c.1.1 := by
          simp only [ret_new, hStep, hn0, ↓reduceIte, ι]
        refine ⟨ι c, Or.inr ⟨c, hc, rfl⟩, retSum e R i c.1.1 + j, ?_, ?_⟩
        · rw [hret_c]
          have h1 : retSum e R (i + 1) c.1.1 =
              retSum e R i c.1.1 + R ((T : B₀E → B₀E)^[i] c).1.1 := by
            rw [retSum_add, retSum_succ, retSum_zero, add_zero, hT_iter_retSum i c]
          have h2 : retSum e R (i + 1) c.1.1 ≤ retSum e R (M + 1) c.1.1 := by
            have hM_eq : M + 1 = (i + 1) + (M + 1 - (i + 1)) := by omega
            conv_rhs => rw [hM_eq, retSum_add]
            exact Nat.le_add_right _ _
          dsimp only [ι] at hj
          omega
        · rw [add_comm, Function.iterate_add_apply, hT_iter_retSum i c]
  have hE_new_sub : E_new ⊆ E := by
    intro x hx
    simp only [E_new, mem_iUnion, mem_singleton_iff, Finset.mem_range] at hx
    rcases hx with ⟨b, hb, k, _, rfl⟩
    exact mapsTo_iterate_of_mapsTo hE_fwd k (hB_sub (hB_new_sub_B hb))
  have hE_new_m : MeasurableSet E_new :=
    (measure_columns_eq_lintegral e μ hmp hB_new_m (Subset.refl _) hret_new_m hret_new_spec).1
  have hE_new_fwd : MapsTo e E_new E_new := by
    intro x hx
    simp only [E_new, mem_iUnion, mem_singleton_iff, Finset.mem_range] at hx ⊢
    rcases hx with ⟨b, hb, k, hk, rfl⟩
    by_cases hlt : k + 1 < ret_new b
    · exact ⟨b, hb, k + 1, hlt, (Function.iterate_succ_apply' e k b).symm⟩
    · have heq : k + 1 = ret_new b := by omega
      have hret_pos : 0 < ret_new (e^[ret_new b] b) :=
        hretSum_pos (hStep (e^[ret_new b] b)) (e^[ret_new b] b)
          (by dsimp only [hStep]; split_ifs <;> omega) (hB_new_sub_B (hret_new_spec b hb).1)
      refine ⟨e^[ret_new b] b, (hret_new_spec b hb).1, 0, hret_pos, ?_⟩
      rw [Function.iterate_zero_apply, ← heq, Function.iterate_succ_apply']
  have hE_new_bwd : MapsTo e.symm E_new E_new := by
    intro x hx
    rw [hE_new_eq_Ugood] at hx ⊢
    simp only [mem_iUnion, mem_singleton_iff, Finset.mem_range] at hx ⊢
    rcases hx with ⟨_, ⟨u, hu, rfl⟩, k, hk, rfl⟩
    cases k with
    | zero =>
      let v : B₀E := T.symm u
      have hv_good : v ∈ Ugood := hUgood_bwd hu
      have hv_pos : 1 ≤ R v.1.1 := hR_pos v.1.1 (hB₀E_sub v.2)
      refine ⟨v.1.1, ⟨v, hv_good, rfl⟩, R v.1.1 - 1, by omega, ?_⟩
      apply e.injective
      rw [e.apply_symm_apply, ← Function.iterate_succ_apply' e (R v.1.1 - 1) v.1.1,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hv_pos, ← hT_step v]
      simp [v, ι]
    | succ k' =>
      refine ⟨u.1.1, ⟨u, hu, rfl⟩, k', Nat.lt_of_succ_lt hk, ?_⟩
      rw [Function.iterate_succ_apply', e.symm_apply_apply]
  have hE_diff_zero : μ (E \ E_new) = 0 := by
    let B_drop : Set X := B \ Ugood_X
    have hB_drop_m : MeasurableSet B_drop := hB_m.diff hUgood_X_m
    have hB_drop_zero : μ B_drop = 0 := by
      have hsub1 : B_drop ⊆
          ((Subtype.val : E → X) '' (BE \ B₀E)) ∪ (ι '' Nmiss) := by
        intro x ⟨hxB, hxNot⟩
        by_cases h0 : (⟨x, hB_sub hxB⟩ : E) ∈ B₀E
        · right
          refine ⟨⟨⟨x, hB_sub hxB⟩, h0⟩, ?_, rfl⟩
          by_contra hnot
          exact hxNot ⟨⟨⟨x, hB_sub hxB⟩, h0⟩, hnot, rfl⟩
        · left
          exact ⟨⟨x, hB_sub hxB⟩, ⟨hxB, h0⟩, rfl⟩
      refine measure_mono_null hsub1 (measure_union_null ?_ ?_)
      · rw [← comap_subtype_coe_apply hE_m]; exact hB₀E_diff
      · have hι_meas : μ (ι '' Nmiss) = ν Nmiss := by
          rw [comap_subtype_coe_apply hB₀E_m, comap_subtype_coe_apply hE_m, ← Set.image_comp]
          rfl
        rw [hι_meas]; exact hNmiss_zero
    have hsub_E : E \ E_new ⊆
        (E \ ⋃ b ∈ B, ⋃ k ∈ Finset.range (R b), {(e : X → X)^[k] b}) ∪
        (⋃ b ∈ B_drop, ⋃ k ∈ Finset.range (R b), {(e : X → X)^[k] b}) := by
      intro x ⟨hxE, hxNot⟩
      by_cases hcovB : x ∈ ⋃ b ∈ B, ⋃ k ∈ Finset.range (R b), {(e : X → X)^[k] b}
      · right
        simp only [mem_iUnion, mem_singleton_iff, Finset.mem_range] at hcovB ⊢
        rcases hcovB with ⟨b, hb, k, hk, rfl⟩
        refine ⟨b, ⟨hb, fun hbU => hxNot ?_⟩, k, hk, rfl⟩
        rw [hE_new_eq_Ugood]
        exact mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hbU, mem_iUnion.mpr ⟨k,
          mem_iUnion.mpr ⟨Finset.mem_range.mpr hk, rfl⟩⟩⟩⟩
      · left; exact ⟨hxE, hcovB⟩
    refine measure_mono_null hsub_E (measure_union_null hB_cov ?_)
    rw [(measure_columns_eq_lintegral e μ hmp hB_drop_m Set.sdiff_subset hR_m hR_spec).2]
    have hrest0 : μ.restrict B_drop = 0 := Measure.restrict_eq_zero.mpr hB_drop_zero
    rw [hrest0, lintegral_zero_measure]
  have hE_new_pos : 0 < μ E_new := by
    have h1 : μ E ≤ μ E_new + μ (E \ E_new) := by
      calc μ E ≤ μ (E_new ∪ (E \ E_new)) := measure_mono (fun x hx => by
            by_cases h : x ∈ E_new
            · exact Or.inl h
            · exact Or.inr ⟨hx, h⟩)
        _ ≤ μ E_new + μ (E \ E_new) := measure_union_le _ _
    rw [hE_diff_zero, add_zero] at h1
    exact lt_of_lt_of_le hE_pos h1
  have hB_new_sub_E_new : B_new ⊆ B ∩ E_new := fun b hb => by
    refine ⟨hB_new_sub_B hb, ?_⟩
    have hret_pos : 0 < ret_new b :=
      hretSum_pos (hStep b) b (by dsimp only [hStep]; split_ifs <;> omega) (hB_new_sub_B hb)
    exact mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hb, mem_iUnion.mpr ⟨0,
      mem_iUnion.mpr ⟨Finset.mem_range.mpr hret_pos, rfl⟩⟩⟩⟩
  have hB_new_pos : 0 < μ B_new := by
    by_contra hnot
    have h0 : μ B_new = 0 := le_antisymm (not_lt.mp hnot) bot_le
    have hE0 : μ E_new = 0 := by
      rw [(measure_columns_eq_lintegral e μ hmp hB_new_m (Subset.refl _) hret_new_m
        hret_new_spec).2, Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
    exact hE_new_pos.ne' hE0
  -- Transfer the pigeonhole integral bound from `(B₀E, ν)` to `(X, μ)`
  have hμ_ι_eq : ∀ s : Set B₀E, μ (ι '' s) = ν s := fun s => by
    rw [comap_subtype_coe_apply hB₀E_m, comap_subtype_coe_apply hE_m, ← Set.image_comp]; rfl
  have hν_map_eq : ν.map ι = μ.restrict (ι '' Set.univ) := by
    ext s hs
    rw [Measure.map_apply hι_emb.measurable hs, Measure.restrict_apply hs, ← hμ_ι_eq]
    congr 1
    ext x
    simp only [mem_image, mem_preimage, mem_inter_iff, mem_univ, true_and]
    exact ⟨fun ⟨u, hu, hux⟩ => ⟨hux ▸ hu, u, hux⟩, fun ⟨hx, u, hux⟩ => ⟨u, hux.symm ▸ hx, hux⟩⟩
  have hlint_transfer : ∀ (s : Set B₀E) (g : X → ℝ≥0∞), MeasurableSet s → Measurable g →
      ∫⁻ b in ι '' s, g b ∂μ = ∫⁻ u in s, g (ι u) ∂ν := fun s g hs hg => by
    have hs_img : MeasurableSet (ι '' s) := hι_emb.measurableSet_image.mpr hs
    rw [← lintegral_indicator hs_img, ← lintegral_indicator hs]
    have hmap : ∫⁻ u, s.indicator (fun u => g (ι u)) u ∂ν =
        ∫⁻ x, (ι '' s).indicator g x ∂(ν.map ι) := by
      rw [lintegral_map (hg.indicator hs_img) hι_emb.measurable]
      congr 1; funext u
      by_cases hu : u ∈ s
      · simp [hu, Set.mem_image_of_mem ι hu]
      · have hnot : ι u ∉ ι '' s := fun ⟨v, hv, hvu⟩ => hu (hι_emb.injective hvu ▸ hv)
        simp [hu, hnot]
    rw [hmap, hν_map_eq,
      ← lintegral_indicator (hι_emb.measurableSet_image.mpr MeasurableSet.univ)]
    congr 1; funext x
    by_cases hx : x ∈ ι '' s
    · rcases hx with ⟨u, hu, rfl⟩
      have h1 : ι u ∈ ι '' s := ⟨u, hu, rfl⟩
      have h2 : ι u ∈ ι '' Set.univ := ⟨u, mem_univ u, rfl⟩
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · simp only [Set.indicator_of_notMem hx]
      by_cases h2 : x ∈ ι '' Set.univ
      · simp only [Set.indicator_of_mem h2, Set.indicator_of_notMem hx]
      · simp only [Set.indicator_of_notMem h2]
  have hcast_m : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_from_top
  have hpigeon : (M : ℝ≥0∞) * ∫⁻ b in B_new ∩ Bad, (ret_new b : ℝ≥0∞) ∂μ ≤
      ((M + 1 : ℕ) : ℝ≥0∞) * ((N_cut : ℝ≥0∞) * μ (B ∩ Bad) +
        ∫⁻ u in B ∩ {u : X | N_cut < R u}, (R u : ℝ≥0∞) ∂μ) := by
    have hB_new_Bad : B_new ∩ Bad = ι '' ((C₀' ∪ C₁') ∩ Bad_sub) := by
      ext x
      simp only [B_new, B0_X, B1_X, Bad_sub, mem_inter_iff, mem_union, mem_image, mem_preimage]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩, hxB⟩
        · exact ⟨u, ⟨Or.inl hu, hxB⟩, rfl⟩
        · exact ⟨u, ⟨Or.inr hu, hxB⟩, rfl⟩
      · rintro ⟨u, ⟨hu0 | hu1, hxB⟩, rfl⟩
        · exact ⟨Or.inl ⟨u, hu0, rfl⟩, hxB⟩
        · exact ⟨Or.inr ⟨u, hu1, rfl⟩, hxB⟩
    have htr := hlint_transfer ((C₀' ∪ C₁') ∩ Bad_sub) (fun x => (ret_new x : ℝ≥0∞))
      ((hC₀'_m.union hC₁'_m).inter hBad_sub_m) (hcast_m.comp hret_new_m)
    rw [hB_new_Bad, htr]
    have hle_lhs : ∫⁻ u in (C₀' ∪ C₁') ∩ Bad_sub, (ret_new (ι u) : ℝ≥0∞) ∂ν ≤
        ∫⁻ u in (C₀ ∪ C₁) ∩ Bad_sub,
          ∑ i ∈ Finset.range (M + 1), (R_sub ((T : B₀E → B₀E)^[i] u) : ℝ≥0∞) ∂ν := by
      refine le_trans (setLIntegral_mono' ((hC₀'_m.union hC₁'_m).inter hBad_sub_m) fun u _ => ?_)
        (lintegral_mono_set (Set.inter_subset_inter_left _
          (Set.union_subset_union Set.sdiff_subset Set.sdiff_subset)))
      have hsteps_le : hStep (ι u) ≤ M + 1 := by dsimp only [hStep]; split_ifs <;> omega
      have hret_sum : ret_new (ι u) = ∑ i ∈ Finset.range (hStep (ι u)), R_sub (T^[i] u) :=
        hT_retSum_eq_sum (hStep (ι u)) u
      rw [hret_sum, Nat.cast_sum]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hsteps_le)
    have hle_rhs1 : ν Bad_sub ≤ μ (B ∩ Bad) := by
      rw [← hμ_ι_eq]
      exact measure_mono (by rintro x ⟨u, hu, rfl⟩; exact ⟨hB₀E_sub u.2, hu⟩)
    have hle_rhs2 : ∫⁻ u in {u : B₀E | N_cut < R_sub u}, (R_sub u : ℝ≥0∞) ∂ν ≤
        ∫⁻ x in B ∩ {x : X | N_cut < R x}, (R x : ℝ≥0∞) ∂μ := by
      have hm_gt : MeasurableSet {u : B₀E | N_cut < R_sub u} := hR_sub_m measurableSet_Ioi
      have htr2 := hlint_transfer {u : B₀E | N_cut < R_sub u} (fun x => (R x : ℝ≥0∞)) hm_gt
        (hcast_m.comp hR_m)
      rw [← htr2]
      refine lintegral_mono_set (by rintro x ⟨u, hu, rfl⟩; exact ⟨hB₀E_sub u.2, hu⟩)
    calc (M : ℝ≥0∞) * ∫⁻ u in (C₀' ∪ C₁') ∩ Bad_sub, (ret_new (ι u) : ℝ≥0∞) ∂ν
        ≤ (M : ℝ≥0∞) * ∫⁻ u in (C₀ ∪ C₁) ∩ Bad_sub,
            ∑ i ∈ Finset.range (M + 1), (R_sub ((T : B₀E → B₀E)^[i] u) : ℝ≥0∞) ∂ν := by
          gcongr
      _ ≤ ((M + 1 : ℕ) : ℝ≥0∞) * ((N_cut : ℝ≥0∞) * ν Bad_sub +
            ∫⁻ u in {u : B₀E | N_cut < R_sub u}, (R_sub u : ℝ≥0∞) ∂ν) := hbound_sh
      _ ≤ ((M + 1 : ℕ) : ℝ≥0∞) * ((N_cut : ℝ≥0∞) * μ (B ∩ Bad) +
            ∫⁻ x in B ∩ {x : X | N_cut < R x}, (R x : ℝ≥0∞) ∂μ) := by
          gcongr
  refine ⟨E_new, B_new, hStep, ret_new, hE_new_sub, hE_new_m, hE_new_fwd, hE_new_bwd,
    hE_diff_zero, hE_new_pos, hB_new_sub_E_new, hB_new_m, hB_new_pos, hhStep_m, hret_new_m,
    ?_, hret_new_spec, ?_, hpigeon⟩
  · intro b hb
    refine ⟨?_, rfl⟩
    dsimp only [hStep]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro x hx
    simp only [E_new, mem_iUnion, mem_singleton_iff, Finset.mem_range] at hx
    rcases hx with ⟨b, hb, k, hk, rfl⟩
    exact ⟨b, hb, k, hk, rfl⟩

end AlpernLift

/-! ### 4. High-Base Initial Stage -/

section HighBaseZero

variable {X : Type*} [MeasurableSpace X]

/-- **High-Base Initial Tower Stage**: for any purely aperiodic invertible measure-preserving
transformation `(X, μ, e)` on a countably separated probability space and any prescribed minimum
height `hMin₀ ≥ 1`, there exists a `0`-level `HTowerStage e μ 0` with `hMin₀ ≤ S₀.hMin` and
constant coding `part = fun _ _ => false`. -/
theorem exists_hStageZero_minHeight [MeasurableSpace.CountablySeparated X]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    (haper : ∀ x : X, ∀ k : ℕ, 1 ≤ k → e^[k] x ≠ x)
    (hMin₀ : ℕ) (hhMin₀ : 1 ≤ hMin₀) :
    ∃ S₀ : HTowerStage e μ 0, hMin₀ ≤ S₀.hMin := by
  classical
  obtain ⟨E_new, B_new, hStep, ret_new, _, hE_m, hE_fwd, hE_bwd, hE_diff, hE_pos,
      hB_sub, hB_m, hB_pos, _, hret_m, hhStep, hret_spec, hE_cov, _⟩ :=
    exists_alpern_lifted_cell_of_induced e μ hmp haper
      MeasurableSet.univ (mapsTo_univ _ _) (mapsTo_univ _ _) (by simp)
      MeasurableSet.univ (Subset.refl _) measurable_const (fun _ _ => le_rfl)
      (fun _ _ => ⟨mem_univ _, fun k hk1 hk2 => by omega⟩)
      (by
        have huniv : (⋃ b ∈ (Set.univ : Set X), ⋃ k ∈ Finset.range 1, {(e : X → X)^[k] b}) =
            Set.univ := by
          ext x
          simp only [mem_iUnion, mem_univ, Finset.mem_range, mem_singleton_iff, iff_true]
          exact ⟨x, ⟨trivial, 0, Nat.zero_lt_one, rfl⟩⟩
        rw [huniv, Set.sdiff_self, measure_empty])
      hMin₀ hhMin₀ ∅ MeasurableSet.empty 1
  have hret_sum_one : ∀ m : ℕ, ∀ x : X, retSum e (fun _ => 1) m x = m := fun m => by
    induction m with
    | zero => intro _; exact retSum_zero e _ _
    | succ m ih => intro x; rw [retSum_succ, ih]; omega
  let part₀ : X → (Fin 1 → Bool) := fun _ _ => false
  let target₀ : ∀ L : ℕ, (Fin L → (Fin 1 → Bool)) → ℝ := fun L w =>
    if w = (fun _ _ => false) then 1 else 0
  let C_cell : HTowerCell e μ 0 :=
    { cell := E_new
      measurableSet_cell := hE_m
      mapsTo_cell := hE_fwd
      mapsTo_symm_cell := hE_bwd
      measure_cell_pos := hE_pos
      base := B_new
      measurableSet_base := hB_m
      base_subset_cell := fun b hb => (hB_sub hb).2
      measure_base_pos := hB_pos
      hMin := hMin₀
      hMax := hMin₀ + 1
      hMin_pos := by omega
      hMin_le_hMax := by omega
      ret := ret_new
      measurable_ret := hret_m
      ret_bounds := fun b hb => by
        obtain ⟨hs, hr⟩ := hhStep b hb
        rw [hr, hret_sum_one]
        rcases hs with h | h <;> omega
      ret_spec := hret_spec
      cell_covered := hE_cov
      part := part₀
      measurable_part := measurable_const
      targetFreq := target₀
      targetFreq_bounds := fun L w => by dsimp only [target₀]; split_ifs <;> norm_num
      errBound := 1
      errBound_pos := zero_lt_one
      minFreq := 1
      minFreq_pos := zero_lt_one
      column_uniform := fun b hb L _ w => by
        have hlen : hMin₀ ≤ ret_new b := by
          obtain ⟨hs, hr⟩ := hhStep b hb; rw [hr, hret_sum_one]; rcases hs with h | h <;> omega
        have hpos : 0 < ret_new b := by omega
        have hsub_le : 0 ≤ subwordFreq (itineraryWord e part₀ (ret_new b) b) w ∧
            subwordFreq (itineraryWord e part₀ (ret_new b) b) w ≤ 1 := by
          constructor
          · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          · have hsf : subwordFreq (itineraryWord e part₀ (ret_new b) b) w =
                (((Finset.univ : Finset (Fin (ret_new b))).filter fun k =>
                  ∃ h : k.1 + L ≤ ret_new b, ∀ i : Fin L,
                    itineraryWord e part₀ (ret_new b) b ⟨k.1 + i.1, by omega⟩ = w i).card : ℝ) /
                  (ret_new b : ℝ) := rfl
            rw [hsf]
            have hRpos : (0 : ℝ) < (ret_new b : ℝ) := Nat.cast_pos.mpr hpos
            rw [div_le_one hRpos]
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        dsimp only [target₀]
        split_ifs
        · rw [abs_le]; constructor <;> linarith
        · rw [sub_zero, abs_of_nonneg hsub_le.1]; exact hsub_le.2
      concat_pos_targetFreq := fun {N} v hv L hL w hw => by
        rcases hv with ⟨ws, hws_mem, hlen, hv_eq⟩
        rcases hw with ⟨off, hoff, hw_eq⟩
        have hall_false : ∀ (i : Fin N) (j : Fin 1), v i j = false := by
          intro i j
          rw [hv_eq i]
          have hcat_false : ∀ (l : List (Σ d : ℕ, Fin d → (Fin 1 → Bool))),
              (∀ p ∈ l, ∃ b ∈ B_new, p = ⟨ret_new b, itineraryWord e part₀ (ret_new b) b⟩) →
              ∀ (t : Fin (BlockConcatenation.totalLen l)),
                BlockConcatenation.concatWords l t j = false := by
            intro l
            induction l with
            | nil => intro _ t; exact Fin.elim0 t
            | cons p rest ih =>
              rcases p with ⟨pd, pu⟩
              intro hmem t
              obtain ⟨b, _, hpb⟩ := hmem ⟨pd, pu⟩ (List.mem_cons_self ..)
              cases hpb
              by_cases ht : t.1 < ret_new b
              · rw [BlockConcatenation.concatWords_cons_lt _ rest t ht]; rfl
              · rw [BlockConcatenation.concatWords_cons_ge _ rest t (not_lt.mp ht)]
                exact ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq)) _
          exact hcat_false ws hws_mem ⟨i.1, by omega⟩
        have hw_eq_f : w = (fun _ _ => false) := by
          funext a b
          rw [← hw_eq a, hall_false]
        simp [target₀, hw_eq_f] }
  have hcov_list : μ (⋃ i : Fin ([C_cell].length), ([C_cell][i]).cell)ᶜ = 0 := by
    have heq : (⋃ i : Fin ([C_cell].length), ([C_cell][i]).cell) = E_new := by
      ext x
      simp only [List.length_singleton, mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => by fin_cases i; exact hi, fun hx => ⟨⟨0, Nat.zero_lt_one⟩, hx⟩⟩
    rw [heq, Set.compl_eq_univ_sdiff]
    exact hE_diff
  obtain ⟨S₀, _, hhMin_ge, _, _⟩ := HTowerStage.exists_ofCellList [C_cell] (by simp)
    (fun i j hne => by fin_cases i; fin_cases j; exact absurd rfl hne) hcov_list 1 zero_lt_one
    (fun i => by fin_cases i; exact le_rfl)
  exact ⟨S₀, hhMin_ge hMin₀ (fun i => by fin_cases i; exact le_rfl)⟩

end HighBaseZero

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselTowerLift
