module

public import PaperLib.Probability.MarkovProcess.ImpreciseMarkov.EvolutionBounds

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
import TauCeti.Analysis.Matrix.Normed

/-!
# Kolmogorov Càdlàg Path-Law Realization of Stochastic Matrix Cocycles

Canonical càdlàg path-space probability measures `{ ω : ℝ≥0 → X // IsCadlag ω }` realizing
continuous two-parameter row-stochastic matrix cocycles `(W s t)_{s ≤ t}` with linear diagonal
holding-probability bounds on finite discrete state spaces, constructed via Kolmogorov projective
limits on nonnegative dyadic rationals and dyadic jump-count control, together with specializations
to time-inhomogeneous Carathéodory Markov evolutions and homogeneous matrix exponentials under
standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Stochastic matrix cocycles and dyadic path-law realization -/

section StochasticCocycleRealization

/-- **Two-parameter row-stochastic matrix cocycle** on `ℝ≥0` with joint continuity on `{s ≤ t}`
and linear diagonal holding-probability bound. -/
structure IsStochasticCocycle {X : Type*} [Fintype X] [DecidableEq X]
    (W : ℝ≥0 → ℝ≥0 → Matrix X X ℝ) : Prop where
  /-- Identity at equal times `W s s = 1`. -/
  self_eq_one : ∀ s : ℝ≥0, W s s = 1
  /-- Row-stochasticity of `W s t` whenever `s ≤ t`. -/
  isStochasticMatrix : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → IsStochasticMatrix (W s t)
  /-- Multiplicative cocycle law `W r s * W s t = W r t` whenever `r ≤ s ≤ t`. -/
  mul_eq : ∀ ⦃r s t : ℝ≥0⦄, r ≤ s → s ≤ t → W r s * W s t = W r t
  /-- Joint continuity of `(s, t) ↦ W s t` on `{p : ℝ≥0 × ℝ≥0 // p.1 ≤ p.2}`. -/
  continuous_le : Continuous (fun p : { p : ℝ≥0 × ℝ≥0 // p.1 ≤ p.2 } ↦ W p.1.1 p.1.2)
  /-- Linear diagonal holding-probability bound `1 - W s t x x ≤ B * (t - s)`. -/
  exists_diag_sub_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ x : X, 1 - W s t x x ≤ B * ((t : ℝ) - (s : ℝ))

@[grind =] theorem isStochasticCocycle_iff {X : Type*} [Fintype X] [DecidableEq X]
    {W : ℝ≥0 → ℝ≥0 → Matrix X X ℝ} :
    IsStochasticCocycle W ↔
      (∀ s, W s s = 1) ∧ (∀ ⦃s t⦄, s ≤ t → IsStochasticMatrix (W s t)) ∧
      (∀ ⦃r s t⦄, r ≤ s → s ≤ t → W r s * W s t = W r t) ∧
      Continuous (fun p : { p : ℝ≥0 × ℝ≥0 // p.1 ≤ p.2 } ↦ W p.1.1 p.1.2) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ x : X,
        1 - W s t x x ≤ B * ((t : ℝ) - (s : ℝ))) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

private abbrev DyadicTime : Type :=
  { q : ℝ≥0 // ∃ m k : ℕ, (q : ℝ) = (m : ℝ) * (2⁻¹ : ℝ) ^ k }

private noncomputable def mkDyadic (m k : ℕ) : DyadicTime :=
  ⟨Real.toNNReal ((m : ℝ) * (2⁻¹ : ℝ) ^ k), m, k, Real.coe_toNNReal _ (by positivity)⟩

private lemma coe_mkDyadic (m k : ℕ) : ((mkDyadic m k).1 : ℝ) = (m : ℝ) * (2⁻¹ : ℝ) ^ k :=
  Real.coe_toNNReal _ (by positivity)

private lemma mkDyadic_double (m k : ℕ) : mkDyadic (2 * m) (k + 1) = mkDyadic m k := by
  apply Subtype.ext; apply NNReal.eq; rw [coe_mkDyadic, coe_mkDyadic]; push_cast; ring

private lemma mkDyadic_strictMono (k : ℕ) : StrictMono (fun m : ℕ ↦ mkDyadic m k) := by
  intro a b hab; refine NNReal.coe_lt_coe.mp ?_; rw [coe_mkDyadic, coe_mkDyadic]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)

private lemma two_pow_mul_inv_pow (m : ℕ) (x : ℝ) : (2 : ℝ) ^ m * x * (2⁻¹ : ℝ) ^ m = x := by
  rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]

private def cocycleChain {X : Type*} (W : ℝ≥0 → ℝ≥0 → Matrix X X ℝ) :
    ℝ≥0 → X → List (ℝ≥0 × X) → ℝ
  | _, _, [] => 1
  | s, x, (t, y) :: rest => W s t x y * cocycleChain W t y rest

private lemma cocycleChain_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    {W : ℝ≥0 → ℝ≥0 → Matrix X X ℝ} (hW : IsStochasticCocycle W) :
    ∀ {s : ℝ≥0} {x : X} {ps : List (ℝ≥0 × X)},
      (∀ p ∈ ps, s ≤ p.1) → (ps.map Prod.fst).Pairwise (· ≤ ·) → 0 ≤ cocycleChain W s x ps
  | _, _, [], _, _ => zero_le_one
  | s, x, (t, y) :: rest, hs, hp => by
    rw [List.map_cons, List.pairwise_cons] at hp
    exact mul_nonneg ((hW.isStochasticMatrix (hs (t, y) List.mem_cons_self)).nonneg x y)
      (cocycleChain_nonneg hW (fun p hp' ↦ hp.1 p.1 (List.mem_map_of_mem hp')) hp.2)

private lemma sum_cocycleChain_insert {X : Type*} [Fintype X] [DecidableEq X]
    {W : ℝ≥0 → ℝ≥0 → Matrix X X ℝ} (hW : IsStochasticCocycle W) :
    ∀ {s t₀ : ℝ≥0} {x : X} {ps₁ ps₂ : List (ℝ≥0 × X)},
      s ≤ t₀ → (∀ p ∈ ps₁, s ≤ p.1) → (∀ p ∈ ps₁, p.1 ≤ t₀) → (∀ p ∈ ps₂, t₀ ≤ p.1) →
      (ps₁.map Prod.fst).Pairwise (· ≤ ·) →
      ∑ y₀ : X, cocycleChain W s x (ps₁ ++ (t₀, y₀) :: ps₂) = cocycleChain W s x (ps₁ ++ ps₂)
  | s, t₀, x, [], [], hs_t₀, _, _, _, _ => by
    simpa [cocycleChain] using (hW.isStochasticMatrix hs_t₀).row_sum x
  | s, t₀, x, [], (u, w) :: rest, hs_t₀, _, _, ht₀_₂, _ => by
    simp only [List.nil_append, cocycleChain, ← mul_assoc, ← Finset.sum_mul]
    rw [← Matrix.mul_apply, hW.mul_eq hs_t₀ (ht₀_₂ (u, w) List.mem_cons_self)]
  | s, t₀, x, (r, v) :: rest₁, ps₂, _, _, h₁_t₀, ht₀_₂, hp₁ => by
    rw [List.map_cons, List.pairwise_cons] at hp₁
    simp only [List.cons_append, cocycleChain, ← Finset.mul_sum]
    rw [sum_cocycleChain_insert hW (h₁_t₀ (r, v) List.mem_cons_self)
      (fun p hp ↦ hp₁.1 p.1 (List.mem_map_of_mem hp))
      (fun p hp ↦ h₁_t₀ p (List.mem_cons_of_mem _ hp)) ht₀_₂ hp₁.2]

private lemma finset_sort_pairwise_lt {α : Type*} [LinearOrder α] (I : Finset α) :
    (I.sort (· ≤ ·)).Pairwise (· < ·) :=
  (I.pairwise_sort (· ≤ ·)).imp₂ (fun _ _ hle hne ↦ lt_of_le_of_ne hle hne) (I.sort_nodup (· ≤ ·))

private lemma sort_insert_split {α : Type*} [LinearOrder α] [DecidableEq α] (I : Finset α) {a : α}
    (ha : a ∉ I) :
    ∃ L₁ L₂ : List α, I.sort (· ≤ ·) = L₁ ++ L₂ ∧ (insert a I).sort (· ≤ ·) = L₁ ++ a :: L₂ ∧
      (∀ x ∈ L₁, x ≤ a) ∧ (∀ x ∈ L₂, a ≤ x) := by
  let L := I.sort (· ≤ ·); let L₁ := L.filter (· < a); let L₂ := L.filter (a < ·)
  have hpL : L.Pairwise (· < ·) := finset_sort_pairwise_lt I
  have hmemL (x : α) : x ∈ L ↔ x ∈ L₁ ∨ x ∈ L₂ := by
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun h1 ↦ (List.mem_filter.mp h1).1)
      (fun h2 ↦ (List.mem_filter.mp h2).1)⟩
    have hxa : x ≠ a := fun h ↦ ha (h ▸ (Finset.mem_sort (r := (· ≤ ·))).mp hx)
    exact (lt_or_gt_of_ne hxa).imp (fun hlt ↦ List.mem_filter.mpr ⟨hx, decide_eq_true hlt⟩)
      (fun hgt ↦ List.mem_filter.mpr ⟨hx, decide_eq_true hgt⟩)
  have h1 : ∀ x ∈ L₁, x < a := fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2
  have h2 : ∀ x ∈ L₂, a < x := fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2
  have hp_ins : (L₁ ++ a :: L₂).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨hpL.filter _, List.pairwise_cons.mpr ⟨h2, hpL.filter _⟩,
      fun x hx y hy ↦ (List.mem_cons.mp hy).elim (fun hya ↦ hya ▸ h1 x hx)
        (fun hy2 ↦ (h1 x hx).trans (h2 y hy2))⟩
  have hp_12 : (L₁ ++ L₂).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨hpL.filter _, hpL.filter _, fun x hx y hy ↦ (h1 x hx).trans (h2 y hy)⟩
  refine ⟨L₁, L₂, hpL.eq_of_mem_iff hp_12 fun x ↦ by rw [List.mem_append]; exact hmemL x,
    (finset_sort_pairwise_lt (insert a I)).eq_of_mem_iff hp_ins fun x ↦ ?_,
    fun x hx ↦ (h1 x hx).le, fun x hx ↦ (h2 x hx).le⟩
  rw [Finset.mem_sort, Finset.mem_insert, ← Finset.mem_sort (r := (· ≤ ·)),
    List.mem_append, List.mem_cons]; change x = a ∨ x ∈ L ↔ _; rw [hmemL]; tauto

private noncomputable def dyadicWeight {X : Type*} [Fintype X] (x₀ : X) (ν₀ : X → ℝ)
    (W : ℝ≥0 → ℝ≥0 → Matrix X X ℝ) (J : Finset DyadicTime) (z : ∀ _ : J, X) : ℝ := by
  classical
  exact ∑ x : X, ν₀ x * cocycleChain W 0 x
    ((J.sort (· ≤ ·)).map fun q ↦ (q.1, if hq : q ∈ J then z ⟨q, hq⟩ else x₀))

private lemma dyadicWeight_nonneg {X : Type*} [Fintype X] [DecidableEq X] {x₀ : X} {ν₀ : X → ℝ}
    (hν_nn : ∀ x, 0 ≤ ν₀ x) {W : ℝ≥0 → ℝ≥0 → Matrix X X ℝ} (hW : IsStochasticCocycle W)
    (J : Finset DyadicTime) (z : ∀ _ : J, X) : 0 ≤ dyadicWeight x₀ ν₀ W J z := by
  classical
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (hν_nn x) (cocycleChain_nonneg hW
    (fun _ _ ↦ zero_le) ?_)
  rw [List.map_map]; exact (J.pairwise_sort (· ≤ ·)).map _ fun _ _ hab ↦ hab

private lemma sum_dyadicWeight_insert {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X)
    (ν₀ : X → ℝ) {W : ℝ≥0 → ℝ≥0 → Matrix X X ℝ} (hW : IsStochasticCocycle W)
    (I : Finset DyadicTime) {a : DyadicTime} (ha : a ∉ I) (z₀ : ∀ _ : I, X) :
    ∑ y : X, dyadicWeight x₀ ν₀ W (insert a I)
      (fun q ↦ if hq : q.1 = a then y else z₀ ⟨q.1, (Finset.mem_insert.mp q.2).resolve_left hq⟩) =
      dyadicWeight x₀ ν₀ W I z₀ := by
  classical
  obtain ⟨L₁, L₂, hI, hIns_eq, h1, h2⟩ := sort_insert_split I ha
  let g₀ : DyadicTime → X := fun q ↦ if hq : q ∈ I then z₀ ⟨q, hq⟩ else x₀
  have hL_nodup : (L₁ ++ a :: L₂).Nodup := hIns_eq ▸ Finset.sort_nodup _ _
  have ha_L₁ : a ∉ L₁ := fun hm ↦
    (List.nodup_cons.mp (List.nodup_middle.mp hL_nodup)).1 (List.mem_append_left L₂ hm)
  have ha_L₂ : a ∉ L₂ := (List.nodup_cons.mp (List.nodup_append'.mp hL_nodup).2.1).1
  have hchain (y : X) :
      ((insert a I).sort (· ≤ ·)).map
        (fun q ↦ (q.1, if hq : q ∈ insert a I then
          (if hqa : q = a then y else z₀ ⟨q, (Finset.mem_insert.mp hq).resolve_left hqa⟩)
          else x₀)) =
      (L₁.map fun q ↦ (q.1, g₀ q)) ++ (a.1, y) :: (L₂.map fun q ↦ (q.1, g₀ q)) := by
    let f_ins : DyadicTime → ℝ≥0 × X := fun q ↦
      (q.1, if hq : q ∈ insert a I then
        (if hqa : q = a then y else z₀ ⟨q, (Finset.mem_insert.mp hq).resolve_left hqa⟩)
      else x₀)
    change List.map f_ins ((insert a I).sort (· ≤ ·)) = _
    rw [hIns_eq, List.map_append, List.map_cons]
    have hm₁ : L₁.map f_ins = L₁.map (fun q ↦ (q.1, g₀ q)) := List.map_congr_left fun q hq ↦ by
      have hqI : q ∈ I := (Finset.mem_sort (r := (· ≤ ·))).mp (hI ▸ List.mem_append_left L₂ hq)
      have hqa : q ≠ a := fun h ↦ ha_L₁ (h ▸ hq); simp [f_ins, g₀, hqI, hqa]
    have hm₂ : L₂.map f_ins = L₂.map (fun q ↦ (q.1, g₀ q)) := List.map_congr_left fun q hq ↦ by
      have hqI : q ∈ I := (Finset.mem_sort (r := (· ≤ ·))).mp (hI ▸ List.mem_append_right L₁ hq)
      have hqa : q ≠ a := fun h ↦ ha_L₂ (h ▸ hq); simp [f_ins, g₀, hqI, hqa]
    rw [hm₁, hm₂]; simp [f_ins]
  have hpI : ((I.sort (· ≤ ·)).map (fun q : DyadicTime ↦ q.1)).Pairwise (· ≤ ·) :=
    (I.pairwise_sort (· ≤ ·)).map _ fun _ _ h ↦ h
  rw [hI, List.map_append] at hpI
  have hp₁ : ((L₁.map fun q ↦ (q.1, g₀ q)).map Prod.fst).Pairwise (· ≤ ·) := by
    rw [List.map_map]; exact (List.pairwise_append.mp hpI).1
  simp only [dyadicWeight, hchain]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum, sum_cocycleChain_insert hW zero_le (fun _ _ ↦ zero_le)
    (by intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact h1 q hq)
    (by intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact h2 q hq) hp₁,
    hI, List.map_append]

private noncomputable def dyadicMarginal {X : Type*} [Fintype X] [MeasurableSpace X]
    (x₀ : X) (ν₀ : X → ℝ) (W : ℝ≥0 → ℝ≥0 → Matrix X X ℝ)
    (J : Finset DyadicTime) : Measure (∀ _ : J, X) :=
  ∑ z : ∀ _ : J, X, ENNReal.ofReal (dyadicWeight x₀ ν₀ W J z) • Measure.dirac z

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (S : Set α) : (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, Finset.sum_insert ha, ih]

private lemma isProjectiveMeasureFamily_dyadicMarginal {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (x₀ : X) {ν₀ : X → ℝ} (hν_nn : ∀ x, 0 ≤ ν₀ x)
    {W : ℝ≥0 → ℝ≥0 → Matrix X X ℝ} (hW : IsStochasticCocycle W) :
    IsProjectiveMeasureFamily (α := fun _ : DyadicTime ↦ X) (dyadicMarginal x₀ ν₀ W) := by
  classical
  have hmeas_r {U V : Finset DyadicTime} (hUV : U ⊆ V) :
      Measurable (Finset.restrict₂ (π := fun _ : DyadicTime ↦ X) hUV) :=
    Measurable.of_eval fun q ↦ measurable_pi_apply (⟨q.1, hUV q.2⟩ : V)
  have hstep : ∀ (I : Finset DyadicTime) {a : DyadicTime}, a ∉ I →
      dyadicMarginal x₀ ν₀ W I =
        (dyadicMarginal x₀ ν₀ W (insert a I)).map
          (Finset.restrict₂ (π := fun _ : DyadicTime ↦ X) (Finset.subset_insert a I)) := by
    intro I a ha
    let r_ins := Finset.restrict₂ (π := fun _ : DyadicTime ↦ X) (Finset.subset_insert a I)
    let e : (∀ _ : I, X) × X ≃ (∀ _ : (insert a I : Finset DyadicTime), X) :=
      { toFun := fun ⟨z₀, y⟩ q ↦
          if hq : q.1 = a then y else z₀ ⟨q.1, (Finset.mem_insert.mp q.2).resolve_left hq⟩
        invFun := fun z ↦ (r_ins z, z ⟨a, Finset.mem_insert_self a I⟩)
        left_inv := fun ⟨z₀, y⟩ ↦ Prod.ext
          (funext fun q ↦ by simp [r_ins, Finset.restrict₂, ne_of_mem_of_not_mem q.2 ha]) (by simp)
        right_inv := fun z ↦ by
          ext ⟨q, hq⟩; by_cases hqa : q = a
          · subst hqa; simp
          · simp [r_ins, hqa, Finset.restrict₂] }
    ext S hS
    have hr_meas : Measurable r_ins := hmeas_r (Finset.subset_insert a I)
    change dyadicMarginal x₀ ν₀ W I S = ((dyadicMarginal x₀ ν₀ W (insert a I)).map r_ins) S
    rw [Measure.map_apply hr_meas hS, dyadicMarginal, dyadicMarginal,
      finset_sum_measure_apply _ _ S, finset_sum_measure_apply _ _ (r_ins ⁻¹' S),
      ← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
    have hr (y : X) : r_ins (e (z₀, y)) = z₀ := by
      ext q; simp [r_ins, e, Finset.restrict₂, ne_of_mem_of_not_mem q.2 ha]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hS.preimage hr_meas),
      Measure.dirac_apply' _ hS, Set.indicator, Pi.one_apply, Set.mem_preimage, hr]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ dyadicWeight_nonneg hν_nn hW _ _]
    congr 2; exact (sum_dyadicWeight_insert x₀ ν₀ hW I ha z₀).symm
  have hcongr : ∀ {I U V : Finset DyadicTime}, U = V → ∀ (hIU : I ⊆ U) (hIV : I ⊆ V),
      (dyadicMarginal x₀ ν₀ W U).map (Finset.restrict₂ (π := fun _ : DyadicTime ↦ X) hIU) =
        (dyadicMarginal x₀ ν₀ W V).map (Finset.restrict₂ (π := fun _ : DyadicTime ↦ X) hIV) := by
    rintro I U _ rfl _ _; rfl
  have hunion : ∀ (I D : Finset DyadicTime), Disjoint I D →
      dyadicMarginal x₀ ν₀ W I =
        (dyadicMarginal x₀ ν₀ W (I ∪ D)).map
          (Finset.restrict₂ (π := fun _ : DyadicTime ↦ X) Finset.subset_union_left) := by
    intro I D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      rw [← hcongr (Finset.union_empty I).symm (Finset.Subset.refl I) Finset.subset_union_left]
      have hid : (Finset.restrict₂ (π := fun _ : DyadicTime ↦ X) (Finset.Subset.refl I)) = id := rfl
      rw [hid, Measure.map_id]
    | insert a D ha ih =>
      intro hdisj; rw [Finset.disjoint_insert_right] at hdisj
      have heq_set : I ∪ insert a D = insert a (I ∪ D) := Finset.union_insert a I D
      have ha_not : a ∉ I ∪ D := by simp [hdisj.1, ha]
      rw [ih hdisj.2, hstep (I ∪ D) ha_not, Measure.map_map (hmeas_r _) (hmeas_r _)]
      exact (hcongr heq_set Finset.subset_union_left
        (Finset.subset_union_left.trans (Finset.subset_insert a _))).symm
  intro J I hIJ
  rw [hcongr (Finset.union_sdiff_of_subset hIJ).symm hIJ Finset.subset_union_left]
  exact hunion I (J \ I) Finset.disjoint_sdiff

private lemma isProbabilityMeasure_dyadicMarginal {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (x₀ : X) {ν₀ : X → ℝ} (hν_nn : ∀ x, 0 ≤ ν₀ x)
    (hν_sum : ∑ x, ν₀ x = 1) {W : ℝ≥0 → ℝ≥0 → Matrix X X ℝ} (hW : IsStochasticCocycle W)
    (J : Finset DyadicTime) : IsProbabilityMeasure (dyadicMarginal x₀ ν₀ W J) where
  measure_univ := by
    have hP := isProjectiveMeasureFamily_dyadicMarginal x₀ hν_nn hW J ∅ (Finset.empty_subset J)
    have hempty : dyadicMarginal x₀ ν₀ W ∅ univ = 1 := by
      rw [dyadicMarginal, finset_sum_measure_apply _ _ univ, Finset.univ_unique]
      simp [dyadicWeight, cocycleChain, hν_sum]
    have hmap : ((dyadicMarginal x₀ ν₀ W J).map
        (Finset.restrict₂ (π := fun _ : DyadicTime ↦ X) (Finset.empty_subset J))) univ =
        dyadicMarginal x₀ ν₀ W J univ := by
      rw [Measure.map_apply
        (Measurable.of_eval fun q ↦ measurable_pi_apply (⟨q.1, Finset.empty_subset J q.2⟩ : J))
        MeasurableSet.univ]; simp
    rw [← hmap, ← hP, hempty]

private lemma cocycleChain_ofFn {X : Type*} (W : ℝ≥0 → ℝ≥0 → Matrix X X ℝ) :
    ∀ (n : ℕ) (s : ℝ≥0) (x : X) (d : Fin (n + 1) → ℝ≥0) (xs : Fin (n + 1) → X),
      cocycleChain W s x (List.ofFn fun j : Fin (n + 1) ↦ (d j, xs j)) =
        W s (d 0) x (xs 0) * ∏ j : Fin n, W (d j.castSucc) (d j.succ) (xs j.castSucc) (xs j.succ)
  | 0, s, x, d, xs => by simp [cocycleChain]
  | n + 1, s, x, d, xs => by
    rw [List.ofFn_succ, cocycleChain, cocycleChain_ofFn W n (d 0) (xs 0) (fun j ↦ d j.succ)
      (fun j ↦ xs j.succ), Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]; rfl

private lemma dyadicProjectiveLimit_strictMono_real {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (x₀ : X) {ν₀ : X → ℝ} (hν_nn : ∀ x, 0 ≤ ν₀ x)
    (hν_sum : ∑ x, ν₀ x = 1) {W : ℝ≥0 → ℝ≥0 → Matrix X X ℝ} (hW : IsStochasticCocycle W) :
    let hprob := isProbabilityMeasure_dyadicMarginal x₀ hν_nn hν_sum hW
    let _ : ∀ J, IsFiniteMeasure (dyadicMarginal x₀ ν₀ W J) := fun J ↦
      have := hprob J; inferInstance
    let μ := MeasureTheory.projectiveLimitExtension (α := fun _ : DyadicTime ↦ X)
      (dyadicMarginal x₀ ν₀ W) (isProjectiveMeasureFamily_dyadicMarginal x₀ hν_nn hW)
    ∀ {n : ℕ} {d : Fin (n + 1) → DyadicTime}, StrictMono d → ∀ xs : Fin (n + 1) → X,
      μ.real {Y : DyadicTime → X | ∀ j : Fin (n + 1), Y (d j) = xs j} =
        (∑ x : X, ν₀ x * W 0 (d 0).1 x (xs 0)) *
          ∏ j : Fin n, W (d j.castSucc).1 (d j.succ).1 (xs j.castSucc) (xs j.succ) := by
  classical
  intro hprob _ μ n d hd xs
  let J : Finset DyadicTime := Finset.univ.image d
  have hsort : J.sort (· ≤ ·) = List.ofFn d :=
    (finset_sort_pairwise_lt J).eq_of_mem_iff (List.pairwise_ofFn.mpr hd) fun q ↦ by
      rw [Finset.mem_sort, Finset.mem_image, List.mem_ofFn]
      exact ⟨fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_univ j, hj⟩⟩
  let z₀ : ∀ _ : J, X := fun q ↦ xs (Finset.mem_image.mp q.2).choose
  have hz₀_val (j : Fin (n + 1)) : z₀ ⟨d j, Finset.mem_image_of_mem d (Finset.mem_univ j)⟩ =
      xs j :=
    congrArg xs (hd.injective
      (Finset.mem_image.mp (Finset.mem_image_of_mem d (Finset.mem_univ j))).choose_spec.2)
  have hcyl : {Y : DyadicTime → X | ∀ j : Fin (n + 1), Y (d j) = xs j} =
      MeasureTheory.cylinder J ({z₀} : Set (∀ _ : J, X)) := by
    ext Y; simp only [MeasureTheory.cylinder, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    refine ⟨fun h ↦ funext fun q ↦ ?_, fun h j ↦ ?_⟩
    · obtain ⟨j, _, hq⟩ := Finset.mem_image.mp q.2
      have hq' : q = ⟨d j, Finset.mem_image_of_mem d (Finset.mem_univ j)⟩ := Subtype.ext hq.symm
      rw [hq']; dsimp [Finset.restrict]; rw [hz₀_val]; exact h j
    · simpa [Finset.restrict, hz₀_val] using
        congr_fun h ⟨d j, Finset.mem_image_of_mem d (Finset.mem_univ j)⟩
  rw [Measure.real, hcyl, MeasureTheory.projectiveLimit_cylinder _ _ J MeasurableSet.of_discrete,
    dyadicMarginal, finset_sum_measure_apply _ _ {z₀},
    Finset.sum_eq_single z₀
      (fun z _ hz ↦ by simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hz]) (by simp)]
  have htoReal : ((ENNReal.ofReal (dyadicWeight x₀ ν₀ W J z₀) •
      (Measure.dirac z₀ : Measure (∀ _ : J, X))) {z₀}).toReal = dyadicWeight x₀ ν₀ W J z₀ := by
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [ENNReal.toReal_ofReal (dyadicWeight_nonneg hν_nn hW J z₀)]
  rw [htoReal]; simp only [dyadicWeight, hsort, List.map_ofFn]
  have hj_mem (j : Fin (n + 1)) : d j ∈ J := Finset.mem_image_of_mem d (Finset.mem_univ j)
  have hfn : ((fun q : DyadicTime ↦ (q.1, if hq : q ∈ J then z₀ ⟨q, hq⟩ else x₀)) ∘ d) =
      fun j : Fin (n + 1) ↦ ((d j).1, xs j) :=
    funext fun j ↦ by simp only [Function.comp_apply, hj_mem j, ↓reduceDIte, hz₀_val]
  rw [hfn]; simp only [cocycleChain_ofFn, ← mul_assoc, ← Finset.sum_mul]

private noncomputable def dyadicJumpCount {X : Type*} [DecidableEq X] (N k : ℕ)
    (Y : DyadicTime → X) : ℕ :=
  ∑ i ∈ Finset.range (N * 2 ^ k), if Y (mkDyadic i k) = Y (mkDyadic (i + 1) k) then 0 else 1

private lemma dyadicJumpCount_mono_level {X : Type*} [DecidableEq X] (N k : ℕ)
    (Y : DyadicTime → X) : dyadicJumpCount N k Y ≤ dyadicJumpCount N (k + 1) Y := by
  have hpair : ∀ (m : ℕ) (f : ℕ → ℕ),
      ∑ j ∈ Finset.range (m * 2), f j = ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [zero_add, add_zero, Nat.mul_two, two_mul, ← add_assoc]
  dsimp only [dyadicJumpCount]; rw [pow_succ, ← mul_assoc, hpair (N * 2 ^ k)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hd₂ : mkDyadic (2 * i + 1 + 1) (k + 1) = mkDyadic (i + 1) k := by
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega]; exact mkDyadic_double (i + 1) k
  rw [mkDyadic_double i k, hd₂]
  by_cases h1 : Y (mkDyadic i k) = Y (mkDyadic (i + 1) k) <;>
    by_cases h2 : Y (mkDyadic i k) = Y (mkDyadic (2 * i + 1) (k + 1)) <;>
    by_cases h3 : Y (mkDyadic (2 * i + 1) (k + 1)) = Y (mkDyadic (i + 1) k) <;> simp_all

private lemma measurableSet_dyadicEq {X : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (q₁ q₂ : DyadicTime) :
    MeasurableSet {Y : DyadicTime → X | Y q₁ = Y q₂} := by
  let _ : Fintype X := Fintype.ofFinite X
  have heq : {Y : DyadicTime → X | Y q₁ = Y q₂} =
      ⋃ x ∈ (Finset.univ : Finset X), {Y | Y q₁ = x} ∩ {Y | Y q₂ = x} := by
    ext Y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and,
      Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨Y q₁, rfl, h.symm⟩, fun ⟨x, h1, h2⟩ ↦ h1.trans h2.symm⟩
  rw [heq]; exact Finset.measurableSet_biUnion _ fun x _ ↦
    ((MeasurableSet.singleton x).preimage (measurable_pi_apply q₁)).inter
      ((MeasurableSet.singleton x).preimage (measurable_pi_apply q₂))

private lemma dyadicJumpCount_measurable {X : Type*} [Finite X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (N k : ℕ) :
    Measurable (fun Y : DyadicTime → X ↦ (dyadicJumpCount N k Y : ℝ≥0∞)) :=
  measurable_from_top.comp (Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (measurableSet_dyadicEq (mkDyadic i k) (mkDyadic (i + 1) k))
      measurable_const measurable_const)

private def goodDyadicEvent {X : Type*} [DecidableEq X] : Set (DyadicTime → X) :=
  {Y | ∀ N : ℕ, ∃ M : ℕ, ∀ k : ℕ, dyadicJumpCount N k Y ≤ M}

private lemma measurableSet_goodDyadicEvent {X : Type*} [Finite X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] :
    MeasurableSet (goodDyadicEvent (X := X)) := by
  have heq : goodDyadicEvent (X := X) =
      ⋂ N : ℕ, ⋃ M : ℕ, ⋂ k : ℕ, {Y | (dyadicJumpCount N k Y : ℝ≥0∞) ≤ (M : ℝ≥0∞)} := by
    ext Y; simp [goodDyadicEvent]
  rw [heq]; exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter
    fun k ↦ measurableSet_le (dyadicJumpCount_measurable N k) measurable_const

private lemma two_pow_sub_mul_inv_pow {a b : ℕ} (hab : a ≤ b) :
    (2 : ℝ) ^ (b - a) * (2⁻¹ : ℝ) ^ b = (2⁻¹ : ℝ) ^ a := by
  let d : ℕ := b - a; have hb : b = d + a := (Nat.sub_add_cancel hab).symm
  change (2 : ℝ) ^ d * (2⁻¹ : ℝ) ^ b = (2⁻¹ : ℝ) ^ a
  rw [hb, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]

private lemma no_alternating_dyadic_chain {X : Type*} [DecidableEq X] {Y : DyadicTime → X}
    {N M : ℕ} (hM : ∀ k : ℕ, dyadicJumpCount N k Y ≤ M)
    (q : Fin (M + 2) → DyadicTime) (hq_mono : StrictMono q)
    (hq_le : ∀ r : Fin (M + 2), (q r).1 ≤ (N : ℝ≥0))
    (halt : ∀ r : Fin (M + 1), Y (q r.castSucc) ≠ Y (q r.succ)) : False := by
  classical
  let K : ℕ := Finset.univ.sup fun r : Fin (M + 2) ↦ (q r).2.choose_spec.choose
  have hrep (r : Fin (M + 2)) : ∃ idx : ℕ, q r = mkDyadic idx K ∧ idx ≤ N * 2 ^ K := by
    let mr := (q r).2.choose; let kr := (q r).2.choose_spec.choose
    have hkr_le : kr ≤ K := Finset.le_sup (f := fun j : Fin (M + 2) ↦ (q j).2.choose_spec.choose)
      (Finset.mem_univ r)
    let idx := mr * 2 ^ (K - kr)
    have hcoe : ((mkDyadic idx K).1 : ℝ) = ((q r).1 : ℝ) := by
      rw [coe_mkDyadic, (q r).2.choose_spec.choose_spec]; dsimp only [idx]
      calc ((mr * 2 ^ (K - kr) : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ K
          = (mr : ℝ) * ((2 : ℝ) ^ (K - kr) * (2⁻¹ : ℝ) ^ K) := by push_cast; ring
        _ = (mr : ℝ) * (2⁻¹ : ℝ) ^ kr := by rw [two_pow_sub_mul_inv_pow hkr_le]
    have hidx_le : idx ≤ N * 2 ^ K := by
      have h1 : (idx : ℝ) * (2⁻¹ : ℝ) ^ K ≤ (N : ℝ) := by
        rw [← coe_mkDyadic, hcoe]; exact NNReal.coe_le_coe.mpr (hq_le r)
      have hmul := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (2 : ℝ) ^ K by positivity)
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one,
        ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul] at hmul
      exact Nat.cast_le.mp hmul
    exact ⟨idx, Subtype.ext (NNReal.eq hcoe.symm), hidx_le⟩
  choose idx hidx_eq hidx_le using hrep
  have hidx_mono : StrictMono idx := fun r₁ r₂ hr ↦ by
    by_contra! hge
    exact (hq_mono hr).not_ge (hidx_eq r₁ ▸ hidx_eq r₂ ▸ (mkDyadic_strictMono K).monotone hge)
  have hex_jump (r : Fin (M + 1)) : ∃ i : ℕ, idx r.castSucc ≤ i ∧ i < idx r.succ ∧
      Y (mkDyadic i K) ≠ Y (mkDyadic (i + 1) K) := by
    by_contra! hconst
    have heq : ∀ b : ℕ, idx r.castSucc ≤ b → b ≤ idx r.succ →
        Y (mkDyadic (idx r.castSucc) K) = Y (mkDyadic b K) := by
      intro b
      induction b with
      | zero => intro h0 _; rw [Nat.le_zero.mp h0]
      | succ b ih =>
        intro h1 h2; rcases eq_or_lt_of_le h1 with h_eq | h_lt
        · rw [h_eq]
        · exact (ih (Nat.le_of_lt_succ h_lt) (Nat.le_of_succ_le h2)).trans
            (hconst b (Nat.le_of_lt_succ h_lt) h2)
    exact halt r (by
      rw [hidx_eq r.castSucc, hidx_eq r.succ]
      exact heq (idx r.succ)
        (hidx_mono (show r.castSucc < r.succ from Nat.lt_succ_self r.1)).le le_rfl)
  choose jPos hj_ge hj_lt hj_neq using hex_jump
  let S_jump :=
    (Finset.range (N * 2 ^ K)).filter fun i ↦ Y (mkDyadic i K) ≠ Y (mkDyadic (i + 1) K)
  have hj_inj : Function.Injective jPos := fun r₁ r₂ _ ↦ by
    rcases lt_trichotomy r₁ r₂ with h12 | rfl | h21
    · have hle : idx r₁.succ ≤ idx r₂.castSucc :=
        hidx_mono.monotone (Fin.succ_le_castSucc_iff.mpr h12)
      linarith [hj_lt r₁, hj_ge r₂]
    · rfl
    · have hle : idx r₂.succ ≤ idx r₁.castSucc :=
        hidx_mono.monotone (Fin.succ_le_castSucc_iff.mpr h21)
      linarith [hj_lt r₂, hj_ge r₁]
  have hcard_le : M + 1 ≤ S_jump.card := by
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ) jPos
      (fun r _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((hj_lt r).trans_le (hidx_le r.succ)), hj_neq r⟩)
      (fun _ _ _ _ h ↦ hj_inj h)
  have hcard_eq : S_jump.card = dyadicJumpCount N K Y := by
    simp [S_jump, dyadicJumpCount, Finset.card_filter]
  exact (Nat.lt_succ_self M).not_ge (hcard_le.trans (hcard_eq ▸ hM K))

private noncomputable def dyadicRightApprox (m : ℕ) (t : ℝ≥0) : DyadicTime :=
  mkDyadic (⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ + 1) m

private lemma dyadicRightApprox_gt (m : ℕ) (t : ℝ≥0) : t < (dyadicRightApprox m t).1 := by
  rw [← NNReal.coe_lt_coe, dyadicRightApprox, coe_mkDyadic]
  have hlt : (2 : ℝ) ^ m * (t : ℝ) < ((⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hm := mul_lt_mul_of_pos_right hlt (show 0 < (2⁻¹ : ℝ) ^ m by positivity)
  rwa [two_pow_mul_inv_pow] at hm

private lemma dyadicRightApprox_le (m : ℕ) (t : ℝ≥0) :
    ((dyadicRightApprox m t).1 : ℝ) ≤ (t : ℝ) + (2⁻¹ : ℝ) ^ m := by
  rw [dyadicRightApprox, coe_mkDyadic]
  have hfl := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ m) t.coe_nonneg)
  have hm := mul_le_mul_of_nonneg_right
    (by push_cast; linarith : ((⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * (t : ℝ) + 1)
    (show 0 ≤ (2⁻¹ : ℝ) ^ m by positivity)
  rwa [add_mul, one_mul, two_pow_mul_inv_pow] at hm

private lemma goodDyadic_right_const {X : Type*} [DecidableEq X] {Y : DyadicTime → X}
    (hY : Y ∈ goodDyadicEvent) (t : ℝ≥0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∃ x : X, ∀ q : DyadicTime, t < q.1 → q.1 < t + δ → Y q = x := by
  let N : ℕ := ⌊(t : ℝ)⌋₊ + 2
  have ht1_le : t + 1 ≤ (N : ℝ≥0) := NNReal.coe_le_coe.mp (by
    push_cast [N]; linarith [Nat.lt_floor_add_one (t : ℝ)])
  obtain ⟨M, hM⟩ := hY N; by_contra! hnot
  have hstep : ∀ (b : ℝ≥0), t < b → ∀ x : X, ∃ q : DyadicTime, t < q.1 ∧ q.1 < b ∧ Y q ≠ x := by
    intro b htb x; by_contra! hconst
    obtain ⟨q, hq1, hq2, hqx⟩ := hnot (b - t) (tsub_pos_of_lt htb) x
    exact hqx (hconst q hq1 (by rwa [add_tsub_cancel_of_le htb.le] at hq2))
  let seq : ℕ → { q : DyadicTime // t < q.1 ∧ q.1 ≤ t + 1 } :=
    Nat.rec ⟨dyadicRightApprox 0 t, dyadicRightApprox_gt 0 t,
      NNReal.coe_le_coe.mp (by simpa using dyadicRightApprox_le 0 t)⟩ fun _ prev ↦
        let h := hstep prev.1.1 prev.2.1 (Y prev.1)
        ⟨Classical.choose h, (Classical.choose_spec h).1,
          (Classical.choose_spec h).2.1.le.trans prev.2.2⟩
  have hseq_anti : StrictAnti (fun r : ℕ ↦ (seq r).1) := strictAnti_nat_of_succ_lt fun r ↦
    (Classical.choose_spec (hstep (seq r).1.1 (seq r).2.1 (Y (seq r).1))).2.1
  have hseq_neq (r : ℕ) : Y (seq (r + 1)).1 ≠ Y (seq r).1 :=
    (Classical.choose_spec (hstep (seq r).1.1 (seq r).2.1 (Y (seq r).1))).2.2
  exact no_alternating_dyadic_chain hM (fun r : Fin (M + 2) ↦ (seq (M + 1 - r.1)).1)
    (fun r₁ r₂ hr ↦ hseq_anti (by omega : M + 1 - r₂.1 < M + 1 - r₁.1))
    (fun r ↦ (seq (M + 1 - r.1)).2.2.trans ht1_le)
    (fun r ↦ by
      have hsub : M + 1 - r.castSucc.1 = (M + 1 - r.succ.1) + 1 := by
        simp [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hsub]; exact hseq_neq _)

private lemma goodDyadic_left_const {X : Type*} [DecidableEq X] {Y : DyadicTime → X}
    (hY : Y ∈ goodDyadicEvent) {t : ℝ≥0} (ht : 0 < t) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ t ∧ ∃ x : X, ∀ q : DyadicTime, t - δ < q.1 → q.1 < t → Y q = x := by
  let N : ℕ := ⌊(t : ℝ)⌋₊ + 1
  have ht_le : t ≤ (N : ℝ≥0) := NNReal.coe_le_coe.mp (by
    push_cast [N]; exact (Nat.lt_floor_add_one (t : ℝ)).le)
  obtain ⟨M, hM⟩ := hY N; by_contra! hnot
  have hstep : ∀ (a : ℝ≥0), a < t → ∀ x : X, ∃ q : DyadicTime, a < q.1 ∧ q.1 < t ∧ Y q ≠ x := by
    intro a hat x; by_contra! hconst
    obtain ⟨q, hq1, hq2, hqx⟩ := hnot (t - a) (tsub_pos_of_lt hat) tsub_le_self x
    exact hqx (hconst q (by rwa [tsub_tsub_cancel_of_le hat.le] at hq1) hq2)
  let seq : ℕ → { q : DyadicTime // q.1 < t } :=
    Nat.rec ⟨mkDyadic 0 0, by simpa [mkDyadic] using ht⟩ fun _ prev ↦
      let h := hstep prev.1.1 prev.2 (Y prev.1)
      ⟨Classical.choose h, (Classical.choose_spec h).2.1⟩
  have hseq_mono : StrictMono (fun r : ℕ ↦ (seq r).1) := strictMono_nat_of_lt_succ fun r ↦
    (Classical.choose_spec (hstep (seq r).1.1 (seq r).2 (Y (seq r).1))).1
  have hseq_neq (r : ℕ) : Y (seq r).1 ≠ Y (seq (r + 1)).1 :=
    (Classical.choose_spec (hstep (seq r).1.1 (seq r).2 (Y (seq r).1))).2.2.symm
  exact no_alternating_dyadic_chain hM (fun r ↦ (seq r.1).1)
    (fun _ _ hr ↦ hseq_mono hr) (fun r ↦ (seq r.1).2.le.trans ht_le)
    (fun r ↦ by simpa [Fin.val_castSucc, Fin.val_succ] using hseq_neq r.1)

private noncomputable def cadlagMod {X : Type*} [DecidableEq X] (x₀ : X) (Y : DyadicTime → X)
    (t : ℝ≥0) : X := by
  classical
  exact if Y ∈ goodDyadicEvent then
    (if h : ∃ x : X, ∀ᶠ m in atTop, Y (dyadicRightApprox m t) = x then Classical.choose h else x₀)
  else x₀

private lemma cadlagMod_eq_of_eventually {X : Type*} [DecidableEq X] (x₀ : X) {Y : DyadicTime → X}
    (hY : Y ∈ goodDyadicEvent) {t : ℝ≥0} {x : X}
    (hev : ∀ᶠ m in atTop, Y (dyadicRightApprox m t) = x) : cadlagMod x₀ Y t = x := by
  classical
  have hex : ∃ z : X, ∀ᶠ m in atTop, Y (dyadicRightApprox m t) = z := ⟨x, hev⟩
  simp only [cadlagMod, hY, ↓reduceIte, hex, ↓reduceDIte]
  obtain ⟨m, hm⟩ := (Classical.choose_spec hex).and hev |>.exists; exact hm.1.symm.trans hm.2

private lemma eventually_dyadicRightApprox_lt {s b : ℝ≥0} (hsb : s < b) :
    ∀ᶠ m in atTop, (dyadicRightApprox m s).1 < b := by
  have hpos : 0 < (b : ℝ) - (s : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hsb)
  filter_upwards [(tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num))).2 _ hpos] with m hm
  exact NNReal.coe_lt_coe.mp ((dyadicRightApprox_le m s).trans_lt (by linarith))

private lemma isCadlag_cadlagMod {X : Type*} [DecidableEq X] [TopologicalSpace X] (x₀ : X)
    (Y : DyadicTime → X) : IsCadlag (cadlagMod x₀ Y) := by
  classical
  by_cases hY : Y ∈ goodDyadicEvent
  · refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · obtain ⟨δ, hδ, x_R, hxR⟩ := goodDyadic_right_const hY t
      have hval : ∀ s ∈ Ico t (t + δ), cadlagMod x₀ Y s = x_R := fun s hs ↦
        cadlagMod_eq_of_eventually x₀ hY ((eventually_dyadicRightApprox_lt hs.2).mono fun m hm ↦
          hxR _ (hs.1.trans_lt (dyadicRightApprox_gt m s)) hm)
      change Tendsto (cadlagMod x₀ Y) (𝓝[>] t) (𝓝 (cadlagMod x₀ Y t))
      rw [hval t ⟨le_rfl, lt_add_of_pos_right t hδ⟩]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ)] with s hs
      exact (hval s ⟨hs.1.le, hs.2⟩).symm
    · rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht
      · refine ⟨x₀, ?_⟩; have h0 : Iio (0 : ℝ≥0) = ∅ := by ext s; simp
        rw [nhdsWithin, h0, principal_empty, inf_bot_eq]; exact tendsto_bot
      · obtain ⟨δ, hδ, hδt, x_L, hxL⟩ := goodDyadic_left_const hY ht
        have hlt : t - δ < t := NNReal.coe_lt_coe.mp (by
          rw [NNReal.coe_sub hδt]; exact sub_lt_self _ hδ)
        refine ⟨x_L, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
        exact (cadlagMod_eq_of_eventually x₀ hY ((eventually_dyadicRightApprox_lt hs.2).mono
          fun m hm ↦ hxL _ (lt_trans hs.1 (dyadicRightApprox_gt m s)) hm)).symm
  · have hconst : cadlagMod x₀ Y = fun _ ↦ x₀ := by ext t; simp [cadlagMod, hY]
    rw [hconst]; exact ⟨fun _ ↦ continuousWithinAt_const, fun _ ↦ ⟨x₀, tendsto_const_nhds⟩⟩

private lemma measurable_cadlagMod {X : Type*} [Finite X] [DecidableEq X] [TopologicalSpace X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (x₀ : X) :
    Measurable (fun Y : DyadicTime → X ↦
      (⟨cadlagMod x₀ Y, isCadlag_cadlagMod x₀ Y⟩ : { ω : ℝ≥0 → X // IsCadlag ω })) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  refine Measurable.subtype_mk (Measurable.of_eval fun t S _ ↦ ?_)
  have hsingle (x : X) : MeasurableSet {Y : DyadicTime → X | cadlagMod x₀ Y t = x} := by
    have heq : {Y : DyadicTime → X | cadlagMod x₀ Y t = x} =
        (goodDyadicEvent ∩ ⋃ M : ℕ, ⋂ m : ℕ, ⋂ (_ : M ≤ m),
          (fun Y : DyadicTime → X ↦ Y (dyadicRightApprox m t)) ⁻¹' {x}) ∪
          (goodDyadicEventᶜ ∩ if x₀ = x then univ else ∅) := by
      ext Y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      by_cases hY : Y ∈ goodDyadicEvent
      · obtain ⟨_, hδ, x_R, hxR⟩ := goodDyadic_right_const hY t
        have hev_R : ∀ᶠ m in atTop, Y (dyadicRightApprox m t) = x_R :=
          (eventually_dyadicRightApprox_lt (lt_add_of_pos_right t hδ)).mono fun m hm ↦
            hxR _ (dyadicRightApprox_gt m t) hm
        have hval := cadlagMod_eq_of_eventually x₀ hY hev_R
        simp only [hY, true_and, not_true_eq_false, false_and, or_false, hval,
          ← Filter.eventually_atTop]
        exact ⟨fun h ↦ h ▸ hev_R, fun hev_x ↦ by
          obtain ⟨m, hm⟩ := (hev_R.and hev_x).exists; exact hm.1.symm.trans hm.2⟩
      · simp [cadlagMod, hY]
    rw [heq]; refine (measurableSet_goodDyadicEvent.inter (MeasurableSet.iUnion fun M ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        (MeasurableSet.singleton x).preimage (measurable_pi_apply _))).union
      (measurableSet_goodDyadicEvent.compl.inter ?_); split_ifs <;> simp
  have hunion : (fun Y : DyadicTime → X ↦ cadlagMod x₀ Y t) ⁻¹' S =
      ⋃ x ∈ (Finset.univ.filter fun x : X ↦ x ∈ S),
        {Y : DyadicTime → X | cadlagMod x₀ Y t = x} := by ext Y; simp
  rw [hunion]; exact Finset.measurableSet_biUnion _ fun x _ ↦ hsingle x

/-- **Kolmogorov càdlàg path-law realization of a stochastic cocycle**: for any probability mass
function `ν₀` on a finite discrete measurable state space `X` and any stochastic cocycle `W`, there
exists a probability measure `P` on `{ ω : ℝ≥0 → X // IsCadlag ω }` whose finite-dimensional
marginals on every monotone grid `0 = t 0 ≤ t 1 ≤ … ≤ t n` are given by `ν₀` and `W`. -/
theorem exists_cadlag_measure_of_stochasticCocycle {X : Type*} [Fintype X] [DecidableEq X]
    [TopologicalSpace X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {ν₀ : X → ℝ} (hν_nn : ∀ x, 0 ≤ ν₀ x) (hν_sum : ∑ x, ν₀ x = 1)
    {W : ℝ≥0 → ℝ≥0 → Matrix X X ℝ} (hW : IsStochasticCocycle W) :
    ∃ P : Measure { ω : ℝ≥0 → X // IsCadlag ω }, IsProbabilityMeasure P ∧
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t → t 0 = 0 → ∀ xs : Fin (n + 1) → X,
        P.real {ω | ∀ j : Fin (n + 1), ω.1 (t j) = xs j} =
          ν₀ (xs 0) * ∏ j : Fin n, W (t j.castSucc) (t j.succ) (xs j.castSucc) (xs j.succ) := by
  classical
  have hne : Nonempty X := by by_contra hemp; rw [not_nonempty_iff] at hemp; simp at hν_sum
  let x₀ : X := Classical.arbitrary X
  let hprob := isProbabilityMeasure_dyadicMarginal x₀ hν_nn hν_sum hW
  let _ : ∀ J, IsProbabilityMeasure (dyadicMarginal x₀ ν₀ W J) := hprob
  let _ : ∀ J, IsFiniteMeasure (dyadicMarginal x₀ ν₀ W J) := fun _ ↦ inferInstance
  let hP := isProjectiveMeasureFamily_dyadicMarginal x₀ hν_nn hW
  let μ : Measure (DyadicTime → X) :=
    MeasureTheory.projectiveLimitExtension (α := fun _ : DyadicTime ↦ X) (dyadicMarginal x₀ ν₀ W) hP
  obtain ⟨B, _, hB_diag⟩ := hW.exists_diag_sub_le
  have hjump_prob : ∀ {q₁ q₂ : DyadicTime}, q₁ < q₂ →
      μ {Y | Y q₁ ≠ Y q₂} ≤ ENNReal.ofReal (B * ((q₂.1 : ℝ) - (q₁.1 : ℝ))) := by
    intro q₁ q₂ hq; let d₂ : Fin 2 → DyadicTime := ![q₁, q₂]
    have hd₂ : StrictMono d₂ := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · exact hq
      · exact (Nat.not_lt_zero _ hij).elim
      · exact (lt_irrefl _ hij).elim
    let p₁ (x : X) : ℝ := ∑ u : X, ν₀ u * W 0 q₁.1 u x
    have hp₁_nn (x : X) : 0 ≤ p₁ x := Finset.sum_nonneg fun u _ ↦
      mul_nonneg (hν_nn u) ((hW.isStochasticMatrix zero_le).nonneg u x)
    have hp₁_sum : ∑ x : X, p₁ x = 1 := by
      dsimp only [p₁]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (hW.isStochasticMatrix zero_le).row_sum, mul_one, hν_sum]
    have hpair (x₁ x₂ : X) : μ.real {Y | Y q₁ = x₁ ∧ Y q₂ = x₂} = p₁ x₁ * W q₁.1 q₂.1 x₁ x₂ := by
      have heq_set : {Y : DyadicTime → X | Y q₁ = x₁ ∧ Y q₂ = x₂} =
          {Y | ∀ j : Fin 2, Y (d₂ j) = ![x₁, x₂] j} := by ext Y; simp [Fin.forall_fin_two, d₂]
      rw [heq_set, dyadicProjectiveLimit_strictMono_real x₀ hν_nn hν_sum hW hd₂]; simp [d₂, p₁]
    have hmeas_eq (x₁ x₂ : X) : MeasurableSet {Y : DyadicTime → X | Y q₁ = x₁ ∧ Y q₂ = x₂} :=
      ((MeasurableSet.singleton x₁).preimage (measurable_pi_apply q₁)).inter
        ((MeasurableSet.singleton x₂).preimage (measurable_pi_apply q₂))
    have hsame_set : {Y : DyadicTime → X | Y q₁ = Y q₂} =
        ⋃ x ∈ (Finset.univ : Finset X), {Y | Y q₁ = x ∧ Y q₂ = x} := by
      ext Y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
      exact ⟨fun h ↦ ⟨Y q₁, rfl, h.symm⟩, fun ⟨x, h1, h2⟩ ↦ h1.trans h2.symm⟩
    have hsame_meas : MeasurableSet {Y : DyadicTime → X | Y q₁ = Y q₂} := by
      rw [hsame_set]; exact Finset.measurableSet_biUnion _ fun x _ ↦ hmeas_eq x x
    have hsame_real : μ.real {Y | Y q₁ = Y q₂} = ∑ x : X, p₁ x * W q₁.1 q₂.1 x x := by
      rw [hsame_set, measureReal_biUnion_finset (s := (Finset.univ : Finset X))
        (fun x _ y _ hxy ↦ Set.disjoint_left.mpr fun Y hx hy ↦
          hxy ((Set.mem_ofPred_eq.mp hx).1.symm.trans (Set.mem_ofPred_eq.mp hy).1))
        (fun x _ ↦ hmeas_eq x x)]
      exact Finset.sum_congr rfl fun x _ ↦ hpair x x
    have hneq_real : μ.real {Y | Y q₁ ≠ Y q₂} ≤ B * ((q₂.1 : ℝ) - (q₁.1 : ℝ)) := by
      have hcompl_eq : {Y : DyadicTime → X | Y q₁ ≠ Y q₂} = {Y | Y q₁ = Y q₂}ᶜ := by ext Y; simp
      have hsum_one := measureReal_add_measureReal_compl (μ := μ) hsame_meas
      dsimp only [Measure.real] at hsum_one ⊢; rw [measure_univ, ENNReal.toReal_one] at hsum_one
      rw [hcompl_eq, show (μ {Y | Y q₁ = Y q₂}ᶜ).toReal = 1 - (μ {Y | Y q₁ = Y q₂}).toReal by
        linarith]
      change 1 - μ.real {Y | Y q₁ = Y q₂} ≤ _; rw [hsame_real, ← hp₁_sum, ← Finset.sum_sub_distrib]
      calc ∑ x : X, (p₁ x - p₁ x * W q₁.1 q₂.1 x x)
          = ∑ x : X, p₁ x * (1 - W q₁.1 q₂.1 x x) := Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ x : X, p₁ x * (B * ((q₂.1 : ℝ) - (q₁.1 : ℝ))) := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hB_diag (le_of_lt hq) x) (hp₁_nn x)
        _ = B * ((q₂.1 : ℝ) - (q₁.1 : ℝ)) := by rw [← Finset.sum_mul, hp₁_sum, one_mul]
    rw [← MeasureTheory.ofReal_measureReal (μ := μ) (s := {Y | Y q₁ ≠ Y q₂})]
    exact ENNReal.ofReal_le_ofReal hneq_real
  have hlintegral (N k : ℕ) :
      ∫⁻ Y, (dyadicJumpCount N k Y : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (B * (N : ℝ)) := by
    let ind (i : ℕ) : Set (DyadicTime → X) := {Y | Y (mkDyadic i k) ≠ Y (mkDyadic (i + 1) k)}
    have hind_meas (i : ℕ) : MeasurableSet (ind i) :=
      (measurableSet_dyadicEq (mkDyadic i k) (mkDyadic (i + 1) k)).compl
    have hsum_lint (m : ℕ) : ∫⁻ Y, (∑ i ∈ Finset.range m, (ind i).indicator 1 Y) ∂μ =
        ∑ i ∈ Finset.range m, ∫⁻ Y, (ind i).indicator 1 Y ∂μ := by
      induction m with
      | zero => simp
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact (lintegral_add_right _ (measurable_const.indicator (hind_meas m))).trans
          (congrArg (· + _) ih)
    have hfn : (fun Y ↦ (dyadicJumpCount N k Y : ℝ≥0∞)) =
        fun Y ↦ ∑ i ∈ Finset.range (N * 2 ^ k), (ind i).indicator 1 Y := by
      ext Y; simp only [dyadicJumpCount, ind, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : Y (mkDyadic i k) = Y (mkDyadic (i + 1) k) <;> simp [Set.indicator, h]
    rw [hfn, hsum_lint]
    calc ∑ i ∈ Finset.range (N * 2 ^ k), ∫⁻ Y, (ind i).indicator 1 Y ∂μ
        = ∑ i ∈ Finset.range (N * 2 ^ k), μ (ind i) :=
          Finset.sum_congr rfl fun i _ ↦ lintegral_indicator_one (hind_meas i)
      _ ≤ ∑ _i ∈ Finset.range (N * 2 ^ k), ENNReal.ofReal (B * (2⁻¹ : ℝ) ^ k) :=
          Finset.sum_le_sum fun i _ ↦
            (hjump_prob (mkDyadic_strictMono k (Nat.lt_succ_self i))).trans_eq
              (by rw [coe_mkDyadic, coe_mkDyadic]; push_cast; ring_nf)
      _ = ENNReal.ofReal (B * (N : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; push_cast
          calc (N : ℝ) * (2 : ℝ) ^ k * (B * (2⁻¹ : ℝ) ^ k)
              = B * (N : ℝ) * ((2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ k) := by ring
            _ = B * (N : ℝ) := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
  have hae_good : ∀ᵐ Y ∂μ, Y ∈ goodDyadicEvent := by
    refine ae_all_iff.mpr fun N ↦ ?_
    have hmono : Monotone (fun (k : ℕ) (Y : DyadicTime → X) ↦ (dyadicJumpCount N k Y : ℝ≥0∞)) :=
      fun a b hab Y ↦ Nat.cast_le.mpr (by
        induction hab with
        | refl => rfl
        | step _ ih => exact ih.trans (dyadicJumpCount_mono_level N _ Y))
    have hsup_lt : ∀ᵐ Y ∂μ, (⨆ k : ℕ, (dyadicJumpCount N k Y : ℝ≥0∞)) < ⊤ :=
      ae_lt_top (Measurable.iSup (dyadicJumpCount_measurable N))
        (((lintegral_iSup (dyadicJumpCount_measurable N) hmono).symm ▸
          iSup_le (hlintegral N)).trans_lt ENNReal.ofReal_lt_top).ne
    filter_upwards [hsup_lt] with Y hY
    let r : ℝ≥0 := (⨆ k : ℕ, (dyadicJumpCount N k Y : ℝ≥0∞)).toNNReal
    refine ⟨⌈(r : ℝ)⌉₊, fun k ↦ Nat.cast_le.mp ((le_iSup (fun j : ℕ ↦
      (dyadicJumpCount N j Y : ℝ≥0∞)) k).trans ((ENNReal.coe_toNNReal hY.ne).symm.trans_le
        (ENNReal.coe_le_coe.mpr (Nat.le_ceil (r : ℝ)))))⟩
  let Φ : (DyadicTime → X) → { ω : ℝ≥0 → X // IsCadlag ω } :=
    fun Y ↦ ⟨cadlagMod x₀ Y, isCadlag_cadlagMod x₀ Y⟩
  have hΦ : Measurable Φ := measurable_cadlagMod x₀
  let P : Measure { ω : ℝ≥0 → X // IsCadlag ω } := μ.map Φ
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.map_apply hΦ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨P, hP_prob, fun n t ht ht0 xs ↦ ?_⟩
  have hE_meas : MeasurableSet {ω : { ω : ℝ≥0 → X // IsCadlag ω } |
      ∀ j : Fin (n + 1), ω.1 (t j) = xs j} := by
    rw [show {ω : { ω : ℝ≥0 → X // IsCadlag ω } | ∀ j : Fin (n + 1), ω.1 (t j) = xs j} =
      ⋂ j : Fin (n + 1), (fun ω ↦ ω.1 (t j)) ⁻¹' {xs j} by ext ω; simp]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.of_discrete.preimage (measurable_cadlagEval _)
  let F : Set (DyadicTime → X) := {Y | ∀ j : Fin (n + 1), cadlagMod x₀ Y (t j) = xs j}
  have hPF : P.real {ω | ∀ j : Fin (n + 1), ω.1 (t j) = xs j} = μ.real F := by
    simp only [Measure.real, P, Measure.map_apply hΦ hE_meas]; rfl
  let dm (m : ℕ) (j : Fin (n + 1)) : DyadicTime :=
    mkDyadic (⌊(2 : ℝ) ^ m * (t j : ℝ)⌋₊ + j.1 + 1) m
  have hdm_strict (m : ℕ) : StrictMono (dm m) := fun i j hij ↦ by
    apply mkDyadic_strictMono m
    have hfl : ⌊(2 : ℝ) ^ m * (t i : ℝ)⌋₊ ≤ ⌊(2 : ℝ) ^ m * (t j : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (ht hij.le)) (by positivity))
    exact Nat.add_lt_add_right (Nat.add_lt_add_of_le_of_lt hfl hij) 1
  have hdm_gt (m : ℕ) (j : Fin (n + 1)) : t j < (dm m j).1 := by
    rw [← NNReal.coe_lt_coe]; dsimp only [dm]; rw [coe_mkDyadic]
    have hlt : (2 : ℝ) ^ m * (t j : ℝ) < ((⌊(2 : ℝ) ^ m * (t j : ℝ)⌋₊ + j.1 + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ m * (t j : ℝ))]
    have hm := mul_lt_mul_of_pos_right hlt (show 0 < (2⁻¹ : ℝ) ^ m by positivity)
    rwa [two_pow_mul_inv_pow] at hm
  have hdm_le (m : ℕ) (j : Fin (n + 1)) :
      ((dm m j).1 : ℝ) ≤ (t j : ℝ) + ((j.1 + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ m := by
    dsimp only [dm]; rw [coe_mkDyadic]
    have hfl := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ m) (t j).coe_nonneg)
    have hm := mul_le_mul_of_nonneg_right
      (by push_cast; linarith :
        ((⌊(2 : ℝ) ^ m * (t j : ℝ)⌋₊ + j.1 + 1 : ℕ) : ℝ) ≤
          (2 : ℝ) ^ m * (t j : ℝ) + ((j.1 + 1 : ℕ) : ℝ))
      (show 0 ≤ (2⁻¹ : ℝ) ^ m by positivity)
    rwa [add_mul, two_pow_mul_inv_pow] at hm
  have hdm_tendsto (j : Fin (n + 1)) : Tendsto (fun m : ℕ ↦ (dm m j).1) atTop (𝓝 (t j)) := by
    rw [← NNReal.tendsto_coe]
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num)).const_mul ((j.1 + 1 : ℕ) : ℝ)))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hdm_gt m j).le))]
    have hle := hdm_le m j
    have hsub : ((dm m j).1 : ℝ) - (t j : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ m := by linarith
    simpa [inv_pow] using hsub
  let Em (m : ℕ) : Set (DyadicTime → X) := {Y | ∀ j : Fin (n + 1), Y (dm m j) = xs j}
  have hEm_meas (m : ℕ) : MeasurableSet (Em m) := by
    rw [show Em m = ⋂ j : Fin (n + 1), (fun Y : DyadicTime → X ↦ Y (dm m j)) ⁻¹' {xs j} by
      ext Y; simp [Em]]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.of_discrete.preimage (measurable_pi_apply _)
  have hlim_prob : Tendsto (fun m ↦ μ.real (Em m)) atTop (𝓝 (μ.real F)) := by
    have hF_meas : MeasurableSet F := hE_meas.preimage hΦ
    have h1 (m : ℕ) : μ.real (Em m) = ∫ Y, (Em m).indicator (1 : (DyadicTime → X) → ℝ) Y ∂μ :=
      (integral_indicator_one (hEm_meas m)).symm
    rw [← integral_indicator_one hF_meas]; simp_rw [h1]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (measurable_const.indicator (hEm_meas m)).aestronglyMeasurable) (integrable_const 1)
      (fun m ↦ Eventually.of_forall fun Y ↦ by by_cases h : Y ∈ Em m <;> simp [Set.indicator, h]) ?_
    filter_upwards [hae_good] with Y hY
    have hev_all : ∀ j : Fin (n + 1), ∀ᶠ m in atTop, Y (dm m j) = cadlagMod x₀ Y (t j) := by
      intro j; obtain ⟨δ, hδ, x_R, hxR⟩ := goodDyadic_right_const hY (t j)
      rw [cadlagMod_eq_of_eventually x₀ hY ((eventually_dyadicRightApprox_lt
        (lt_add_of_pos_right (t j) hδ)).mono fun m hm ↦ hxR _ (dyadicRightApprox_gt m _) hm)]
      have hlim0 : Tendsto (fun m : ℕ ↦ ((j.1 + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ m) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num)).const_mul ((j.1 + 1 : ℕ) : ℝ)
      filter_upwards [(tendsto_order.mp hlim0).2 (δ : ℝ) hδ] with m hm
      have hle := hdm_le m j; have hlt_coe : ((dm m j).1 : ℝ) < (t j : ℝ) + (δ : ℝ) := by linarith
      exact hxR (dm m j) (hdm_gt m j) (NNReal.coe_lt_coe.mp (by push_cast; exact hlt_coe))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_all.mpr hev_all] with m hm
    have hiff : Y ∈ Em m ↔ Y ∈ F := by simp only [Em, F, Set.mem_ofPred_eq, hm]
    by_cases hYF : Y ∈ F <;> simp [hYF, hiff]
  have hlim_rhs : Tendsto (fun m ↦ μ.real (Em m)) atTop
      (𝓝 (ν₀ (xs 0) * ∏ j : Fin n, W (t j.castSucc) (t j.succ) (xs j.castSucc) (xs j.succ))) := by
    have hform (m : ℕ) : μ.real (Em m) =
        (∑ x : X, ν₀ x * W 0 (dm m 0).1 x (xs 0)) *
          ∏ j : Fin n, W (dm m j.castSucc).1 (dm m j.succ).1 (xs j.castSucc) (xs j.succ) :=
      dyadicProjectiveLimit_strictMono_real x₀ hν_nn hν_sum hW (hdm_strict m) xs
    simp_rw [hform]
    have hentry {s_seq t_seq : ℕ → ℝ≥0} {s₀ t₀ : ℝ≥0} (hle : ∀ m, s_seq m ≤ t_seq m)
        (hs : Tendsto s_seq atTop (𝓝 s₀)) (ht' : Tendsto t_seq atTop (𝓝 t₀)) (x y : X) :
        Tendsto (fun m ↦ W (s_seq m) (t_seq m) x y) atTop (𝓝 (W s₀ t₀ x y)) := by
      have hp_tendsto :
          Tendsto (fun m ↦ (⟨(s_seq m, t_seq m), hle m⟩ : { p : ℝ≥0 × ℝ≥0 // p.1 ≤ p.2 }))
            atTop (𝓝 ⟨(s₀, t₀), le_of_tendsto_of_tendsto hs ht' (Eventually.of_forall hle)⟩) :=
        tendsto_subtype_rng.mpr (hs.prodMk_nhds ht')
      exact (((continuous_apply y).comp
        ((continuous_apply x).comp hW.continuous_le)).tendsto _).comp hp_tendsto
    have hsum_t (s : Finset X) (f : X → ℕ → ℝ) (l : X → ℝ)
        (hf : ∀ i, Tendsto (f i) atTop (𝓝 (l i))) :
        Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, l i)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
    have hprod_t (s : Finset (Fin n)) (f : Fin n → ℕ → ℝ) (l : Fin n → ℝ)
        (hf : ∀ i, Tendsto (f i) atTop (𝓝 (l i))) :
        Tendsto (fun m ↦ ∏ i ∈ s, f i m) atTop (𝓝 (∏ i ∈ s, l i)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hf a).mul ih
    have heval : ∑ x : X, ν₀ x * W 0 (t 0) x (xs 0) = ν₀ (xs 0) := by
      rw [ht0, hW.self_eq_one 0, Finset.sum_eq_single (xs 0)
        (fun x _ hx ↦ by simp [Matrix.one_apply_ne hx]) (by simp)]; simp
    have h1 : Tendsto (fun m ↦ ∑ x : X, ν₀ x * W 0 (dm m 0).1 x (xs 0)) atTop (𝓝 (ν₀ (xs 0))) :=
      heval ▸ hsum_t Finset.univ (fun x m ↦ ν₀ x * W 0 (dm m 0).1 x (xs 0))
        (fun x ↦ ν₀ x * W 0 (t 0) x (xs 0)) fun x ↦ tendsto_const_nhds.mul
          (hentry (fun _ ↦ zero_le) tendsto_const_nhds (hdm_tendsto 0) x (xs 0))
    exact h1.mul (hprod_t Finset.univ
      (fun j m ↦ W (dm m j.castSucc).1 (dm m j.succ).1 (xs j.castSucc) (xs j.succ))
      (fun j ↦ W (t j.castSucc) (t j.succ) (xs j.castSucc) (xs j.succ)) fun j ↦
        hentry (fun m ↦ (hdm_strict m).monotone (Fin.castSucc_le_succ j))
          (hdm_tendsto j.castSucc) (hdm_tendsto j.succ) (xs j.castSucc) (xs j.succ))
  rw [hPF]; exact tendsto_nhds_unique hlim_prob hlim_rhs

open scoped Matrix.Norms.Operator in
/-- **Stochastic cocycle of a bounded Carathéodory Markov evolution**: if `a : ℝ → Matrix X X ℝ`
is measurable with `(a u).IsMarkovGenerator` and `‖a u‖ ≤ B` for all `0 ≤ u`, then
`(s, t) ↦ Matrix.markovEvolution a s t` is a stochastic cocycle on `ℝ≥0`. -/
theorem isStochasticCocycle_markovEvolution {X : Type*} [Fintype X] [DecidableEq X]
    {a : ℝ → Matrix X X ℝ} (hmeas : Measurable a) (hgen : ∀ u, 0 ≤ u → (a u).IsMarkovGenerator)
    {B : ℝ} (hB : ∀ u, 0 ≤ u → ‖a u‖ ≤ B) :
    IsStochasticCocycle (fun s t : ℝ≥0 ↦ Matrix.markovEvolution a s t) := by
  have hB_nn : 0 ≤ B := (norm_nonneg (a 0)).trans (hB 0 le_rfl)
  have ha : Matrix.IsLocallyIntegrableGenerator a := by
    refine ⟨hmeas, hgen, fun T _ ↦ ⟨(Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _
      fun _ _ ↦ hmeas.eval_matrix).aestronglyMeasurable.restrict,
      .restrict_of_bounded (C := (Fintype.card X : ℝ) * B) measure_Icc_lt_top ?_⟩⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hQu := hgen u hu.1
    rw [Real.norm_eq_abs, abs_of_nonneg (Matrix.totalOffDiagRate_nonneg hQu.isMetzler),
      Matrix.totalOffDiagRate_eq_sum_departureRate]
    calc ∑ i : X, Matrix.departureRate (a u) i
        ≤ ∑ _i : X, B := Finset.sum_le_sum fun i _ ↦ by
          rw [hQu.departureRate_eq_neg_diag i]
          have hrow := Matrix.norm_apply_le_linfty_opNorm (a u) i i
          rw [Real.norm_eq_abs, abs_of_nonpos (hQu.diag_nonpos i)] at hrow
          exact hrow.trans (hB u hu.1)
      _ = (Fintype.card X : ℝ) * B := by simp
  have hord : ∀ {s₁ t₁ s₂ t₂ : ℝ}, 0 ≤ s₁ → s₁ ≤ t₁ → s₁ ≤ s₂ → s₂ ≤ t₂ →
      ‖Matrix.markovEvolution a s₁ t₁ - Matrix.markovEvolution a s₂ t₂‖ ≤
        ((s₂ - s₁) + |t₁ - t₂|) * B := by
    intro s₁ t₁ s₂ t₂ hs₁ hst₁ hs₁₂ hst₂
    rcases lt_or_ge t₁ s₂ with ht₁s₂ | hs₂t₁
    · have h1 := Matrix.norm_markovEvolution_sub_one_le ha hB_nn hs₁ hst₁
        fun u hu ↦ hB u (hs₁.trans hu.1)
      have h2 := Matrix.norm_markovEvolution_sub_one_le ha hB_nn (hs₁.trans hs₁₂) hst₂
        fun u hu ↦ hB u ((hs₁.trans hs₁₂).trans hu.1)
      have htri : ‖Matrix.markovEvolution a s₁ t₁ - Matrix.markovEvolution a s₂ t₂‖ ≤
          ‖Matrix.markovEvolution a s₁ t₁ - 1‖ + ‖Matrix.markovEvolution a s₂ t₂ - 1‖ := by
        rw [← norm_sub_rev 1 (Matrix.markovEvolution a s₂ t₂)]
        simpa [sub_add_sub_cancel] using
          norm_add_le (Matrix.markovEvolution a s₁ t₁ - 1) (1 - Matrix.markovEvolution a s₂ t₂)
      rw [abs_of_neg (sub_neg.mpr (ht₁s₂.trans_le hst₂))]; nlinarith
    · have hleft : ‖Matrix.markovEvolution a s₁ t₁ - Matrix.markovEvolution a s₂ t₁‖ ≤
          (s₂ - s₁) * B := by
        rw [← Matrix.markovEvolution_comp ha hs₁ hs₁₂ hs₂t₁,
          show Matrix.markovEvolution a s₁ s₂ * Matrix.markovEvolution a s₂ t₁ -
              Matrix.markovEvolution a s₂ t₁ =
            (Matrix.markovEvolution a s₁ s₂ - 1) * Matrix.markovEvolution a s₂ t₁ by noncomm_ring]
        exact (Matrix.linfty_opNorm_mul _ _).trans (((mul_le_mul_of_nonneg_left
          (Matrix.linfty_opNorm_le_one_of_isStochasticMatrix
            (Matrix.isStochasticMatrix_markovEvolution ha (hs₁.trans hs₁₂) hs₂t₁))
          (norm_nonneg _)).trans_eq (mul_one _)).trans
          (Matrix.norm_markovEvolution_sub_one_le ha hB_nn hs₁ hs₁₂
            fun u hu ↦ hB u (hs₁.trans hu.1)))
      have hright_of_le : ∀ {u₁ u₂ : ℝ}, s₂ ≤ u₁ → u₁ ≤ u₂ →
          ‖Matrix.markovEvolution a s₂ u₁ - Matrix.markovEvolution a s₂ u₂‖ ≤ (u₂ - u₁) * B := by
        intro u₁ u₂ hsu₁ hu₁₂
        rw [← Matrix.markovEvolution_comp ha (hs₁.trans hs₁₂) hsu₁ hu₁₂,
          show Matrix.markovEvolution a s₂ u₁ -
              Matrix.markovEvolution a s₂ u₁ * Matrix.markovEvolution a u₁ u₂ =
            Matrix.markovEvolution a s₂ u₁ * (1 - Matrix.markovEvolution a u₁ u₂) by noncomm_ring]
        refine (Matrix.linfty_opNorm_mul _ _).trans (((mul_le_mul_of_nonneg_right
          (Matrix.linfty_opNorm_le_one_of_isStochasticMatrix
            (Matrix.isStochasticMatrix_markovEvolution ha (hs₁.trans hs₁₂) hsu₁))
          (norm_nonneg _)).trans_eq (one_mul _)).trans ?_)
        rw [norm_sub_rev]
        exact Matrix.norm_markovEvolution_sub_one_le ha hB_nn ((hs₁.trans hs₁₂).trans hsu₁) hu₁₂
          fun u hu ↦ hB u (((hs₁.trans hs₁₂).trans hsu₁).trans hu.1)
      have hright : ‖Matrix.markovEvolution a s₂ t₁ - Matrix.markovEvolution a s₂ t₂‖ ≤
          |t₁ - t₂| * B := by
        rcases le_total t₁ t₂ with ht₁₂ | ht₂₁
        · rw [abs_of_nonpos (sub_nonpos.mpr ht₁₂), neg_sub]; exact hright_of_le hs₂t₁ ht₁₂
        · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr ht₂₁)]; exact hright_of_le hst₂ ht₂₁
      have htri2 : ‖Matrix.markovEvolution a s₁ t₁ - Matrix.markovEvolution a s₂ t₂‖ ≤
          ‖Matrix.markovEvolution a s₁ t₁ - Matrix.markovEvolution a s₂ t₁‖ +
            ‖Matrix.markovEvolution a s₂ t₁ - Matrix.markovEvolution a s₂ t₂‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (Matrix.markovEvolution a s₁ t₁ - Matrix.markovEvolution a s₂ t₁)
            (Matrix.markovEvolution a s₂ t₁ - Matrix.markovEvolution a s₂ t₂)
      exact (htri2.trans (add_le_add hleft hright)).trans_eq (by ring)
  have hlip_pair (p q : { p : ℝ≥0 × ℝ≥0 // p.1 ≤ p.2 }) :
      ‖Matrix.markovEvolution a p.1.1 p.1.2 - Matrix.markovEvolution a q.1.1 q.1.2‖ ≤
        (|(p.1.1 : ℝ) - (q.1.1 : ℝ)| + |(p.1.2 : ℝ) - (q.1.2 : ℝ)|) * B := by
    rcases le_total p.1.1 q.1.1 with hpq | hqp
    · rw [abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hpq)), neg_sub]
      exact hord p.1.1.coe_nonneg (NNReal.coe_le_coe.mpr p.2) (NNReal.coe_le_coe.mpr hpq)
        (NNReal.coe_le_coe.mpr q.2)
    · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hqp)),
        abs_sub_comm (p.1.2 : ℝ)]
      exact hord q.1.1.coe_nonneg (NNReal.coe_le_coe.mpr q.2) (NNReal.coe_le_coe.mpr hqp)
        (NNReal.coe_le_coe.mpr p.2)
  refine
    { self_eq_one := fun s ↦ Matrix.markovEvolution_self a s
      isStochasticMatrix := fun s t hst ↦
        Matrix.isStochasticMatrix_markovEvolution ha s.coe_nonneg (NNReal.coe_le_coe.mpr hst)
      mul_eq := fun r s t hrs hst ↦
        Matrix.markovEvolution_comp ha r.coe_nonneg (NNReal.coe_le_coe.mpr hrs)
          (NNReal.coe_le_coe.mpr hst)
      continuous_le := continuous_matrix fun i j ↦ Metric.continuous_iff.mpr fun p ε hε ↦ by
        refine ⟨ε / (2 * (B + 1)), div_pos hε (by positivity), fun q hpq ↦ ?_⟩
        have hd1 : |(q.1.1 : ℝ) - (p.1.1 : ℝ)| < ε / (2 * (B + 1)) :=
          (le_max_left _ _).trans_lt hpq
        have hd2 : |(q.1.2 : ℝ) - (p.1.2 : ℝ)| < ε / (2 * (B + 1)) :=
          (le_max_right _ _).trans_lt hpq
        have hentry : |Matrix.markovEvolution a q.1.1 q.1.2 i j -
            Matrix.markovEvolution a p.1.1 p.1.2 i j| ≤
            (|(q.1.1 : ℝ) - (p.1.1 : ℝ)| + |(q.1.2 : ℝ) - (p.1.2 : ℝ)|) * B :=
          (Matrix.norm_apply_le_linfty_opNorm _ i j).trans (hlip_pair q p)
        rw [Real.dist_eq]
        have hsum_lt : |(q.1.1 : ℝ) - (p.1.1 : ℝ)| + |(q.1.2 : ℝ) - (p.1.2 : ℝ)| <
            ε / (B + 1) := (add_lt_add hd1 hd2).trans_eq (by field_simp; ring)
        have hmul_lt : (ε / (B + 1)) * B < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < B + 1)]; nlinarith
        exact hentry.trans_lt ((mul_le_mul_of_nonneg_right hsum_lt.le hB_nn).trans_lt hmul_lt)
      exists_diag_sub_le := ⟨B, hB_nn, fun s t hst x ↦ by
        have h1 : 1 - Matrix.markovEvolution a s t x x ≤ ‖Matrix.markovEvolution a s t - 1‖ := by
          have hn := Matrix.norm_apply_le_linfty_opNorm (Matrix.markovEvolution a s t - 1) x x
          rw [Matrix.sub_apply, Matrix.one_apply_eq, Real.norm_eq_abs] at hn
          linarith [neg_abs_le (Matrix.markovEvolution a s t x x - 1)]
        exact (h1.trans (Matrix.norm_markovEvolution_sub_one_le ha hB_nn s.coe_nonneg
          (NNReal.coe_le_coe.mpr hst) fun u hu ↦ hB u (s.coe_nonneg.trans hu.1))).trans_eq
          (mul_comm _ _)⟩ }

open scoped Matrix.Norms.Operator in
/-- **Càdlàg path-law realization of a bounded Carathéodory Markov evolution**. -/
theorem exists_cadlag_measure_markovEvolution {X : Type*} [Fintype X] [DecidableEq X]
    [TopologicalSpace X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {ν₀ : X → ℝ} (hν_nn : ∀ x, 0 ≤ ν₀ x) (hν_sum : ∑ x, ν₀ x = 1)
    {a : ℝ → Matrix X X ℝ} (hmeas : Measurable a) (hgen : ∀ u, 0 ≤ u → (a u).IsMarkovGenerator)
    {B : ℝ} (hB : ∀ u, 0 ≤ u → ‖a u‖ ≤ B) :
    ∃ P : Measure { ω : ℝ≥0 → X // IsCadlag ω }, IsProbabilityMeasure P ∧
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t → t 0 = 0 → ∀ xs : Fin (n + 1) → X,
        P.real {ω | ∀ j : Fin (n + 1), ω.1 (t j) = xs j} =
          ν₀ (xs 0) * ∏ j : Fin n,
            Matrix.markovEvolution a (t j.castSucc) (t j.succ) (xs j.castSucc) (xs j.succ) :=
  exists_cadlag_measure_of_stochasticCocycle hν_nn hν_sum
    (isStochasticCocycle_markovEvolution hmeas hgen hB)

/-- **Stochastic cocycle of a homogeneous Markov generator exponential** `(s, t) ↦ exp ((t - s) Q)`.
-/
theorem isStochasticCocycle_exp_generator {X : Type*} [Fintype X] [DecidableEq X]
    {Q : Matrix X X ℝ} (hQ : Q.IsMarkovGenerator) :
    IsStochasticCocycle (fun s t : ℝ≥0 ↦ NormedSpace.exp (((t : ℝ) - (s : ℝ)) • Q)) := by
  open scoped Matrix.Norms.Operator in
  have hM := isStochasticCocycle_markovEvolution (a := fun _ ↦ Q) measurable_const
    (fun _ _ ↦ hQ) (fun _ _ ↦ le_refl ‖Q‖)
  have heq : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      NormedSpace.exp (((t : ℝ) - (s : ℝ)) • Q) = Matrix.markovEvolution (fun _ ↦ Q) s t :=
    fun s t hst ↦ (Matrix.markovEvolution_const hQ s.coe_nonneg (NNReal.coe_le_coe.mpr hst)).symm
  refine
    { self_eq_one := fun s ↦ by simp
      isStochasticMatrix := fun s t hst ↦ heq hst ▸ hM.isStochasticMatrix hst
      mul_eq := fun r s t hrs hst ↦ by
        rw [heq hrs, heq hst, heq (hrs.trans hst)]; exact hM.mul_eq hrs hst
      continuous_le := hM.continuous_le.congr fun p ↦ (heq p.2).symm
      exists_diag_sub_le := by
        obtain ⟨B, hB0, hB⟩ := hM.exists_diag_sub_le
        exact ⟨B, hB0, fun s t hst x ↦ by rw [heq hst]; exact hB hst x⟩ }

/-- **Homogeneous continuous-time Markov chain càdlàg path-law realization** for a Markov generator
`Q`. -/
theorem exists_cadlag_measure_exp_generator {X : Type*} [Fintype X] [DecidableEq X]
    [TopologicalSpace X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {ν₀ : X → ℝ} (hν_nn : ∀ x, 0 ≤ ν₀ x) (hν_sum : ∑ x, ν₀ x = 1)
    {Q : Matrix X X ℝ} (hQ : Q.IsMarkovGenerator) :
    ∃ P : Measure { ω : ℝ≥0 → X // IsCadlag ω }, IsProbabilityMeasure P ∧
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t → t 0 = 0 → ∀ xs : Fin (n + 1) → X,
        P.real {ω | ∀ j : Fin (n + 1), ω.1 (t j) = xs j} =
          ν₀ (xs 0) * ∏ j : Fin n,
            NormedSpace.exp (((t j.succ : ℝ) - (t j.castSucc : ℝ)) • Q)
              (xs j.castSucc) (xs j.succ) :=
  exists_cadlag_measure_of_stochasticCocycle hν_nn hν_sum (isStochasticCocycle_exp_generator hQ)

end StochasticCocycleRealization


/-! ### 2. Two-state cocycle realization and sharpness witnesses -/

section TwoStateCocycleWitnesses
/-- The symmetric two-state flip generator `Matrix.flipGeneratorFinTwo` induces a stochastic
cocycle `(s, t) ↦ exp ((t - s) • flipGeneratorFinTwo)`. -/
theorem isStochasticCocycle_exp_flipGeneratorFinTwo :
    IsStochasticCocycle
      (fun s t : ℝ≥0 ↦ NormedSpace.exp (((t : ℝ) - (s : ℝ)) • Matrix.flipGeneratorFinTwo)) :=
  isStochasticCocycle_exp_generator Matrix.isMarkovGenerator_flipGeneratorFinTwo

/-- Non-vacuity witness for `exists_cadlag_measure_exp_generator` on `Fin 2`: starting at `0`, the
càdlàg path law of `Matrix.flipGeneratorFinTwo` assigns strictly positive probability to
`{ω | ω 0 = 0 ∧ ω 1 = 1}`. -/
theorem exists_cadlag_measure_flipGeneratorFinTwo :
    ∃ P : Measure { ω : ℝ≥0 → Fin 2 // IsCadlag ω }, IsProbabilityMeasure P ∧
      0 < P.real {ω | ω.1 0 = 0 ∧ ω.1 1 = 1} := by
  let ν₀ : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 else 0
  obtain ⟨P, hP_prob, hP_marg⟩ := exists_cadlag_measure_exp_generator
    (ν₀ := ν₀) (fun x ↦ by fin_cases x <;> simp [ν₀]) (by simp [ν₀])
    Matrix.isMarkovGenerator_flipGeneratorFinTwo
  refine ⟨P, hP_prob, ?_⟩
  have hmono : Monotone (![(0 : ℝ≥0), 1] : Fin 2 → ℝ≥0) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have heq_set : {ω : { ω : ℝ≥0 → Fin 2 // IsCadlag ω } | ω.1 0 = 0 ∧ ω.1 1 = 1} =
      {ω | ∀ j : Fin 2, ω.1 (![(0 : ℝ≥0), 1] j) = ![(0 : Fin 2), 1] j} := by
    ext ω; simp [Fin.forall_fin_two]
  rw [heq_set, hP_marg 1 ![(0 : ℝ≥0), 1] hmono rfl ![(0 : Fin 2), 1]]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, ν₀, ↓reduceIte, one_mul]
  change 0 < NormedSpace.exp (((1 : ℝ) - (0 : ℝ)) • Matrix.flipGeneratorFinTwo) 0 1; rw [sub_zero]
  have hsum := Matrix.hasSum_exp_smul_uniformizedChain_apply
    Matrix.flipGeneratorFinTwo one_ne_zero 1 0 1
  have hnn : ∀ n : ℕ, 0 ≤ Real.exp (-(1 * 1)) * ((1 * 1) ^ n / (n.factorial : ℝ)) *
      (Matrix.uniformizedChain Matrix.flipGeneratorFinTwo 1 ^ n) 0 1 := fun n ↦
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) (by positivity))
      ((Matrix.isStochasticMatrix_uniformizedChain_pow
        Matrix.isMarkovGenerator_flipGeneratorFinTwo one_pos
        (fun i ↦ by rw [Matrix.departureRate_flipGeneratorFinTwo]) n).nonneg 0 1)
  have hle : ∑ n ∈ ({1} : Finset ℕ),
      Real.exp (-(1 * 1)) * ((1 * 1) ^ n / (n.factorial : ℝ)) *
        (Matrix.uniformizedChain Matrix.flipGeneratorFinTwo 1 ^ n) 0 1 ≤
      NormedSpace.exp ((1 : ℝ) • Matrix.flipGeneratorFinTwo) 0 1 :=
    sum_le_hasSum ({1} : Finset ℕ) (fun j _ ↦ hnn j) hsum
  simp only [Finset.sum_singleton, pow_one, Matrix.uniformizedChain_flipGeneratorFinTwo_one] at hle
  have hterm : 0 < Real.exp (-(1 * 1)) * ((1 * 1) / ((1 : ℕ).factorial : ℝ)) *
      swapMatrixFinTwo 0 1 := by simp [swapMatrixFinTwo_apply, Real.exp_pos]
  exact hterm.trans_le hle

/-- Discontinuous rank-one projection cocycle on `Fin 2`: identity at `s = t` and projection onto
state `0` for `s ≠ t`. -/
noncomputable def discontinuousProjCocycleFinTwo (s t : ℝ≥0) : Matrix (Fin 2) (Fin 2) ℝ :=
  if s = t then 1 else Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Sharpness of continuity and linear holding bounds in `IsStochasticCocycle`:
`discontinuousProjCocycleFinTwo` satisfies `W s s = 1`, row-stochasticity, and `W r s * W s t =
W r t` for all `r ≤ s ≤ t`, yet fails `IsStochasticCocycle`. -/
theorem not_isStochasticCocycle_discontinuousProjCocycleFinTwo :
    (∀ s, discontinuousProjCocycleFinTwo s s = 1) ∧
      (∀ ⦃s t⦄, s ≤ t → IsStochasticMatrix (discontinuousProjCocycleFinTwo s t)) ∧
      (∀ ⦃r s t⦄, r ≤ s → s ≤ t →
        discontinuousProjCocycleFinTwo r s * discontinuousProjCocycleFinTwo s t =
          discontinuousProjCocycleFinTwo r t) ∧
      ¬ IsStochasticCocycle discontinuousProjCocycleFinTwo := by
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hM_sq : M₀ * M₀ = M₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₀, Matrix.mul_apply]
  refine ⟨fun s ↦ by simp [discontinuousProjCocycleFinTwo], fun s t _ ↦ ?_,
    fun r s t hrs hst ↦ ?_, fun hcoc ↦ ?_⟩
  · by_cases h : s = t
    · simp only [discontinuousProjCocycleFinTwo, h, ↓reduceIte]; rw [isStochasticMatrix_iff]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp
      · fin_cases i <;> simp [Matrix.one_apply]
    · simp only [discontinuousProjCocycleFinTwo, h, ↓reduceIte]; rw [isStochasticMatrix_iff]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp
      · fin_cases i <;> simp
  · rcases eq_or_lt_of_le hrs with rfl | hrs_lt
    · simp [discontinuousProjCocycleFinTwo]
    · rcases eq_or_lt_of_le hst with rfl | hst_lt
      · simp [discontinuousProjCocycleFinTwo]
      · simp [discontinuousProjCocycleFinTwo, hrs_lt.ne, hst_lt.ne, (hrs_lt.trans hst_lt).ne, M₀,
          hM_sq]
  · obtain ⟨B, hB_nn, hB⟩ := hcoc.exists_diag_sub_le
    let t : ℝ≥0 := Real.toNNReal ((B + 2)⁻¹)
    have ht_coe : (t : ℝ) = (B + 2)⁻¹ := Real.coe_toNNReal _ (by positivity)
    have ht_ne : (0 : ℝ≥0) ≠ t := fun h0 ↦ by
      have : (0 : ℝ) = (B + 2)⁻¹ := by rw [← ht_coe, ← h0]; rfl
      exact (inv_ne_zero (by positivity : B + 2 ≠ 0)) this.symm
    have hineq := hB (zero_le : (0 : ℝ≥0) ≤ t) 1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [discontinuousProjCocycleFinTwo, ht_ne, ↓reduceIte, Matrix.of_apply, h10,
      sub_zero, NNReal.coe_zero, ht_coe] at hineq
    have hlt : B * (B + 2)⁻¹ < 1 := (mul_inv_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
end TwoStateCocycleWitnesses

end PaperLib.ProbabilityTheory
