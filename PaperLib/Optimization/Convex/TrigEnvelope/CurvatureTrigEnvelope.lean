module

public import PaperLib.Optimization.Convex.TrigEnvelope.CosineCurvature

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Curvature-Aware Polyhedral Trigonometric Convex Envelopes

Curvature-aware polyhedral convex envelopes `PaperLib.Optimization.InPolyCosEnvelope` and
`PaperLib.Optimization.InPolySinEnvelope` for univariate cosine and sine functions on arbitrary
intervals `[L, U]` with `L < U` and `U - L ≤ π`, including intervals containing an interior
inflection point.

## Main definitions

- `PaperLib.Optimization.InPolyCosEnvelope`: curvature-aware polyhedral cosine envelope membership
  on `[L, U]` with `Ntan` tangent lines.
- `PaperLib.Optimization.InPolySinEnvelope`: curvature-aware polyhedral sine envelope membership
  on `[L, U]` via the phase shift `x ↦ x - π / 2`.

## Main results

- `PaperLib.Optimization.inPolyCosEnvelope_neg_iff`,
  `PaperLib.Optimization.inPolyCosEnvelope_iff_of_nonneg`,
  `PaperLib.Optimization.inPolyCosEnvelope_iff_of_nonpos`,
  `PaperLib.Optimization.inPolyCosEnvelope_iff_of_convexConcave`,
  `PaperLib.Optimization.inPolyCosEnvelope_iff_of_concaveConvex`,
  `PaperLib.Optimization.inPolySinEnvelope_iff`: reflection symmetry and regime reductions.
- `PaperLib.Optimization.cos_mem_inPolyCosEnvelope`,
  `PaperLib.Optimization.convex_setOf_inPolyCosEnvelope`,
  `PaperLib.Optimization.convex_inPolyCosEnvelope`,
  `PaperLib.Optimization.sin_mem_inPolySinEnvelope`,
  `PaperLib.Optimization.convex_inPolySinEnvelope`: pointwise soundness and planar convexity of
  the polyhedral cosine and sine envelopes.

## References

- Mohit Tawarmalani and Nikolaos V. Sahinidis, *Convexification and Global Optimization in
  Continuous and Mixed-Integer Nonlinear Programming*, Springer, 2002,
  DOI `10.1007/978-1-4757-3532-1`, ISBN `9781441952356`.
- R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI `10.1515/9781400873173`, ISBN `0-691-08069-0`.
- Hassan Hijazi, Carleton Coffrin, and Pascal Van Hentenryck, "Convex quadratic relaxations for
  mixed-integer nonlinear programs in power systems", *Mathematical Programming Computation* 9
  (2016), 321–367, DOI `10.1007/s12532-016-0112-z`.
- Carleton Coffrin, Hassan L. Hijazi, and Pascal Van Hentenryck, "The QC Relaxation: A Theoretical
  and Computational Study on Optimal Power Flow", *IEEE Transactions on Power Systems* 31 (2015),
  3008–3018, DOI `10.1109/tpwrs.2015.2463111`.
- Garth P. McCormick, "Computability of global solutions to factorable nonconvex programs: Part I —
  Convex underestimating problems", *Mathematical Programming* 10 (1976), 147–175,
  DOI `10.1007/bf01580665`.
-/

public section

namespace PaperLib.Optimization

private lemma affine_combo_poly {a b m x₀ y₀ x₁ x₂ : ℝ} (hab : a + b = 1) :
    a * (m * (x₁ - x₀) + y₀) + b * (m * (x₂ - x₀) + y₀) =
      m * ((a * x₁ + b * x₂) - x₀) + y₀ := by
  calc
    a * (m * (x₁ - x₀) + y₀) + b * (m * (x₂ - x₀) + y₀)
        = m * (a * x₁ + b * x₂) + (a + b) * (y₀ - m * x₀) := by ring
    _ = m * ((a * x₁ + b * x₂) - x₀) + y₀ := by rw [hab]; ring

private lemma affine_le_snd_combo_poly {a b m x₀ y₀ : ℝ} {p q : ℝ × ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hp : m * (p.1 - x₀) + y₀ ≤ p.2) (hq : m * (q.1 - x₀) + y₀ ≤ q.2) :
    m * ((a * p.1 + b * q.1) - x₀) + y₀ ≤ a * p.2 + b * q.2 := by
  have hid := affine_combo_poly (m := m) (x₀ := x₀) (y₀ := y₀) (x₁ := p.1) (x₂ := q.1) hab
  linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

private lemma snd_le_affine_combo_poly {a b m x₀ y₀ : ℝ} {p q : ℝ × ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hp : p.2 ≤ m * (p.1 - x₀) + y₀) (hq : q.2 ≤ m * (q.1 - x₀) + y₀) :
    a * p.2 + b * q.2 ≤ m * ((a * p.1 + b * q.1) - x₀) + y₀ := by
  have hid := affine_combo_poly (m := m) (x₀ := x₀) (y₀ := y₀) (x₁ := p.1) (x₂ := q.1) hab
  linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

/-! ### Curvature-aware polyhedral cosine and sine envelopes -/

section PolyEnvelopes

/-- Curvature-aware polyhedral cosine envelope membership on `[L, U]` with `Ntan` tangent lines
(requiring `L < U`, `U - L ≤ π`, and `0 < Ntan`). -/
@[expose] def InPolyCosEnvelope (L U : ℝ) (Ntan : ℕ) (x c : ℝ) : Prop :=
  L < U ∧ U - L ≤ Real.pi ∧ 0 < Ntan ∧
  ((∀ t ∈ Set.Icc L U, 0 ≤ Real.cos t) →
    cosSecant L U x ≤ c ∧ ∀ i : Fin Ntan, c ≤ cosTangent (unifGrid L U Ntan i) x) ∧
  ((∀ t ∈ Set.Icc L U, Real.cos t ≤ 0) →
    c ≤ cosSecant L U x ∧ ∀ i : Fin Ntan, cosTangent (unifGrid L U Ntan i) x ≤ c) ∧
  (∀ r, IsCosConvexConcave L U r →
    (Real.cos L ≤ cosTangent U L →
      ∀ Rhi ∈ Set.Ioc r U, cosTangent Rhi L = Real.cos L →
        ∀ i : Fin Ntan, c ≤ cosTangent (unifGrid Rhi U Ntan i) x) ∧
    (cosTangent U L < Real.cos L → c ≤ cosSecant L U x) ∧
    (cosTangent L U ≤ Real.cos U →
      ∀ Rlo ∈ Set.Ico L r, cosTangent Rlo U = Real.cos U →
        ∀ i : Fin Ntan, cosTangent (unifGrid L Rlo Ntan i) x ≤ c) ∧
    (Real.cos U < cosTangent L U → cosSecant L U x ≤ c)) ∧
  (∀ r, IsCosConcaveConvex L U r →
    (Real.cos U ≤ cosTangent L U →
      ∀ Rhi ∈ Set.Ico L r, cosTangent Rhi U = Real.cos U →
        ∀ i : Fin Ntan, c ≤ cosTangent (unifGrid L Rhi Ntan i) x) ∧
    (cosTangent L U < Real.cos U → c ≤ cosSecant L U x) ∧
    (cosTangent U L ≤ Real.cos L →
      ∀ Rlo ∈ Set.Ioc r U, cosTangent Rlo L = Real.cos L →
        ∀ i : Fin Ntan, cosTangent (unifGrid Rlo U Ntan i) x ≤ c) ∧
    (Real.cos L < cosTangent U L → cosSecant L U x ≤ c))

/-- Definitional unfolding lemma for `InPolyCosEnvelope`. -/
theorem inPolyCosEnvelope_def (L U : ℝ) (Ntan : ℕ) (x c : ℝ) :
    InPolyCosEnvelope L U Ntan x c ↔
      L < U ∧ U - L ≤ Real.pi ∧ 0 < Ntan ∧
      ((∀ t ∈ Set.Icc L U, 0 ≤ Real.cos t) →
        cosSecant L U x ≤ c ∧ ∀ i : Fin Ntan, c ≤ cosTangent (unifGrid L U Ntan i) x) ∧
      ((∀ t ∈ Set.Icc L U, Real.cos t ≤ 0) →
        c ≤ cosSecant L U x ∧ ∀ i : Fin Ntan, cosTangent (unifGrid L U Ntan i) x ≤ c) ∧
      (∀ r, IsCosConvexConcave L U r →
        (Real.cos L ≤ cosTangent U L →
          ∀ Rhi ∈ Set.Ioc r U, cosTangent Rhi L = Real.cos L →
            ∀ i : Fin Ntan, c ≤ cosTangent (unifGrid Rhi U Ntan i) x) ∧
        (cosTangent U L < Real.cos L → c ≤ cosSecant L U x) ∧
        (cosTangent L U ≤ Real.cos U →
          ∀ Rlo ∈ Set.Ico L r, cosTangent Rlo U = Real.cos U →
            ∀ i : Fin Ntan, cosTangent (unifGrid L Rlo Ntan i) x ≤ c) ∧
        (Real.cos U < cosTangent L U → cosSecant L U x ≤ c)) ∧
      (∀ r, IsCosConcaveConvex L U r →
        (Real.cos U ≤ cosTangent L U →
          ∀ Rhi ∈ Set.Ico L r, cosTangent Rhi U = Real.cos U →
            ∀ i : Fin Ntan, c ≤ cosTangent (unifGrid L Rhi Ntan i) x) ∧
        (cosTangent L U < Real.cos U → c ≤ cosSecant L U x) ∧
        (cosTangent U L ≤ Real.cos L →
          ∀ Rlo ∈ Set.Ioc r U, cosTangent Rlo L = Real.cos L →
            ∀ i : Fin Ntan, cosTangent (unifGrid Rlo U Ntan i) x ≤ c) ∧
        (Real.cos L < cosTangent U L → cosSecant L U x ≤ c)) :=
  Iff.rfl

private lemma forall_grid_tangent_neg_iff (a b : ℝ) (Ntan : ℕ) (x : ℝ) (P : ℝ → Prop) :
    (∀ i : Fin Ntan, P (cosTangent (unifGrid (-b) (-a) Ntan i) (-x))) ↔
      (∀ i : Fin Ntan, P (cosTangent (unifGrid a b Ntan i) x)) := by
  constructor
  · intro h i
    have hi := h i.rev
    rwa [← cosTangent_neg (unifGrid (-b) (-a) Ntan i.rev) (-x), neg_neg, unifGrid_neg_rev] at hi
  · intro h i
    have hi := h i.rev
    rw [← unifGrid_neg_rev a b i.rev, Fin.rev_rev] at hi
    have hneg := cosTangent_neg (unifGrid (-b) (-a) Ntan i) (-x)
    rw [neg_neg] at hneg
    rwa [← hneg]

private lemma inPoly_neg_inflection_branch {L U : ℝ} {Ntan : ℕ} {x c : ℝ} :
    (∀ r, IsCosConvexConcave (-U) (-L) r →
      (Real.cos (-U) ≤ cosTangent (-L) (-U) →
        ∀ Rhi ∈ Set.Ioc r (-L), cosTangent Rhi (-U) = Real.cos (-U) →
          ∀ i : Fin Ntan, c ≤ cosTangent (unifGrid Rhi (-L) Ntan i) (-x)) ∧
      (cosTangent (-L) (-U) < Real.cos (-U) → c ≤ cosSecant (-U) (-L) (-x)) ∧
      (cosTangent (-U) (-L) ≤ Real.cos (-L) →
        ∀ Rlo ∈ Set.Ico (-U) r, cosTangent Rlo (-L) = Real.cos (-L) →
          ∀ i : Fin Ntan, cosTangent (unifGrid (-U) Rlo Ntan i) (-x) ≤ c) ∧
      (Real.cos (-L) < cosTangent (-U) (-L) → cosSecant (-U) (-L) (-x) ≤ c)) ↔
    (∀ r, IsCosConcaveConvex L U r →
      (Real.cos U ≤ cosTangent L U →
        ∀ Rhi ∈ Set.Ico L r, cosTangent Rhi U = Real.cos U →
          ∀ i : Fin Ntan, c ≤ cosTangent (unifGrid L Rhi Ntan i) x) ∧
      (cosTangent L U < Real.cos U → c ≤ cosSecant L U x) ∧
      (cosTangent U L ≤ Real.cos L →
        ∀ Rlo ∈ Set.Ioc r U, cosTangent Rlo L = Real.cos L →
          ∀ i : Fin Ntan, cosTangent (unifGrid Rlo U Ntan i) x ≤ c) ∧
      (Real.cos L < cosTangent U L → cosSecant L U x ≤ c)) := by
  simp only [Real.cos_neg, cosTangent_neg, cosSecant_neg]
  constructor
  · intro h r hr
    have hr' := h (-r) ((isCosConcaveConvex_neg_iff L U r).mp hr)
    refine ⟨fun h1 Rhi hmem heq ↦ ?_, hr'.2.1, fun h1 Rlo hmem heq ↦ ?_, hr'.2.2.2⟩
    · have heq' : cosTangent (-Rhi) (-U) = Real.cos U := by
        rw [cosTangent_neg]; exact heq
      have hhi := hr'.1 h1 (-Rhi) ⟨by linarith [hmem.2], by linarith [hmem.1]⟩ heq'
      exact (forall_grid_tangent_neg_iff L Rhi Ntan x (fun y ↦ c ≤ y)).mp (by simpa using hhi)
    · have heq' : cosTangent (-Rlo) (-L) = Real.cos L := by
        rw [cosTangent_neg]; exact heq
      have hlo := hr'.2.2.1 h1 (-Rlo) ⟨by linarith [hmem.2], by linarith [hmem.1]⟩ heq'
      exact (forall_grid_tangent_neg_iff Rlo U Ntan x (fun y ↦ y ≤ c)).mp (by simpa using hlo)
  · intro h r hr
    have hr' := h (-r) ((isCosConcaveConvex_neg_iff L U (-r)).mpr (by simpa using hr))
    refine ⟨fun h1 Rhi hmem heq ↦ ?_, hr'.2.1, fun h1 Rlo hmem heq ↦ ?_, hr'.2.2.2⟩
    · have heq' : cosTangent (-Rhi) U = Real.cos U := by
        have hneg := cosTangent_neg Rhi (-U)
        rw [neg_neg] at hneg
        rwa [hneg]
      have hhi := hr'.1 h1 (-Rhi) ⟨by linarith [hmem.2], by linarith [hmem.1]⟩ heq'
      have hgrid := (forall_grid_tangent_neg_iff L (-Rhi) Ntan x (fun y ↦ c ≤ y)).mpr hhi
      simpa only [neg_neg] using hgrid
    · have heq' : cosTangent (-Rlo) L = Real.cos L := by
        have hneg := cosTangent_neg Rlo (-L)
        rw [neg_neg] at hneg
        rwa [hneg]
      have hlo := hr'.2.2.1 h1 (-Rlo) ⟨by linarith [hmem.2], by linarith [hmem.1]⟩ heq'
      have hgrid := (forall_grid_tangent_neg_iff (-Rlo) U Ntan x (fun y ↦ y ≤ c)).mpr hlo
      simpa only [neg_neg] using hgrid

private lemma inPoly_neg_inflection_branch_rev {L U : ℝ} {Ntan : ℕ} {x c : ℝ} :
    (∀ r, IsCosConcaveConvex (-U) (-L) r →
      (Real.cos (-L) ≤ cosTangent (-U) (-L) →
        ∀ Rhi ∈ Set.Ico (-U) r, cosTangent Rhi (-L) = Real.cos (-L) →
          ∀ i : Fin Ntan, c ≤ cosTangent (unifGrid (-U) Rhi Ntan i) (-x)) ∧
      (cosTangent (-U) (-L) < Real.cos (-L) → c ≤ cosSecant (-U) (-L) (-x)) ∧
      (cosTangent (-L) (-U) ≤ Real.cos (-U) →
        ∀ Rlo ∈ Set.Ioc r (-L), cosTangent Rlo (-U) = Real.cos (-U) →
          ∀ i : Fin Ntan, cosTangent (unifGrid Rlo (-L) Ntan i) (-x) ≤ c) ∧
      (Real.cos (-U) < cosTangent (-L) (-U) → cosSecant (-U) (-L) (-x) ≤ c)) ↔
    (∀ r, IsCosConvexConcave L U r →
      (Real.cos L ≤ cosTangent U L →
        ∀ Rhi ∈ Set.Ioc r U, cosTangent Rhi L = Real.cos L →
          ∀ i : Fin Ntan, c ≤ cosTangent (unifGrid Rhi U Ntan i) x) ∧
      (cosTangent U L < Real.cos L → c ≤ cosSecant L U x) ∧
      (cosTangent L U ≤ Real.cos U →
        ∀ Rlo ∈ Set.Ico L r, cosTangent Rlo U = Real.cos U →
          ∀ i : Fin Ntan, cosTangent (unifGrid L Rlo Ntan i) x ≤ c) ∧
      (Real.cos U < cosTangent L U → cosSecant L U x ≤ c)) := by
  have h := inPoly_neg_inflection_branch (L := -U) (U := -L) (Ntan := Ntan) (x := -x) (c := c)
  simpa only [neg_neg] using h.symm

/-- Exact reflection symmetry of `InPolyCosEnvelope` under `x ↦ -x` and `[L, U] ↦ [-U, -L]`. -/
theorem inPolyCosEnvelope_neg_iff (L U : ℝ) (Ntan : ℕ) (x c : ℝ) :
    InPolyCosEnvelope (-U) (-L) Ntan (-x) c ↔ InPolyCosEnvelope L U Ntan x c := by
  have hpos_iff : (∀ t ∈ Set.Icc (-U) (-L), 0 ≤ Real.cos t) ↔
      (∀ t ∈ Set.Icc L U, 0 ≤ Real.cos t) :=
    ⟨fun h t ht ↦ by simpa using h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      fun h t ht ↦ by simpa using h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have hneg_iff : (∀ t ∈ Set.Icc (-U) (-L), Real.cos t ≤ 0) ↔
      (∀ t ∈ Set.Icc L U, Real.cos t ≤ 0) :=
    ⟨fun h t ht ↦ by simpa using h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      fun h t ht ↦ by simpa using h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  simp only [inPolyCosEnvelope_def]
  constructor
  · rintro ⟨hLU, hpi, hN, h1, h2, h3, h4⟩
    refine ⟨by linarith, by linarith, hN, ?_, ?_,
      inPoly_neg_inflection_branch_rev.mp h4, inPoly_neg_inflection_branch.mp h3⟩
    · intro hp
      have h1' := h1 (hpos_iff.mpr hp)
      rw [cosSecant_neg] at h1'
      exact ⟨h1'.1, (forall_grid_tangent_neg_iff L U Ntan x (fun y ↦ c ≤ y)).mp h1'.2⟩
    · intro hn
      have h2' := h2 (hneg_iff.mpr hn)
      rw [cosSecant_neg] at h2'
      exact ⟨h2'.1, (forall_grid_tangent_neg_iff L U Ntan x (fun y ↦ y ≤ c)).mp h2'.2⟩
  · rintro ⟨hLU, hpi, hN, h1, h2, h3, h4⟩
    refine ⟨by linarith, by linarith, hN, ?_, ?_,
      inPoly_neg_inflection_branch.mpr h4, inPoly_neg_inflection_branch_rev.mpr h3⟩
    · intro hp
      have h1' := h1 (hpos_iff.mp hp)
      rw [← cosSecant_neg] at h1'
      exact ⟨h1'.1, (forall_grid_tangent_neg_iff L U Ntan x (fun y ↦ c ≤ y)).mpr h1'.2⟩
    · intro hn
      have h2' := h2 (hneg_iff.mp hn)
      rw [← cosSecant_neg] at h2'
      exact ⟨h2'.1, (forall_grid_tangent_neg_iff L U Ntan x (fun y ↦ y ≤ c)).mpr h2'.2⟩

/-- Simplification of `InPolyCosEnvelope` in the negative-curvature regime `0 ≤ cos`. -/
theorem inPolyCosEnvelope_iff_of_nonneg {L U : ℝ} (hLU : L < U) (hpi : U - L ≤ Real.pi)
    {Ntan : ℕ} (hN : 0 < Ntan) (hnonneg : ∀ t ∈ Set.Icc L U, 0 ≤ Real.cos t) (x c : ℝ) :
    InPolyCosEnvelope L U Ntan x c ↔
      cosSecant L U x ≤ c ∧ ∀ i : Fin Ntan, c ≤ cosTangent (unifGrid L U Ntan i) x := by
  rw [inPolyCosEnvelope_def]
  refine ⟨fun ⟨_, _, _, h1, _, _, _⟩ ↦ h1 hnonneg, fun h ↦ ⟨hLU, hpi, hN, fun _ ↦ h, ?_, ?_, ?_⟩⟩
  · exact fun hp ↦ absurd hp (fun hp' ↦ not_cos_nonneg_and_nonpos hLU hpi hnonneg hp')
  · exact fun _ hcc ↦ absurd hcc (not_cos_nonneg_of_isCosConvexConcave hpi hnonneg)
  · intro r hcv
    exact absurd ((isCosConcaveConvex_neg_iff L U r).mp hcv)
      (not_cos_nonneg_of_isCosConvexConcave (by linarith) fun t ht ↦ by
        simpa using hnonneg (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)

/-- Simplification of `InPolyCosEnvelope` in the positive-curvature regime `cos ≤ 0`. -/
theorem inPolyCosEnvelope_iff_of_nonpos {L U : ℝ} (hLU : L < U) (hpi : U - L ≤ Real.pi)
    {Ntan : ℕ} (hN : 0 < Ntan) (hnonpos : ∀ t ∈ Set.Icc L U, Real.cos t ≤ 0) (x c : ℝ) :
    InPolyCosEnvelope L U Ntan x c ↔
      c ≤ cosSecant L U x ∧ ∀ i : Fin Ntan, cosTangent (unifGrid L U Ntan i) x ≤ c := by
  rw [inPolyCosEnvelope_def]
  refine ⟨fun ⟨_, _, _, _, h2, _, _⟩ ↦ h2 hnonpos, fun h ↦ ⟨hLU, hpi, hN, ?_, fun _ ↦ h, ?_, ?_⟩⟩
  · exact fun hp ↦ absurd hp (fun hp' ↦ not_cos_nonneg_and_nonpos hLU hpi hp' hnonpos)
  · exact fun _ hcc ↦ absurd hcc (not_cos_nonpos_of_isCosConvexConcave hpi hnonpos)
  · intro r hcv
    exact absurd ((isCosConcaveConvex_neg_iff L U r).mp hcv)
      (not_cos_nonpos_of_isCosConvexConcave (by linarith) fun t ht ↦ by
        simpa using hnonpos (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)

/-- Simplification of `InPolyCosEnvelope` in the convex-then-concave inflection regime using
`cosUpperBoundRoot` and `cosLowerBoundRoot`. -/
theorem inPolyCosEnvelope_iff_of_convexConcave {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    {Ntan : ℕ} (hN : 0 < Ntan) (hcc : IsCosConvexConcave L U r) (x c : ℝ) :
    InPolyCosEnvelope L U Ntan x c ↔
      (∀ hUL : Real.cos L ≤ cosTangent U L,
        ∀ i : Fin Ntan, c ≤ cosTangent (unifGrid (cosUpperBoundRoot hpi hcc hUL) U Ntan i) x) ∧
      (cosTangent U L < Real.cos L → c ≤ cosSecant L U x) ∧
      (∀ hLU_tan : cosTangent L U ≤ Real.cos U,
        ∀ i : Fin Ntan, cosTangent (unifGrid L (cosLowerBoundRoot hpi hcc hLU_tan) Ntan i) x ≤ c) ∧
      (Real.cos U < cosTangent L U → cosSecant L U x ≤ c) := by
  have hLU : L < U := hcc.1.1.trans hcc.1.2
  rw [inPolyCosEnvelope_def]
  constructor
  · rintro ⟨_, _, _, _, _, h3, _⟩
    have hr := h3 r hcc
    exact ⟨fun hUL ↦ hr.1 hUL _ (cosUpperBoundRoot_mem hpi hcc hUL)
        (cosUpperBoundRoot_spec hpi hcc hUL), hr.2.1,
      fun hLU_tan ↦ hr.2.2.1 hLU_tan _ (cosLowerBoundRoot_mem hpi hcc hLU_tan)
        (cosLowerBoundRoot_spec hpi hcc hLU_tan), hr.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨hLU, hpi, hN, fun hn ↦ absurd hcc (not_cos_nonneg_of_isCosConvexConcave hpi hn),
      fun hn ↦ absurd hcc (not_cos_nonpos_of_isCosConvexConcave hpi hn), ?_,
      fun _ hcv ↦ absurd hcv (not_isCosConvexConcave_and_concaveConvex hpi hcc)⟩
    intro r' hr'
    obtain rfl := (cos_eq_zero_unique_of_sub_le_pi hpi hr'.1 hcc.1 hr'.2.1 hcc.2.1).symm
    exact ⟨fun hUL Rhi hmem hspec ↦
        (cosUpperBoundRoot_eq hpi hcc hUL hmem hspec).symm ▸ h1 hUL, h2,
      fun hLU_tan Rlo hmem hspec ↦
        (cosLowerBoundRoot_eq hpi hcc hLU_tan hmem hspec).symm ▸ h3 hLU_tan, h4⟩

/-- Simplification of `InPolyCosEnvelope` in the concave-then-convex inflection regime. -/
theorem inPolyCosEnvelope_iff_of_concaveConvex {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    {Ntan : ℕ} (hN : 0 < Ntan) (hcv : IsCosConcaveConvex L U r) (x c : ℝ) :
    InPolyCosEnvelope L U Ntan x c ↔
      (Real.cos U ≤ cosTangent L U →
        ∀ Rhi ∈ Set.Ico L r, cosTangent Rhi U = Real.cos U →
          ∀ i : Fin Ntan, c ≤ cosTangent (unifGrid L Rhi Ntan i) x) ∧
      (cosTangent L U < Real.cos U → c ≤ cosSecant L U x) ∧
      (cosTangent U L ≤ Real.cos L →
        ∀ Rlo ∈ Set.Ioc r U, cosTangent Rlo L = Real.cos L →
          ∀ i : Fin Ntan, cosTangent (unifGrid Rlo U Ntan i) x ≤ c) ∧
      (Real.cos L < cosTangent U L → cosSecant L U x ≤ c) := by
  have hLU : L < U := hcv.1.1.trans hcv.1.2
  rw [inPolyCosEnvelope_def]
  constructor
  · rintro ⟨_, _, _, _, _, _, h4⟩
    exact h4 r hcv
  · intro h
    have hcc := (isCosConcaveConvex_neg_iff L U r).mp hcv
    refine ⟨hLU, hpi, hN, ?_, ?_,
      fun _ hcc' ↦ absurd hcv (fun h2 ↦ not_isCosConvexConcave_and_concaveConvex hpi hcc' h2), ?_⟩
    · exact fun hnonneg ↦ absurd hcc (not_cos_nonneg_of_isCosConvexConcave (by linarith)
        fun t ht ↦ by simpa using hnonneg (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    · exact fun hnonpos ↦ absurd hcc (not_cos_nonpos_of_isCosConvexConcave (by linarith)
        fun t ht ↦ by simpa using hnonpos (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    · intro r' hcv'
      obtain rfl := (cos_eq_zero_unique_of_sub_le_pi hpi hcv'.1 hcv.1 hcv'.2.1 hcv.2.1).symm
      exact h

/-- Curvature-aware polyhedral sine envelope membership on `[L, U]`, defined via the
phase shift `sin x = cos (x - π / 2)` on `[L - π / 2, U - π / 2]`. -/
@[expose] def InPolySinEnvelope (L U : ℝ) (Ntan : ℕ) (x s : ℝ) : Prop :=
  InPolyCosEnvelope (L - Real.pi / 2) (U - Real.pi / 2) Ntan (x - Real.pi / 2) s

/-- Definitional unfolding lemma for `InPolySinEnvelope`. -/
theorem inPolySinEnvelope_def (L U : ℝ) (Ntan : ℕ) (x s : ℝ) :
    InPolySinEnvelope L U Ntan x s =
      InPolyCosEnvelope (L - Real.pi / 2) (U - Real.pi / 2) Ntan (x - Real.pi / 2) s :=
  rfl

/-- Logical equivalence unfolding `InPolySinEnvelope`. -/
@[simp, grind =]
theorem inPolySinEnvelope_iff (L U : ℝ) (Ntan : ℕ) (x s : ℝ) :
    InPolySinEnvelope L U Ntan x s ↔
      InPolyCosEnvelope (L - Real.pi / 2) (U - Real.pi / 2) Ntan (x - Real.pi / 2) s :=
  Iff.rfl

/-- Every point `(x, cos x)` for `x ∈ [L, U]` lies in the curvature-aware polyhedral cosine
envelope `InPolyCosEnvelope L U Ntan` whenever `L < U`, `U - L ≤ π`, and `0 < Ntan`. -/
theorem cos_mem_inPolyCosEnvelope {L U : ℝ} (hLU : L < U) (hpi : U - L ≤ Real.pi)
    {Ntan : ℕ} (hN : 0 < Ntan) {x : ℝ} (hx : x ∈ Set.Icc L U) :
    InPolyCosEnvelope L U Ntan x (Real.cos x) := by
  rcases cos_curvature_classification hpi with hnonneg | hnonpos | ⟨r, hcc, _⟩ | ⟨r, hcv, _⟩
  · rw [inPolyCosEnvelope_iff_of_nonneg hLU hpi hN hnonneg]
    have hconc := (strictConcaveOn_cos_of_nonneg hLU.le hpi hnonneg).concaveOn
    refine ⟨affine_le_cos_of_concaveOn hLU.le hconc ?_ ?_ hx,
      fun i ↦ cos_le_cosTangent_of_concaveOn hconc (unifGrid_mem_Icc hLU.le i) hx⟩
    · simp
    · simpa [cosSecant_def] using (cosSecant_right hLU.ne).le
  · rw [inPolyCosEnvelope_iff_of_nonpos hLU hpi hN hnonpos]
    have hconv := (strictConvexOn_cos_of_nonpos hLU.le hpi hnonpos).convexOn
    refine ⟨cos_le_affine_of_convexOn hLU.le hconv ?_ ?_ hx,
      fun i ↦ cosTangent_le_cos_of_convexOn hconv (unifGrid_mem_Icc hLU.le i) hx⟩
    · simp
    · simpa [cosSecant_def] using (cosSecant_right hLU.ne).ge
  · rw [inPolyCosEnvelope_iff_of_convexConcave hpi hN hcc]
    exact ⟨fun hUL i ↦ cos_le_cosTangent_of_mem_Icc_cosUpperBoundRoot hpi hcc hUL
        (unifGrid_mem_Icc (cosUpperBoundRoot_mem hpi hcc hUL).2 i) hx,
      fun hUL ↦ cos_le_cosSecant_of_convexConcave hpi hcc hUL hx,
      fun hLU_tan i ↦ cosTangent_le_cos_of_mem_Icc_cosLowerBoundRoot hpi hcc hLU_tan
        (unifGrid_mem_Icc (cosLowerBoundRoot_mem hpi hcc hLU_tan).1 i) hx,
      fun hLU_tan ↦ cosSecant_le_cos_of_convexConcave hpi hcc hLU_tan hx⟩
  · rw [← inPolyCosEnvelope_neg_iff, ← Real.cos_neg x]
    have hcc := (isCosConcaveConvex_neg_iff L U r).mp hcv
    rw [inPolyCosEnvelope_iff_of_convexConcave (by linarith) hN hcc]
    have hx' : -x ∈ Set.Icc (-U) (-L) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact ⟨fun hUL i ↦ cos_le_cosTangent_of_mem_Icc_cosUpperBoundRoot (by linarith) hcc hUL
        (unifGrid_mem_Icc (cosUpperBoundRoot_mem (by linarith) hcc hUL).2 i) hx',
      fun hUL ↦ cos_le_cosSecant_of_convexConcave (by linarith) hcc hUL hx',
      fun hLU_tan i ↦ cosTangent_le_cos_of_mem_Icc_cosLowerBoundRoot (by linarith) hcc hLU_tan
        (unifGrid_mem_Icc (cosLowerBoundRoot_mem (by linarith) hcc hLU_tan).1 i) hx',
      fun hLU_tan ↦ cosSecant_le_cos_of_convexConcave (by linarith) hcc hLU_tan hx'⟩

/-- The unrestricted curvature-aware polyhedral cosine envelope
`{(x, c) ∈ ℝ² | InPolyCosEnvelope L U Ntan x c}` is convex in `ℝ × ℝ`. -/
theorem convex_setOf_inPolyCosEnvelope (L U : ℝ) (Ntan : ℕ) :
    Convex ℝ {p : ℝ × ℝ | InPolyCosEnvelope L U Ntan p.1 p.2} := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hpLU, hppi, hpN, hp_c1, hp_c2, hp_c3, hp_c4⟩
  rcases hq with ⟨_, _, _, hq_c1, hq_c2, hq_c3, hq_c4⟩
  refine ⟨hpLU, hppi, hpN, ?_, ?_, ?_, ?_⟩
  · intro hnonneg
    exact ⟨affine_le_snd_combo_poly ha hb hab (hp_c1 hnonneg).1 (hq_c1 hnonneg).1,
      fun i ↦ snd_le_affine_combo_poly ha hb hab ((hp_c1 hnonneg).2 i) ((hq_c1 hnonneg).2 i)⟩
  · intro hnonpos
    exact ⟨snd_le_affine_combo_poly ha hb hab (hp_c2 hnonpos).1 (hq_c2 hnonpos).1,
      fun i ↦ affine_le_snd_combo_poly ha hb hab ((hp_c2 hnonpos).2 i) ((hq_c2 hnonpos).2 i)⟩
  · intro r hcc
    obtain ⟨hp_u1, hp_u2, hp_l1, hp_l2⟩ := hp_c3 r hcc
    obtain ⟨hq_u1, hq_u2, hq_l1, hq_l2⟩ := hq_c3 r hcc
    exact ⟨fun hUL Rhi hm hs i ↦ snd_le_affine_combo_poly ha hb hab
        (hp_u1 hUL Rhi hm hs i) (hq_u1 hUL Rhi hm hs i),
      fun hUL ↦ snd_le_affine_combo_poly ha hb hab (hp_u2 hUL) (hq_u2 hUL),
      fun hLU_tan Rlo hm hs i ↦ affine_le_snd_combo_poly ha hb hab
        (hp_l1 hLU_tan Rlo hm hs i) (hq_l1 hLU_tan Rlo hm hs i),
      fun hLU_tan ↦ affine_le_snd_combo_poly ha hb hab (hp_l2 hLU_tan) (hq_l2 hLU_tan)⟩
  · intro r hcv
    obtain ⟨hp_u1, hp_u2, hp_l1, hp_l2⟩ := hp_c4 r hcv
    obtain ⟨hq_u1, hq_u2, hq_l1, hq_l2⟩ := hq_c4 r hcv
    exact ⟨fun hLU_tan Rhi hm hs i ↦ snd_le_affine_combo_poly ha hb hab
        (hp_u1 hLU_tan Rhi hm hs i) (hq_u1 hLU_tan Rhi hm hs i),
      fun hLU_tan ↦ snd_le_affine_combo_poly ha hb hab (hp_u2 hLU_tan) (hq_u2 hLU_tan),
      fun hUL Rlo hm hs i ↦ affine_le_snd_combo_poly ha hb hab
        (hp_l1 hUL Rlo hm hs i) (hq_l1 hUL Rlo hm hs i),
      fun hUL ↦ affine_le_snd_combo_poly ha hb hab (hp_l2 hUL) (hq_l2 hUL)⟩

/-- The curvature-aware polyhedral cosine envelope feasible region
`{(x, c) ∈ ℝ² | L ≤ x ≤ U ∧ InPolyCosEnvelope L U Ntan x c}` is convex in `ℝ × ℝ`. -/
theorem convex_inPolyCosEnvelope (L U : ℝ) (Ntan : ℕ) :
    Convex ℝ {p : ℝ × ℝ | L ≤ p.1 ∧ p.1 ≤ U ∧ InPolyCosEnvelope L U Ntan p.1 p.2} := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1, hp2, hp3⟩
  rcases hq with ⟨hq1, hq2, hq3⟩
  have hL_comb : a * L + b * L = L := by rw [← add_mul, hab, one_mul]
  have hU_comb : a * U + b * U = U := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, convex_setOf_inPolyCosEnvelope L U Ntan hp3 hq3 ha hb hab⟩
  · change L ≤ a * p.1 + b * q.1
    linarith [mul_le_mul_of_nonneg_left hp1 ha, mul_le_mul_of_nonneg_left hq1 hb]
  · change a * p.1 + b * q.1 ≤ U
    linarith [mul_le_mul_of_nonneg_left hp2 ha, mul_le_mul_of_nonneg_left hq2 hb]

/-- Every point `(x, sin x)` for `x ∈ [L, U]` lies in the curvature-aware polyhedral sine
envelope `InPolySinEnvelope L U Ntan` whenever `L < U`, `U - L ≤ π`, and `0 < Ntan`. -/
theorem sin_mem_inPolySinEnvelope {L U : ℝ} (hLU : L < U) (hpi : U - L ≤ Real.pi)
    {Ntan : ℕ} (hN : 0 < Ntan) {x : ℝ} (hx : x ∈ Set.Icc L U) :
    InPolySinEnvelope L U Ntan x (Real.sin x) := by
  rw [inPolySinEnvelope_iff, ← Real.cos_sub_pi_div_two x]
  exact cos_mem_inPolyCosEnvelope (by linarith) (by linarith) hN
    ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The curvature-aware polyhedral sine envelope feasible region
`{(x, s) ∈ ℝ² | L ≤ x ≤ U ∧ InPolySinEnvelope L U Ntan x s}` is convex in `ℝ × ℝ`. -/
theorem convex_inPolySinEnvelope (L U : ℝ) (Ntan : ℕ) :
    Convex ℝ {p : ℝ × ℝ | L ≤ p.1 ∧ p.1 ≤ U ∧ InPolySinEnvelope L U Ntan p.1 p.2} := by
  intro p hp q hq a b ha hb hab
  have hshift : ∀ r : ℝ × ℝ,
      r ∈ {p : ℝ × ℝ | L ≤ p.1 ∧ p.1 ≤ U ∧ InPolySinEnvelope L U Ntan p.1 p.2} →
      (r.1 - Real.pi / 2, r.2) ∈
        {q : ℝ × ℝ | L - Real.pi / 2 ≤ q.1 ∧ q.1 ≤ U - Real.pi / 2 ∧
          InPolyCosEnvelope (L - Real.pi / 2) (U - Real.pi / 2) Ntan q.1 q.2} := by
    rintro ⟨rx, rs⟩ ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, h3⟩
  have hconv := convex_inPolyCosEnvelope (L - Real.pi / 2) (U - Real.pi / 2) Ntan
    (hshift p hp) (hshift q hq) ha hb hab
  have hfst : a * p.1 + b * q.1 - Real.pi / 2 =
      a * (p.1 - Real.pi / 2) + b * (q.1 - Real.pi / 2) := by
    calc
      a * p.1 + b * q.1 - Real.pi / 2 = a * p.1 + b * q.1 - (a + b) * (Real.pi / 2) := by
        rw [hab, one_mul]
      _ = a * (p.1 - Real.pi / 2) + b * (q.1 - Real.pi / 2) := by ring
  rcases hconv with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · change L ≤ a * p.1 + b * q.1
    linarith [show L - Real.pi / 2 ≤ a * (p.1 - Real.pi / 2) + b * (q.1 - Real.pi / 2) from h1]
  · change a * p.1 + b * q.1 ≤ U
    linarith [show a * (p.1 - Real.pi / 2) + b * (q.1 - Real.pi / 2) ≤ U - Real.pi / 2 from h2]
  · change InPolySinEnvelope L U Ntan (a * p.1 + b * q.1) (a * p.2 + b * q.2)
    rw [inPolySinEnvelope_iff, hfst]; exact h3

end PolyEnvelopes

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Strict polyhedral tightening witness over box bounds `[1/2, 1]` on `[-π/3, π/3]`: for any
`2 ≤ Ntan`, `(π/3, cos(π/3)) = (π/3, 1/2)` lies in `InPolyCosEnvelope` whereas `(π/3, 1)` is
excluded by the right-endpoint tangent line. -/
private theorem cos_inPolyCosEnvelope_tighter_than_box_witness {Ntan : ℕ} (hN : 2 ≤ Ntan) :
    InPolyCosEnvelope (-(Real.pi / 3)) (Real.pi / 3) Ntan (Real.pi / 3) (1 / 2) ∧
    ¬ InPolyCosEnvelope (-(Real.pi / 3)) (Real.pi / 3) Ntan (Real.pi / 3) 1 := by
  have hLU : -(Real.pi / 3) < Real.pi / 3 := by linarith [Real.pi_pos]
  have hpi : Real.pi / 3 - -(Real.pi / 3) ≤ Real.pi := by linarith [Real.pi_pos]
  have hpos : 0 < Ntan := by omega
  have hmem := cos_mem_inPolyCosEnvelope hLU hpi hpos (x := Real.pi / 3)
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  rw [Real.cos_pi_div_three] at hmem
  refine ⟨hmem, fun hbox ↦ ?_⟩
  have hnonneg : ∀ t ∈ Set.Icc (-(Real.pi / 3)) (Real.pi / 3), 0 ≤ Real.cos t := fun t ht ↦
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  rw [inPolyCosEnvelope_iff_of_nonneg hLU hpi hpos hnonneg] at hbox
  have hlast := hbox.2 ⟨Ntan - 1, by omega⟩
  rw [unifGrid_last (-(Real.pi / 3)) (Real.pi / 3) hN, cosTangent_self,
    Real.cos_pi_div_three] at hlast
  norm_num at hlast

/-- Sharpness witness for `2 ≤ Ntan`: when `Ntan = 1`, the sole tangent point on `[-π/3, π/3]`
is the midpoint `0`, so `(π/3, 1)` still satisfies `InPolyCosEnvelope`. -/
private theorem cos_inPolyCosEnvelope_one_tangent_box_witness :
    InPolyCosEnvelope (-(Real.pi / 3)) (Real.pi / 3) 1 (Real.pi / 3) 1 := by
  have hLU : -(Real.pi / 3) < Real.pi / 3 := by linarith [Real.pi_pos]
  have hpi : Real.pi / 3 - -(Real.pi / 3) ≤ Real.pi := by linarith [Real.pi_pos]
  have hnonneg : ∀ t ∈ Set.Icc (-(Real.pi / 3)) (Real.pi / 3), 0 ≤ Real.cos t := fun t ht ↦
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  rw [inPolyCosEnvelope_iff_of_nonneg hLU hpi Nat.one_pos hnonneg]
  refine ⟨by rw [cosSecant_right hLU.ne, Real.cos_pi_div_three]; norm_num, fun i ↦ ?_⟩
  rw [show unifGrid (-(Real.pi / 3)) (Real.pi / 3) 1 i = 0 by
      rw [unifGrid_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; ring,
    cosTangent_def, Real.sin_zero, Real.cos_zero]
  norm_num

/-- Interior-inflection witness on `[-2π/3, π/3]` (inflection `r = -π/2`): for `2 ≤ Ntan`,
both endpoints `(π/3, 1/2)` and `(-2π/3, -1/2)` lie in `InPolyCosEnvelope`, while `(π/3, 1)`,
`(-2π/3, 0)` (excluded by the `cosUpperBoundRoot` tangent at `i = 0`), and `(-π/2, -1)`
(excluded by the secant lower bound) all lie outside. -/
private theorem cos_inPolyCosEnvelope_inflection_witness {Ntan : ℕ} (hN : 2 ≤ Ntan) :
    InPolyCosEnvelope (-(2 * Real.pi / 3)) (Real.pi / 3) Ntan (Real.pi / 3) (1 / 2) ∧
    InPolyCosEnvelope (-(2 * Real.pi / 3)) (Real.pi / 3) Ntan (-(2 * Real.pi / 3)) (-(1 / 2)) ∧
    ¬ InPolyCosEnvelope (-(2 * Real.pi / 3)) (Real.pi / 3) Ntan (Real.pi / 3) 1 ∧
    ¬ InPolyCosEnvelope (-(2 * Real.pi / 3)) (Real.pi / 3) Ntan (-(2 * Real.pi / 3)) 0 ∧
    ¬ InPolyCosEnvelope (-(2 * Real.pi / 3)) (Real.pi / 3) Ntan (-(Real.pi / 2)) (-1) := by
  set L : ℝ := -(2 * Real.pi / 3)
  set U : ℝ := Real.pi / 3
  set r : ℝ := -(Real.pi / 2)
  have hLU : L < U := by dsimp only [L, U]; linarith [Real.pi_pos]
  have hpi : U - L ≤ Real.pi := by dsimp only [L, U]; linarith [Real.pi_pos]
  have hpos : 0 < Ntan := by omega
  have hcc : IsCosConvexConcave L U r :=
    ⟨⟨by dsimp only [L, r]; linarith [Real.pi_pos], by dsimp only [U, r]; linarith [Real.pi_pos]⟩,
      by simp [r, Real.cos_neg, Real.cos_pi_div_two],
      by simp [r, Real.sin_neg, Real.sin_pi_div_two]⟩
  have hcosL : Real.cos L = -(1 / 2) := by
    rw [show L = Real.pi / 3 - Real.pi by simp [L]; ring, Real.cos_sub_pi, Real.cos_pi_div_three]
  have hsinL : Real.sin L = -(√3 / 2) := by
    rw [show L = Real.pi / 3 - Real.pi by simp [L]; ring, Real.sin_sub_pi, Real.sin_pi_div_three]
  have hcosU : Real.cos U = 1 / 2 := Real.cos_pi_div_three
  have hsinU : Real.sin U = √3 / 2 := Real.sin_pi_div_three
  have hUL : Real.cos L ≤ cosTangent U L := by
    rw [cosTangent_def, hcosL, hsinU, hcosU, show L - U = -Real.pi by simp [L, U]; ring]
    have hsqrt_pos : 0 < √3 := by positivity
    nlinarith [Real.pi_pos]
  have hLU_tan : Real.cos U < cosTangent L U := by
    rw [cosTangent_def, hcosU, hsinL, hcosL, show U - L = Real.pi by simp [L, U]; ring]
    have hsqrt_gt : 1 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    nlinarith [Real.two_le_pi]
  have hmemU := cos_mem_inPolyCosEnvelope hLU hpi hpos (x := U) ⟨hLU.le, le_rfl⟩
  have hmemL := cos_mem_inPolyCosEnvelope hLU hpi hpos (x := L) ⟨le_rfl, hLU.le⟩
  rw [hcosU] at hmemU; rw [hcosL] at hmemL
  refine ⟨hmemU, hmemL, fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · rw [inPolyCosEnvelope_iff_of_convexConcave hpi hpos hcc] at h1
    have hlast := h1.1 hUL ⟨Ntan - 1, by omega⟩
    rw [unifGrid_last _ U hN, cosTangent_self, hcosU] at hlast
    norm_num at hlast
  · rw [inPolyCosEnvelope_iff_of_convexConcave hpi hpos hcc] at h2
    have hzero := h2.1 hUL ⟨0, hpos⟩
    rw [unifGrid_zero _ U hN, cosUpperBoundRoot_spec hpi hcc hUL, hcosL] at hzero
    norm_num at hzero
  · rw [inPolyCosEnvelope_iff_of_convexConcave hpi hpos hcc] at h3
    have hsec := h3.2.2.2 hLU_tan
    rw [cosSecant_def, hcosU, hcosL] at hsec
    have hval : ((1 / 2 - -(1 / 2 : ℝ)) / (U - L)) * (r - L) + -(1 / 2) = -(1 / 3) := by
      rw [show U - L = Real.pi by simp [L, U]; ring, show r - L = Real.pi / 6 by simp [r, L]; ring]
      field_simp; ring
    rw [hval] at hsec
    norm_num at hsec

/-- Soundness and strict tightening witness for `InPolySinEnvelope` on `[π/6, 5π/6]`:
`(5π/6, 1/2)` lies in the envelope while `(5π/6, 1)` is excluded for `2 ≤ Ntan`. -/
private theorem sin_inPolySinEnvelope_witness {Ntan : ℕ} (hN : 2 ≤ Ntan) :
    InPolySinEnvelope (Real.pi / 6) (5 * Real.pi / 6) Ntan (5 * Real.pi / 6) (1 / 2) ∧
    ¬ InPolySinEnvelope (Real.pi / 6) (5 * Real.pi / 6) Ntan (5 * Real.pi / 6) 1 := by
  simpa only [inPolySinEnvelope_iff, show Real.pi / 6 - Real.pi / 2 = -(Real.pi / 3) by ring,
    show 5 * Real.pi / 6 - Real.pi / 2 = Real.pi / 3 by ring] using
    cos_inPolyCosEnvelope_tighter_than_box_witness hN

end Witnesses

end PaperLib.Optimization
