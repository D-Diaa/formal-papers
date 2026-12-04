/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoCutoffData

/-!
# Duhamel Transport-Damping Semigroup and Local Regularized Approximate Solutions

Constructs the transport-damping Duhamel semigroup `guoS` and its phase-space derivative,
measure-invariance, and velocity-moment estimates for solving the regularized periodic Boltzmann
equation `∂_t h + v · ∇_x h + L h = Γ_{θ_R}(h, h)` on `[0, Δt]` via Picard iteration.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section TransportDampingSemigroup

variable {d : ℕ}

/-- Free-transport backward pullback along characteristics:
`phaseShiftFlow τ φ x v = φ (x - toUnitAddTorus (τ • v)) v`. -/
noncomputable def phaseShiftFlow (τ : ℝ)
    (φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ (x - toUnitAddTorus (τ • v)) v

@[simp]
lemma phaseShiftFlow_apply (τ : ℝ)
    (φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    phaseShiftFlow τ φ x v = φ (x - toUnitAddTorus (τ • v)) v := rfl

@[simp]
lemma phaseShiftFlow_zero (φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseShiftFlow (0 : ℝ) φ = φ := by
  ext x v; simp [phaseShiftFlow]

lemma phaseShiftFlow_add (τ₁ τ₂ : ℝ)
    (φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseShiftFlow τ₁ (phaseShiftFlow τ₂ φ) = phaseShiftFlow (τ₁ + τ₂) φ := by
  ext x v
  simp only [phaseShiftFlow, add_smul, toUnitAddTorus_add, sub_sub]

/-- Measurable equivalence `(x, v) ↦ (x - toUnitAddTorus (τ • v), v)` on `𝕋^d × ℝ^d`. -/
noncomputable def phaseShiftMeasurableEquiv (d : ℕ) (τ : ℝ) :
    (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
      (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) where
  toFun p := (p.1 - toUnitAddTorus (τ • p.2), p.2)
  invFun p := (p.1 + toUnitAddTorus (τ • p.2), p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun :=
    (measurable_fst.sub ((continuous_toUnitAddTorus.comp
      (continuous_const_smul τ)).measurable.comp measurable_snd)).prodMk measurable_snd
  measurable_invFun :=
    (measurable_fst.add ((continuous_toUnitAddTorus.comp
      (continuous_const_smul τ)).measurable.comp measurable_snd)).prodMk measurable_snd

lemma measurePreserving_phaseShiftMeasurableEquiv (d : ℕ) (τ : ℝ) :
    MeasurePreserving (phaseShiftMeasurableEquiv d τ)
      (volume.prod volume) (volume.prod volume) := by
  have hskew : MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin d) × UnitAddTorus (Fin d) ↦
        (p.1, p.2 - toUnitAddTorus (τ • p.1)))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        (volume : Measure (UnitAddTorus (Fin d))))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        (volume : Measure (UnitAddTorus (Fin d)))) := by
    refine (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin d)))).skew_product
      (g := fun v x ↦ x - toUnitAddTorus (τ • v)) ?_ ?_
    · exact measurable_snd.sub ((continuous_toUnitAddTorus.comp
        (continuous_const_smul τ)).measurable.comp measurable_fst)
    · refine .of_forall fun v ↦ ?_
      simpa [sub_eq_add_neg] using
        map_add_right_eq_self (volume : Measure (UnitAddTorus (Fin d))) (-toUnitAddTorus (τ • v))
  have hcomp := (Measure.measurePreserving_swap
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := (volume : Measure (UnitAddTorus (Fin d))))).comp
    (hskew.comp (Measure.measurePreserving_swap
      (μ := (volume : Measure (UnitAddTorus (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))))
  have heq : Prod.swap ∘
      (fun p : EuclideanSpace ℝ (Fin d) × UnitAddTorus (Fin d) ↦
        (p.1, p.2 - toUnitAddTorus (τ • p.1))) ∘ Prod.swap =
      phaseShiftMeasurableEquiv d τ := by
    ext ⟨x, v⟩ <;> rfl
  rwa [heq] at hcomp

lemma integrable_phaseShiftFlow_iff (τ : ℝ)
    {F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        phaseShiftFlow τ F q.1 q.2) (volume.prod volume) ↔
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        F q.1 q.2) (volume.prod volume) := by
  have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      phaseShiftFlow τ F q.1 q.2) =
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F q.1 q.2) ∘
        phaseShiftMeasurableEquiv d τ := rfl
  rw [heq]
  exact (measurePreserving_phaseShiftMeasurableEquiv d τ).integrable_comp_emb
    (phaseShiftMeasurableEquiv d τ).measurableEmbedding

lemma integrable_velWeight_phaseShiftFlow_iff (τ : ℝ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        w q.2 * phaseShiftFlow τ F q.1 q.2) (volume.prod volume) ↔
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        w q.2 * F q.1 q.2) (volume.prod volume) := by
  have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      w q.2 * phaseShiftFlow τ F q.1 q.2) =
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ w q.2 * F q.1 q.2) ∘
        phaseShiftMeasurableEquiv d τ := rfl
  rw [heq]
  exact (measurePreserving_phaseShiftMeasurableEquiv d τ).integrable_comp_emb
    (phaseShiftMeasurableEquiv d τ).measurableEmbedding

lemma integral_phaseShiftFlow (τ : ℝ)
    (F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), phaseShiftFlow τ F q.1 q.2) =
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), F q.1 q.2 := by
  have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      phaseShiftFlow τ F q.1 q.2) =
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F q.1 q.2) ∘
        phaseShiftMeasurableEquiv d τ := rfl
  rw [Measure.volume_eq_prod, heq]
  exact (measurePreserving_phaseShiftMeasurableEquiv d τ).integral_comp'
    (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F q.1 q.2)

lemma integral_velWeight_phaseShiftFlow (τ : ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      w q.2 * phaseShiftFlow τ F q.1 q.2) =
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), w q.2 * F q.1 q.2 := by
  simpa only [phaseShiftFlow_apply] using
    integral_phaseShiftFlow (d := d) τ (fun y u ↦ w u * F y u)

lemma isPhaseSmooth_phaseShiftFlow {k : WithTop ℕ∞} (τ : ℝ)
    {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsPhaseSmooth d k φ) :
    IsPhaseSmooth d k (phaseShiftFlow τ φ) := by
  intro x₀
  let L : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    { toLinearMap :=
        { toFun := fun p ↦ (p.1 - τ • p.2, p.2)
          map_add' := fun p q ↦ by
            ext i
            · change (p.1 + q.1) i - τ * (p.2 + q.2) i =
                (p.1 i - τ * p.2 i) + (q.1 i - τ * q.2 i)
              simp only [PiLp.add_apply]; ring
            · rfl
          map_smul' := fun c p ↦ by
            ext i
            · change (c • p.1) i - τ * (c • p.2) i = c * (p.1 i - τ * p.2 i)
              simp only [PiLp.smul_apply, smul_eq_mul]; ring
            · rfl }
      cont := (continuous_fst.sub (continuous_const_smul τ |>.comp continuous_snd)).prodMk
        continuous_snd }
  have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      phaseShiftFlow τ φ (x₀ + toUnitAddTorus q.1) q.2) =
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ (x₀ + toUnitAddTorus q.1) q.2) ∘ L := by
    ext ⟨u, v⟩
    simp only [Function.comp_apply, phaseShiftFlow, L, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, toUnitAddTorus_sub, add_sub_assoc]
  rw [heq]
  exact (hφ x₀).comp (L.contDiff.of_le le_top)

lemma torusDeriv_phaseShiftFlow (τ : ℝ)
    {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (_hφ : IsPhaseSmooth d 1 φ) (i : Fin d) :
    torusDeriv i (phaseShiftFlow τ φ) = phaseShiftFlow τ (torusDeriv i φ) := by
  ext x v
  simp only [torusDeriv_def, phaseShiftFlow]
  congr 1
  ext s
  congr 1
  abel

lemma velDeriv_phaseShiftFlow (τ : ℝ)
    {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsPhaseSmooth d 1 φ) (j : Fin d) :
    velDeriv j (phaseShiftFlow τ φ) =
      fun x v ↦ phaseShiftFlow τ (velDeriv j φ) x v -
        τ * phaseShiftFlow τ (torusDeriv j φ) x v := by
  ext x v
  let x' := x - toUnitAddTorus (τ • v)
  let Φ := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    φ (x' + toUnitAddTorus q.1) q.2
  have hΦ : DifferentiableAt ℝ Φ (0, v) :=
    ((hφ x').differentiable one_ne_zero).differentiableAt
  let γ : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun s ↦ ((-τ * s) • EuclideanSpace.single j 1, v + s • EuclideanSpace.single j 1)
  have hγ : HasDerivAt γ
      ((-τ) • EuclideanSpace.single j (1 : ℝ),
        EuclideanSpace.single j (1 : ℝ)) (0 : ℝ) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (-τ * s) • EuclideanSpace.single j (1 : ℝ))
        ((-τ) • EuclideanSpace.single j (1 : ℝ)) (0 : ℝ) := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-τ)).smul_const
        (EuclideanSpace.single j (1 : ℝ)))
    have h2 : HasDerivAt (fun s : ℝ ↦ v + s • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single j (1 : ℝ))).const_add v
    exact h1.prodMk h2
  have hγ0 : γ (0 : ℝ) = (0, v) := by simp [γ]
  have hΦ_at : HasFDerivAt Φ (fderiv ℝ Φ (0, v)) (γ (0 : ℝ)) := by
    rw [hγ0]
    exact hΦ.hasFDerivAt
  have hcomp : HasDerivAt
      (fun s : ℝ ↦
        φ (x - toUnitAddTorus (τ • (v + s • EuclideanSpace.single j (1 : ℝ))))
          (v + s • EuclideanSpace.single j (1 : ℝ)))
      ((fderiv ℝ Φ (0, v)) ((-τ) • EuclideanSpace.single j (1 : ℝ),
        EuclideanSpace.single j (1 : ℝ))) (0 : ℝ) := by
    refine (hΦ_at.comp_hasDerivAt (0 : ℝ) hγ).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    dsimp only [Function.comp_apply, Φ, γ, x']
    congr 1
    rw [smul_add, toUnitAddTorus_add, sub_add_eq_sub_sub, sub_eq_add_neg,
      ← toUnitAddTorus_neg, smul_smul, ← neg_smul, neg_mul]
  rw [velDeriv_def]
  dsimp only [phaseShiftFlow]
  rw [hcomp.deriv]
  have hlin : ((-τ) • EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single j (1 : ℝ)) =
      (-τ) • (EuclideanSpace.single j (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) +
        ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ)) := by
    ext <;> simp
  rw [hlin, map_add, map_smul, smul_eq_mul]
  have ht := torusDeriv_eq_fderiv hφ j x' 0 v
  have hv := velDeriv_eq_fderiv hφ j x' 0 v
  rw [toUnitAddTorus_zero, add_zero] at ht hv
  rw [← ht, ← hv]
  simp only [x']
  ring

private lemma isPhaseSmooth_list_map_sum {ι : Type*} {k : ℕ}
    (L : List ι) (f : ι → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ t ∈ L, IsPhaseSmooth d k (f t)) :
    IsPhaseSmooth d k (fun x v ↦ (L.map fun t ↦ f t x v).sum) := by
  induction L with
  | nil => simpa using (IsPhaseSmooth.const (d := d) 0).of_infty (k := k)
  | cons a L ih =>
    have ha := hf a (List.mem_cons_self)
    have hl := ih fun t ht ↦ hf t (List.mem_cons_of_mem _ ht)
    have heq : (fun x v ↦ (List.map (fun t ↦ f t x v) (a :: L)).sum) =
        f a + fun x v ↦ (List.map (fun t ↦ f t x v) L).sum := by
      ext x v; simp [List.map_cons, List.sum_cons]
    rw [heq]
    exact ha.add hl

lemma exists_phasePartialDeriv_phaseShiftFlow (α β : Fin d → ℕ) :
    ∃ L : List (ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ),
      (∀ t ∈ L, 1 ≤ t.1 ∧
        ∑ i, t.2.1 i + ∑ i, t.2.2.1 i = ∑ i, α i + ∑ i, β i ∧
        ∑ i, t.2.2.1 i < ∑ i, β i) ∧
      ∀ (τ : ℝ) {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
        (_hφ : IsPhaseSmooth d ∞ φ) x v,
        phasePartialDeriv α β (phaseShiftFlow τ φ) x v =
          phaseShiftFlow τ (phasePartialDeriv α β φ) x v +
          (L.map fun t ↦ t.2.2.2 * τ ^ t.1 *
            phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) x v).sum := by
  have hsum_add : ∀ a b : Fin d → ℕ, ∑ i, (a + b) i = ∑ i, a i + ∑ i, b i :=
    fun a b ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib]
  suffices h : ∀ n : ℕ, ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i = n →
      ∃ L : List (ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ),
        (∀ t ∈ L, 1 ≤ t.1 ∧
          ∑ i, t.2.1 i + ∑ i, t.2.2.1 i = ∑ i, α i + ∑ i, β i ∧
          ∑ i, t.2.2.1 i < ∑ i, β i) ∧
        ∀ (τ : ℝ) {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
          (_hφ : IsPhaseSmooth d ∞ φ) x v,
          phasePartialDeriv α β (phaseShiftFlow τ φ) x v =
            phaseShiftFlow τ (phasePartialDeriv α β φ) x v +
            (L.map fun t ↦ t.2.2.2 * τ ^ t.1 *
              phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) x v).sum from
    h (∑ i, α i + ∑ i, β i) α β rfl
  intro n
  induction n with
  | zero =>
    intro α β hsum
    have hα : α = 0 := by ext i; exact Finset.sum_eq_zero_iff.mp (by omega) i (Finset.mem_univ i)
    have hβ : β = 0 := by ext i; exact Finset.sum_eq_zero_iff.mp (by omega) i (Finset.mem_univ i)
    subst hα; subst hβ
    refine ⟨[], fun _ hp ↦ absurd hp List.not_mem_nil, fun τ φ _ x v ↦ ?_⟩
    simp [phasePartialDeriv_zero_zero]
  | succ n ih =>
    intro α β hsum
    by_cases hα0 : ∑ i, α i = 0
    · have hβ_pos : 0 < ∑ i, β i := by omega
      obtain ⟨j, hj⟩ : ∃ j : Fin d, 0 < β j := by
        by_contra hnone
        push Not at hnone
        have h0 : ∑ i, β i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hnone i)
        omega
      let ej : Fin d → ℕ := Pi.single j 1
      let β' : Fin d → ℕ := fun i ↦ if i = j then β j - 1 else β i
      have hβ_eq : β = β' + ej := by
        ext i
        by_cases hi : i = j
        · subst hi; simp [β', ej]; omega
        · simp [β', ej, hi]
      have hej : ∑ i, ej i = 1 := by simp [ej]
      have hβ_sum : ∑ i, β i = ∑ i, β' i + 1 := by
        rw [hβ_eq, hsum_add, hej]
      have hsum' : ∑ i, α i + ∑ i, β' i = n := by omega
      obtain ⟨L₀, hL₀_prop, hL₀_eq⟩ := ih α β' hsum'
      let step : (ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ) →
          List (ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ) :=
        fun t ↦ [(t.1, t.2.1, t.2.2.1 + ej, t.2.2.2), (t.1 + 1, t.2.1 + ej, t.2.2.1, -t.2.2.2)]
      refine ⟨(1, α + ej, β', -1) :: L₀.flatMap step, ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht_fm
        · dsimp only
          rw [hsum_add, hej]
          exact ⟨le_rfl, by omega, by omega⟩
        · obtain ⟨u, hu, htu⟩ := List.mem_flatMap.mp ht_fm
          obtain ⟨hu1, hu2, hu3⟩ := hL₀_prop u hu
          rcases List.mem_cons.mp htu with rfl | htu2
          · dsimp only
            rw [hsum_add, hej]
            exact ⟨hu1, by omega, by omega⟩
          · rcases List.mem_cons.mp htu2 with rfl | hnil
            · dsimp only
              rw [hsum_add, hej]
              exact ⟨by omega, by omega, by omega⟩
            · exact absurd hnil List.not_mem_nil
      · intro τ φ hφ x v
        have hsm_sh : IsPhaseSmooth d ∞ (phaseShiftFlow τ φ) :=
          isPhaseSmooth_phaseShiftFlow τ hφ
        have hadd := phasePartialDeriv_add_single_right α β' j hsm_sh.of_infty
        rw [← hβ_eq] at hadd
        have hih_fun : phasePartialDeriv α β' (phaseShiftFlow τ φ) =
            fun y w ↦ phaseShiftFlow τ (phasePartialDeriv α β' φ) y w +
              (L₀.map fun t ↦ t.2.2.2 * τ ^ t.1 *
                phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) y w).sum := by
          ext y w
          exact hL₀_eq τ hφ y w
        have hsm_term : IsPhaseSmooth d 1
            (phaseShiftFlow τ (phasePartialDeriv α β' φ)) :=
          isPhaseSmooth_phaseShiftFlow τ
            (IsPhaseSmooth.phasePartialDeriv_smooth α β' hφ.of_infty)
        have hsm_L : ∀ t ∈ L₀, IsPhaseSmooth d 1
            (fun y w ↦ t.2.2.2 * τ ^ t.1 *
              phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) y w) := fun t _ ↦
          (isPhaseSmooth_phaseShiftFlow τ
            (IsPhaseSmooth.phasePartialDeriv_smooth t.2.1 t.2.2.1 hφ.of_infty)).const_mul _
        have hsum_L : IsPhaseSmooth d 1 (fun y w ↦ (L₀.map fun t ↦
            t.2.2.2 * τ ^ t.1 *
              phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) y w).sum) :=
          isPhaseSmooth_list_map_sum L₀ _ hsm_L
        rw [hadd, hih_fun]
        change velDeriv j (phaseShiftFlow τ (phasePartialDeriv α β' φ) +
          (fun y w ↦ (L₀.map fun t ↦ t.2.2.2 * τ ^ t.1 *
            phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) y w).sum)) x v = _
        rw [congrFun (congrFun (velDeriv_add hsm_term hsum_L j) x) v]
        dsimp only [Pi.add_apply]
        have hv1 := velDeriv_phaseShiftFlow τ
          (IsPhaseSmooth.phasePartialDeriv_smooth α β' hφ.of_infty) j
        have hv_main : velDeriv j (phaseShiftFlow τ (phasePartialDeriv α β' φ)) x v =
            phaseShiftFlow τ (phasePartialDeriv α β φ) x v +
              (-1) * τ ^ 1 * phaseShiftFlow τ (phasePartialDeriv (α + ej) β' φ) x v := by
          rw [hv1]
          have hd1 := phasePartialDeriv_add_single_right α β' j hφ.of_infty
          have hd2 := phasePartialDeriv_add_single_left α β' j hφ.of_infty
          simp only [ej] at hd1 hd2 ⊢
          rw [← hβ_eq] at hd1
          rw [hd1, hd2, pow_one]; ring
        have hv_tail : velDeriv j (fun y w ↦ (L₀.map fun t ↦
              t.2.2.2 * τ ^ t.1 *
                phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) y w).sum) x v =
            ((L₀.flatMap step).map fun t ↦ t.2.2.2 * τ ^ t.1 *
              phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) x v).sum := by
          clear hL₀_eq hih_fun hadd hsum_L hv1 hv_main
          induction L₀ with
          | nil =>
            simp only [List.flatMap_nil, List.map_nil, List.sum_nil]
            simp [velDeriv_def]
          | cons t L ihL =>
            have hsm_t := hsm_L t (List.mem_cons_self)
            have hsm_rest := isPhaseSmooth_list_map_sum L _
              fun u hu ↦ hsm_L u (List.mem_cons_of_mem _ hu)
            simp only [List.map_cons, List.sum_cons, List.flatMap_cons]
            change velDeriv j ((fun y w ↦ t.2.2.2 * τ ^ t.1 *
                phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) y w) +
              (fun y w ↦ (L.map fun u ↦ u.2.2.2 * τ ^ u.1 *
                phaseShiftFlow τ (phasePartialDeriv u.2.1 u.2.2.1 φ) y w).sum)) x v = _
            rw [congrFun (congrFun (velDeriv_add hsm_t hsm_rest j) x) v]
            dsimp only [Pi.add_apply]
            rw [ihL (fun u hu ↦ hL₀_prop u (List.mem_cons_of_mem _ hu))
              (fun u hu ↦ hsm_L u (List.mem_cons_of_mem _ hu)),
              List.map_append, List.sum_append]
            congr 1
            have hvt := velDeriv_phaseShiftFlow τ
              (IsPhaseSmooth.phasePartialDeriv_smooth t.2.1 t.2.2.1 hφ.of_infty) j
            have hd1 := phasePartialDeriv_add_single_right t.2.1 t.2.2.1 j hφ.of_infty
            have hd2 := phasePartialDeriv_add_single_left t.2.1 t.2.2.1 j hφ.of_infty
            have hcm := velDeriv_const_mul (t.2.2.2 * τ ^ t.1)
              (phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ)) j
            rw [congrFun (congrFun hcm x) v, hvt]
            simp only [step, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, ej]
            rw [hd1, hd2, pow_succ]; ring
        rw [hv_main, hv_tail, List.map_cons, List.sum_cons]
        ring
    · obtain ⟨i, hi⟩ : ∃ i : Fin d, 0 < α i := by
        by_contra hnone
        push Not at hnone
        have h0 : ∑ k, α k = 0 := Finset.sum_eq_zero fun k _ ↦ Nat.eq_zero_of_le_zero (hnone k)
        exact hα0 h0
      let ei : Fin d → ℕ := Pi.single i 1
      let α' : Fin d → ℕ := fun k ↦ if k = i then α i - 1 else α k
      have hα_eq : α = α' + ei := by
        ext k
        by_cases hk : k = i
        · subst hk; simp [α', ei]; omega
        · simp [α', ei, hk]
      have hei : ∑ k, ei k = 1 := by simp [ei]
      have hα_sum : ∑ k, α k = ∑ k, α' k + 1 := by
        rw [hα_eq, hsum_add, hei]
      have hsum' : ∑ k, α' k + ∑ k, β k = n := by omega
      obtain ⟨L₀, hL₀_prop, hL₀_eq⟩ := ih α' β hsum'
      let step : (ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ) →
          (ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ) :=
        fun t ↦ (t.1, t.2.1 + ei, t.2.2.1, t.2.2.2)
      refine ⟨L₀.map step, ?_, ?_⟩
      · intro t ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        obtain ⟨hu1, hu2, hu3⟩ := hL₀_prop u hu
        dsimp only [step]
        rw [hsum_add, hei]
        exact ⟨hu1, by omega, hu3⟩
      · intro τ φ hφ x v
        have hsm_sh : IsPhaseSmooth d ∞ (phaseShiftFlow τ φ) :=
          isPhaseSmooth_phaseShiftFlow τ hφ
        have hadd := phasePartialDeriv_add_single_left α' β i hsm_sh.of_infty
        rw [← hα_eq] at hadd
        have hih_fun : phasePartialDeriv α' β (phaseShiftFlow τ φ) =
            fun y w ↦ phaseShiftFlow τ (phasePartialDeriv α' β φ) y w +
              (L₀.map fun t ↦ t.2.2.2 * τ ^ t.1 *
                phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) y w).sum := by
          ext y w
          exact hL₀_eq τ hφ y w
        have hsm_term : IsPhaseSmooth d 1
            (phaseShiftFlow τ (phasePartialDeriv α' β φ)) :=
          isPhaseSmooth_phaseShiftFlow τ
            (IsPhaseSmooth.phasePartialDeriv_smooth α' β hφ.of_infty)
        have hsm_L : ∀ t ∈ L₀, IsPhaseSmooth d 1
            (fun y w ↦ t.2.2.2 * τ ^ t.1 *
              phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) y w) := fun t _ ↦
          (isPhaseSmooth_phaseShiftFlow τ
            (IsPhaseSmooth.phasePartialDeriv_smooth t.2.1 t.2.2.1 hφ.of_infty)).const_mul _
        have hsum_L : IsPhaseSmooth d 1 (fun y w ↦ (L₀.map fun t ↦
            t.2.2.2 * τ ^ t.1 *
              phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) y w).sum) :=
          isPhaseSmooth_list_map_sum L₀ _ hsm_L
        rw [hadd, hih_fun]
        change torusDeriv i (phaseShiftFlow τ (phasePartialDeriv α' β φ) +
          (fun y w ↦ (L₀.map fun t ↦ t.2.2.2 * τ ^ t.1 *
            phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) y w).sum)) x v = _
        rw [congrFun (congrFun (torusDeriv_add hsm_term hsum_L i) x) v]
        dsimp only [Pi.add_apply]
        have ht1 := torusDeriv_phaseShiftFlow τ
          (IsPhaseSmooth.phasePartialDeriv_smooth α' β hφ.of_infty) i
        have hd1 := phasePartialDeriv_add_single_left α' β i hφ.of_infty
        rw [← hα_eq] at hd1
        have ht_main : torusDeriv i (phaseShiftFlow τ (phasePartialDeriv α' β φ)) x v =
            phaseShiftFlow τ (phasePartialDeriv α β φ) x v := by
          rw [ht1, hd1]
        have ht_tail : torusDeriv i (fun y w ↦ (L₀.map fun t ↦
              t.2.2.2 * τ ^ t.1 *
                phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) y w).sum) x v =
            ((L₀.map step).map fun t ↦ t.2.2.2 * τ ^ t.1 *
              phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) x v).sum := by
          clear hL₀_eq hih_fun hadd hsum_L ht1 ht_main
          induction L₀ with
          | nil =>
            simp only [List.map_nil, List.sum_nil]
            simp [torusDeriv_def]
          | cons t L ihL =>
            have hsm_t := hsm_L t (List.mem_cons_self)
            have hsm_rest := isPhaseSmooth_list_map_sum L _
              fun u hu ↦ hsm_L u (List.mem_cons_of_mem _ hu)
            simp only [List.map_cons, List.sum_cons]
            change torusDeriv i ((fun y w ↦ t.2.2.2 * τ ^ t.1 *
                phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) y w) +
              (fun y w ↦ (L.map fun u ↦ u.2.2.2 * τ ^ u.1 *
                phaseShiftFlow τ (phasePartialDeriv u.2.1 u.2.2.1 φ) y w).sum)) x v = _
            rw [congrFun (congrFun (torusDeriv_add hsm_t hsm_rest i) x) v]
            dsimp only [Pi.add_apply]
            rw [ihL (fun u hu ↦ hL₀_prop u (List.mem_cons_of_mem _ hu))
              (fun u hu ↦ hsm_L u (List.mem_cons_of_mem _ hu))]
            congr 1
            have htt := torusDeriv_phaseShiftFlow τ
              (IsPhaseSmooth.phasePartialDeriv_smooth t.2.1 t.2.2.1 hφ.of_infty) i
            have hd2 := phasePartialDeriv_add_single_left t.2.1 t.2.2.1 i hφ.of_infty
            have hcm := torusDeriv_const_mul (t.2.2.2 * τ ^ t.1)
              (phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ)) i
            rw [congrFun (congrFun hcm x) v, htt, hd2]
        rw [ht_main, ht_tail]

end TransportDampingSemigroup

section TransportDampingDuhamel

variable {d : ℕ}

/-- Transport-damping semigroup `S(τ) φ(x, v) = exp(-τ * ν(v)) * φ(x - τ v, v)`. -/
noncomputable def guoS (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (τ : ℝ)
    (φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-τ * guoCollisionFreq d γ b v) * phaseShiftFlow τ φ x v

@[simp]
lemma guoS_apply (γ : ℝ) (b : ℝ → ℝ) (τ : ℝ)
    (φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoS d γ b τ φ x v =
      Real.exp (-τ * guoCollisionFreq d γ b v) * phaseShiftFlow τ φ x v := rfl

@[simp]
lemma guoS_zero (γ : ℝ) (b : ℝ → ℝ)
    (φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    guoS d γ b 0 φ = φ := by
  ext x v; simp [guoS]

lemma guoS_add (γ : ℝ) (b : ℝ → ℝ) (τ₁ τ₂ : ℝ)
    (φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    guoS d γ b τ₁ (guoS d γ b τ₂ φ) = guoS d γ b (τ₁ + τ₂) φ := by
  ext x v
  simp only [guoS_apply, phaseShiftFlow_apply]
  have hsh := congrFun (congrFun (phaseShiftFlow_add τ₁ τ₂ φ) x) v
  simp only [phaseShiftFlow_apply] at hsh
  rw [hsh]
  calc Real.exp (-τ₁ * guoCollisionFreq d γ b v) *
        (Real.exp (-τ₂ * guoCollisionFreq d γ b v) *
          φ (x - toUnitAddTorus ((τ₁ + τ₂) • v)) v)
      = (Real.exp (-τ₁ * guoCollisionFreq d γ b v) *
          Real.exp (-τ₂ * guoCollisionFreq d γ b v)) *
          φ (x - toUnitAddTorus ((τ₁ + τ₂) • v)) v := by ring
    _ = Real.exp (-(τ₁ + τ₂) * guoCollisionFreq d γ b v) *
          φ (x - toUnitAddTorus ((τ₁ + τ₂) • v)) v := by
        rw [← Real.exp_add]; congr 2; ring

lemma contDiff_exp_neg_mul_nu {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) (τ : ℝ) :
    ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-τ * guoCollisionFreq d γ b v)) :=
  (contDiff_const.mul (contDiff_guoCollisionFreq hγ₀ hγ₁ b)).exp

lemma velOnlyDeriv_exp_neg_mul_nu {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) (τ : ℝ) (j : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    velOnlyDeriv j (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v =
      (-τ * velOnlyDeriv j (guoCollisionFreq d γ b) v) *
        Real.exp (-τ * guoCollisionFreq d γ b v) := by
  have hdiff : DifferentiableAt ℝ
      (fun s : ℝ ↦ guoCollisionFreq d γ b (v + s • EuclideanSpace.single j 1)) 0 := by
    have hc : ContDiff ℝ ∞
        (fun s : ℝ ↦ guoCollisionFreq d γ b (v + s • EuclideanSpace.single j 1)) :=
      (contDiff_guoCollisionFreq hγ₀ hγ₁ b).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const))
    exact (hc.differentiable (by simp)) 0
  have hd_nu : HasDerivAt
      (fun s : ℝ ↦ guoCollisionFreq d γ b (v + s • EuclideanSpace.single j 1))
      (velOnlyDeriv j (guoCollisionFreq d γ b) v) 0 := by
    simpa only [velOnlyDeriv_def] using hdiff.hasDerivAt
  have hd_exp : HasDerivAt
      (fun s : ℝ ↦
        Real.exp (-τ * guoCollisionFreq d γ b (v + s • EuclideanSpace.single j 1)))
      (Real.exp (-τ * guoCollisionFreq d γ b v) *
        (-τ * velOnlyDeriv j (guoCollisionFreq d γ b) v)) 0 := by
    simpa using (hd_nu.const_mul (-τ)).exp
  rw [velOnlyDeriv_def, hd_exp.deriv, mul_comm]

private lemma one_add_pow_le_two_mul_pow {x : ℝ} (hx : 0 ≤ x) {k M : ℕ} (hk : k ≤ M) :
    1 + x ^ k ≤ 2 * (1 + x ^ M) := by
  by_cases hx1 : x ≤ 1
  · have hpow : x ^ k ≤ 1 := pow_le_one₀ hx hx1
    linarith [pow_nonneg hx M]
  · have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hpow : x ^ k ≤ x ^ M := pow_le_pow_right₀ hx1' hk
    linarith [pow_nonneg hx M]

private lemma guoCollisionFreq_nonneg (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ guoCollisionFreq d γ b v := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  exact le_trans (mul_nonneg hν₀.le (by positivity)) (hbd v).1

lemma exists_velOnlyMultiDeriv_exp_neg_mul_nu_bound (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (β : Fin d → ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ {τ : ℝ}, 0 ≤ τ → ∀ v : EuclideanSpace ℝ (Fin d),
        |velOnlyMultiDeriv β (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v| ≤
          C * (1 + (τ * guoCollisionFreq d γ b v) ^ m) *
            Real.exp (-τ * guoCollisionFreq d γ b v) := by
  suffices h : ∀ (n : ℕ) (α : Fin d → ℕ), ∑ i, α i = n →
      ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
        ∀ {τ : ℝ}, 0 ≤ τ → ∀ v : EuclideanSpace ℝ (Fin d),
          |velOnlyMultiDeriv α (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v| ≤
            C * (1 + (τ * guoCollisionFreq d γ b v) ^ m) *
              Real.exp (-τ * guoCollisionFreq d γ b v) from
    h (∑ i, β i) β rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · intro α hα
      have hα0 : α = 0 := by
        ext i; exact (Finset.sum_eq_zero_iff.mp hα) i (Finset.mem_univ i)
      subst hα0
      refine ⟨0, 1, zero_le_one, fun {τ} _ v ↦ ?_⟩
      rw [velOnlyMultiDeriv_zero, abs_of_pos (Real.exp_pos _)]
      have hpos : 0 < Real.exp (-τ * guoCollisionFreq d γ b v) := Real.exp_pos _
      nlinarith
    · intro α hα
      obtain ⟨j, α', hα_eq, hsum'⟩ := exists_split_multiIndex hα
      obtain ⟨m₀, C₀, hC₀_nn, hih₀⟩ := ih n (Nat.lt_succ_self n) α' hsum'
      obtain ⟨S, c, hS_lt, hS_eq⟩ := exists_leibniz_velOnlyMultiDeriv_mul d α'
      have hp_ex : ∀ p : { q : (Fin d → ℕ) × (Fin d → ℕ) // q ∈ S },
          ∃ (mp : ℕ) (Cp : ℝ), 0 ≤ Cp ∧
            ∀ {τ : ℝ}, 0 ≤ τ → ∀ v : EuclideanSpace ℝ (Fin d),
              |velOnlyMultiDeriv p.1.2 (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v| ≤
                Cp * (1 + (τ * guoCollisionFreq d γ b v) ^ mp) *
                  Real.exp (-τ * guoCollisionFreq d γ b v) := fun p ↦ by
        have hlt : ∑ i, p.1.2 i < n + 1 :=
          ((hS_lt p.1 p.2).trans_eq hsum').trans (Nat.lt_succ_self n)
        exact ih (∑ i, p.1.2 i) hlt p.1.2 rfl
      classical
      choose mp Cp hCp_nn hCp_bd using hp_ex
      have hnu_p : ∀ p : { q : (Fin d → ℕ) × (Fin d → ℕ) // q ∈ S },
          ∃ Kp : ℝ, 0 ≤ Kp ∧ ∀ v : EuclideanSpace ℝ (Fin d),
            |velOnlyMultiDeriv (p.1.1 + Pi.single j 1) (guoCollisionFreq d γ b) v| ≤
              Kp * guoCollisionFreq d γ b v := fun p ↦
        abs_velOnlyMultiDeriv_guoCollisionFreq_le hd hγ₀ hγ₁ hb (p.1.1 + Pi.single j 1)
      choose Kp hKp_nn hKp_bd using hnu_p
      obtain ⟨K₀, hK₀_nn, hK₀_bd⟩ :=
        abs_velOnlyMultiDeriv_guoCollisionFreq_le hd hγ₀ hγ₁ hb (Pi.single j 1)
      let M : ℕ := max m₀ (Finset.univ.sup mp) + 1
      let C : ℝ := 2 * (K₀ * C₀ + ∑ p : { q // q ∈ S }, |c p.1| * Kp p * Cp p)
      have hC_nn : 0 ≤ C := by
        refine mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hK₀_nn hC₀_nn) ?_)
        exact Finset.sum_nonneg fun p _ ↦
          mul_nonneg (mul_nonneg (abs_nonneg _) (hKp_nn p)) (hCp_nn p)
      refine ⟨M, C, hC_nn, fun {τ} hτ v ↦ ?_⟩
      have hν_nn : 0 ≤ guoCollisionFreq d γ b v := guoCollisionFreq_nonneg hd hγ₀ hγ₁ hb v
      have hx_nn : 0 ≤ τ * guoCollisionFreq d γ b v := mul_nonneg hτ hν_nn
      have hE_cd : ∀ s : ℝ, ContDiff ℝ ∞
          (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-s * guoCollisionFreq d γ b w)) :=
        fun s ↦ contDiff_exp_neg_mul_nu hγ₀ hγ₁ b s
      have hstep : velOnlyMultiDeriv α (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v =
          velOnlyMultiDeriv α' (fun w ↦
            (-τ * velOnlyDeriv j (guoCollisionFreq d γ b) w) *
              Real.exp (-τ * guoCollisionFreq d γ b w)) v := by
        rw [hα_eq, ← velOnlyMultiDeriv_velOnlyDeriv α' j (hE_cd τ)]
        congr 1; ext w
        exact velOnlyDeriv_exp_neg_mul_nu hγ₀ hγ₁ b τ j w
      have hdv_eq : velOnlyDeriv j (guoCollisionFreq d γ b) =
          velOnlyMultiDeriv (Pi.single j 1) (guoCollisionFreq d γ b) := by
        rw [← zero_add (Pi.single j 1),
          ← velOnlyMultiDeriv_velOnlyDeriv 0 j (contDiff_guoCollisionFreq hγ₀ hγ₁ b),
          velOnlyMultiDeriv_zero]
      have hf_cd : ContDiff ℝ ∞
          (fun w : EuclideanSpace ℝ (Fin d) ↦
            -τ * velOnlyDeriv j (guoCollisionFreq d γ b) w) :=
        contDiff_const.mul (contDiff_infty.mpr fun m ↦ by
          rw [hdv_eq]
          exact contDiff_velOnlyMultiDeriv (Pi.single j 1)
            ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).of_le (by simp)))
      rw [hstep, hS_eq hf_cd (hE_cd τ) v]
      have hterm0 : |(-τ * velOnlyDeriv j (guoCollisionFreq d γ b) v) *
            velOnlyMultiDeriv α' (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v| ≤
          2 * (K₀ * C₀) * (1 + (τ * guoCollisionFreq d γ b v) ^ M) *
            Real.exp (-τ * guoCollisionFreq d γ b v) := by
        have hderiv_j : velOnlyDeriv j (guoCollisionFreq d γ b) v =
            velOnlyMultiDeriv (Pi.single j 1) (guoCollisionFreq d γ b) v :=
          congrFun hdv_eq v
        have hdj : |-τ * velOnlyDeriv j (guoCollisionFreq d γ b) v| ≤
            K₀ * (τ * guoCollisionFreq d γ b v) := by
          rw [abs_mul, abs_neg, abs_of_nonneg hτ, hderiv_j]
          calc τ * |velOnlyMultiDeriv (Pi.single j 1) (guoCollisionFreq d γ b) v|
              ≤ τ * (K₀ * guoCollisionFreq d γ b v) :=
                mul_le_mul_of_nonneg_left (hK₀_bd v) hτ
            _ = K₀ * (τ * guoCollisionFreq d γ b v) := by ring
        have hα'_bd := hih₀ hτ v
        have hm₀_le : m₀ + 1 ≤ M := by omega
        have hpoly : (τ * guoCollisionFreq d γ b v) *
            (1 + (τ * guoCollisionFreq d γ b v) ^ m₀) ≤
            2 * (1 + (τ * guoCollisionFreq d γ b v) ^ M) := by
          have hx_le : τ * guoCollisionFreq d γ b v ≤
              1 + (τ * guoCollisionFreq d γ b v) ^ M := by
            by_cases hx1 : τ * guoCollisionFreq d γ b v ≤ 1
            · linarith [pow_nonneg hx_nn M]
            · have hle : (1 : ℕ) ≤ M := by omega
              have hp1 : (τ * guoCollisionFreq d γ b v) ^ 1 ≤
                  (τ * guoCollisionFreq d γ b v) ^ M :=
                pow_le_pow_right₀ (le_of_not_ge hx1) hle
              simpa using hp1.trans (by linarith)
          have hpow0 : (τ * guoCollisionFreq d γ b v) ^ (m₀ + 1) ≤
              1 + (τ * guoCollisionFreq d γ b v) ^ M := by
            by_cases hx1 : τ * guoCollisionFreq d γ b v ≤ 1
            · exact (pow_le_one₀ hx_nn hx1).trans (by linarith [pow_nonneg hx_nn M])
            · exact (pow_le_pow_right₀ (le_of_not_ge hx1) hm₀_le).trans (by linarith)
          calc (τ * guoCollisionFreq d γ b v) * (1 + (τ * guoCollisionFreq d γ b v) ^ m₀)
              = τ * guoCollisionFreq d γ b v + (τ * guoCollisionFreq d γ b v) ^ (m₀ + 1) := by
                  ring
            _ ≤ (1 + (τ * guoCollisionFreq d γ b v) ^ M) +
                  (1 + (τ * guoCollisionFreq d γ b v) ^ M) := add_le_add hx_le hpow0
            _ = 2 * (1 + (τ * guoCollisionFreq d γ b v) ^ M) := by ring
        rw [abs_mul]
        calc |-τ * velOnlyDeriv j (guoCollisionFreq d γ b) v| *
              |velOnlyMultiDeriv α' (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v|
            ≤ (K₀ * (τ * guoCollisionFreq d γ b v)) *
                (C₀ * (1 + (τ * guoCollisionFreq d γ b v) ^ m₀) *
                  Real.exp (-τ * guoCollisionFreq d γ b v)) :=
              mul_le_mul hdj hα'_bd (abs_nonneg _) (mul_nonneg hK₀_nn hx_nn)
          _ = K₀ * C₀ * ((τ * guoCollisionFreq d γ b v) *
                (1 + (τ * guoCollisionFreq d γ b v) ^ m₀)) *
                Real.exp (-τ * guoCollisionFreq d γ b v) := by ring
          _ ≤ K₀ * C₀ * (2 * (1 + (τ * guoCollisionFreq d γ b v) ^ M)) *
                Real.exp (-τ * guoCollisionFreq d γ b v) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpoly (mul_nonneg hK₀_nn hC₀_nn))
                (Real.exp_pos _).le
          _ = 2 * (K₀ * C₀) * (1 + (τ * guoCollisionFreq d γ b v) ^ M) *
                Real.exp (-τ * guoCollisionFreq d γ b v) := by ring
      have hterm_p : ∀ p : { q : (Fin d → ℕ) × (Fin d → ℕ) // q ∈ S },
          |c p.1 * velOnlyMultiDeriv p.1.1
              (fun w ↦ -τ * velOnlyDeriv j (guoCollisionFreq d γ b) w) v *
              velOnlyMultiDeriv p.1.2 (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v| ≤
            2 * (|c p.1| * Kp p * Cp p) * (1 + (τ * guoCollisionFreq d γ b v) ^ M) *
              Real.exp (-τ * guoCollisionFreq d γ b v) := fun p ↦ by
        have hderiv_p : velOnlyMultiDeriv p.1.1
            (fun w ↦ -τ * velOnlyDeriv j (guoCollisionFreq d γ b) w) v =
            -τ * velOnlyMultiDeriv (p.1.1 + Pi.single j 1) (guoCollisionFreq d γ b) v := by
          rw [velOnlyMultiDeriv_const_mul,
            velOnlyMultiDeriv_velOnlyDeriv p.1.1 j (contDiff_guoCollisionFreq hγ₀ hγ₁ b)]
        have hdp : |velOnlyMultiDeriv p.1.1
            (fun w ↦ -τ * velOnlyDeriv j (guoCollisionFreq d γ b) w) v| ≤
            Kp p * (τ * guoCollisionFreq d γ b v) := by
          rw [hderiv_p, abs_mul, abs_neg, abs_of_nonneg hτ]
          calc τ * |velOnlyMultiDeriv (p.1.1 + Pi.single j 1) (guoCollisionFreq d γ b) v|
              ≤ τ * (Kp p * guoCollisionFreq d γ b v) :=
                mul_le_mul_of_nonneg_left (hKp_bd p v) hτ
            _ = Kp p * (τ * guoCollisionFreq d γ b v) := by ring
        have hmp_le : mp p + 1 ≤ M := by
          have hle : mp p ≤ Finset.univ.sup mp := Finset.le_sup (Finset.mem_univ p)
          omega
        have hpoly_p : (τ * guoCollisionFreq d γ b v) *
            (1 + (τ * guoCollisionFreq d γ b v) ^ mp p) ≤
            2 * (1 + (τ * guoCollisionFreq d γ b v) ^ M) := by
          have hx_le : τ * guoCollisionFreq d γ b v ≤
              1 + (τ * guoCollisionFreq d γ b v) ^ M := by
            by_cases hx1 : τ * guoCollisionFreq d γ b v ≤ 1
            · linarith [pow_nonneg hx_nn M]
            · have hle : (1 : ℕ) ≤ M := by omega
              have hp1 : (τ * guoCollisionFreq d γ b v) ^ 1 ≤
                  (τ * guoCollisionFreq d γ b v) ^ M :=
                pow_le_pow_right₀ (le_of_not_ge hx1) hle
              simpa using hp1.trans (by linarith)
          have hpow_le : (τ * guoCollisionFreq d γ b v) ^ (mp p + 1) ≤
              1 + (τ * guoCollisionFreq d γ b v) ^ M := by
            by_cases hx1 : τ * guoCollisionFreq d γ b v ≤ 1
            · exact (pow_le_one₀ hx_nn hx1).trans (by linarith [pow_nonneg hx_nn M])
            · exact (pow_le_pow_right₀ (le_of_not_ge hx1) hmp_le).trans (by linarith)
          calc (τ * guoCollisionFreq d γ b v) * (1 + (τ * guoCollisionFreq d γ b v) ^ mp p)
              = τ * guoCollisionFreq d γ b v +
                  (τ * guoCollisionFreq d γ b v) ^ (mp p + 1) := by ring
            _ ≤ (1 + (τ * guoCollisionFreq d γ b v) ^ M) +
                  (1 + (τ * guoCollisionFreq d γ b v) ^ M) := add_le_add hx_le hpow_le
            _ = 2 * (1 + (τ * guoCollisionFreq d γ b v) ^ M) := by ring
        rw [abs_mul, abs_mul]
        calc |c p.1| * |velOnlyMultiDeriv p.1.1
              (fun w ↦ -τ * velOnlyDeriv j (guoCollisionFreq d γ b) w) v| *
              |velOnlyMultiDeriv p.1.2 (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v|
            ≤ |c p.1| * (Kp p * (τ * guoCollisionFreq d γ b v)) *
                (Cp p * (1 + (τ * guoCollisionFreq d γ b v) ^ mp p) *
                  Real.exp (-τ * guoCollisionFreq d γ b v)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hdp (abs_nonneg _))
                (hCp_bd p hτ v) (abs_nonneg _)
                (mul_nonneg (abs_nonneg _) (mul_nonneg (hKp_nn p) hx_nn))
          _ = |c p.1| * Kp p * Cp p *
                ((τ * guoCollisionFreq d γ b v) *
                  (1 + (τ * guoCollisionFreq d γ b v) ^ mp p)) *
                Real.exp (-τ * guoCollisionFreq d γ b v) := by ring
          _ ≤ |c p.1| * Kp p * Cp p * (2 * (1 + (τ * guoCollisionFreq d γ b v) ^ M)) *
                Real.exp (-τ * guoCollisionFreq d γ b v) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpoly_p
                  (mul_nonneg (mul_nonneg (abs_nonneg _) (hKp_nn p)) (hCp_nn p)))
                (Real.exp_pos _).le
          _ = 2 * (|c p.1| * Kp p * Cp p) * (1 + (τ * guoCollisionFreq d γ b v) ^ M) *
                Real.exp (-τ * guoCollisionFreq d γ b v) := by ring
      have hsum_bd : |∑ q ∈ S, c q * velOnlyMultiDeriv q.1
            (fun w ↦ -τ * velOnlyDeriv j (guoCollisionFreq d γ b) w) v *
            velOnlyMultiDeriv q.2 (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v| ≤
          2 * (∑ p : { q // q ∈ S }, |c p.1| * Kp p * Cp p) *
            (1 + (τ * guoCollisionFreq d γ b v) ^ M) *
            Real.exp (-τ * guoCollisionFreq d γ b v) := by
        calc |∑ q ∈ S, _|
            ≤ ∑ q ∈ S, |c q * velOnlyMultiDeriv q.1
                (fun w ↦ -τ * velOnlyDeriv j (guoCollisionFreq d γ b) w) v *
                velOnlyMultiDeriv q.2 (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ p : { q // q ∈ S }, |c p.1 * velOnlyMultiDeriv p.1.1
                (fun w ↦ -τ * velOnlyDeriv j (guoCollisionFreq d γ b) w) v *
                velOnlyMultiDeriv p.1.2 (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v| :=
              (Finset.sum_coe_sort S _).symm
          _ ≤ ∑ p : { q // q ∈ S },
                2 * (|c p.1| * Kp p * Cp p) * (1 + (τ * guoCollisionFreq d γ b v) ^ M) *
                  Real.exp (-τ * guoCollisionFreq d γ b v) :=
              Finset.sum_le_sum fun p _ ↦ hterm_p p
          _ = 2 * (∑ p : { q // q ∈ S }, |c p.1| * Kp p * Cp p) *
                (1 + (τ * guoCollisionFreq d γ b v) ^ M) *
                Real.exp (-τ * guoCollisionFreq d γ b v) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      calc |(-τ * velOnlyDeriv j (guoCollisionFreq d γ b) v) *
              velOnlyMultiDeriv α' (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v +
            ∑ q ∈ S, c q * velOnlyMultiDeriv q.1
              (fun w ↦ -τ * velOnlyDeriv j (guoCollisionFreq d γ b) w) v *
              velOnlyMultiDeriv q.2 (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v|
          ≤ |(-τ * velOnlyDeriv j (guoCollisionFreq d γ b) v) *
              velOnlyMultiDeriv α' (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v| +
            |∑ q ∈ S, _| := abs_add_le _ _
        _ ≤ 2 * (K₀ * C₀) * (1 + (τ * guoCollisionFreq d γ b v) ^ M) *
              Real.exp (-τ * guoCollisionFreq d γ b v) +
            2 * (∑ p : { q // q ∈ S }, |c p.1| * Kp p * Cp p) *
              (1 + (τ * guoCollisionFreq d γ b v) ^ M) *
              Real.exp (-τ * guoCollisionFreq d γ b v) := add_le_add hterm0 hsum_bd
        _ = C * (1 + (τ * guoCollisionFreq d γ b v) ^ M) *
              Real.exp (-τ * guoCollisionFreq d γ b v) := by
            dsimp only [C]; ring

lemma exists_velOnlyMultiDeriv_exp_neg_mul_nu_exp_half (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (β : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {τ : ℝ}, 0 ≤ τ → ∀ v : EuclideanSpace ℝ (Fin d),
        |velOnlyMultiDeriv β (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v| ≤
          C * Real.exp (-(τ * guoCollisionFreq d γ b v) / 2) := by
  obtain ⟨m, C₀, hC₀_nn, hbd⟩ :=
    exists_velOnlyMultiDeriv_exp_neg_mul_nu_bound hd hγ₀ hγ₁ hb β
  refine ⟨C₀ * (1 + (2 * (m : ℝ)) ^ m),
    mul_nonneg hC₀_nn (by positivity), fun {τ} hτ v ↦ ?_⟩
  have hν_nn : 0 ≤ guoCollisionFreq d γ b v := guoCollisionFreq_nonneg hd hγ₀ hγ₁ hb v
  have hx_nn : 0 ≤ τ * guoCollisionFreq d γ b v := mul_nonneg hτ hν_nn
  let x : ℝ := τ * guoCollisionFreq d γ b v
  have hexp_half : Real.exp (-x) ≤ Real.exp (-x / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow_exp : x ^ m * Real.exp (-x) ≤ (2 * (m : ℝ)) ^ m * Real.exp (-x / 2) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [pow_zero, one_mul]; exact hexp_half
    · have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
      have ht_nn : 0 ≤ x / (2 * (m : ℝ)) := div_nonneg hx_nn hm_pos.le
      have hle_exp : x / (2 * (m : ℝ)) ≤ Real.exp (x / (2 * (m : ℝ))) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      have hpow_le : (x / (2 * (m : ℝ))) ^ m ≤ (Real.exp (x / (2 * (m : ℝ)))) ^ m :=
        pow_le_pow_left₀ ht_nn hle_exp m
      have hexp_eq : (Real.exp (x / (2 * (m : ℝ)))) ^ m = Real.exp (x / 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
      rw [div_pow, hexp_eq, div_le_iff₀ (pow_pos hm_pos m)] at hpow_le
      calc x ^ m * Real.exp (-x)
          ≤ (Real.exp (x / 2) * (2 * (m : ℝ)) ^ m) * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
        _ = (2 * (m : ℝ)) ^ m * (Real.exp (x / 2) * Real.exp (-x)) := by ring
        _ = (2 * (m : ℝ)) ^ m * Real.exp (-x / 2) := by
            rw [← Real.exp_add]; congr 2; ring
  have hcomb : (1 + x ^ m) * Real.exp (-x) ≤
      (1 + (2 * (m : ℝ)) ^ m) * Real.exp (-x / 2) := by
    rw [add_mul, one_mul, add_mul, one_mul]
    exact add_le_add hexp_half hpow_exp
  calc |velOnlyMultiDeriv β (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v|
      ≤ C₀ * (1 + x ^ m) * Real.exp (-x) := by simpa only [x, neg_mul] using hbd hτ v
    _ = C₀ * ((1 + x ^ m) * Real.exp (-x)) := by ring
    _ ≤ C₀ * ((1 + (2 * (m : ℝ)) ^ m) * Real.exp (-x / 2)) :=
        mul_le_mul_of_nonneg_left hcomb hC₀_nn
    _ = C₀ * (1 + (2 * (m : ℝ)) ^ m) * Real.exp (-x / 2) := by ring

lemma isPhaseSmooth_guoS {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) (τ : ℝ) {k : ℕ∞}
    {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsPhaseSmooth d k φ) :
    IsPhaseSmooth d k (guoS d γ b τ φ) := by
  have hE : IsPhaseSmooth d k (fun _ w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) :=
    fun _ ↦ ((contDiff_exp_neg_mul_nu hγ₀ hγ₁ b τ).of_le (by exact_mod_cast le_top)).comp
      contDiff_snd
  exact hE.mul (isPhaseSmooth_phaseShiftFlow τ hφ)

lemma hasDerivAt_guoS (γ : ℝ) (b : ℝ → ℝ)
    {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsPhaseSmooth d 1 φ) (τ₀ : ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun τ ↦ guoS d γ b τ φ x v)
      (-(transportOp (guoS d γ b τ₀ φ) x v) -
        guoCollisionFreq d γ b v * guoS d γ b τ₀ φ x v) τ₀ := by
  let y : UnitAddTorus (Fin d) := x - toUnitAddTorus (τ₀ • v)
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ φ (y + toUnitAddTorus u) v
  have hF_cd : ContDiff ℝ 1 F := (hφ y).comp (contDiff_id.prodMk contDiff_const)
  have hF_diff : Differentiable ℝ F := hF_cd.differentiable one_ne_zero
  have hline : HasDerivAt (fun τ : ℝ ↦ (τ₀ - τ) • v) (-v) τ₀ := by
    have hs : HasDerivAt (fun τ : ℝ ↦ τ₀ - τ) (-1 : ℝ) τ₀ :=
      (((hasDerivAt_const τ₀ τ₀).sub (hasDerivAt_id τ₀)).congr_deriv
        (by ring)).congr_of_eventuallyEq (.of_forall fun τ ↦ rfl)
    simpa using hs.smul_const v
  have hshift_eq : (fun τ : ℝ ↦ F ((τ₀ - τ) • v)) =
      fun τ ↦ phaseShiftFlow τ φ x v := by
    ext τ
    dsimp only [F, y, phaseShiftFlow]
    rw [sub_smul, toUnitAddTorus_sub]
    have hxy : (x - toUnitAddTorus (τ₀ • v)) +
        (toUnitAddTorus (τ₀ • v) - toUnitAddTorus (τ • v)) =
        x - toUnitAddTorus (τ • v) := by abel
    rw [hxy]
  have hd_shift0 : HasDerivAt (fun τ ↦ phaseShiftFlow τ φ x v)
      (fderiv ℝ F 0 (-v)) τ₀ := by
    rw [← hshift_eq]
    have h0 : (τ₀ - τ₀) • v = 0 := by simp
    have hfd0 : HasFDerivAt F (fderiv ℝ F 0) ((τ₀ - τ₀) • v) := by
      rw [h0]; exact (hF_diff 0).hasFDerivAt
    exact hfd0.comp_hasDerivAt τ₀ hline
  have hv_sum : -v = ∑ i : Fin d, (-v i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp only [PiLp.neg_apply]
    change -v.ofLp j =
      (∑ i : Fin d, (-v.ofLp i) • EuclideanSpace.single i (1 : ℝ)).ofLp j
    simp [EuclideanSpace.single, Pi.single_apply]
  have hfd_single : ∀ i : Fin d,
      fderiv ℝ F 0 (EuclideanSpace.single i (1 : ℝ)) =
        torusDeriv i (phaseShiftFlow τ₀ φ) x v := fun i ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    have h0 : (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = 0 := zero_smul ℝ _
    have hfd0 : HasFDerivAt F (fderiv ℝ F 0)
        ((0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      rw [h0]; exact (hF_diff 0).hasFDerivAt
    have hds : HasDerivAt (fun s : ℝ ↦ F (s • EuclideanSpace.single i (1 : ℝ)))
        (fderiv ℝ F 0 (EuclideanSpace.single i (1 : ℝ))) 0 := by
      simpa only [Function.comp_def] using hfd0.comp_hasDerivAt 0 hl
    have ht : torusDeriv i φ y v = torusDeriv i (phaseShiftFlow τ₀ φ) x v := by
      have htp := torusDeriv_phaseShiftFlow τ₀ hφ i
      exact (congrFun (congrFun htp x) v).symm
    rw [← ht, torusDeriv_def]
    exact hds.deriv.symm
  have hfd_val : fderiv ℝ F 0 (-v) = -transportOp (phaseShiftFlow τ₀ φ) x v := by
    rw [hv_sum, map_sum]
    simp_rw [map_smul, smul_eq_mul, hfd_single]
    rw [transportOp_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hd_shift : HasDerivAt (fun τ ↦ phaseShiftFlow τ φ x v)
      (-transportOp (phaseShiftFlow τ₀ φ) x v) τ₀ := by
    rwa [hfd_val] at hd_shift0
  have hd_exp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ * guoCollisionFreq d γ b v))
      (-guoCollisionFreq d γ b v * Real.exp (-τ₀ * guoCollisionFreq d γ b v)) τ₀ := by
    have hl : HasDerivAt (fun τ : ℝ ↦ -τ * guoCollisionFreq d γ b v)
        (-guoCollisionFreq d γ b v) τ₀ := by
      simpa using (hasDerivAt_id τ₀).neg.mul_const (guoCollisionFreq d γ b v)
    simpa [mul_comm] using hl.exp
  have hprod := hd_exp.mul hd_shift
  have hsm_sh : IsPhaseSmooth d 1 (phaseShiftFlow τ₀ φ) :=
    isPhaseSmooth_phaseShiftFlow τ₀ hφ
  have htr_mul : Real.exp (-τ₀ * guoCollisionFreq d γ b v) *
      transportOp (phaseShiftFlow τ₀ φ) x v =
      transportOp (guoS d γ b τ₀ φ) x v := by
    rw [transportOp_def, transportOp_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htm : torusDeriv i (guoS d γ b τ₀ φ) x v =
        Real.exp (-τ₀ * guoCollisionFreq d γ b v) *
          torusDeriv i (phaseShiftFlow τ₀ φ) x v := by
      rw [torusDeriv_def, torusDeriv_def]
      exact deriv_const_mul (Real.exp (-τ₀ * guoCollisionFreq d γ b v))
        (hsm_sh.hasDerivAt_torus i x v 0).differentiableAt
    rw [htm]
    ring
  refine (hprod.congr_of_eventuallyEq (.of_forall fun τ ↦ rfl)).congr_deriv ?_
  dsimp only [guoS_apply]
  rw [← htr_mul]
  ring

lemma phasePartialDeriv_guoS_split {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) (α β : Fin d → ℕ) :
    ∃ (LT : List ((Fin d → ℕ) × ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ)),
      (∀ q ∈ LT, ∑ i, q.2.2.2.1 i < ∑ i, β i ∧
        ∑ i, q.2.2.1 i + ∑ i, q.2.2.2.1 i ≤ ∑ i, α i + ∑ i, β i) ∧
      ∀ (τ : ℝ) {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ φ → ∀ x v,
          phasePartialDeriv α β (guoS d γ b τ φ) x v =
            Real.exp (-τ * guoCollisionFreq d γ b v) *
              phaseShiftFlow τ (phasePartialDeriv α β φ) x v +
            (LT.map fun q ↦ q.2.2.2.2 * τ ^ q.2.1 *
              velOnlyMultiDeriv q.1 (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v *
              phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x v).sum := by
  obtain ⟨S, c, hS_lt, hS_eq⟩ := phasePartialDeriv_velFun_mul (d := d) α β
  obtain ⟨L, hL_prop, hL_eq⟩ := exists_phasePartialDeriv_phaseShiftFlow (d := d) α β
  have hL_p : ∀ p : (Fin d → ℕ) × (Fin d → ℕ),
      ∃ Lp : List (ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ),
        (∀ t ∈ Lp, 1 ≤ t.1 ∧
          ∑ i, t.2.1 i + ∑ i, t.2.2.1 i = ∑ i, α i + ∑ i, p.2 i ∧
          ∑ i, t.2.2.1 i < ∑ i, p.2 i) ∧
        ∀ (τ : ℝ) {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ φ → ∀ x v,
            phasePartialDeriv α p.2 (phaseShiftFlow τ φ) x v =
              phaseShiftFlow τ (phasePartialDeriv α p.2 φ) x v +
              (Lp.map fun t ↦ t.2.2.2 * τ ^ t.1 *
                phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) x v).sum :=
    fun p ↦ exists_phasePartialDeriv_phaseShiftFlow (d := d) α p.2
  classical
  choose Lp hLp_prop hLp_eq using hL_p
  let L_top : List ((Fin d → ℕ) × ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ) :=
    L.map fun t ↦ (0, t.1, t.2.1, t.2.2.1, t.2.2.2)
  let L_sub : List ((Fin d → ℕ) × ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ) :=
    S.toList.flatMap fun p ↦
      (p.1, 0, α, p.2, c p) ::
        (Lp p).map fun t ↦ (p.1, t.1, t.2.1, t.2.2.1, c p * t.2.2.2)
  refine ⟨L_top ++ L_sub, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq1 | hq2
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq1
      obtain ⟨_, h2, h1⟩ := hL_prop t ht
      exact ⟨h1, h2.le⟩
    · obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hq2
      have hpS : p ∈ S := Finset.mem_toList.mp hp
      have hplt := hS_lt p hpS
      rcases List.mem_cons.mp hqp with rfl | hqp'
      · dsimp only; exact ⟨hplt, by omega⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hqp'
        obtain ⟨_, h2, h1⟩ := hLp_prop p t ht
        dsimp only; exact ⟨h1.trans hplt, by omega⟩
  · intro τ φ hφ x v
    let E : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)
    have hE_cd : ContDiff ℝ ∞ E := contDiff_exp_neg_mul_nu hγ₀ hγ₁ b τ
    have hsh_sm : IsPhaseSmooth d ∞ (phaseShiftFlow τ φ) :=
      isPhaseSmooth_phaseShiftFlow τ hφ
    have hsplit := hS_eq (g := E) (h := phaseShiftFlow τ φ) hE_cd hsh_sm x v
    have hguo_eq : guoS d γ b τ φ = fun y w ↦ E w * phaseShiftFlow τ φ y w := rfl
    rw [hguo_eq, hsplit, hL_eq τ hφ x v]
    have htop_eq : (L_top.map fun q ↦ q.2.2.2.2 * τ ^ q.2.1 *
        velOnlyMultiDeriv q.1 E v *
        phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x v).sum =
        E v * (L.map fun t ↦ t.2.2.2 * τ ^ t.1 *
          phaseShiftFlow τ (phasePartialDeriv t.2.1 t.2.2.1 φ) x v).sum := by
      rw [List.map_map]
      simp only [Function.comp_def, velOnlyMultiDeriv_zero]
      clear hL_prop hL_eq
      induction L with
      | nil => simp
      | cons t L ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        rw [ih]
        ring
    have hsub_eq : (L_sub.map fun q ↦ q.2.2.2.2 * τ ^ q.2.1 *
        velOnlyMultiDeriv q.1 E v *
        phaseShiftFlow τ (phasePartialDeriv q.2.2.1 q.2.2.2.1 φ) x v).sum =
        ∑ p ∈ S, c p * velOnlyMultiDeriv p.1 E v *
          phasePartialDeriv α p.2 (phaseShiftFlow τ φ) x v := by
      have htoList : ∀ (f : (Fin d → ℕ) × (Fin d → ℕ) → ℝ),
          ∑ p ∈ S, f p = (S.toList.map f).sum := fun f ↦ by
        rw [Finset.sum_eq_multiset_sum]
        conv_lhs => rw [← Multiset.coe_toList S.val]
        rfl
      rw [htoList]
      dsimp only [L_sub]
      induction S.toList with
      | nil => simp
      | cons p ps ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons]
        rw [ih]
        refine congr_arg₂ (· + ·) ?_ rfl
        rw [hLp_eq p τ hφ x v, pow_zero, mul_one, mul_add]
        refine congr_arg₂ (· + ·) (by ring) ?_
        rw [List.map_map]
        clear hLp_prop hLp_eq ih
        induction (Lp p) with
        | nil => simp
        | cons t rest ihL =>
          simp only [List.map_cons, List.sum_cons, mul_add, Function.comp_def] at ihL ⊢
          rw [ihL]
          ring
    rw [List.map_append, List.sum_append, htop_eq, hsub_eq]
    ring

end TransportDampingDuhamel

section DuhamelL2Estimates

variable {d : ℕ}

lemma sq_intervalIntegral_mul_le {t : ℝ} (ht : 0 ≤ t) {a b : ℝ → ℝ}
    (ha_m : AEStronglyMeasurable a (volume.restrict (Set.Ioc 0 t)))
    (hb_m : AEStronglyMeasurable b (volume.restrict (Set.Ioc 0 t)))
    (ha2 : IntervalIntegrable (fun s ↦ (a s) ^ 2) volume 0 t)
    (hb2 : IntervalIntegrable (fun s ↦ (b s) ^ 2) volume 0 t) :
    (∫ s in (0 : ℝ)..t, |a s * b s|) ^ 2 ≤
      (∫ s in (0 : ℝ)..t, (a s) ^ 2) * (∫ s in (0 : ℝ)..t, (b s) ^ 2) := by
  have hab_m : AEStronglyMeasurable (fun s ↦ |a s * b s|) (volume.restrict (Set.Ioc 0 t)) :=
    continuous_abs.comp_aestronglyMeasurable (ha_m.mul hb_m)
  have hab_ii : IntervalIntegrable (fun s ↦ |a s * b s|) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at ha2 hb2 ⊢
    refine ((ha2.add hb2).const_mul (1 / 2 : ℝ)).mono' hab_m (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|a s| - |b s|), abs_mul (a s) (b s), sq_abs (a s), sq_abs (b s)]
  set A : ℝ := ∫ s in (0 : ℝ)..t, (a s) ^ 2
  set B : ℝ := ∫ s in (0 : ℝ)..t, (b s) ^ 2
  set C : ℝ := ∫ s in (0 : ℝ)..t, |a s * b s|
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg ht fun _ _ ↦ abs_nonneg _
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * A - 2 * r * C + B := fun r ↦ by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (r * |a s| - |b s|) ^ 2 :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
    have hexp : (fun s ↦ (r * |a s| - |b s|) ^ 2) =
        fun s ↦ r ^ 2 * (a s) ^ 2 - 2 * r * |a s * b s| + (b s) ^ 2 := by
      ext s
      rw [abs_mul, sub_sq, mul_pow, sq_abs, sq_abs]
      ring
    rw [hexp, intervalIntegral.integral_add ((ha2.const_mul (r ^ 2)).sub (hab_ii.const_mul _)) hb2,
      intervalIntegral.integral_sub (ha2.const_mul (r ^ 2)) (hab_ii.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  rcases hA.eq_or_lt with hA0 | hA_pos
  · rw [← hA0, zero_mul]
    have hC0 : C = 0 := by
      by_contra hC_ne
      have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC_ne)
      have hq := hquad ((B + 1) / (2 * C))
      rw [← hA0, mul_zero, zero_sub] at hq
      have hmul : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp
      linarith
    rw [hC0]; norm_num
  · have hq := hquad (C / A)
    have hmul1 : (C / A) ^ 2 * A = C ^ 2 / A := by field_simp
    have hmul2 : 2 * (C / A) * C = 2 * (C ^ 2 / A) := by field_simp
    rw [hmul1, hmul2] at hq
    have hle : C ^ 2 / A ≤ B := by linarith
    exact ((div_le_iff₀ hA_pos).mp hle).trans_eq (mul_comm B A)

lemma intervalIntegral_exp_neg_sub_le {r a b : ℝ} (hr : 0 < r) (_hab : a ≤ b) :
    (∫ s in a..b, Real.exp (-r * (b - s))) ≤ 1 / r := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (-r * (b - s)) / r
  have hd : ∀ s ∈ Set.uIcc a b, HasDerivAt F (Real.exp (-r * (b - s))) s := fun s _ ↦ by
    have hl : HasDerivAt (fun u : ℝ ↦ -r * (b - u)) r s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ b - u) (-1) s :=
        ((hasDerivAt_const s b).sub (hasDerivAt_id s)).congr_deriv (by ring)
      simpa using h1.const_mul (-r)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-r * (b - u)))
        (Real.exp (-r * (b - s)) * r) s := hl.exp
    simpa [F, hr.ne'] using hexp.div_const r
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-r * (b - s))) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp only [F]
  rw [sub_self, mul_zero, Real.exp_zero]
  have hnn : 0 ≤ Real.exp (-r * (b - a)) / r := div_nonneg (Real.exp_pos _).le hr.le
  linarith

lemma intervalIntegral_exp_neg_sub_left_le {r a b : ℝ} (hr : 0 < r) (_hab : a ≤ b) :
    (∫ t in a..b, Real.exp (-r * (t - a))) ≤ 1 / r := by
  let F : ℝ → ℝ := fun t ↦ -Real.exp (-r * (t - a)) / r
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt F (Real.exp (-r * (t - a))) t := fun t _ ↦ by
    have hl : HasDerivAt (fun u : ℝ ↦ -r * (u - a)) (-r) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u - a) 1 t :=
        ((hasDerivAt_id t).sub (hasDerivAt_const t a)).congr_deriv (by ring)
      simpa using h1.const_mul (-r)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-r * (u - a)))
        (Real.exp (-r * (t - a)) * (-r)) t := hl.exp
    have hneg : HasDerivAt (fun u : ℝ ↦ -Real.exp (-r * (u - a)))
        (Real.exp (-r * (t - a)) * r) t :=
      (hexp.neg).congr_deriv (by ring)
    simpa [F, hr.ne'] using hneg.div_const r
  have hint : IntervalIntegrable (fun t ↦ Real.exp (-r * (t - a))) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp only [F]
  rw [sub_self, mul_zero, Real.exp_zero, neg_div, neg_div, sub_neg_eq_add]
  have hnn : 0 ≤ Real.exp (-r * (b - a)) / r := div_nonneg (Real.exp_pos _).le hr.le
  linarith

lemma integrable_sq_guoS (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {τ : ℝ} (hτ : 0 ≤ τ)
    {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_sm : AEStronglyMeasurable (Function.uncurry (phaseShiftFlow τ φ))
      (volume.prod volume))
    (hφ : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (φ q.1 q.2) ^ 2) (volume.prod volume)) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoS d γ b τ φ q.1 q.2) ^ 2) (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoS d γ b τ φ q.1 q.2) ^ 2) ≤
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (φ q.1 q.2) ^ 2 := by
  have hsh_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phaseShiftFlow τ φ q.1 q.2) ^ 2) (volume.prod volume) :=
    (integrable_phaseShiftFlow_iff (d := d) τ (F := fun y w ↦ (φ y w) ^ 2)).mpr hφ
  have hsh_eq : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phaseShiftFlow τ φ q.1 q.2) ^ 2) =
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (φ q.1 q.2) ^ 2 :=
    integral_phaseShiftFlow (d := d) τ (F := fun y w ↦ (φ y w) ^ 2)
  have hE_cont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-τ * guoCollisionFreq d γ b q.2)) :=
    ((contDiff_exp_neg_mul_nu hγ₀ hγ₁ b τ).continuous).comp continuous_snd
  have hm : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoS d γ b τ φ q.1 q.2) ^ 2) (volume.prod volume) :=
    ((hE_cont.aestronglyMeasurable.mul hφ_sm).pow 2)
  have hint : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoS d γ b τ φ q.1 q.2) ^ 2) (volume.prod volume) := by
    refine hsh_int.mono' hm (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), guoS_apply, mul_pow]
    have hE_le : (Real.exp (-τ * guoCollisionFreq d γ b q.2)) ^ 2 ≤ 1 := by
      have hν_nn := guoCollisionFreq_nonneg hd hγ₀ hγ₁ hb q.2
      have h1 : Real.exp (-τ * guoCollisionFreq d γ b q.2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith [Real.exp_pos (-τ * guoCollisionFreq d γ b q.2)]
    nlinarith [sq_nonneg (phaseShiftFlow τ φ q.1 q.2)]
  refine ⟨hint, ?_⟩
  rw [← hsh_eq]
  refine integral_mono hint hsh_int fun q ↦ ?_
  rw [guoS_apply, mul_pow]
  have hE_le : (Real.exp (-τ * guoCollisionFreq d γ b q.2)) ^ 2 ≤ 1 := by
    have hν_nn := guoCollisionFreq_nonneg hd hγ₀ hγ₁ hb q.2
    have h1 : Real.exp (-τ * guoCollisionFreq d γ b q.2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [Real.exp_pos (-τ * guoCollisionFreq d γ b q.2)]
  nlinarith [sq_nonneg (phaseShiftFlow τ φ q.1 q.2)]

lemma integrable_nu_sq_guoS (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {τ : ℝ} (hτ : 0 ≤ τ)
    {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_sm : AEStronglyMeasurable (Function.uncurry (phaseShiftFlow τ φ))
      (volume.prod volume))
    (hφ : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (φ q.1 q.2) ^ 2) (volume.prod volume)) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (guoS d γ b τ φ q.1 q.2) ^ 2) (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (guoS d γ b τ φ q.1 q.2) ^ 2) ≤
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (φ q.1 q.2) ^ 2 := by
  have hsh_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (phaseShiftFlow τ φ q.1 q.2) ^ 2) (volume.prod volume) :=
    (integrable_velWeight_phaseShiftFlow_iff (d := d) τ
      (w := guoCollisionFreq d γ b) (F := fun y w ↦ (φ y w) ^ 2)).mpr hφ
  have hsh_eq : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phaseShiftFlow τ φ q.1 q.2) ^ 2) =
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (φ q.1 q.2) ^ 2 :=
    integral_velWeight_phaseShiftFlow (d := d) τ
      (guoCollisionFreq d γ b) (fun y w ↦ (φ y w) ^ 2)
  have hν_cont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2) :=
    ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous).comp continuous_snd
  have hE_cont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-τ * guoCollisionFreq d γ b q.2)) :=
    ((contDiff_exp_neg_mul_nu hγ₀ hγ₁ b τ).continuous).comp continuous_snd
  have hm : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 * (guoS d γ b τ φ q.1 q.2) ^ 2) (volume.prod volume) :=
    hν_cont.aestronglyMeasurable.mul ((hE_cont.aestronglyMeasurable.mul hφ_sm).pow 2)
  have hint : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (guoS d γ b τ φ q.1 q.2) ^ 2) (volume.prod volume) := by
    refine hsh_int.mono' hm (.of_forall fun q ↦ ?_)
    have hν_nn := guoCollisionFreq_nonneg hd hγ₀ hγ₁ hb q.2
    rw [Real.norm_of_nonneg (mul_nonneg hν_nn (sq_nonneg _)), guoS_apply, mul_pow]
    have hE_le : (Real.exp (-τ * guoCollisionFreq d γ b q.2)) ^ 2 ≤ 1 := by
      have h1 : Real.exp (-τ * guoCollisionFreq d γ b q.2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith [Real.exp_pos (-τ * guoCollisionFreq d γ b q.2)]
    calc guoCollisionFreq d γ b q.2 *
          (Real.exp (-τ * guoCollisionFreq d γ b q.2) ^ 2 *
            phaseShiftFlow τ φ q.1 q.2 ^ 2)
        ≤ guoCollisionFreq d γ b q.2 * (1 * phaseShiftFlow τ φ q.1 q.2 ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hE_le (sq_nonneg _)) hν_nn
      _ = guoCollisionFreq d γ b q.2 * phaseShiftFlow τ φ q.1 q.2 ^ 2 := by ring
  refine ⟨hint, ?_⟩
  rw [← hsh_eq]
  refine integral_mono hint hsh_int fun q ↦ ?_
  have hν_nn := guoCollisionFreq_nonneg hd hγ₀ hγ₁ hb q.2
  rw [guoS_apply, mul_pow]
  have hE_le : (Real.exp (-τ * guoCollisionFreq d γ b q.2)) ^ 2 ≤ 1 := by
    have h1 : Real.exp (-τ * guoCollisionFreq d γ b q.2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [Real.exp_pos (-τ * guoCollisionFreq d γ b q.2)]
  calc guoCollisionFreq d γ b q.2 *
        (Real.exp (-τ * guoCollisionFreq d γ b q.2) ^ 2 *
          phaseShiftFlow τ φ q.1 q.2 ^ 2)
      ≤ guoCollisionFreq d γ b q.2 * (1 * phaseShiftFlow τ φ q.1 q.2 ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hE_le (sq_nonneg _)) hν_nn
    _ = guoCollisionFreq d γ b q.2 * phaseShiftFlow τ φ q.1 q.2 ^ 2 := by ring

lemma integral_time_nu_sq_guoS_le (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {T : ℝ} (hT : 0 ≤ T)
    {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cont : Continuous (Function.uncurry φ))
    (hφ_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (φ q.1 q.2) ^ 2) (volume.prod volume))
    (hφ_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (φ q.1 q.2) ^ 2) (volume.prod volume)) :
    IntervalIntegrable (fun t ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (guoS d γ b t φ q.1 q.2) ^ 2) volume 0 T ∧
    (∫ t in (0 : ℝ)..T, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (guoS d γ b t φ q.1 q.2) ^ 2) ≤
      (1 / 2 : ℝ) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (φ q.1 q.2) ^ 2 := by
  let g : ℝ → UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun t q ↦
    guoCollisionFreq d γ b q.2 * Real.exp (-2 * t * guoCollisionFreq d γ b q.2) *
      (φ q.1 q.2) ^ 2
  have heq_t : ∀ t : ℝ,
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (guoS d γ b t φ q.1 q.2) ^ 2) =
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), g t q := fun t ↦ by
    have hrew : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 * (guoS d γ b t φ q.1 q.2) ^ 2) =
        fun q ↦ phaseShiftFlow t (fun y w ↦ g t (y, w)) q.1 q.2 := by
      ext q
      simp only [guoS_apply, phaseShiftFlow_apply, g, mul_pow]
      have hexp : Real.exp (-t * guoCollisionFreq d γ b q.2) ^ 2 =
          Real.exp (-2 * t * guoCollisionFreq d γ b q.2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    rw [hrew]
    exact integral_phaseShiftFlow (d := d) t (fun y w ↦ g t (y, w))
  have hg_cont : Continuous (fun p : ℝ × UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p.1 p.2) := by
    have hν : Continuous (fun p : ℝ × UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b p.2.2) :=
      ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous).comp continuous_snd.snd
    have hφc : Continuous (fun p : ℝ × UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ p.2.1 p.2.2) :=
      hφ_cont.comp continuous_snd
    have hex : Continuous (fun p : ℝ × UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-2 * p.1 * guoCollisionFreq d γ b p.2.2)) :=
      Real.continuous_exp.comp ((continuous_const.mul continuous_fst).mul hν)
    exact (hν.mul hex).mul (hφc.pow 2)
  have hg_dom : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ q,
      ‖g t q‖ ≤ guoCollisionFreq d γ b q.2 * (φ q.1 q.2) ^ 2 := fun t ht q ↦ by
    have hν_nn := guoCollisionFreq_nonneg hd hγ₀ hγ₁ hb q.2
    have hnn : 0 ≤ g t q :=
      mul_nonneg (mul_nonneg hν_nn (Real.exp_pos _).le) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have hE_le : Real.exp (-2 * t * guoCollisionFreq d γ b q.2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    calc g t q
        = guoCollisionFreq d γ b q.2 *
            Real.exp (-2 * t * guoCollisionFreq d γ b q.2) * (φ q.1 q.2) ^ 2 := rfl
      _ ≤ guoCollisionFreq d γ b q.2 * 1 * (φ q.1 q.2) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_le hν_nn) (sq_nonneg _)
      _ = guoCollisionFreq d γ b q.2 * (φ q.1 q.2) ^ 2 := by ring
  have hcont_int : ContinuousOn (fun t ↦ ∫ q, g t q) (Set.Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated
      (bound := fun q ↦ guoCollisionFreq d γ b q.2 * (φ q.1 q.2) ^ 2) ?_ ?_ hφ_nu ?_
    · intro t
      exact (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro t; exact .of_forall fun q ↦ hg_dom t.1 t.2 q
    · exact .of_forall fun q ↦
        (hg_cont.comp (continuous_id.prodMk continuous_const)).comp continuous_subtype_val
  have hii : IntervalIntegrable (fun t ↦ ∫ q, g t q) volume 0 T :=
    hcont_int.intervalIntegrable_of_Icc hT
  have hii' : IntervalIntegrable (fun t ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (guoS d γ b t φ q.1 q.2) ^ 2) volume 0 T :=
    hii.congr (fun t _ ↦ (heq_t t).symm)
  refine ⟨hii', ?_⟩
  simp_rw [heq_t]
  have hprod_int : Integrable (fun p : ℝ × UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p.1 p.2) ((volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume)) := by
    have hm : AEStronglyMeasurable
        (fun p : ℝ × UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2)
        ((volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume)) :=
      hg_cont.aestronglyMeasurable
    rw [integrable_prod_iff hm]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      refine hφ_nu.mono'
        ((hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (.of_forall fun q ↦ hg_dom t ⟨ht.1.le, ht.2⟩ q)
    · have hnorm_eq : (fun x ↦ ∫ y, ‖g (x, y).1 (x, y).2‖ ∂(volume.prod volume)) =
          fun t ↦ ∫ q, g t q := by
        ext t
        rw [← Measure.volume_eq_prod]
        refine integral_congr_ae (.of_forall fun q ↦ ?_)
        dsimp only
        have hν_nn := guoCollisionFreq_nonneg hd hγ₀ hγ₁ hb q.2
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hν_nn (Real.exp_pos _).le) (sq_nonneg _))]
      rw [hnorm_eq]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hii
  rw [intervalIntegral.integral_of_le hT, integral_integral_swap hprod_int]
  have hq_bd : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (∫ t in Set.Ioc 0 T, g t q) ≤ (1 / 2 : ℝ) * (φ q.1 q.2) ^ 2 := fun q ↦ by
    have hν_nn := guoCollisionFreq_nonneg hd hγ₀ hγ₁ hb q.2
    have heq_q : (∫ t in Set.Ioc 0 T, g t q) =
        (φ q.1 q.2) ^ 2 * (guoCollisionFreq d γ b q.2 *
          ∫ t in (0 : ℝ)..T, Real.exp (-(2 * guoCollisionFreq d γ b q.2) * (t - 0))) := by
      rw [← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [g]
      rw [sub_zero, show -(2 * guoCollisionFreq d γ b q.2) * t =
        -2 * t * guoCollisionFreq d γ b q.2 by ring]
      ring
    rw [heq_q]
    rcases hν_nn.eq_or_lt with hν0 | hν_pos
    · rw [← hν0]; simp [sq_nonneg]
    · have hexp_le := intervalIntegral_exp_neg_sub_left_le
        (r := 2 * guoCollisionFreq d γ b q.2) (a := 0) (b := T) (by positivity) hT
      have hmul : guoCollisionFreq d γ b q.2 *
          (∫ t in (0 : ℝ)..T, Real.exp (-(2 * guoCollisionFreq d γ b q.2) * (t - 0))) ≤
          1 / 2 := by
        calc guoCollisionFreq d γ b q.2 * _
            ≤ guoCollisionFreq d γ b q.2 * (1 / (2 * guoCollisionFreq d γ b q.2)) :=
              mul_le_mul_of_nonneg_left hexp_le hν_nn
          _ = 1 / 2 := by field_simp
      calc (φ q.1 q.2) ^ 2 * _ ≤ (φ q.1 q.2) ^ 2 * (1 / 2) :=
            mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
        _ = (1 / 2 : ℝ) * (φ q.1 q.2) ^ 2 := by ring
  have hL_int : Integrable (fun q ↦ ∫ t in Set.Ioc 0 T, g t q) (volume.prod volume) :=
    hprod_int.integral_prod_right
  rw [← integral_const_mul]
  exact integral_mono hL_int (hφ_l2.const_mul (1 / 2 : ℝ)) hq_bd

end DuhamelL2Estimates

end MeasureTheory
