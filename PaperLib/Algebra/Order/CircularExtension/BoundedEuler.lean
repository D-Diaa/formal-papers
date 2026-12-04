module

public import PaperLib.Algebra.Order.CircularExtension.Basic
public import PaperLib.Dynamics.Circle.TranslationQuasimorphism
public import PaperLib.GroupTheory.BoundedCohomology.Cochain

/-!
# Bounded Euler Classes, Semiconjugacy, and Central Extension Automorphisms

Integral and real bounded cohomology classes of bounded inhomogeneous $2$-cocycles, canonical
normalized lifts and Euler $2$-cocycles of orientation-preserving circle actions on
`UnitAddCircle`, orientation reversal, Ghys' forward semiconjugacy invariance theorem in Lean with
standard axioms,
and central extension automorphism criteria from equality and sign reversal of bounded Euler
classes.

## Main declarations

- `Order.Circular.boundedCocycleInt`, `Order.Circular.boundedCohomologyClassInt`,
  `Order.Circular.boundedCohomologyClassInt_eq_iff`, `Order.Circular.boundedCohomologyClassInt_neg`,
  `Order.Circular.boundedCohomologyClassInt_add`, `Order.Circular.boundedCocycleReal`,
  `Order.Circular.boundedCohomologyClassReal`, `Order.Circular.boundedCohomologyClassReal_eq_iff`,
  `Order.Circular.boundedCohomologyClassReal_eq_of_boundedCohomologyClassInt_eq`.
- `Order.Circular.existsUnique_canonicalCircleLift`, `Order.Circular.canonicalCircleLift`,
  `Order.Circular.eq_canonicalCircleLift_of_mem_Ico`, `Order.Circular.canonicalCircleLift_one`,
  `Order.Circular.eulerCocycleInt`, `Order.Circular.canonicalCircleLift_mul_eq`,
  `Order.Circular.eulerCocycleInt_cast_eq`, `Order.Circular.eulerCocycleInt_eq_zero_or_one`,
  `Order.Circular.eulerCocycleInt_cocycle`, `Order.Circular.boundedEulerClassInt`,
  `Order.Circular.boundedEulerClassReal`,
  `Order.Circular.boundedEulerClassInt_eq_of_normalized_lift`,
  `Order.Circular.boundedEulerClassReal_eq_of_normalized_lift`.
- `Order.Circular.unitAddCircleNegHomeo`, `Order.Circular.reverseCircleAction`,
  `Order.Circular.isOrientationPreservingCircleHomeo_reverseCircleAction`,
  `Order.Circular.boundedEulerClassInt_reverseCircleAction`,
  `Order.Circular.boundedEulerClassReal_reverseCircleAction`.
- `Order.Circular.IsCircleActionSemiconj`, `Order.Circular.isCircleActionSemiconj_refl`,
  `Order.Circular.IsCircleActionSemiconj.trans`, `Order.Circular.isCircleActionSemiconj_conj`,
  `Order.Circular.boundedEulerClassInt_eq_of_isCircleActionSemiconj`,
  `Order.Circular.boundedEulerClassReal_eq_of_isCircleActionSemiconj`,
  `Order.Circular.boundedEulerClassInt_eq_of_eqvGen_isCircleActionSemiconj`.
- `Order.Circular.centralExtensionMulInvHom`, `Order.Circular.centralExtensionQuotientMulInvHom`,
  `Order.Circular.exists_mulAut_of_boundedEuler_eq`,
  `Order.Circular.exists_mulAut_inv_of_boundedEuler_eq_neg`.
- `Order.Circular.unitsIntHalfTurnAction`,
  `Order.Circular.eulerCocycleInt_unitsIntHalfTurnAction`,
  `Order.Circular.boundedEulerClassInt_unitsIntHalfTurnAction_ne_zero`,
  `Order.Circular.boundedEulerClassReal_unitsIntHalfTurnAction_eq_zero`.
-/

@[expose] public section

namespace Order.Circular

open CircleDeg1Lift groupCohomology

/-! ### Bounded inhomogeneous $2$-cocycles in $H_b^2(G; \mathbb{Z})$ and $H_b^2(G; \mathbb{R})$ -/

section BoundedCohomologyClasses

variable {G : Type*} [Group G]

private lemma norm_int_eq_abs_real (n : ℤ) : ‖n‖ = |(n : ℝ)| := by
  rw [← Int.norm_cast_real, Real.norm_eq_abs]

/-- Every inhomogeneous circular ordering on `G` is uniformly bounded by `1`. -/
theorem IsInhomCircularOrder.bounded {f : G → G → ℤ} (hf : IsInhomCircularOrder f) :
    ∃ C : ℝ, ∀ g h : G, |(f g h : ℝ)| ≤ C :=
  ⟨1, fun g h ↦ by rcases hf.zero_or_one g h with hv | hv <;> simp [hv]⟩

section SingleCocycle
variable (c : G → G → ℤ) (hbdd : ∃ C : ℝ, ∀ g h : G, |(c g h : ℝ)| ≤ C)
  (hcoc : ∀ g₁ g₂ g₃ : G, c g₂ g₃ - c (g₁ * g₂) g₃ + c g₁ (g₂ * g₃) - c g₁ g₂ = 0)

/-- Construct a bounded integral $2$-cocycle in `Z_b^2(G; ℤ)` from a uniformly bounded function
`c : G → G → ℤ` satisfying the inhomogeneous $2$-cocycle identity. -/
noncomputable def boundedCocycleInt : boundedCocycles (Representation.trivial ℤ G ℤ) 2 :=
  ⟨BoundedCochain.ofBound (fun g : Fin 2 → G ↦ c (g 0) (g 1)) (max (Classical.choose hbdd) 0)
      (le_max_right _ _) (fun g ↦ by
        rw [norm_int_eq_abs_real]
        exact (Classical.choose_spec hbdd (g 0) (g 1)).trans (le_max_left _ _)),
    by
      rw [mem_boundedCocycles_iff]; apply lp.ext; funext g
      change boundedD (Representation.trivial ℤ G ℤ) 2 _ g = 0
      rw [boundedD_two_apply]
      simpa only [Representation.trivial_apply, LinearMap.id_apply, BoundedCochain.ofBound_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] using hcoc (g 0) (g 1) (g 2)⟩

@[simp, grind =] theorem coe_boundedCocycleInt_apply (g : Fin 2 → G) :
    (boundedCocycleInt c hbdd hcoc : BoundedCochain G ℤ 2) g = c (g 0) (g 1) := rfl

/-- Bounded cohomology class `[c] ∈ H_b^2(G; ℤ)` of a bounded inhomogeneous $2$-cocycle `c`. -/
noncomputable def boundedCohomologyClassInt :
    BoundedCohomology (Representation.trivial ℤ G ℤ) 2 :=
  boundedCohomologyπ (Representation.trivial ℤ G ℤ) 2 (boundedCocycleInt c hbdd hcoc)

/-- Definitional unfolding of `Order.Circular.boundedCohomologyClassInt`. -/
theorem boundedCohomologyClassInt_def :
    boundedCohomologyClassInt c hbdd hcoc =
      boundedCohomologyπ (Representation.trivial ℤ G ℤ) 2 (boundedCocycleInt c hbdd hcoc) := rfl

/-- Construct a bounded real $2$-cocycle in `Z_b^2(G; ℝ)` from a bounded integral $2$-cocycle. -/
noncomputable def boundedCocycleReal : boundedCocycles (Representation.trivial ℝ G ℝ) 2 :=
  ⟨BoundedCochain.ofBound (fun g : Fin 2 → G ↦ (c (g 0) (g 1) : ℝ)) (max (Classical.choose hbdd) 0)
      (le_max_right _ _) (fun g ↦ by
        rw [Real.norm_eq_abs]
        exact (Classical.choose_spec hbdd (g 0) (g 1)).trans (le_max_left _ _)),
    by
      rw [mem_boundedCocycles_iff]; apply lp.ext; funext g
      change boundedD (Representation.trivial ℝ G ℝ) 2 _ g = 0
      rw [boundedD_two_apply]
      simp only [Representation.trivial_apply, BoundedCochain.ofBound_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact_mod_cast hcoc (g 0) (g 1) (g 2)⟩

@[simp, grind =] theorem coe_boundedCocycleReal_apply (g : Fin 2 → G) :
    (boundedCocycleReal c hbdd hcoc : BoundedCochain G ℝ 2) g = (c (g 0) (g 1) : ℝ) := rfl

/-- Real bounded cohomology class `[c]_ℝ ∈ H_b^2(G; ℝ)` of a bounded integral $2$-cocycle `c`. -/
noncomputable def boundedCohomologyClassReal :
    BoundedCohomology (Representation.trivial ℝ G ℝ) 2 :=
  boundedCohomologyπ (Representation.trivial ℝ G ℝ) 2 (boundedCocycleReal c hbdd hcoc)

/-- Definitional unfolding of `Order.Circular.boundedCohomologyClassReal`. -/
theorem boundedCohomologyClassReal_def :
    boundedCohomologyClassReal c hbdd hcoc =
      boundedCohomologyπ (Representation.trivial ℝ G ℝ) 2 (boundedCocycleReal c hbdd hcoc) := rfl

end SingleCocycle

section TwoCocycles
variable {c₁ c₂ : G → G → ℤ}
  (hbdd₁ : ∃ C : ℝ, ∀ g h : G, |(c₁ g h : ℝ)| ≤ C)
  (hcoc₁ : ∀ g₁ g₂ g₃ : G, c₁ g₂ g₃ - c₁ (g₁ * g₂) g₃ + c₁ g₁ (g₂ * g₃) - c₁ g₁ g₂ = 0)
  (hbdd₂ : ∃ C : ℝ, ∀ g h : G, |(c₂ g h : ℝ)| ≤ C)
  (hcoc₂ : ∀ g₁ g₂ g₃ : G, c₂ g₂ g₃ - c₂ (g₁ * g₂) g₃ + c₂ g₁ (g₂ * g₃) - c₂ g₁ g₂ = 0)

/-- Equal bounded $2$-cocycles define the same class in $H_b^2(G; \mathbb{Z})$. -/
theorem boundedCohomologyClassInt_congr (h : c₁ = c₂) :
    boundedCohomologyClassInt c₁ hbdd₁ hcoc₁ = boundedCohomologyClassInt c₂ hbdd₂ hcoc₂ := by
  subst h; rfl

/-- Exact coboundary characterization of equality in $H_b^2(G; \mathbb{Z})$. -/
theorem boundedCohomologyClassInt_eq_iff :
    boundedCohomologyClassInt c₁ hbdd₁ hcoc₁ = boundedCohomologyClassInt c₂ hbdd₂ hcoc₂ ↔
      ∃ (d : G → ℤ) (M : ℝ), (∀ g : G, |(d g : ℝ)| ≤ M) ∧
        ∀ g h : G, c₁ g h - c₂ g h = d h - d (g * h) + d g := by
  rw [boundedCohomologyClassInt_def, boundedCohomologyClassInt_def, boundedCohomologyπ_eq_iff,
    mem_boundedCoboundaries_succ_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun g ↦ b ![g], ‖b‖, fun g ↦ ?_, fun g h ↦ ?_⟩
    · rw [← norm_int_eq_abs_real]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero b ![g]
    · have hval := congrFun (congrArg (fun x : BoundedCochain G ℤ 2 ↦ (x : (Fin 2 → G) → ℤ)) hb)
        ![g, h]
      change boundedD (Representation.trivial ℤ G ℤ) 1 b ![g, h] = c₁ g h - c₂ g h at hval
      rw [boundedD_one_apply] at hval
      simpa only [Representation.trivial_apply, LinearMap.id_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] using hval.symm
  · rintro ⟨d, M, hM, hcob⟩
    refine ⟨BoundedCochain.ofBound (fun g : Fin 1 → G ↦ d (g 0)) (max M 0) (le_max_right _ _)
      (fun g ↦ by rw [norm_int_eq_abs_real]; exact (hM (g 0)).trans (le_max_left _ _)), ?_⟩
    apply lp.ext; funext g
    change boundedD (Representation.trivial ℤ G ℤ) 1 _ g = c₁ (g 0) (g 1) - c₂ (g 0) (g 1)
    rw [boundedD_one_apply]
    simpa only [Representation.trivial_apply, LinearMap.id_apply, BoundedCochain.ofBound_apply,
      Matrix.cons_val_zero] using (hcob (g 0) (g 1)).symm

/-- Equal bounded $2$-cocycles define the same class in $H_b^2(G; \mathbb{R})$. -/
theorem boundedCohomologyClassReal_congr (h : c₁ = c₂) :
    boundedCohomologyClassReal c₁ hbdd₁ hcoc₁ = boundedCohomologyClassReal c₂ hbdd₂ hcoc₂ := by
  subst h; rfl

/-- Exact coboundary characterization of equality in $H_b^2(G; \mathbb{R})$. -/
theorem boundedCohomologyClassReal_eq_iff :
    boundedCohomologyClassReal c₁ hbdd₁ hcoc₁ = boundedCohomologyClassReal c₂ hbdd₂ hcoc₂ ↔
      ∃ (d : G → ℝ) (M : ℝ), (∀ g : G, |d g| ≤ M) ∧
        ∀ g h : G, (c₁ g h : ℝ) - (c₂ g h : ℝ) = d h - d (g * h) + d g := by
  rw [boundedCohomologyClassReal_def, boundedCohomologyClassReal_def, boundedCohomologyπ_eq_iff,
    mem_boundedCoboundaries_succ_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun g ↦ b ![g], ‖b‖, fun g ↦ ?_, fun g h ↦ ?_⟩
    · rw [← Real.norm_eq_abs]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero b ![g]
    · have hval := congrFun (congrArg (fun x : BoundedCochain G ℝ 2 ↦ (x : (Fin 2 → G) → ℝ)) hb)
        ![g, h]
      change boundedD (Representation.trivial ℝ G ℝ) 1 b ![g, h] = (c₁ g h : ℝ) - (c₂ g h : ℝ)
        at hval
      rw [boundedD_one_apply] at hval
      simpa only [Representation.trivial_apply, LinearMap.id_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] using hval.symm
  · rintro ⟨d, M, hM, hcob⟩
    refine ⟨BoundedCochain.ofBound (fun g : Fin 1 → G ↦ d (g 0)) (max M 0) (le_max_right _ _)
      (fun g ↦ by rw [Real.norm_eq_abs]; exact (hM (g 0)).trans (le_max_left _ _)), ?_⟩
    apply lp.ext; funext g
    change boundedD (Representation.trivial ℝ G ℝ) 1 _ g =
      (c₁ (g 0) (g 1) : ℝ) - (c₂ (g 0) (g 1) : ℝ)
    rw [boundedD_one_apply]
    simpa only [Representation.trivial_apply, LinearMap.id_apply, BoundedCochain.ofBound_apply,
      Matrix.cons_val_zero] using (hcob (g 0) (g 1)).symm

/-- Adding two bounded $2$-cocycles adds their classes in $H_b^2(G; \mathbb{Z})$. -/
theorem boundedCohomologyClassInt_add
    (hbdd' : ∃ C : ℝ, ∀ g h : G, |((c₁ g h + c₂ g h : ℤ) : ℝ)| ≤ C :=
      let ⟨C₁, hC₁⟩ := hbdd₁; let ⟨C₂, hC₂⟩ := hbdd₂
      ⟨C₁ + C₂, fun g h ↦ by
        push_cast; exact (abs_add_le _ _).trans (add_le_add (hC₁ g h) (hC₂ g h))⟩)
    (hcoc' : ∀ g₁ g₂ g₃ : G,
      (c₁ g₂ g₃ + c₂ g₂ g₃) - (c₁ (g₁ * g₂) g₃ + c₂ (g₁ * g₂) g₃) +
        (c₁ g₁ (g₂ * g₃) + c₂ g₁ (g₂ * g₃)) - (c₁ g₁ g₂ + c₂ g₁ g₂) = 0 :=
      fun g₁ g₂ g₃ ↦ by linarith [hcoc₁ g₁ g₂ g₃, hcoc₂ g₁ g₂ g₃]) :
    boundedCohomologyClassInt (fun g h ↦ c₁ g h + c₂ g h) hbdd' hcoc' =
      boundedCohomologyClassInt c₁ hbdd₁ hcoc₁ + boundedCohomologyClassInt c₂ hbdd₂ hcoc₂ := by
  rw [boundedCohomologyClassInt_def, boundedCohomologyClassInt_def,
    boundedCohomologyClassInt_def, ← map_add]
  exact congrArg _ (Subtype.ext (lp.ext (funext fun _ ↦ rfl)))

/-- Adding two bounded $2$-cocycles adds their classes in $H_b^2(G; \mathbb{R})$. -/
theorem boundedCohomologyClassReal_add
    (hbdd' : ∃ C : ℝ, ∀ g h : G, |((c₁ g h + c₂ g h : ℤ) : ℝ)| ≤ C :=
      let ⟨C₁, hC₁⟩ := hbdd₁; let ⟨C₂, hC₂⟩ := hbdd₂
      ⟨C₁ + C₂, fun g h ↦ by
        push_cast; exact (abs_add_le _ _).trans (add_le_add (hC₁ g h) (hC₂ g h))⟩)
    (hcoc' : ∀ g₁ g₂ g₃ : G,
      (c₁ g₂ g₃ + c₂ g₂ g₃) - (c₁ (g₁ * g₂) g₃ + c₂ (g₁ * g₂) g₃) +
        (c₁ g₁ (g₂ * g₃) + c₂ g₁ (g₂ * g₃)) - (c₁ g₁ g₂ + c₂ g₁ g₂) = 0 :=
      fun g₁ g₂ g₃ ↦ by linarith [hcoc₁ g₁ g₂ g₃, hcoc₂ g₁ g₂ g₃]) :
    boundedCohomologyClassReal (fun g h ↦ c₁ g h + c₂ g h) hbdd' hcoc' =
      boundedCohomologyClassReal c₁ hbdd₁ hcoc₁ + boundedCohomologyClassReal c₂ hbdd₂ hcoc₂ := by
  rw [boundedCohomologyClassReal_def, boundedCohomologyClassReal_def,
    boundedCohomologyClassReal_def, ← map_add]
  exact congrArg _ (Subtype.ext (lp.ext (funext fun g ↦ by
    change ((c₁ (g 0) (g 1) + c₂ (g 0) (g 1) : ℤ) : ℝ) = (c₁ (g 0) (g 1) : ℝ) + (c₂ (g 0) (g 1) : ℝ)
    exact Int.cast_add _ _)))

end TwoCocycles

/-- Equality in $H_b^2(G; \mathbb{Z})$ implies equality in $H_b^2(G; \mathbb{R})$. -/
theorem boundedCohomologyClassReal_eq_of_boundedCohomologyClassInt_eq {c₁ c₂ : G → G → ℤ}
    {hbdd₁ : ∃ C : ℝ, ∀ g h : G, |(c₁ g h : ℝ)| ≤ C}
    {hcoc₁ : ∀ g₁ g₂ g₃ : G, c₁ g₂ g₃ - c₁ (g₁ * g₂) g₃ + c₁ g₁ (g₂ * g₃) - c₁ g₁ g₂ = 0}
    {hbdd₂ : ∃ C : ℝ, ∀ g h : G, |(c₂ g h : ℝ)| ≤ C}
    {hcoc₂ : ∀ g₁ g₂ g₃ : G, c₂ g₂ g₃ - c₂ (g₁ * g₂) g₃ + c₂ g₁ (g₂ * g₃) - c₂ g₁ g₂ = 0}
    (h : boundedCohomologyClassInt c₁ hbdd₁ hcoc₁ = boundedCohomologyClassInt c₂ hbdd₂ hcoc₂) :
    boundedCohomologyClassReal c₁ hbdd₁ hcoc₁ = boundedCohomologyClassReal c₂ hbdd₂ hcoc₂ := by
  obtain ⟨d, M, hM, hcob⟩ := (boundedCohomologyClassInt_eq_iff hbdd₁ hcoc₁ hbdd₂ hcoc₂).mp h
  refine (boundedCohomologyClassReal_eq_iff hbdd₁ hcoc₁ hbdd₂ hcoc₂).mpr
    ⟨fun g ↦ (d g : ℝ), M, hM, fun g h ↦ ?_⟩
  simpa only [Int.cast_sub, Int.cast_add] using congrArg (Int.cast (R := ℝ)) (hcob g h)

/-- The zero $2$-cocycle represents `0` in $H_b^2(G; \mathbb{Z})$. -/
theorem boundedCohomologyClassInt_zero :
    boundedCohomologyClassInt (fun _ _ : G ↦ (0 : ℤ))
      ⟨0, fun _ _ ↦ by simp⟩ (fun _ _ _ ↦ by omega) = 0 := by
  rw [boundedCohomologyClassInt_def, boundedCohomologyπ_eq_zero_iff]
  have h0 : (boundedCocycleInt (fun _ _ : G ↦ (0 : ℤ))
      ⟨0, fun _ _ ↦ by simp⟩ (fun _ _ _ ↦ by omega) : BoundedCochain G ℤ 2) = 0 :=
    lp.ext (funext fun _ ↦ rfl)
  rw [h0]; exact Submodule.zero_mem _

/-- The zero $2$-cocycle represents `0` in $H_b^2(G; \mathbb{R})$. -/
theorem boundedCohomologyClassReal_zero :
    boundedCohomologyClassReal (fun _ _ : G ↦ (0 : ℤ))
      ⟨0, fun _ _ ↦ by simp⟩ (fun _ _ _ ↦ by omega) = 0 := by
  rw [boundedCohomologyClassReal_def, boundedCohomologyπ_eq_zero_iff]
  have h0 : (boundedCocycleReal (fun _ _ : G ↦ (0 : ℤ))
      ⟨0, fun _ _ ↦ by simp⟩ (fun _ _ _ ↦ by omega) : BoundedCochain G ℝ 2) = 0 :=
    lp.ext (funext fun _ ↦ by simp)
  rw [h0]; exact Submodule.zero_mem _

/-- Negating a bounded $2$-cocycle negates its class in $H_b^2(G; \mathbb{Z})$. -/
theorem boundedCohomologyClassInt_neg {c : G → G → ℤ}
    (hbdd : ∃ C : ℝ, ∀ g h : G, |(c g h : ℝ)| ≤ C)
    (hcoc : ∀ g₁ g₂ g₃ : G, c g₂ g₃ - c (g₁ * g₂) g₃ + c g₁ (g₂ * g₃) - c g₁ g₂ = 0)
    (hbdd' : ∃ C : ℝ, ∀ g h : G, |((-c g h : ℤ) : ℝ)| ≤ C :=
      let ⟨C, hC⟩ := hbdd; ⟨C, fun g h ↦ by simpa using hC g h⟩)
    (hcoc' : ∀ g₁ g₂ g₃ : G,
      -c g₂ g₃ - -c (g₁ * g₂) g₃ + -c g₁ (g₂ * g₃) - -c g₁ g₂ = 0 :=
      fun g₁ g₂ g₃ ↦ by linarith [hcoc g₁ g₂ g₃]) :
    boundedCohomologyClassInt (fun g h ↦ -c g h) hbdd' hcoc' =
      -boundedCohomologyClassInt c hbdd hcoc := by
  rw [boundedCohomologyClassInt_def, boundedCohomologyClassInt_def, ← map_neg]
  exact congrArg _ (Subtype.ext (lp.ext (funext fun _ ↦ rfl)))

/-- Negating a bounded $2$-cocycle negates its class in $H_b^2(G; \mathbb{R})$. -/
theorem boundedCohomologyClassReal_neg {c : G → G → ℤ}
    (hbdd : ∃ C : ℝ, ∀ g h : G, |(c g h : ℝ)| ≤ C)
    (hcoc : ∀ g₁ g₂ g₃ : G, c g₂ g₃ - c (g₁ * g₂) g₃ + c g₁ (g₂ * g₃) - c g₁ g₂ = 0)
    (hbdd' : ∃ C : ℝ, ∀ g h : G, |((-c g h : ℤ) : ℝ)| ≤ C :=
      let ⟨C, hC⟩ := hbdd; ⟨C, fun g h ↦ by simpa using hC g h⟩)
    (hcoc' : ∀ g₁ g₂ g₃ : G,
      -c g₂ g₃ - -c (g₁ * g₂) g₃ + -c g₁ (g₂ * g₃) - -c g₁ g₂ = 0 :=
      fun g₁ g₂ g₃ ↦ by linarith [hcoc g₁ g₂ g₃]) :
    boundedCohomologyClassReal (fun g h ↦ -c g h) hbdd' hcoc' =
      -boundedCohomologyClassReal c hbdd hcoc := by
  rw [boundedCohomologyClassReal_def, boundedCohomologyClassReal_def, ← map_neg]
  exact congrArg _ (Subtype.ext (lp.ext (funext fun g ↦ by
    change ((-c (g 0) (g 1) : ℤ) : ℝ) = -(c (g 0) (g 1) : ℝ); exact Int.cast_neg _)))

end BoundedCohomologyClasses

/-! ### Canonical normalized lifts, Euler $2$-cocycles, and bounded Euler classes -/

section CanonicalLiftAndEuler

private lemma toUnitAddCircleHomeo_intShiftHom (k : ℤ) :
    toUnitAddCircleHomeo (intShiftHom (Multiplicative.ofAdd k)) = 1 :=
  (toUnitAddCircleHomeo_eq_one_iff _).mpr ⟨k, rfl⟩

private lemma exists_intShift_of_toUnitAddCircleHomeo_eq {F₁ F₂ : Units CircleDeg1Lift}
    (h : toUnitAddCircleHomeo F₁ = toUnitAddCircleHomeo F₂) :
    ∃ k : ℤ, F₁ = intShiftHom (Multiplicative.ofAdd k) * F₂ := by
  have h1 : toUnitAddCircleHomeo (F₁ * F₂⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨k, hk⟩ := (toUnitAddCircleHomeo_eq_one_iff _).mp h1
  exact ⟨k, by rw [← hk, inv_mul_cancel_right]⟩

private lemma intShiftHom_mul_apply (k : ℤ) (F : Units CircleDeg1Lift) (x : ℝ) :
    ((intShiftHom (Multiplicative.ofAdd k) * F : Units CircleDeg1Lift) : CircleDeg1Lift) x =
      (k : ℝ) + (F : CircleDeg1Lift) x := rfl

private lemma intShiftHom_comm (k : ℤ) (F : Units CircleDeg1Lift) :
    F * intShiftHom (Multiplicative.ofAdd k) = intShiftHom (Multiplicative.ofAdd k) * F :=
  Subgroup.mem_center_iff.mp (intShiftHom_mem_center (Multiplicative.ofAdd k)) F

variable {G : Type*} [Group G] (ρ : G →* (UnitAddCircle ≃ₜ UnitAddCircle))
  (hρ : ∀ g : G, Dynamics.IsOrientationPreservingCircleHomeo (ρ g))

include hρ in
/-- For every orientation-preserving circle action `ρ` and `g : G`, there exists a unique lift
`F : Units CircleDeg1Lift` of `ρ g` satisfying `0 ≤ F 0 < 1`. -/
theorem existsUnique_canonicalCircleLift (g : G) :
    ∃! F : Units CircleDeg1Lift,
      toUnitAddCircleHomeo F = ρ g ∧ 0 ≤ (F : CircleDeg1Lift) 0 ∧ (F : CircleDeg1Lift) 0 < 1 := by
  obtain ⟨F₀, hF₀⟩ := (mem_range_toUnitAddCircleHomeo_iff (ρ g)).mpr (hρ g)
  set F₂ := intShiftHom (Multiplicative.ofAdd (-⌊(F₀ : CircleDeg1Lift) 0⌋)) * F₀
  have hF₂_proj : toUnitAddCircleHomeo F₂ = ρ g := by
    rw [map_mul, toUnitAddCircleHomeo_intShiftHom, one_mul, hF₀]
  have hF₂_0 : 0 ≤ (F₂ : CircleDeg1Lift) 0 := by
    rw [intShiftHom_mul_apply, Int.cast_neg]; linarith [Int.floor_le ((F₀ : CircleDeg1Lift) 0)]
  have hF₂_1 : (F₂ : CircleDeg1Lift) 0 < 1 := by
    rw [intShiftHom_mul_apply, Int.cast_neg]
    linarith [Int.lt_floor_add_one ((F₀ : CircleDeg1Lift) 0)]
  refine ⟨F₂, ⟨hF₂_proj, hF₂_0, hF₂_1⟩, fun F₁ ⟨h1, h0, hlt⟩ ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_intShift_of_toUnitAddCircleHomeo_eq (h1.trans hF₂_proj.symm)
  have hm0 : (F₁ : CircleDeg1Lift) 0 = (m : ℝ) + (F₂ : CircleDeg1Lift) 0 := by
    rw [hm, intShiftHom_mul_apply]
  have hm_gt : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < (m : ℝ))
  have hm_lt : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
  have hm_zero : m = 0 := by omega
  rw [hm, hm_zero, ofAdd_zero, map_one, one_mul]

/-- The unique normalized lift `F : Units CircleDeg1Lift` of `ρ g` satisfying `F 0 ∈ [0, 1)`. -/
noncomputable def canonicalCircleLift (g : G) : Units CircleDeg1Lift :=
  Classical.choose (existsUnique_canonicalCircleLift ρ hρ g).exists

/-- Definitional unfolding of `Order.Circular.canonicalCircleLift`. -/
theorem canonicalCircleLift_def (g : G) :
    canonicalCircleLift ρ hρ g =
      Classical.choose (existsUnique_canonicalCircleLift ρ hρ g).exists := rfl

private lemma canonicalCircleLift_spec (g : G) :
    toUnitAddCircleHomeo (canonicalCircleLift ρ hρ g) = ρ g ∧
      0 ≤ (canonicalCircleLift ρ hρ g : CircleDeg1Lift) 0 ∧
      (canonicalCircleLift ρ hρ g : CircleDeg1Lift) 0 < 1 :=
  Classical.choose_spec (existsUnique_canonicalCircleLift ρ hρ g).exists

@[simp, grind =] theorem toUnitAddCircleHomeo_canonicalCircleLift (g : G) :
    toUnitAddCircleHomeo (canonicalCircleLift ρ hρ g) = ρ g :=
  (canonicalCircleLift_spec ρ hρ g).1

/-- Lower normalization bound `0 ≤ (canonicalCircleLift ρ hρ g) 0`. -/
theorem canonicalCircleLift_zero_nonneg (g : G) :
    0 ≤ (canonicalCircleLift ρ hρ g : CircleDeg1Lift) 0 :=
  (canonicalCircleLift_spec ρ hρ g).2.1

/-- Strict upper normalization bound `(canonicalCircleLift ρ hρ g) 0 < 1`. -/
theorem canonicalCircleLift_zero_lt_one (g : G) :
    (canonicalCircleLift ρ hρ g : CircleDeg1Lift) 0 < 1 :=
  (canonicalCircleLift_spec ρ hρ g).2.2

/-- `(canonicalCircleLift ρ hρ g) 0` lies in `[0, 1)`. -/
theorem canonicalCircleLift_zero_mem_Ico (g : G) :
    (canonicalCircleLift ρ hρ g : CircleDeg1Lift) 0 ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨canonicalCircleLift_zero_nonneg ρ hρ g, canonicalCircleLift_zero_lt_one ρ hρ g⟩

/-- Uniqueness of `canonicalCircleLift`: any lift `F` of `ρ g` with `F 0 ∈ [0, 1)` equals
`canonicalCircleLift ρ hρ g`. -/
theorem eq_canonicalCircleLift_of_mem_Ico {ρ : G →* (UnitAddCircle ≃ₜ UnitAddCircle)}
    {hρ : ∀ g : G, Dynamics.IsOrientationPreservingCircleHomeo (ρ g)} {g : G}
    {F : Units CircleDeg1Lift} (hF : toUnitAddCircleHomeo F = ρ g)
    (h0 : 0 ≤ (F : CircleDeg1Lift) 0) (h1 : (F : CircleDeg1Lift) 0 < 1) :
    F = canonicalCircleLift ρ hρ g :=
  (existsUnique_canonicalCircleLift ρ hρ g).unique ⟨hF, h0, h1⟩ (canonicalCircleLift_spec ρ hρ g)

@[simp, grind =] theorem canonicalCircleLift_one : canonicalCircleLift ρ hρ 1 = 1 :=
  (eq_canonicalCircleLift_of_mem_Ico (by simp) (by simp) (by simp)).symm

/-- The canonical integral Euler $2$-cocycle of an orientation-preserving circle action `ρ`,
defined by `eulerCocycleInt ρ hρ g h = ⌊F_g (F_h 0)⌋` where `F = canonicalCircleLift ρ hρ`. -/
noncomputable def eulerCocycleInt (g h : G) : ℤ :=
  ⌊(canonicalCircleLift ρ hρ g : CircleDeg1Lift)
      ((canonicalCircleLift ρ hρ h : CircleDeg1Lift) 0)⌋

/-- Definitional unfolding of `Order.Circular.eulerCocycleInt`. -/
theorem eulerCocycleInt_def (g h : G) :
    eulerCocycleInt ρ hρ g h =
      ⌊(canonicalCircleLift ρ hρ g : CircleDeg1Lift)
          ((canonicalCircleLift ρ hρ h : CircleDeg1Lift) 0)⌋ := rfl

/-- Fundamental group-extension identity `F_g * F_h = T_{eulerCocycleInt g h} * F_{g * h}`. -/
theorem canonicalCircleLift_mul_eq (g h : G) :
    canonicalCircleLift ρ hρ g * canonicalCircleLift ρ hρ h =
      intShiftHom (Multiplicative.ofAdd (eulerCocycleInt ρ hρ g h)) *
        canonicalCircleLift ρ hρ (g * h) := by
  have hproj : toUnitAddCircleHomeo (canonicalCircleLift ρ hρ g * canonicalCircleLift ρ hρ h) =
      toUnitAddCircleHomeo (canonicalCircleLift ρ hρ (g * h)) := by simp
  obtain ⟨k, hk⟩ := exists_intShift_of_toUnitAddCircleHomeo_eq hproj
  have hk0 : (canonicalCircleLift ρ hρ g : CircleDeg1Lift)
      ((canonicalCircleLift ρ hρ h : CircleDeg1Lift) 0) =
      (k : ℝ) + (canonicalCircleLift ρ hρ (g * h) : CircleDeg1Lift) 0 := by
    have hval := congrArg (fun u : Units CircleDeg1Lift ↦ (u : CircleDeg1Lift) 0) hk
    exact hval
  have hk_eq : eulerCocycleInt ρ hρ g h = k := by
    rw [eulerCocycleInt_def, hk0, add_comm, Int.floor_add_intCast,
      Int.floor_eq_zero_iff.mpr (canonicalCircleLift_zero_mem_Ico ρ hρ (g * h)), zero_add]
  rw [hk_eq]; exact hk

/-- Evaluation formula for `eulerCocycleInt` as `F_g (F_h 0) - F_{gh} 0`. -/
theorem eulerCocycleInt_cast_eq (g h : G) :
    (eulerCocycleInt ρ hρ g h : ℝ) =
      (canonicalCircleLift ρ hρ g : CircleDeg1Lift)
        ((canonicalCircleLift ρ hρ h : CircleDeg1Lift) 0) -
      (canonicalCircleLift ρ hρ (g * h) : CircleDeg1Lift) 0 := by
  have hval := congrArg (fun u : Units CircleDeg1Lift ↦ (u : CircleDeg1Lift) 0)
    (canonicalCircleLift_mul_eq ρ hρ g h)
  change (canonicalCircleLift ρ hρ g : CircleDeg1Lift)
      ((canonicalCircleLift ρ hρ h : CircleDeg1Lift) 0) =
    (eulerCocycleInt ρ hρ g h : ℝ) + (canonicalCircleLift ρ hρ (g * h) : CircleDeg1Lift) 0 at hval
  linarith

/-- Every value of `eulerCocycleInt ρ hρ` is `0` or `1`. -/
theorem eulerCocycleInt_eq_zero_or_one (g h : G) :
    eulerCocycleInt ρ hρ g h = 0 ∨ eulerCocycleInt ρ hρ g h = 1 := by
  set Fg : CircleDeg1Lift := (canonicalCircleLift ρ hρ g : CircleDeg1Lift)
  set Fh : CircleDeg1Lift := (canonicalCircleLift ρ hρ h : CircleDeg1Lift)
  have hlo : (0 : ℝ) ≤ Fg (Fh 0) :=
    (canonicalCircleLift_zero_nonneg ρ hρ g).trans
      (Fg.mono (canonicalCircleLift_zero_nonneg ρ hρ h))
  have hhi : Fg (Fh 0) < 2 := by
    have h1 : Fg (Fh 0) ≤ Fg 1 := Fg.mono (canonicalCircleLift_zero_lt_one ρ hρ h).le
    have h2 : Fg 1 = Fg 0 + 1 := by simpa only [zero_add] using Fg.map_add_one 0
    linarith [canonicalCircleLift_zero_lt_one ρ hρ g]
  have hge0 : (0 : ℤ) ≤ eulerCocycleInt ρ hρ g h := Int.floor_nonneg.mpr hlo
  have hlt2 : eulerCocycleInt ρ hρ g h < 2 := Int.floor_lt.mpr (by exact_mod_cast hhi)
  omega

/-- Every value of `eulerCocycleInt ρ hρ` lies in `{0, 1}`. -/
theorem eulerCocycleInt_mem_pair (g h : G) : eulerCocycleInt ρ hρ g h ∈ ({0, 1} : Set ℤ) :=
  eulerCocycleInt_eq_zero_or_one ρ hρ g h

@[simp, grind =] theorem eulerCocycleInt_one_left (g : G) : eulerCocycleInt ρ hρ 1 g = 0 := by
  rw [eulerCocycleInt_def, canonicalCircleLift_one]
  exact Int.floor_eq_zero_iff.mpr (canonicalCircleLift_zero_mem_Ico ρ hρ g)

@[simp, grind =] theorem eulerCocycleInt_one_right (g : G) : eulerCocycleInt ρ hρ g 1 = 0 := by
  rw [eulerCocycleInt_def, canonicalCircleLift_one]
  exact Int.floor_eq_zero_iff.mpr (canonicalCircleLift_zero_mem_Ico ρ hρ g)

/-- Whenever `ρ g` does not fix `0 : UnitAddCircle`, `eulerCocycleInt ρ hρ g g⁻¹ = 1`. -/
theorem eulerCocycleInt_mul_inv_of_ne_zero {g : G} (hg : ρ g 0 ≠ 0) :
    eulerCocycleInt ρ hρ g g⁻¹ = 1 := by
  have hfg_ne : (canonicalCircleLift ρ hρ g : CircleDeg1Lift) 0 ≠ 0 := fun h0 ↦ hg <| by
    have h := toUnitAddCircleHomeo_coe (canonicalCircleLift ρ hρ g) 0
    rw [toUnitAddCircleHomeo_canonicalCircleLift, h0] at h; simpa using h
  have hfg_pos : 0 < (canonicalCircleLift ρ hρ g : CircleDeg1Lift) 0 :=
    (canonicalCircleLift_zero_nonneg ρ hρ g).lt_of_ne' hfg_ne
  have hcast := eulerCocycleInt_cast_eq ρ hρ g g⁻¹
  rw [mul_inv_cancel, canonicalCircleLift_one] at hcast
  have hmono : (canonicalCircleLift ρ hρ g : CircleDeg1Lift) 0 ≤
      (canonicalCircleLift ρ hρ g : CircleDeg1Lift)
        ((canonicalCircleLift ρ hρ g⁻¹ : CircleDeg1Lift) 0) :=
    (canonicalCircleLift ρ hρ g : CircleDeg1Lift).mono (canonicalCircleLift_zero_nonneg ρ hρ g⁻¹)
  have hpos : (0 : ℝ) < (eulerCocycleInt ρ hρ g g⁻¹ : ℝ) := by
    have h1 : ((1 : Units CircleDeg1Lift) : CircleDeg1Lift) 0 = 0 := rfl; linarith
  rcases eulerCocycleInt_eq_zero_or_one ρ hρ g g⁻¹ with h0 | h1
  · exfalso; rw [h0, Int.cast_zero] at hpos; exact lt_irrefl 0 hpos
  · exact h1

/-- Inhomogeneous $2$-cocycle identity for `eulerCocycleInt`. -/
theorem eulerCocycleInt_cocycle (g₁ g₂ g₃ : G) :
    eulerCocycleInt ρ hρ g₂ g₃ - eulerCocycleInt ρ hρ (g₁ * g₂) g₃ +
      eulerCocycleInt ρ hρ g₁ (g₂ * g₃) - eulerCocycleInt ρ hρ g₁ g₂ = 0 := by
  set F := canonicalCircleLift ρ hρ; set c := eulerCocycleInt ρ hρ
  have hlhs : (F g₁ * F g₂) * F g₃ =
      intShiftHom (Multiplicative.ofAdd (c g₁ g₂ + c (g₁ * g₂) g₃)) * F (g₁ * g₂ * g₃) := by
    rw [canonicalCircleLift_mul_eq ρ hρ g₁ g₂, mul_assoc,
      canonicalCircleLift_mul_eq ρ hρ (g₁ * g₂) g₃, ← mul_assoc, ← map_mul, ← ofAdd_add]
  have hrhs : F g₁ * (F g₂ * F g₃) =
      intShiftHom (Multiplicative.ofAdd (c g₂ g₃ + c g₁ (g₂ * g₃))) * F (g₁ * g₂ * g₃) := by
    rw [canonicalCircleLift_mul_eq ρ hρ g₂ g₃, ← mul_assoc, intShiftHom_comm, mul_assoc,
      canonicalCircleLift_mul_eq ρ hρ g₁ (g₂ * g₃), ← mul_assoc, ← map_mul, ← ofAdd_add, mul_assoc]
  have hint := Multiplicative.ofAdd.injective
    (injective_intShiftHom (mul_right_cancel (hlhs.symm.trans ((mul_assoc _ _ _).trans hrhs))))
  omega

/-- `eulerCocycleInt ρ hρ` is uniformly bounded by `1`. -/
theorem eulerCocycleInt_bounded : ∃ C : ℝ, ∀ g h : G, |(eulerCocycleInt ρ hρ g h : ℝ)| ≤ C :=
  ⟨1, fun g h ↦ by rcases eulerCocycleInt_eq_zero_or_one ρ hρ g h with hv | hv <;> simp [hv]⟩

/-- The integral bounded Euler class `e_b^ℤ(ρ) ∈ H_b^2(G; ℤ)`. -/
noncomputable def boundedEulerClassInt : BoundedCohomology (Representation.trivial ℤ G ℤ) 2 :=
  boundedCohomologyClassInt (eulerCocycleInt ρ hρ) (eulerCocycleInt_bounded ρ hρ)
    (eulerCocycleInt_cocycle ρ hρ)

/-- Definitional unfolding of `Order.Circular.boundedEulerClassInt`. -/
theorem boundedEulerClassInt_def :
    boundedEulerClassInt ρ hρ =
      boundedCohomologyClassInt (eulerCocycleInt ρ hρ) (eulerCocycleInt_bounded ρ hρ)
        (eulerCocycleInt_cocycle ρ hρ) := rfl

/-- The real bounded Euler class `e_b^ℝ(ρ) ∈ H_b^2(G; ℝ)`. -/
noncomputable def boundedEulerClassReal : BoundedCohomology (Representation.trivial ℝ G ℝ) 2 :=
  boundedCohomologyClassReal (eulerCocycleInt ρ hρ) (eulerCocycleInt_bounded ρ hρ)
    (eulerCocycleInt_cocycle ρ hρ)

/-- Definitional unfolding of `Order.Circular.boundedEulerClassReal`. -/
theorem boundedEulerClassReal_def :
    boundedEulerClassReal ρ hρ =
      boundedCohomologyClassReal (eulerCocycleInt ρ hρ) (eulerCocycleInt_bounded ρ hρ)
        (eulerCocycleInt_cocycle ρ hρ) := rfl

/-- Any normalized lift family `L : G → Units CircleDeg1Lift` satisfying
`L g * L h = T_{f g h} * L (g * h)` identifies `eulerCocycleInt ρ hρ` with `f`. -/
theorem eulerCocycleInt_eq_of_normalized_lift (L : G → Units CircleDeg1Lift) (f : G → G → ℤ)
    (hproj : ∀ g : G, toUnitAddCircleHomeo (L g) = ρ g)
    (hnorm : ∀ g : G, 0 ≤ (L g : CircleDeg1Lift) 0 ∧ (L g : CircleDeg1Lift) 0 < 1)
    (hmul : ∀ g h : G, L g * L h = intShiftHom (Multiplicative.ofAdd (f g h)) * L (g * h)) :
    eulerCocycleInt ρ hρ = f := by
  have hL : ∀ g : G, L g = canonicalCircleLift ρ hρ g :=
    fun g ↦ eq_canonicalCircleLift_of_mem_Ico (hproj g) (hnorm g).1 (hnorm g).2
  funext g h
  have hmul' : canonicalCircleLift ρ hρ g * canonicalCircleLift ρ hρ h =
      intShiftHom (Multiplicative.ofAdd (f g h)) * canonicalCircleLift ρ hρ (g * h) := by
    rw [← hL g, ← hL h, ← hL (g * h)]; exact hmul g h
  exact Multiplicative.ofAdd.injective
    (injective_intShiftHom (mul_right_cancel ((canonicalCircleLift_mul_eq ρ hρ g h).symm.trans
      hmul')))

/-- General lift computation lemma in $H_b^2(G; \mathbb{Z})$: a normalized lift family with cocycle
`f` computes `boundedEulerClassInt ρ hρ = [f]`. -/
theorem boundedEulerClassInt_eq_of_normalized_lift (L : G → Units CircleDeg1Lift) (f : G → G → ℤ)
    (hbdd : ∃ C : ℝ, ∀ g h : G, |(f g h : ℝ)| ≤ C)
    (hcoc : ∀ g₁ g₂ g₃ : G, f g₂ g₃ - f (g₁ * g₂) g₃ + f g₁ (g₂ * g₃) - f g₁ g₂ = 0)
    (hproj : ∀ g : G, toUnitAddCircleHomeo (L g) = ρ g)
    (hnorm : ∀ g : G, 0 ≤ (L g : CircleDeg1Lift) 0 ∧ (L g : CircleDeg1Lift) 0 < 1)
    (hmul : ∀ g h : G, L g * L h = intShiftHom (Multiplicative.ofAdd (f g h)) * L (g * h)) :
    boundedEulerClassInt ρ hρ = boundedCohomologyClassInt f hbdd hcoc :=
  boundedCohomologyClassInt_congr _ _ hbdd hcoc
    (eulerCocycleInt_eq_of_normalized_lift ρ hρ L f hproj hnorm hmul)

/-- General lift computation lemma in $H_b^2(G; \mathbb{R})$: a normalized lift family with cocycle
`f` computes `boundedEulerClassReal ρ hρ = [f]_ℝ`. -/
theorem boundedEulerClassReal_eq_of_normalized_lift (L : G → Units CircleDeg1Lift) (f : G → G → ℤ)
    (hbdd : ∃ C : ℝ, ∀ g h : G, |(f g h : ℝ)| ≤ C)
    (hcoc : ∀ g₁ g₂ g₃ : G, f g₂ g₃ - f (g₁ * g₂) g₃ + f g₁ (g₂ * g₃) - f g₁ g₂ = 0)
    (hproj : ∀ g : G, toUnitAddCircleHomeo (L g) = ρ g)
    (hnorm : ∀ g : G, 0 ≤ (L g : CircleDeg1Lift) 0 ∧ (L g : CircleDeg1Lift) 0 < 1)
    (hmul : ∀ g h : G, L g * L h = intShiftHom (Multiplicative.ofAdd (f g h)) * L (g * h)) :
    boundedEulerClassReal ρ hρ = boundedCohomologyClassReal f hbdd hcoc :=
  boundedCohomologyClassReal_congr _ _ hbdd hcoc
    (eulerCocycleInt_eq_of_normalized_lift ρ hρ L f hproj hnorm hmul)

end CanonicalLiftAndEuler

/-! ### Orientation reversal of circle actions -/

section OrientationReversal

/-- The orientation-reversing negation homeomorphism `x ↦ -x` of `UnitAddCircle`. -/
def unitAddCircleNegHomeo : UnitAddCircle ≃ₜ UnitAddCircle := Homeomorph.neg UnitAddCircle

/-- Definitional unfolding of `Order.Circular.unitAddCircleNegHomeo`. -/
theorem unitAddCircleNegHomeo_def : unitAddCircleNegHomeo = Homeomorph.neg UnitAddCircle := rfl

@[simp, grind =] theorem unitAddCircleNegHomeo_apply (x : UnitAddCircle) :
    unitAddCircleNegHomeo x = -x := rfl

@[simp, grind =] theorem unitAddCircleNegHomeo_mul_self :
    unitAddCircleNegHomeo * unitAddCircleNegHomeo = 1 := by ext x; exact neg_neg x

@[simp, grind =] theorem unitAddCircleNegHomeo_inv :
    unitAddCircleNegHomeo⁻¹ = unitAddCircleNegHomeo := rfl

private def negConjLift (F : CircleDeg1Lift) : CircleDeg1Lift where
  toFun x := -F (-x)
  monotone' _ _ hxy := neg_le_neg (F.mono (neg_le_neg hxy))
  map_add_one' x := by
    have h1 := F.map_add_one (-x - 1)
    rw [show -x - 1 + 1 = -x by ring] at h1
    rw [show -(x + 1) = -x - 1 by ring]; linarith

private def negConjUnit (F : Units CircleDeg1Lift) : Units CircleDeg1Lift where
  val := negConjLift (F : CircleDeg1Lift)
  inv := negConjLift (F⁻¹ : Units CircleDeg1Lift)
  val_inv := CircleDeg1Lift.ext fun x ↦ by
    change -((F : CircleDeg1Lift) (-(-((F⁻¹ : Units CircleDeg1Lift) : CircleDeg1Lift) (-x)))) = x
    rw [neg_neg, units_apply_inv_apply, neg_neg]
  inv_val := CircleDeg1Lift.ext fun x ↦ by
    change -(((F⁻¹ : Units CircleDeg1Lift) : CircleDeg1Lift) (-(-((F : CircleDeg1Lift) (-x))))) = x
    rw [neg_neg, units_inv_apply_apply, neg_neg]

private lemma negConjUnit_apply (F : Units CircleDeg1Lift) (x : ℝ) :
    (negConjUnit F : CircleDeg1Lift) x = -((F : CircleDeg1Lift) (-x)) := rfl

private lemma negConjUnit_mul (F₁ F₂ : Units CircleDeg1Lift) :
    negConjUnit (F₁ * F₂) = negConjUnit F₁ * negConjUnit F₂ := by
  apply Units.ext; apply CircleDeg1Lift.ext; intro x
  change -((F₁ : CircleDeg1Lift) ((F₂ : CircleDeg1Lift) (-x))) =
    -((F₁ : CircleDeg1Lift) (-(-((F₂ : CircleDeg1Lift) (-x)))))
  rw [neg_neg]

private lemma negConjUnit_intShiftHom (k : ℤ) :
    negConjUnit (intShiftHom (Multiplicative.ofAdd k)) = intShiftHom (Multiplicative.ofAdd (-k)) :=
  Units.ext <| CircleDeg1Lift.ext fun x ↦ by
    rw [negConjUnit_apply, intShiftHom_apply, intShiftHom_apply, Int.cast_neg]; ring

private lemma toUnitAddCircleHomeo_negConjUnit (F : Units CircleDeg1Lift) :
    toUnitAddCircleHomeo (negConjUnit F) =
      unitAddCircleNegHomeo * toUnitAddCircleHomeo F * unitAddCircleNegHomeo := by
  ext z; induction z using QuotientAddGroup.induction_on with | H x =>
  rw [toUnitAddCircleHomeo_coe, negConjUnit_apply]
  change ((-(F : CircleDeg1Lift) (-x) : ℝ) : UnitAddCircle) =
    -(toUnitAddCircleHomeo F (-(x : UnitAddCircle)))
  rw [← QuotientAddGroup.mk_neg, toUnitAddCircleHomeo_coe, QuotientAddGroup.mk_neg]

variable {G : Type*} [Group G] (ρ : G →* (UnitAddCircle ≃ₜ UnitAddCircle))

/-- Orientation reversal of a circle action `ρ : G →* (UnitAddCircle ≃ₜ UnitAddCircle)`, given by
conjugation with `x ↦ -x`. -/
def reverseCircleAction : G →* (UnitAddCircle ≃ₜ UnitAddCircle) where
  toFun g := unitAddCircleNegHomeo * ρ g * unitAddCircleNegHomeo
  map_one' := by simp
  map_mul' g h := by
    ext x; change -(ρ (g * h) (-x)) = -(ρ g (-(-(ρ h (-x))))); rw [neg_neg, map_mul]; rfl

/-- Definitional unfolding of `Order.Circular.reverseCircleAction`. -/
theorem reverseCircleAction_def (g : G) :
    reverseCircleAction ρ g = unitAddCircleNegHomeo * ρ g * unitAddCircleNegHomeo := rfl

@[simp, grind =] theorem reverseCircleAction_apply (g : G) (x : UnitAddCircle) :
    reverseCircleAction ρ g x = -(ρ g (-x)) := rfl

@[simp, grind =] theorem reverseCircleAction_reverseCircleAction :
    reverseCircleAction (reverseCircleAction ρ) = ρ := by ext g x; simp

/-- Orientation reversal preserves injectivity of circle actions. -/
theorem injective_reverseCircleAction_iff :
    Function.Injective (reverseCircleAction ρ) ↔ Function.Injective ρ := by
  refine ⟨fun hinj g₁ g₂ h ↦ hinj (by rw [reverseCircleAction_def, reverseCircleAction_def, h]),
    fun hinj g₁ g₂ h ↦ hinj (Homeomorph.ext fun x ↦ ?_)⟩
  simpa only [reverseCircleAction_apply, neg_neg, neg_inj] using DFunLike.congr_fun h (-x)

/-- The orientation reversal of an orientation-preserving circle action is orientation-preserving.
-/
theorem isOrientationPreservingCircleHomeo_reverseCircleAction
    (hρ : ∀ g : G, Dynamics.IsOrientationPreservingCircleHomeo (ρ g)) (g : G) :
    Dynamics.IsOrientationPreservingCircleHomeo (reverseCircleAction ρ g) := by
  rw [← mem_range_toUnitAddCircleHomeo_iff]
  exact ⟨negConjUnit (canonicalCircleLift ρ hρ g), by
    rw [toUnitAddCircleHomeo_negConjUnit, toUnitAddCircleHomeo_canonicalCircleLift,
      reverseCircleAction_def]⟩

/-- Orientation reversal negates the integral bounded Euler class in $H_b^2(G; \mathbb{Z})$. -/
theorem boundedEulerClassInt_reverseCircleAction
    (hρ : ∀ g : G, Dynamics.IsOrientationPreservingCircleHomeo (ρ g)) :
    boundedEulerClassInt (reverseCircleAction ρ)
        (isOrientationPreservingCircleHomeo_reverseCircleAction ρ hρ) =
      -boundedEulerClassInt ρ hρ := by
  classical
  set hρ' := isOrientationPreservingCircleHomeo_reverseCircleAction ρ hρ
  set F := canonicalCircleLift ρ hρ
  set b : G → ℤ := fun g ↦ if (F g : CircleDeg1Lift) 0 = 0 then 0 else 1
  set H : G → Units CircleDeg1Lift :=
    fun g ↦ intShiftHom (Multiplicative.ofAdd (b g)) * negConjUnit (F g)
  have hH_eq : ∀ g : G, H g = canonicalCircleLift (reverseCircleAction ρ) hρ' g := fun g ↦ by
    refine eq_canonicalCircleLift_of_mem_Ico ?_ ?_ ?_
    · rw [map_mul, toUnitAddCircleHomeo_intShiftHom, one_mul, toUnitAddCircleHomeo_negConjUnit,
        toUnitAddCircleHomeo_canonicalCircleLift, reverseCircleAction_def]
    · rw [intShiftHom_mul_apply, negConjUnit_apply, neg_zero]
      dsimp only [b]; split_ifs with h0
      · rw [h0]; norm_num
      · push_cast; linarith [canonicalCircleLift_zero_lt_one ρ hρ g]
    · rw [intShiftHom_mul_apply, negConjUnit_apply, neg_zero]
      dsimp only [b]; split_ifs with h0
      · rw [h0]; norm_num
      · have hpos := (canonicalCircleLift_zero_nonneg ρ hρ g).lt_of_ne' h0; push_cast; linarith
  have hcob : ∀ g h : G,
      eulerCocycleInt (reverseCircleAction ρ) hρ' g h - (-eulerCocycleInt ρ hρ g h) =
        b h - b (g * h) + b g := fun g h ↦ by
    have hmul : H g * H h =
        intShiftHom (Multiplicative.ofAdd (b g + b h - b (g * h) - eulerCocycleInt ρ hρ g h)) *
          H (g * h) := by
      dsimp only [H]
      have h1 :
          (intShiftHom (Multiplicative.ofAdd (b g)) * negConjUnit (F g)) *
            (intShiftHom (Multiplicative.ofAdd (b h)) * negConjUnit (F h)) =
          intShiftHom (Multiplicative.ofAdd (b g + b h)) *
            (negConjUnit (F g) * negConjUnit (F h)) := by
        rw [mul_assoc, ← mul_assoc (negConjUnit (F g)), intShiftHom_comm, mul_assoc, ← mul_assoc,
          ← map_mul, ← ofAdd_add]
      rw [h1, ← negConjUnit_mul, canonicalCircleLift_mul_eq ρ hρ g h, negConjUnit_mul,
        negConjUnit_intShiftHom, ← mul_assoc, ← map_mul, ← ofAdd_add]
      have h2 : b g + b h + -eulerCocycleInt ρ hρ g h =
          (b g + b h - b (g * h) - eulerCocycleInt ρ hρ g h) + b (g * h) := by omega
      rw [h2, ofAdd_add, map_mul, mul_assoc]
    have hmul' :
        canonicalCircleLift (reverseCircleAction ρ) hρ' g *
            canonicalCircleLift (reverseCircleAction ρ) hρ' h =
          intShiftHom (Multiplicative.ofAdd (b g + b h - b (g * h) - eulerCocycleInt ρ hρ g h)) *
            canonicalCircleLift (reverseCircleAction ρ) hρ' (g * h) := by
      rw [← hH_eq g, ← hH_eq h, ← hH_eq (g * h)]; exact hmul
    have hint := Multiplicative.ofAdd.injective (injective_intShiftHom
      (mul_right_cancel ((canonicalCircleLift_mul_eq (reverseCircleAction ρ) hρ' g h).symm.trans
        hmul')))
    omega
  rw [boundedEulerClassInt_def, boundedEulerClassInt_def, ← boundedCohomologyClassInt_neg]
  exact (boundedCohomologyClassInt_eq_iff _ _ _ _).mpr
    ⟨b, 1, fun g ↦ by dsimp only [b]; split_ifs <;> norm_num, hcob⟩

/-- Orientation reversal negates the real bounded Euler class in $H_b^2(G; \mathbb{R})$. -/
theorem boundedEulerClassReal_reverseCircleAction
    (hρ : ∀ g : G, Dynamics.IsOrientationPreservingCircleHomeo (ρ g)) :
    boundedEulerClassReal (reverseCircleAction ρ)
        (isOrientationPreservingCircleHomeo_reverseCircleAction ρ hρ) =
      -boundedEulerClassReal ρ hρ := by
  have h := boundedEulerClassInt_reverseCircleAction ρ hρ
  rw [boundedEulerClassInt_def, boundedEulerClassInt_def, ← boundedCohomologyClassInt_neg] at h
  rw [boundedEulerClassReal_def, boundedEulerClassReal_def, ← boundedCohomologyClassReal_neg]
  exact boundedCohomologyClassReal_eq_of_boundedCohomologyClassInt_eq h

end OrientationReversal

/-! ### Semiconjugacy and Ghys' forward invariance theorem -/

section Semiconjugacy

variable {G : Type*} [Group G]

/-- Forward monotone degree-$1$ semiconjugacy between two circle actions `ρ₁, ρ₂`: there exists a
(not necessarily continuous or injective) monotone degree-$1$ lift `H : CircleDeg1Lift` such that
every `g : G` admits lifts `F₁, F₂` of `ρ₁ g, ρ₂ g` satisfying `H ∘ F₁ = F₂ ∘ H`. -/
def IsCircleActionSemiconj (ρ₁ ρ₂ : G →* (UnitAddCircle ≃ₜ UnitAddCircle)) : Prop :=
  ∃ H : CircleDeg1Lift, ∀ g : G, ∃ F₁ F₂ : Units CircleDeg1Lift,
    toUnitAddCircleHomeo F₁ = ρ₁ g ∧ toUnitAddCircleHomeo F₂ = ρ₂ g ∧
      ∀ x : ℝ, H ((F₁ : CircleDeg1Lift) x) = (F₂ : CircleDeg1Lift) (H x)

/-- Definitional unfolding of `Order.Circular.IsCircleActionSemiconj`. -/
theorem isCircleActionSemiconj_def (ρ₁ ρ₂ : G →* (UnitAddCircle ≃ₜ UnitAddCircle)) :
    IsCircleActionSemiconj ρ₁ ρ₂ =
      ∃ H : CircleDeg1Lift, ∀ g : G, ∃ F₁ F₂ : Units CircleDeg1Lift,
        toUnitAddCircleHomeo F₁ = ρ₁ g ∧ toUnitAddCircleHomeo F₂ = ρ₂ g ∧
          ∀ x : ℝ, H ((F₁ : CircleDeg1Lift) x) = (F₂ : CircleDeg1Lift) (H x) := rfl

/-- Equivalence form of `Order.Circular.IsCircleActionSemiconj`. -/
theorem isCircleActionSemiconj_iff
    {ρ₁ ρ₂ : G →* (UnitAddCircle ≃ₜ UnitAddCircle)} :
    IsCircleActionSemiconj ρ₁ ρ₂ ↔
      ∃ H : CircleDeg1Lift, ∀ g : G, ∃ F₁ F₂ : Units CircleDeg1Lift,
        toUnitAddCircleHomeo F₁ = ρ₁ g ∧ toUnitAddCircleHomeo F₂ = ρ₂ g ∧
          ∀ x : ℝ, H ((F₁ : CircleDeg1Lift) x) = (F₂ : CircleDeg1Lift) (H x) := Iff.rfl

/-- Every orientation-preserving circle action is semiconjugate to itself. -/
theorem isCircleActionSemiconj_refl (ρ : G →* (UnitAddCircle ≃ₜ UnitAddCircle))
    (hρ : ∀ g : G, Dynamics.IsOrientationPreservingCircleHomeo (ρ g)) :
    IsCircleActionSemiconj ρ ρ :=
  ⟨1, fun g ↦ ⟨canonicalCircleLift ρ hρ g, canonicalCircleLift ρ hρ g,
    toUnitAddCircleHomeo_canonicalCircleLift ρ hρ g,
    toUnitAddCircleHomeo_canonicalCircleLift ρ hρ g, fun _ ↦ rfl⟩⟩

/-- Forward semiconjugacy of circle actions is transitive. -/
theorem IsCircleActionSemiconj.trans {ρ₁ ρ₂ ρ₃ : G →* (UnitAddCircle ≃ₜ UnitAddCircle)}
    (h₁₂ : IsCircleActionSemiconj ρ₁ ρ₂) (h₂₃ : IsCircleActionSemiconj ρ₂ ρ₃) :
    IsCircleActionSemiconj ρ₁ ρ₃ := by
  obtain ⟨H₁₂, hH₁₂⟩ := h₁₂; obtain ⟨H₂₃, hH₂₃⟩ := h₂₃
  refine ⟨H₂₃ * H₁₂, fun g ↦ ?_⟩
  obtain ⟨F₁, F₂, hF₁, hF₂, hcomm₁₂⟩ := hH₁₂ g
  obtain ⟨F₂', F₃, hF₂', hF₃, hcomm₂₃⟩ := hH₂₃ g
  obtain ⟨k, hk⟩ := exists_intShift_of_toUnitAddCircleHomeo_eq (hF₂.trans hF₂'.symm)
  refine ⟨F₁, intShiftHom (Multiplicative.ofAdd k) * F₃, hF₁,
    by rw [map_mul, toUnitAddCircleHomeo_intShiftHom, one_mul, hF₃], fun x ↦ ?_⟩
  change H₂₃ (H₁₂ ((F₁ : CircleDeg1Lift) x)) = (k : ℝ) + (F₃ : CircleDeg1Lift) (H₂₃ (H₁₂ x))
  rw [hcomm₁₂ x, hk, intShiftHom_mul_apply, add_comm, H₂₃.map_add_int, hcomm₂₃, add_comm]

/-- Conjugating an orientation-preserving circle action by an orientation-preserving circle
homeomorphism produces a semiconjugate action. -/
theorem isCircleActionSemiconj_conj (ρ : G →* (UnitAddCircle ≃ₜ UnitAddCircle))
    (hρ : ∀ g : G, Dynamics.IsOrientationPreservingCircleHomeo (ρ g))
    (U : Units CircleDeg1Lift) :
    IsCircleActionSemiconj ρ ((MulAut.conj (toUnitAddCircleHomeo U)).toMonoidHom.comp ρ) := by
  refine ⟨(U : CircleDeg1Lift), fun g ↦ ?_⟩
  set F := canonicalCircleLift ρ hρ g
  refine ⟨F, U * F * U⁻¹, toUnitAddCircleHomeo_canonicalCircleLift ρ hρ g,
    by simp [F, MulAut.conj_apply], fun x ↦ ?_⟩
  change (U : CircleDeg1Lift) ((F : CircleDeg1Lift) x) =
    (U : CircleDeg1Lift) ((F : CircleDeg1Lift)
      (((U⁻¹ : Units CircleDeg1Lift) : CircleDeg1Lift) ((U : CircleDeg1Lift) x)))
  rw [units_inv_apply_apply]

/-- **Ghys' Forward Invariance Theorem** in $H_b^2(G; \mathbb{Z})$: forward semiconjugate
orientation-preserving circle actions have equal integral bounded Euler classes. -/
theorem boundedEulerClassInt_eq_of_isCircleActionSemiconj
    {ρ₁ ρ₂ : G →* (UnitAddCircle ≃ₜ UnitAddCircle)}
    (hρ₁ : ∀ g : G, Dynamics.IsOrientationPreservingCircleHomeo (ρ₁ g))
    (hρ₂ : ∀ g : G, Dynamics.IsOrientationPreservingCircleHomeo (ρ₂ g))
    (hsem : IsCircleActionSemiconj ρ₁ ρ₂) :
    boundedEulerClassInt ρ₁ hρ₁ = boundedEulerClassInt ρ₂ hρ₂ := by
  obtain ⟨H, hH⟩ := hsem
  set F₁ := canonicalCircleLift ρ₁ hρ₁; set F₂ := canonicalCircleLift ρ₂ hρ₂
  have hex : ∀ g : G, ∃ d : ℤ, ∀ x : ℝ,
      H ((F₁ g : CircleDeg1Lift) x) = (F₂ g : CircleDeg1Lift) (H x) + (d : ℝ) := fun g ↦ by
    obtain ⟨L₁, L₂, hL₁, hL₂, hcomm⟩ := hH g
    obtain ⟨k₁, hk₁⟩ := exists_intShift_of_toUnitAddCircleHomeo_eq
      (hL₁.trans (toUnitAddCircleHomeo_canonicalCircleLift ρ₁ hρ₁ g).symm)
    obtain ⟨k₂, hk₂⟩ := exists_intShift_of_toUnitAddCircleHomeo_eq
      (hL₂.trans (toUnitAddCircleHomeo_canonicalCircleLift ρ₂ hρ₂ g).symm)
    refine ⟨k₂ - k₁, fun x ↦ ?_⟩
    have hx := hcomm x
    rw [hk₁, hk₂, intShiftHom_mul_apply, intShiftHom_mul_apply, add_comm (k₁ : ℝ),
      H.map_add_int] at hx
    push_cast; linarith
  choose d hd using hex
  have hbdd : ∀ g : G, |(d g : ℝ)| ≤ 2 := fun g ↦ by
    have h0 := hd g 0
    have hH_lo : H 0 ≤ H ((F₁ g : CircleDeg1Lift) 0) :=
      H.mono (canonicalCircleLift_zero_nonneg ρ₁ hρ₁ g)
    have hH_hi : H ((F₁ g : CircleDeg1Lift) 0) ≤ H 0 + 1 :=
      (H.mono (canonicalCircleLift_zero_lt_one ρ₁ hρ₁ g).le).trans_eq
        (by simpa only [zero_add] using H.map_add_one 0)
    have hF₂_eq : (F₂ g : CircleDeg1Lift) (H 0) =
        (F₂ g : CircleDeg1Lift) (Int.fract (H 0)) + (⌊H 0⌋ : ℝ) := by
      conv_lhs => rw [(Int.fract_add_floor (H 0)).symm]
      exact (F₂ g : CircleDeg1Lift).map_add_int (Int.fract (H 0)) ⌊H 0⌋
    have hfr_lo : (0 : ℝ) ≤ (F₂ g : CircleDeg1Lift) (Int.fract (H 0)) :=
      (canonicalCircleLift_zero_nonneg ρ₂ hρ₂ g).trans
        ((F₂ g : CircleDeg1Lift).mono (Int.fract_nonneg (H 0)))
    have hfr_hi : (F₂ g : CircleDeg1Lift) (Int.fract (H 0)) < 2 := by
      have h1 : (F₂ g : CircleDeg1Lift) (Int.fract (H 0)) ≤ (F₂ g : CircleDeg1Lift) 1 :=
        (F₂ g : CircleDeg1Lift).mono (Int.fract_lt_one (H 0)).le
      have h2 : (F₂ g : CircleDeg1Lift) 1 = (F₂ g : CircleDeg1Lift) 0 + 1 := by
        simpa only [zero_add] using (F₂ g : CircleDeg1Lift).map_add_one 0
      linarith [canonicalCircleLift_zero_lt_one ρ₂ hρ₂ g]
    have hfl_le : (⌊H 0⌋ : ℝ) ≤ H 0 := Int.floor_le (H 0)
    have hfl_gt : H 0 < (⌊H 0⌋ : ℝ) + 1 := Int.lt_floor_add_one (H 0)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcob : ∀ g h : G,
      eulerCocycleInt ρ₁ hρ₁ g h - eulerCocycleInt ρ₂ hρ₂ g h = d h - d (g * h) + d g := by
    intro g h
    have hway1 : H ((F₁ g : CircleDeg1Lift) ((F₁ h : CircleDeg1Lift) 0)) =
        (eulerCocycleInt ρ₂ hρ₂ g h : ℝ) + (F₂ (g * h) : CircleDeg1Lift) (H 0) +
          (d h : ℝ) + (d g : ℝ) := by
      rw [hd g, hd h, (F₂ g : CircleDeg1Lift).map_add_int]
      have hmul₂ := congrArg (fun u : Units CircleDeg1Lift ↦ (u : CircleDeg1Lift) (H 0))
        (canonicalCircleLift_mul_eq ρ₂ hρ₂ g h)
      change (F₂ g : CircleDeg1Lift) ((F₂ h : CircleDeg1Lift) (H 0)) =
        (eulerCocycleInt ρ₂ hρ₂ g h : ℝ) + (F₂ (g * h) : CircleDeg1Lift) (H 0) at hmul₂
      linarith
    have hway2 : H ((F₁ g : CircleDeg1Lift) ((F₁ h : CircleDeg1Lift) 0)) =
        (F₂ (g * h) : CircleDeg1Lift) (H 0) + (d (g * h) : ℝ) +
          (eulerCocycleInt ρ₁ hρ₁ g h : ℝ) := by
      have hmul₁ := congrArg (fun u : Units CircleDeg1Lift ↦ (u : CircleDeg1Lift) 0)
        (canonicalCircleLift_mul_eq ρ₁ hρ₁ g h)
      change (F₁ g : CircleDeg1Lift) ((F₁ h : CircleDeg1Lift) 0) =
        (eulerCocycleInt ρ₁ hρ₁ g h : ℝ) + (F₁ (g * h) : CircleDeg1Lift) 0 at hmul₁
      rw [hmul₁, add_comm, H.map_add_int, hd (g * h) 0]
    exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
  rw [boundedEulerClassInt_def, boundedEulerClassInt_def]
  exact (boundedCohomologyClassInt_eq_iff _ _ _ _).mpr ⟨d, 2, hbdd, hcob⟩

/-- **Ghys' Forward Invariance Theorem** in $H_b^2(G; \mathbb{R})$: forward semiconjugate
orientation-preserving circle actions have equal real bounded Euler classes. -/
theorem boundedEulerClassReal_eq_of_isCircleActionSemiconj
    {ρ₁ ρ₂ : G →* (UnitAddCircle ≃ₜ UnitAddCircle)}
    (hρ₁ : ∀ g : G, Dynamics.IsOrientationPreservingCircleHomeo (ρ₁ g))
    (hρ₂ : ∀ g : G, Dynamics.IsOrientationPreservingCircleHomeo (ρ₂ g))
    (hsem : IsCircleActionSemiconj ρ₁ ρ₂) :
    boundedEulerClassReal ρ₁ hρ₁ = boundedEulerClassReal ρ₂ hρ₂ :=
  boundedCohomologyClassReal_eq_of_boundedCohomologyClassInt_eq
    (boundedEulerClassInt_eq_of_isCircleActionSemiconj hρ₁ hρ₂ hsem)

/-- Equivalence-relation closure of Ghys' invariance theorem: any two orientation-preserving circle
actions related by the equivalence relation generated by `IsCircleActionSemiconj` have equal
integral bounded Euler classes. -/
theorem boundedEulerClassInt_eq_of_eqvGen_isCircleActionSemiconj
    {ρ₁ ρ₂ : G →* (UnitAddCircle ≃ₜ UnitAddCircle)}
    (hρ₁ : ∀ g : G, Dynamics.IsOrientationPreservingCircleHomeo (ρ₁ g))
    (hρ₂ : ∀ g : G, Dynamics.IsOrientationPreservingCircleHomeo (ρ₂ g))
    (hsem : Relation.EqvGen (IsCircleActionSemiconj (G := G)) ρ₁ ρ₂) :
    boundedEulerClassInt ρ₁ hρ₁ = boundedEulerClassInt ρ₂ hρ₂ := by
  have hpres : ∀ {σ₁ σ₂ : G →* (UnitAddCircle ≃ₜ UnitAddCircle)},
      Relation.EqvGen (IsCircleActionSemiconj (G := G)) σ₁ σ₂ →
      ((∀ g, Dynamics.IsOrientationPreservingCircleHomeo (σ₁ g)) ↔
        (∀ g, Dynamics.IsOrientationPreservingCircleHomeo (σ₂ g))) := fun h ↦ by
    induction h with
    | rel _ _ hrel =>
      obtain ⟨_, hH⟩ := hrel
      exact iff_of_true
        (fun g ↦ let ⟨F₁, _, hF₁, _, _⟩ := hH g
          (mem_range_toUnitAddCircleHomeo_iff _).mp ⟨F₁, hF₁⟩)
        (fun g ↦ let ⟨_, F₂, _, hF₂, _⟩ := hH g
          (mem_range_toUnitAddCircleHomeo_iff _).mp ⟨F₂, hF₂⟩)
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  induction hsem with
  | rel _ _ h => exact boundedEulerClassInt_eq_of_isCircleActionSemiconj hρ₁ hρ₂ h
  | refl _ => rfl
  | symm _ _ _ ih => exact (ih hρ₂ hρ₁).symm
  | trans _ _ _ h₁₂ _ ih₁₂ ih₂₃ =>
    have hσ₂ := (hpres h₁₂).mp hρ₁
    exact (ih₁₂ hρ₁ hσ₂).trans (ih₂₃ hσ₂ hρ₂)

end Semiconjugacy

/-! ### Central extension automorphism lemmas -/

section CentralExtensionAutomorphisms

/-- If `π : G →* H` has central kernel and `φ, ψ : MulAut G` induce the same map along `π`
(`∀ g, π (φ g) = π (ψ g)`), then `g ↦ φ g * (ψ g)⁻¹` is a group homomorphism `G →* π.ker`. -/
def centralExtensionMulInvHom {G H : Type*} [Group G] [Group H] (π : G →* H)
    (hcentral : π.ker ≤ Subgroup.center G) (φ ψ : MulAut G)
    (hquot : ∀ g : G, π (φ g) = π (ψ g)) : G →* π.ker where
  toFun g := ⟨φ g * (ψ g)⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hquot g, mul_inv_cancel]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    have hmem : φ g₂ * (ψ g₂)⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hquot g₂, mul_inv_cancel]
    have hcomm := Subgroup.mem_center_iff.mp (hcentral hmem) (ψ g₁)⁻¹
    change φ (g₁ * g₂) * (ψ (g₁ * g₂))⁻¹ = (φ g₁ * (ψ g₁)⁻¹) * (φ g₂ * (ψ g₂)⁻¹)
    rw [map_mul, map_mul, mul_inv_rev, mul_assoc (φ g₁), ← mul_assoc (φ g₂), ← hcomm]; group

/-- Definitional unfolding of `Order.Circular.centralExtensionMulInvHom`. -/
theorem centralExtensionMulInvHom_def {G H : Type*} [Group G] [Group H] (π : G →* H)
    (hcentral : π.ker ≤ Subgroup.center G) (φ ψ : MulAut G)
    (hquot : ∀ g : G, π (φ g) = π (ψ g)) (g : G) :
    centralExtensionMulInvHom π hcentral φ ψ hquot g =
      ⟨φ g * (ψ g)⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hquot g, mul_inv_cancel]⟩ := rfl

@[simp, grind =] theorem coe_centralExtensionMulInvHom_apply {G H : Type*} [Group G] [Group H]
    (π : G →* H) (hcentral : π.ker ≤ Subgroup.center G) (φ ψ : MulAut G)
    (hquot : ∀ g : G, π (φ g) = π (ψ g)) (g : G) :
    ((centralExtensionMulInvHom π hcentral φ ψ hquot g : π.ker) : G) = φ g * (ψ g)⁻¹ := rfl

/-- Quotient-subgroup form of `centralExtensionMulInvHom`: for a central normal subgroup `A ≤ Z(G)`
and `φ, ψ : MulAut G` agreeing modulo `A`, `g ↦ φ g * (ψ g)⁻¹` is a homomorphism `G →* A`. -/
def centralExtensionQuotientMulInvHom {G : Type*} [Group G] (A : Subgroup G) [A.Normal]
    (hA : A ≤ Subgroup.center G) (φ ψ : MulAut G)
    (hquot : ∀ g : G, (φ g : G ⧸ A) = (ψ g : G ⧸ A)) : G →* A where
  toFun g := ⟨φ g * (ψ g)⁻¹, by
    rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' A (φ g * (ψ g)⁻¹) = 1
    rw [map_mul, map_inv]
    exact (congrArg (· * (ψ g : G ⧸ A)⁻¹) (hquot g)).trans (mul_inv_cancel _)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    have hmem : φ g₂ * (ψ g₂)⁻¹ ∈ A := by
      rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' A (φ g₂ * (ψ g₂)⁻¹) = 1
      rw [map_mul, map_inv]
      exact (congrArg (· * (ψ g₂ : G ⧸ A)⁻¹) (hquot g₂)).trans (mul_inv_cancel _)
    have hcomm := Subgroup.mem_center_iff.mp (hA hmem) (ψ g₁)⁻¹
    change φ (g₁ * g₂) * (ψ (g₁ * g₂))⁻¹ = (φ g₁ * (ψ g₁)⁻¹) * (φ g₂ * (ψ g₂)⁻¹)
    rw [map_mul, map_mul, mul_inv_rev, mul_assoc (φ g₁), ← mul_assoc (φ g₂), ← hcomm]; group

/-- Definitional unfolding of `Order.Circular.centralExtensionQuotientMulInvHom`. -/
theorem centralExtensionQuotientMulInvHom_def {G : Type*} [Group G] (A : Subgroup G) [A.Normal]
    (hA : A ≤ Subgroup.center G) (φ ψ : MulAut G)
    (hquot : ∀ g : G, (φ g : G ⧸ A) = (ψ g : G ⧸ A)) (g : G) :
    centralExtensionQuotientMulInvHom A hA φ ψ hquot g =
      ⟨φ g * (ψ g)⁻¹, by
        rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' A (φ g * (ψ g)⁻¹) = 1
        rw [map_mul, map_inv]
        exact (congrArg (· * (ψ g : G ⧸ A)⁻¹) (hquot g)).trans (mul_inv_cancel _)⟩ := rfl

@[simp, grind =] theorem coe_centralExtensionQuotientMulInvHom_apply {G : Type*} [Group G]
    (A : Subgroup G) [A.Normal] (hA : A ≤ Subgroup.center G) (φ ψ : MulAut G)
    (hquot : ∀ g : G, (φ g : G ⧸ A) = (ψ g : G ⧸ A)) (g : G) :
    ((centralExtensionQuotientMulInvHom A hA φ ψ hquot g : A) : G) = φ g * (ψ g)⁻¹ := rfl

private lemma mul_zpow_center {G : Type*} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) (k : ℤ) (x : G) : x * z ^ k = z ^ k * x :=
  Subgroup.mem_center_iff.mp (Subgroup.zpow_mem (Subgroup.center G) hz k) x

private lemma cofinalFloor_mul_eq {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] {z : G}
    (hz : z ∈ Subgroup.center G) (hz1 : 1 < z) (hzc : Group.IsCofinal z)
    [(Subgroup.zpowers z).Normal] (g h : G) :
    Group.cofinalFloor z (g * h) =
      Group.cofinalFloor z g + Group.cofinalFloor z h +
        quotientCircularOrder z (g : G ⧸ Subgroup.zpowers z) (h : G ⧸ Subgroup.zpowers z) := by
  simpa only [equivCircularExtensionQuotientMul_apply, CircularExtension.mul_z] using
    congrArg CircularExtension.z ((equivCircularExtensionQuotientMul hz hz1 hzc).map_mul g h)

private lemma eq_zpow_mul_fundamentalRep {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G]
    {z : G} (hz : z ∈ Subgroup.center G) (hz1 : 1 < z) (hzc : Group.IsCofinal z) (g : G) :
    g = z ^ Group.cofinalFloor z g * fundamentalRep z (g : G ⧸ Subgroup.zpowers z) := by
  rw [fundamentalRep_mk hz hz1 hzc]; group

private lemma exists_signed_mulAut_of_coboundary {G : Type*} [Group G]
    (L₁ L₂ : LinearOrder G) (hM₁ : @MulLeftMono G _ L₁.toLE) (hM₂ : @MulLeftMono G _ L₂.toLE)
    {z : G} (hz : z ∈ Subgroup.center G) [(Subgroup.zpowers z).Normal]
    (hz₁ : @LT.lt G L₁.toLT 1 z) (hz₂ : @LT.lt G L₂.toLT 1 z)
    (hzc₁ : @Group.IsCofinal G _ L₁ z) (hzc₂ : @Group.IsCofinal G _ L₂ z)
    (ε : ℤ) (hε : ε * ε = 1) (d : (G ⧸ Subgroup.zpowers z) → ℤ)
    (hcob : ∀ q₁ q₂ : G ⧸ Subgroup.zpowers z,
      ε * @quotientCircularOrder G _ L₁ hM₁ z q₁ q₂ -
          @quotientCircularOrder G _ L₂ hM₂ z q₁ q₂ =
        d q₂ - d (q₁ * q₂) + d q₁) :
    ∃ φ : MulAut G,
      φ z = z ^ ε ∧
      (∀ g : G, (φ g : G ⧸ Subgroup.zpowers z) = (g : G ⧸ Subgroup.zpowers z)) ∧
      ∀ g : G, @Group.cofinalFloor G _ L₂ hM₂ z (φ g) =
        ε * @Group.cofinalFloor G _ L₁ hM₁ z g + d (g : G ⧸ Subgroup.zpowers z) := by
  let Q := G ⧸ Subgroup.zpowers z
  let f₂ := @quotientCircularOrder G _ L₂ hM₂ z
  let s₁ := @fundamentalRep G _ L₁ hM₁ z; let s₂ := @fundamentalRep G _ L₂ hM₂ z
  let fl₁ := @Group.cofinalFloor G _ L₁ hM₁ z; let fl₂ := @Group.cofinalFloor G _ L₂ hM₂ z
  have hf₁ := @isInhomCircularOrder_quotientCircularOrder G _ L₁ hM₁ z hz hz₁ hzc₁ _
  have hf₂ := @isInhomCircularOrder_quotientCircularOrder G _ L₂ hM₂ z hz hz₂ hzc₂ _
  have hd1 : d 1 = 0 := by
    have h := hcob 1 1; rw [mul_one, hf₁.one_left, hf₂.one_left] at h; linarith
  let toFun : G → G := fun g ↦ z ^ (ε * fl₁ g + d (g : Q)) * s₂ (g : Q)
  let invFun : G → G := fun g ↦ z ^ (ε * fl₂ g - ε * d (g : Q)) * s₁ (g : Q)
  have hzpow_mk : ∀ k : ℤ, QuotientGroup.mk' (Subgroup.zpowers z) (z ^ k) = 1 := fun k ↦
    (QuotientGroup.eq_one_iff (z ^ k)).mpr ⟨k, rfl⟩
  have hq_to : ∀ g : G, (toFun g : Q) = (g : Q) := fun g ↦ by
    change QuotientGroup.mk' (Subgroup.zpowers z) (z ^ (ε * fl₁ g + d (g : Q)) * s₂ (g : Q)) =
      (g : Q)
    rw [map_mul, hzpow_mk, one_mul]
    exact @mk_fundamentalRep G _ L₂ hM₂ z hz hz₂ hzc₂ (g : Q)
  have hq_inv : ∀ g : G, (invFun g : Q) = (g : Q) := fun g ↦ by
    change QuotientGroup.mk' (Subgroup.zpowers z)
      (z ^ (ε * fl₂ g - ε * d (g : Q)) * s₁ (g : Q)) = (g : Q)
    rw [map_mul, hzpow_mk, one_mul]
    exact @mk_fundamentalRep G _ L₁ hM₁ z hz hz₁ hzc₁ (g : Q)
  have hfl₂_to : ∀ g : G, fl₂ (toFun g) = ε * fl₁ g + d (g : Q) := fun g ↦ by
    dsimp only [toFun, fl₂, s₂]
    rw [@Group.cofinalFloor_zpow_mul G _ L₂ hM₂ z hz₂ hzc₂,
      @cofinalFloor_fundamentalRep G _ L₂ hM₂ z hz hz₂ hzc₂, add_zero]
  have hfl₁_inv : ∀ g : G, fl₁ (invFun g) = ε * fl₂ g - ε * d (g : Q) := fun g ↦ by
    dsimp only [invFun, fl₁, s₁]
    rw [@Group.cofinalFloor_zpow_mul G _ L₁ hM₁ z hz₁ hzc₁,
      @cofinalFloor_fundamentalRep G _ L₁ hM₁ z hz hz₁ hzc₁, add_zero]
  let φ : MulAut G :=
    { toFun := toFun, invFun := invFun
      left_inv := fun g ↦ by
        dsimp only [invFun]; rw [hfl₂_to g, hq_to g]
        have hexp : ε * (ε * fl₁ g + d (g : Q)) - ε * d (g : Q) = fl₁ g := by
          calc ε * (ε * fl₁ g + d (g : Q)) - ε * d (g : Q) = (ε * ε) * fl₁ g := by ring
            _ = fl₁ g := by rw [hε, one_mul]
        rw [hexp]; exact (@eq_zpow_mul_fundamentalRep G _ L₁ hM₁ z hz hz₁ hzc₁ g).symm
      right_inv := fun g ↦ by
        dsimp only [toFun]; rw [hfl₁_inv g, hq_inv g]
        have hexp : ε * (ε * fl₂ g - ε * d (g : Q)) + d (g : Q) = fl₂ g := by
          calc ε * (ε * fl₂ g - ε * d (g : Q)) + d (g : Q) =
                (ε * ε) * fl₂ g - (ε * ε) * d (g : Q) + d (g : Q) := by ring
            _ = fl₂ g := by rw [hε, one_mul, one_mul, sub_add_cancel]
        rw [hexp]; exact (@eq_zpow_mul_fundamentalRep G _ L₂ hM₂ z hz hz₂ hzc₂ g).symm
      map_mul' := fun g h ↦ by
        dsimp only [toFun]
        have hmk : ((g * h : G) : Q) = (g : Q) * (h : Q) :=
          (QuotientGroup.mk' (Subgroup.zpowers z)).map_mul g h
        have hfl_mul := @cofinalFloor_mul_eq G _ L₁ hM₁ z hz hz₁ hzc₁ _ g h
        have hs₂_mul := @fundamentalRep_mul G _ L₂ hM₂ z hz hz₂ hzc₂ _ (g : Q) (h : Q)
        symm
        calc z ^ (ε * fl₁ g + d (g : Q)) * s₂ (g : Q) *
                (z ^ (ε * fl₁ h + d (h : Q)) * s₂ (h : Q))
            = z ^ (ε * fl₁ g + d (g : Q)) *
                (s₂ (g : Q) * z ^ (ε * fl₁ h + d (h : Q))) * s₂ (h : Q) := by group
          _ = z ^ (ε * fl₁ g + d (g : Q)) *
                (z ^ (ε * fl₁ h + d (h : Q)) * s₂ (g : Q)) * s₂ (h : Q) := by
              rw [mul_zpow_center hz]
          _ = z ^ (ε * fl₁ g + d (g : Q) + (ε * fl₁ h + d (h : Q))) *
                (s₂ (g : Q) * s₂ (h : Q)) := by rw [zpow_add]; group
          _ = z ^ (ε * fl₁ g + d (g : Q) + (ε * fl₁ h + d (h : Q)) + f₂ (g : Q) (h : Q)) *
                s₂ ((g : Q) * (h : Q)) := by rw [hs₂_mul, ← mul_assoc, ← zpow_add]
          _ = z ^ (ε * fl₁ (g * h) + d ((g * h : G) : Q)) * s₂ ((g * h : G) : Q) := by
              rw [hmk]; dsimp only [fl₁, f₂]; rw [hfl_mul]; congr 2
              linarith [hcob (g : Q) (h : Q)] }
  refine ⟨φ, ?_, hq_to, hfl₂_to⟩
  change z ^ (ε * fl₁ z + d (z : Q)) * s₂ (z : Q) = z ^ ε
  have hzQ : (z : Q) = 1 := (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_zpowers z)
  dsimp only [fl₁, s₂]
  rw [hzQ, hd1, add_zero, @Group.cofinalFloor_self G _ L₁ hM₁ z hz₁ hzc₁, mul_one,
    @fundamentalRep_one G _ L₂ hM₂ z hz hz₂ hzc₂ _, mul_one]

/-- If two left orders `L₁, L₂` on `G` share a central positive cofinal element `z` whose induced
quotient circular orders define the same class in `H_b^2(G / ⟨z⟩; ℤ)`, then there exist an
automorphism `φ : MulAut G` fixing `z` and inducing the identity on `G / ⟨z⟩` and a uniform bound
`M : ℝ` with `|⌊φ g⌋_{L₂} - ⌊g⌋_{L₁}| ≤ M` for all `g : G`. -/
theorem exists_mulAut_of_boundedEuler_eq {G : Type*} [Group G]
    (L₁ L₂ : LinearOrder G) (hM₁ : @MulLeftMono G _ L₁.toLE) (hM₂ : @MulLeftMono G _ L₂.toLE)
    {z : G} (hz : z ∈ Subgroup.center G) [(Subgroup.zpowers z).Normal]
    (hz₁ : @LT.lt G L₁.toLT 1 z) (hz₂ : @LT.lt G L₂.toLT 1 z)
    (hzc₁ : @Group.IsCofinal G _ L₁ z) (hzc₂ : @Group.IsCofinal G _ L₂ z)
    (heq :
      boundedCohomologyClassInt (@quotientCircularOrder G _ L₁ hM₁ z)
        (@isInhomCircularOrder_quotientCircularOrder G _ L₁ hM₁ z hz hz₁ hzc₁ _).bounded
        (@isInhomCircularOrder_quotientCircularOrder G _ L₁ hM₁ z hz hz₁ hzc₁ _).cocycle =
      boundedCohomologyClassInt (@quotientCircularOrder G _ L₂ hM₂ z)
        (@isInhomCircularOrder_quotientCircularOrder G _ L₂ hM₂ z hz hz₂ hzc₂ _).bounded
        (@isInhomCircularOrder_quotientCircularOrder G _ L₂ hM₂ z hz hz₂ hzc₂ _).cocycle) :
    ∃ (φ : MulAut G) (M : ℝ),
      φ z = z ∧
      (∀ g : G, (φ g : G ⧸ Subgroup.zpowers z) = (g : G ⧸ Subgroup.zpowers z)) ∧
      ∀ g : G,
        |((@Group.cofinalFloor G _ L₂ hM₂ z (φ g) : ℤ) -
          (@Group.cofinalFloor G _ L₁ hM₁ z g : ℤ) : ℝ)| ≤ M := by
  obtain ⟨d, M, hM, hcob⟩ := (boundedCohomologyClassInt_eq_iff _ _ _ _).mp heq
  obtain ⟨φ, hφz, hφq, hφfl⟩ := exists_signed_mulAut_of_coboundary L₁ L₂ hM₁ hM₂ hz hz₁ hz₂
    hzc₁ hzc₂ 1 (by norm_num) d (fun q₁ q₂ ↦ by simpa only [one_mul] using hcob q₁ q₂)
  refine ⟨φ, M, by simpa only [zpow_one] using hφz, hφq, fun g ↦ ?_⟩
  rw [hφfl g, one_mul]
  have hsub : ((@Group.cofinalFloor G _ L₁ hM₁ z g + d (g : G ⧸ Subgroup.zpowers z) : ℤ) : ℝ) -
      (@Group.cofinalFloor G _ L₁ hM₁ z g : ℝ) = (d (g : G ⧸ Subgroup.zpowers z) : ℝ) := by
    push_cast; ring
  rw [hsub]; exact hM (g : G ⧸ Subgroup.zpowers z)

/-- Negative-sign companion of `exists_mulAut_of_boundedEuler_eq`: if the quotient circular orders
of two left orders `L₁, L₂` on `G` with shared central positive cofinal element `z` satisfy
`[f₁] = -[f₂]` in `H_b^2(G / ⟨z⟩; ℤ)`, then there exists `φ : MulAut G` sending `z ↦ z⁻¹` and
inducing the identity on `G / ⟨z⟩`. -/
theorem exists_mulAut_inv_of_boundedEuler_eq_neg {G : Type*} [Group G]
    (L₁ L₂ : LinearOrder G) (hM₁ : @MulLeftMono G _ L₁.toLE) (hM₂ : @MulLeftMono G _ L₂.toLE)
    {z : G} (hz : z ∈ Subgroup.center G) [(Subgroup.zpowers z).Normal]
    (hz₁ : @LT.lt G L₁.toLT 1 z) (hz₂ : @LT.lt G L₂.toLT 1 z)
    (hzc₁ : @Group.IsCofinal G _ L₁ z) (hzc₂ : @Group.IsCofinal G _ L₂ z)
    (heq :
      boundedCohomologyClassInt (@quotientCircularOrder G _ L₁ hM₁ z)
        (@isInhomCircularOrder_quotientCircularOrder G _ L₁ hM₁ z hz hz₁ hzc₁ _).bounded
        (@isInhomCircularOrder_quotientCircularOrder G _ L₁ hM₁ z hz hz₁ hzc₁ _).cocycle =
      -boundedCohomologyClassInt (@quotientCircularOrder G _ L₂ hM₂ z)
        (@isInhomCircularOrder_quotientCircularOrder G _ L₂ hM₂ z hz hz₂ hzc₂ _).bounded
        (@isInhomCircularOrder_quotientCircularOrder G _ L₂ hM₂ z hz hz₂ hzc₂ _).cocycle) :
    ∃ φ : MulAut G,
      φ z = z⁻¹ ∧ ∀ g : G, (φ g : G ⧸ Subgroup.zpowers z) = (g : G ⧸ Subgroup.zpowers z) := by
  rw [← boundedCohomologyClassInt_neg] at heq
  obtain ⟨d, _, _, hcob⟩ := (boundedCohomologyClassInt_eq_iff _ _ _ _).mp heq
  obtain ⟨φ, hφz, hφq, _⟩ := exists_signed_mulAut_of_coboundary L₁ L₂ hM₁ hM₂ hz hz₁ hz₂
    hzc₁ hzc₂ (-1) (by norm_num) (fun q ↦ -d q) (fun q₁ q₂ ↦ by linarith [hcob q₁ q₂])
  exact ⟨φ, by simpa only [zpow_neg_one] using hφz, hφq⟩

end CentralExtensionAutomorphisms

/-! ### Concrete (under standard Lean axioms) $2$-torsion witness -/

section ConcreteWitness

/-- The faithful half-turn circle action of `ℤˣ ≅ ℤ/2ℤ` on `UnitAddCircle`, sending `-1` to
rotation by `1 / 2`. -/
noncomputable def unitsIntHalfTurnAction : ℤˣ →* (UnitAddCircle ≃ₜ UnitAddCircle) where
  toFun u :=
    if u = 1 then 1
    else toUnitAddCircleHomeo (translate (Multiplicative.ofAdd (1 / 2 : ℝ)))
  map_one' := by simp
  map_mul' u v := by
    have hsq :
        toUnitAddCircleHomeo (translate (Multiplicative.ofAdd (1 / 2 : ℝ))) *
          toUnitAddCircleHomeo (translate (Multiplicative.ofAdd (1 / 2 : ℝ))) = 1 := by
      rw [← map_mul, ← map_mul, ← ofAdd_add, show ((1 / 2 : ℝ) + 1 / 2) = ((1 : ℤ) : ℝ) by norm_num]
      exact toUnitAddCircleHomeo_intShiftHom 1
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp
    · simp
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simpa only [hne, ↓reduceIte, neg_mul, neg_neg, one_mul] using hsq.symm

/-- Definitional unfolding of `Order.Circular.unitsIntHalfTurnAction`. -/
theorem unitsIntHalfTurnAction_def (u : ℤˣ) :
    unitsIntHalfTurnAction u =
      if u = 1 then 1
      else toUnitAddCircleHomeo (translate (Multiplicative.ofAdd (1 / 2 : ℝ))) := rfl

/-- `unitsIntHalfTurnAction` acts by orientation-preserving circle homeomorphisms. -/
theorem isOrientationPreservingCircleHomeo_unitsIntHalfTurnAction (u : ℤˣ) :
    Dynamics.IsOrientationPreservingCircleHomeo (unitsIntHalfTurnAction u) := by
  rw [← mem_range_toUnitAddCircleHomeo_iff, unitsIntHalfTurnAction_def]
  split_ifs
  · exact ⟨1, map_one _⟩
  · exact ⟨translate (Multiplicative.ofAdd (1 / 2 : ℝ)), rfl⟩

/-- The Euler $2$-cocycle of `unitsIntHalfTurnAction` equals `unitsIntCircularOrder`. -/
theorem eulerCocycleInt_unitsIntHalfTurnAction :
    eulerCocycleInt unitsIntHalfTurnAction
        isOrientationPreservingCircleHomeo_unitsIntHalfTurnAction =
      unitsIntCircularOrder := by
  let L : ℤˣ → Units CircleDeg1Lift := fun u ↦
    if u = 1 then 1 else translate (Multiplicative.ofAdd (1 / 2 : ℝ))
  refine eulerCocycleInt_eq_of_normalized_lift unitsIntHalfTurnAction
    isOrientationPreservingCircleHomeo_unitsIntHalfTurnAction L unitsIntCircularOrder
    (fun u ↦ ?_) (fun u ↦ ?_) (fun u v ↦ ?_)
  · rcases Int.units_eq_one_or u with rfl | rfl <;> simp [L, unitsIntHalfTurnAction_def]
  · rcases Int.units_eq_one_or u with rfl | rfl
    · simp [L]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp [L, hne]; norm_num
  · rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl
    · simp [L, unitsIntCircularOrder_def]
    · simp [L, unitsIntCircularOrder_def]
    · simp [L, unitsIntCircularOrder_def]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [L, hne, ↓reduceIte, unitsIntCircularOrder_def, and_self, neg_mul, neg_neg, one_mul,
        mul_one, intShiftHom_ofAdd, Int.cast_one]
      rw [← map_mul, ← ofAdd_add]; norm_num

/-- Non-vanishing witness in $H_b^2(\mathbb{Z}^\times; \mathbb{Z})$: the integral bounded Euler
class of `unitsIntHalfTurnAction` is nonzero. -/
theorem boundedEulerClassInt_unitsIntHalfTurnAction_ne_zero :
    boundedEulerClassInt unitsIntHalfTurnAction
        isOrientationPreservingCircleHomeo_unitsIntHalfTurnAction ≠ 0 := by
  intro h0
  rw [boundedEulerClassInt_def, ← boundedCohomologyClassInt_zero,
    boundedCohomologyClassInt_eq_iff] at h0
  obtain ⟨d, _, _, hcob⟩ := h0
  rw [eulerCocycleInt_unitsIntHalfTurnAction] at hcob
  have h1 := hcob 1 1; have h2 := hcob (-1) (-1)
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  have hmul : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := by decide
  rw [mul_one, unitsIntCircularOrder_def, sub_zero] at h1
  rw [hmul, unitsIntCircularOrder_def, sub_zero] at h2
  simp only [hne, and_self, ↓reduceIte] at h1; simp only [and_self, ↓reduceIte] at h2; omega

/-- Separation witness between integral and real bounded cohomology: the real bounded Euler class
of `unitsIntHalfTurnAction` vanishes in $H_b^2(\mathbb{Z}^\times; \mathbb{R})$ even though its
integral class is nonzero. -/
theorem boundedEulerClassReal_unitsIntHalfTurnAction_eq_zero :
    boundedEulerClassReal unitsIntHalfTurnAction
        isOrientationPreservingCircleHomeo_unitsIntHalfTurnAction = 0 := by
  rw [boundedEulerClassReal_def, ← boundedCohomologyClassReal_zero,
    boundedCohomologyClassReal_eq_iff]
  refine ⟨fun u ↦ if u = 1 then 0 else (1 / 2 : ℝ), 1,
    fun u ↦ by dsimp only; split_ifs <;> norm_num, fun u v ↦ ?_⟩
  rw [eulerCocycleInt_unitsIntHalfTurnAction]
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  · simp [unitsIntCircularOrder_def]
  · simp [unitsIntCircularOrder_def]
  · simp [unitsIntCircularOrder_def]
  · simp [unitsIntCircularOrder_def]; norm_num

end ConcreteWitness

end Order.Circular
