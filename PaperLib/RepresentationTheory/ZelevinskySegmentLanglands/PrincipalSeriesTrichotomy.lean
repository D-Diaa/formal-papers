module

public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.BruhatPrincipalSeries

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Subrepresentation Trichotomy and Jacquet Whittaker Functional for $\mathrm{GL}_2(F)$

Under standard Lean axioms, this module proves the structural subrepresentation trichotomy and
stabilized Jacquet Whittaker functional for normalized smooth principal series
`principalSeriesGL2 F χ₁ χ₂` over any non-Archimedean local field $F$:

1. `subrep_principalSeriesGL2_trichotomy`: every subrepresentation is `⊥`, `⊤`, the $1$-dimensional
   determinant subrepresentation (forcing $\chi_2 = \nu\chi_1$), or a codimension-$1$
   zero-integral-lift subrepresentation (forcing $\chi_1 = \nu\chi_2$).
2. `isIrreducible_principalSeriesGL2_of_unlinked`: irreducibility whenever $\chi_1 \neq \nu\chi_2$
   and $\chi_2 \neq \nu\chi_1$.
3. `exists_jacquetWhittaker`, `isGeneric_principalSeriesGL2`,
   `isGeneric_principalSeriesGL2_of_unlinked`: stabilized Jacquet Whittaker functionals and
   unconditional $\psi$-genericity.
-/

public section

open Matrix ValuativeRel TauCeti MeasureTheory Filter
open scoped NNReal ENNReal TensorProduct Topology Pointwise

namespace ZelevinskyLanglands

open PaperLib.ZelevinskyLanglands

universe u

/-! ### Section 4: Subrepresentation Trichotomy, Stabilized Jacquet Whittaker, and Unlinked Case -/

section TrichotomyAndUnlinked

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma integral_indicator_ball_dilate [MeasurableSpace F] [BorelSpace F] (t : Fˣ) :
    ∫ x : F, (valBall F 0).indicator (fun _ ↦ (1 : ℂ)) ((t : F) * x) ∂(haarMeasure F) =
      (((TauCeti.normalizedAbsoluteValue F (t : F) : ℝ)⁻¹ : ℝ) : ℂ) := by
  have hpre : (fun x : F ↦ (t : F) * x) ⁻¹' valBall F 0 =
      ((t⁻¹ : Fˣ) : F) • valBall F 0 := by
    ext x; simp only [Set.mem_preimage, Set.mem_smul_set]
    refine ⟨fun hx ↦ ⟨(t : F) * x, hx, by simp⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩; simpa using hy
  have hfn : (fun x : F ↦ (valBall F 0).indicator (fun _ ↦ (1 : ℂ)) ((t : F) * x)) =
      (((t⁻¹ : Fˣ) : F) • valBall F 0).indicator (fun _ ↦ (1 : ℂ)) := by
    funext x; by_cases hx : (t : F) * x ∈ valBall F 0
    · have hx' : x ∈ ((t⁻¹ : Fˣ) : F) • valBall F 0 := hpre ▸ hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    · have hx' : x ∉ ((t⁻¹ : Fˣ) : F) • valBall F 0 := hpre ▸ hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  rw [hfn, integral_indicator_const _ (((isOpen_valBall 0).smul₀ t⁻¹.ne_zero).measurableSet),
    Complex.real_smul, mul_one, Measure.real, haarMeasure_smul_units, valBall_zero,
    haarMeasure_integer, mul_one, Units.val_inv_eq_inv_val, map_inv₀]
  change ((((((TauCeti.normalizedAbsoluteValue F (t : F))⁻¹ : ℚ≥0) : ℝ≥0) : ℝ≥0∞).toReal : ℝ) : ℂ) =
    _
  rw [NNRat.cast_inv, ENNReal.coe_toReal, NNReal.coe_inv]; rfl

/-- Core subrepresentation trichotomy for `principalSeriesGL2 F χ₁ χ₂`: every subrepresentation $S$
is either `⊥`, `⊤`, the unique 1-dimensional determinant subrepresentation (forcing
$\chi_2 = \nu\chi_1$), or the unique codimension-$1$ zero-integral-lift subrepresentation (forcing
$\chi_1 = \nu\chi_2$). -/
theorem subrep_principalSeriesGL2_trichotomy [MeasurableSpace F] [BorelSpace F]
    {χ₁ χ₂ : SmoothGL1Char F} (S : Subrepresentation (principalSeriesGL2 F χ₁ χ₂)) :
    S = ⊥ ∨ S = ⊤ ∨
      (χ₂.1 = nuComplexChar F 1 1 * χ₁.1 ∧
        ∀ f : principalSeriesGL2Carrier (F := F) χ₁ χ₂, f ∈ S ↔
          ∀ g : GL (Fin 2) F, f.1 g =
            (detCharGL2 F (nuHalfShift (1 / 2) χ₁) g : ℂ) • f.1 1) ∨
      (χ₁.1 = nuComplexChar F 1 1 * χ₂.1 ∧
        ∀ f : principalSeriesGL2Carrier (F := F) χ₁ χ₂, evOne χ₁ χ₂ f = 0 →
          (f ∈ S ↔ ∫ x : F, bruhatRestrict f x ∂(haarMeasure F) = 0)) := by
  let U : Submodule ℂ (F → ℂ) :=
    { carrier := {φ : F → ℂ | ∃ f ∈ S, evOne χ₁ χ₂ f = 0 ∧ bruhatRestrict f = φ}
      zero_mem' := ⟨0, S.toSubmodule.zero_mem, map_zero _, rfl⟩
      add_mem' := by
        rintro _ _ ⟨f₁, hf₁, he₁, rfl⟩ ⟨f₂, hf₂, he₂, rfl⟩
        exact ⟨f₁ + f₂, S.toSubmodule.add_mem hf₁ hf₂, by rw [map_add, he₁, he₂, add_zero],
          bruhatRestrict_add f₁ f₂⟩
      smul_mem' := by
        rintro c _ ⟨f, hf, he, rfl⟩
        exact ⟨c • f, S.toSubmodule.smul_mem c hf, by rw [map_smul, he, smul_zero],
          bruhatRestrict_smul c f⟩ }
  have hU_sub : ∀ φ ∈ U, φ ∈ schwartzSpace F := by
    rintro _ ⟨f, _, hf0, rfl⟩; exact bruhatRestrict_mem_localSchwartz_of_evOne_eq_zero hf0
  have hU_T : ∀ (b : F) {φ : F → ℂ}, φ ∈ U → (fun x ↦ φ (x + b)) ∈ U := by
    rintro b _ ⟨f, hfS, hf0, rfl⟩
    refine ⟨principalSeriesGL2 F χ₁ χ₂ (gl2Unipotent b) f, S.apply_mem_toSubmodule _ hfS, ?_,
      funext fun x ↦ bruhatRestrict_unipotent b f x⟩
    change TensorProduct.lid ℂ ℂ (f.1 (1 * gl2Unipotent b)) = 0
    rw [one_mul, ← mul_one (gl2Unipotent b),
      principalSeriesGL2_parabolic_left χ₁ χ₂ f ⟨gl2Unipotent b,
        gl2Unipotent_mem_twoBlockParabolic b⟩ 1,
      show TensorProduct.lid ℂ ℂ (f.1 1) = 0 from hf0, mul_zero]
  have hU_D : ∀ (t : Fˣ) {φ : F → ℂ}, φ ∈ U → (fun x ↦ φ ((t : F) * x)) ∈ U := by
    rintro t _ ⟨f, hfS, hf0, rfl⟩
    let c : ℂˣ := borelIndChar χ₁ χ₂ ⟨gl2Diag t 1, gl2Diag_mem_twoBlockParabolic t 1⟩
    refine ⟨((c⁻¹ : ℂˣ) : ℂ) • principalSeriesGL2 F χ₁ χ₂ (gl2Diag 1 t) f,
      S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule _ hfS), ?_, funext fun x ↦ ?_⟩
    · rw [map_smul]
      have he0 : evOne χ₁ χ₂ (principalSeriesGL2 F χ₁ χ₂ (gl2Diag 1 t) f) = 0 := by
        change TensorProduct.lid ℂ ℂ (f.1 (1 * gl2Diag 1 t)) = 0
        rw [one_mul, ← mul_one (gl2Diag 1 t),
          principalSeriesGL2_parabolic_left χ₁ χ₂ f ⟨gl2Diag 1 t,
            gl2Diag_mem_twoBlockParabolic 1 t⟩ 1,
          show TensorProduct.lid ℂ ℂ (f.1 1) = 0 from hf0, mul_zero]
      rw [he0, smul_zero]
    · rw [bruhatRestrict_smul, Pi.smul_apply, smul_eq_mul, bruhatRestrict_diag]
      change ((c⁻¹ : ℂˣ) : ℂ) * ((c : ℂ) * bruhatRestrict f ((1⁻¹ : F) * (t : F) * x)) = _
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, inv_one, one_mul]
  rcases subspace_localSchwartz_trichotomy U hU_sub hU_T hU_D with hbot | hzero | htop
  · -- Case 1: U = ⊥ (S ∩ ker(evOne) = ⊥)
    by_cases hSbot : S = ⊥
    · exact Or.inl hSbot
    · obtain ⟨f₀, hf₀S, hf₀_ne⟩ : ∃ f₀ ∈ S, f₀ ≠ 0 := by
        by_contra h; push Not at h
        exact hSbot (Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).mpr h))
      have hev_ne : evOne χ₁ χ₂ f₀ ≠ 0 := fun h0 ↦ by
        have hmem : bruhatRestrict f₀ ∈ U := ⟨f₀, hf₀S, h0, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hf₀_ne ((bruhatRestrict_eq_zero_iff_of_evOne_eq_zero h0).mp hmem)
      let f₁ : principalSeriesGL2Carrier (F := F) χ₁ χ₂ := (evOne χ₁ χ₂ f₀)⁻¹ • f₀
      have hf₁S : f₁ ∈ S := S.toSubmodule.smul_mem _ hf₀S
      have hf₁_one : evOne χ₁ χ₂ f₁ = 1 := by simp [f₁, inv_mul_cancel₀ hev_ne]
      have hS_span : ∀ h ∈ S, h = evOne χ₁ χ₂ h • f₁ := fun h hhS ↦ by
        have hdiff_ev : evOne χ₁ χ₂ (h - evOne χ₁ χ₂ h • f₁) = 0 := by
          rw [map_sub, map_smul, hf₁_one, smul_eq_mul, mul_one, sub_self]
        have hmem : bruhatRestrict (h - evOne χ₁ χ₂ h • f₁) ∈ U :=
          ⟨_, S.toSubmodule.sub_mem hhS (S.toSubmodule.smul_mem _ hf₁S), hdiff_ev, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact sub_eq_zero.mp ((bruhatRestrict_eq_zero_iff_of_evOne_eq_zero hdiff_ev).mp hmem)
      let ω : GL (Fin 2) F → ℂ := fun g ↦ TensorProduct.lid ℂ ℂ (f₁.1 g)
      have hact : ∀ g : GL (Fin 2) F, principalSeriesGL2 F χ₁ χ₂ g f₁ = ω g • f₁ := fun g ↦ by
        have h := hS_span (principalSeriesGL2 F χ₁ χ₂ g f₁) (S.apply_mem_toSubmodule g hf₁S)
        simpa [ω, evOne_apply] using h
      have hω_mul : ∀ g₁ g₂ : GL (Fin 2) F, ω (g₁ * g₂) = ω g₁ * ω g₂ := fun g₁ g₂ ↦ by
        have h2 : principalSeriesGL2 F χ₁ χ₂ (g₁ * g₂) f₁ = (ω g₂ * ω g₁) • f₁ := by
          rw [map_mul]
          change principalSeriesGL2 F χ₁ χ₂ g₁ (principalSeriesGL2 F χ₁ χ₂ g₂ f₁) = _
          rw [hact g₂, map_smul, hact g₁, smul_smul]
        have h1 := congrArg (evOne χ₁ χ₂) ((hact (g₁ * g₂)).symm.trans h2)
        rw [map_smul (evOne χ₁ χ₂) (ω (g₁ * g₂)) f₁, map_smul (evOne χ₁ χ₂) (ω g₂ * ω g₁) f₁,
          hf₁_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
        exact h1.trans (mul_comm _ _)
      have hω_B : ∀ p : twoBlockParabolic F 1 1, ω p.1 = (borelIndChar χ₁ χ₂ p : ℂ) :=
        fun p ↦ by
          have := principalSeriesGL2_parabolic_left χ₁ χ₂ f₁ p 1
          rw [mul_one, show TensorProduct.lid ℂ ℂ (f₁.1 1) =
            1 from hf₁_one, mul_one] at this; exact this
      have hω_w_sq : ω gl2Weyl * ω gl2Weyl = 1 := by
        rw [← hω_mul, gl2Weyl_mul_self]; exact hf₁_one
      have hlink : χ₂.1 = nuComplexChar F 1 1 * χ₁.1 := by
        ext g
        let a : Fˣ := gl1MulEquivUnits F g
        have hg : (gl1MulEquivUnits F).symm a = g :=
          (gl1MulEquivUnits F).symm_apply_apply g
        have hconj : ω (gl2Diag 1 a) = ω (gl2Diag a 1) := by
          rw [← gl2Weyl_mul_gl2Diag_mul_gl2Weyl a 1, hω_mul, hω_mul]
          calc ω gl2Weyl * ω (gl2Diag a 1) * ω gl2Weyl
            _ = (ω gl2Weyl * ω gl2Weyl) * ω (gl2Diag a 1) := by ring
            _ = ω (gl2Diag a 1) := by rw [hω_w_sq, one_mul]
        have h1 := hω_B ⟨gl2Diag 1 a, gl2Diag_mem_twoBlockParabolic 1 a⟩
        have h2 := hω_B ⟨gl2Diag a 1, gl2Diag_mem_twoBlockParabolic a 1⟩
        rw [h1, h2, borelIndChar_diag, borelIndChar_diag, map_one, map_one, map_one, map_one,
          Units.val_one, hg] at hconj
        simp only [one_mul, mul_one] at hconj
        have hadd := congrArg (fun φ : GL (Fin 1) F →* ℂˣ ↦ (φ g : ℂ))
          (nuComplexChar_add (F := F) (n := 1) (1 / 2 : ℂ) (1 / 2 : ℂ))
        rw [add_halves] at hadd
        have hinv : (nuComplexChar F 1 (-(1 / 2 : ℂ)) g : ℂ) *
            (nuComplexChar F 1 (1 / 2 : ℂ) g : ℂ) = 1 := by
          rw [← Units.val_mul, nuComplexChar_neg, MonoidHom.inv_apply, inv_mul_cancel,
            Units.val_one]
        change (χ₂.1 g : ℂ) = (nuComplexChar F 1 1 g : ℂ) * (χ₁.1 g : ℂ)
        calc (χ₂.1 g : ℂ)
          _ = ((nuComplexChar F 1 (-(1 / 2 : ℂ)) g : ℂ) *
                (nuComplexChar F 1 (1 / 2 : ℂ) g : ℂ)) * (χ₂.1 g : ℂ) := by
                  rw [hinv, one_mul]
          _ = (nuComplexChar F 1 (1 / 2 : ℂ) g : ℂ) *
                ((nuComplexChar F 1 (-(1 / 2 : ℂ)) g : ℂ) * (χ₂.1 g : ℂ)) := by ring
          _ = (nuComplexChar F 1 (1 / 2 : ℂ) g : ℂ) *
                ((nuComplexChar F 1 (1 / 2 : ℂ) g : ℂ) * (χ₁.1 g : ℂ)) := by
                  rw [hconj, map_one, Units.val_one, mul_one]
          _ = ((nuComplexChar F 1 (1 / 2 : ℂ) g : ℂ) *
                (nuComplexChar F 1 (1 / 2 : ℂ) g : ℂ)) * (χ₁.1 g : ℂ) := by ring
          _ = (nuComplexChar F 1 1 g : ℂ) * (χ₁.1 g : ℂ) := by
            rw [← Units.val_mul, ← MonoidHom.mul_apply, ← hadd]
      right; right; left; refine ⟨hlink, fun f ↦ ⟨fun hfS g ↦ ?_, fun hdet ↦ ?_⟩⟩
      · have hω_det : ∀ x : GL (Fin 2) F, ω x = (detCharGL2 F (nuHalfShift (1 / 2) χ₁) x : ℂ) := by
          have hB_det : ∀ p : twoBlockParabolic F 1 1,
              ω p.1 = (detCharGL2 F (nuHalfShift (1 / 2) χ₁) p.1 : ℂ) := fun p ↦ by
            obtain ⟨a, d, y, hpad⟩ := twoBlockParabolic_eq_diag_mul_unipotent p.2
            have hp_eq : p = ⟨gl2Diag a d, gl2Diag_mem_twoBlockParabolic a d⟩ *
                ⟨gl2Unipotent y, gl2Unipotent_mem_twoBlockParabolic y⟩ := Subtype.ext hpad
            rw [hω_B p, hp_eq, map_mul, borelIndChar_unipotent, mul_one, borelIndChar_diag]
            simp only [Subgroup.coe_mul, detCharGL2_apply, nuHalfShift_val, map_mul, det_gl2Diag,
              det_gl2Unipotent, MonoidHom.mul_apply, Units.val_mul, map_one, mul_one]
            have hχ₂d : (χ₂.1 ((gl1MulEquivUnits F).symm d) : ℂ) =
                (nuComplexChar F 1 1 ((gl1MulEquivUnits F).symm d) : ℂ) *
                  (χ₁.1 ((gl1MulEquivUnits F).symm d) : ℂ) := by
              rw [hlink]; rfl
            have hnu_d :
                (nuComplexChar F 1 (-(1 / 2 : ℂ)) ((gl1MulEquivUnits F).symm d) : ℂ) *
                (nuComplexChar F 1 1 ((gl1MulEquivUnits F).symm d) : ℂ) =
                (nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm d) : ℂ) := by
              rw [← Units.val_mul]
              have hadd := congrArg (fun φ : GL (Fin 1) F →* ℂˣ ↦
                (φ ((gl1MulEquivUnits F).symm d) : ℂ))
                (nuComplexChar_add (F := F) (n := 1) (-(1 / 2 : ℂ)) 1)
              rw [show -(1 / 2 : ℂ) + 1 = 1 / 2 by ring] at hadd; exact hadd.symm
            rw [hχ₂d]; linear_combination
              (nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm a) : ℂ) *
              (χ₁.1 ((gl1MulEquivUnits F).symm a) : ℂ) *
              (χ₁.1 ((gl1MulEquivUnits F).symm d) : ℂ) * hnu_d
          have hω_w : ω gl2Weyl = (detCharGL2 F (nuHalfShift (1 / 2) χ₁) gl2Weyl : ℂ) := by
            have hrel := gl2Weyl_mul_unipotent_mul_weyl (1 : Fˣ)
            have h1 := congrArg ω hrel
            simp only [hω_mul, Units.val_one, inv_one] at h1
            have hu1 : ω (gl2Unipotent (1 : F)) = 1 := by
              rw [hω_B ⟨gl2Unipotent 1, gl2Unipotent_mem_twoBlockParabolic 1⟩,
                borelIndChar_unipotent, Units.val_one]
            have hu_neg : ω (gl2Unipotent (-1 : F)) = 1 := by
              rw [hω_B ⟨gl2Unipotent (-1), gl2Unipotent_mem_twoBlockParabolic (-1)⟩,
                borelIndChar_unipotent, Units.val_one]
            rw [hu1, hu_neg, mul_one, mul_one] at h1
            have hw_ne : ω gl2Weyl ≠ 0 :=
              fun h0 ↦ by rw [h0, mul_zero] at hω_w_sq; exact zero_ne_one hω_w_sq
            have hdiag : ω (gl2Diag (-1 : Fˣ) 1) =
                (detCharGL2 F (nuHalfShift (1 / 2) χ₁) gl2Weyl : ℂ) := by
              rw [hB_det ⟨gl2Diag (-1) 1, gl2Diag_mem_twoBlockParabolic (-1) 1⟩]
              simp [detCharGL2_apply]
            have hcancel : ω gl2Weyl = ω (gl2Diag (-1 : Fˣ) 1) :=
              mul_right_cancel₀ hw_ne (by simpa using h1)
            rw [hcancel, hdiag]
          intro x
          rcases gl2_bruhat_decomp x with hxB | ⟨p, hp, y, rfl⟩
          · exact hB_det ⟨x, hxB⟩
          · rw [hω_mul, hω_mul, hB_det ⟨p, hp⟩, hω_w,
              hB_det ⟨gl2Unipotent y, gl2Unipotent_mem_twoBlockParabolic y⟩,
              ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
        have hf_eq := hS_span f hfS
        rw [hf_eq]
        change (evOne χ₁ χ₂ f • f₁.1 g) = (detCharGL2 F (nuHalfShift (1 / 2) χ₁) g : ℂ) •
          (evOne χ₁ χ₂ f • f₁.1 1)
        have hfg : f₁.1 g = ω g • f₁.1 1 := by
          have := congrArg (fun v : principalSeriesGL2Carrier (F := F) χ₁ χ₂ ↦ v.1 1) (hact g)
          simpa using this
        rw [hfg, hω_det g, smul_comm]
      · have hdiff : f - evOne χ₁ χ₂ f • f₁ = 0 := by
          have h0 : evOne χ₁ χ₂ (f - evOne χ₁ χ₂ f • f₁) = 0 := by
            rw [map_sub, map_smul, hf₁_one, smul_eq_mul, mul_one, sub_self]
          refine (bruhatRestrict_eq_zero_iff_of_evOne_eq_zero h0).mp (funext fun x ↦ ?_)
          have h1 : f.1 (gl2Weyl * gl2Unipotent x) =
              (detCharGL2 F (nuHalfShift (1 / 2) χ₁) (gl2Weyl * gl2Unipotent x) : ℂ) • f.1 1 :=
            hdet _
          -- Also f₁ satisfies the same formula since f₁ ∈ S
          have h2 : f₁.1 (gl2Weyl * gl2Unipotent x) =
              (detCharGL2 F (nuHalfShift (1 / 2) χ₁) (gl2Weyl * gl2Unipotent x) : ℂ) • f₁.1 1 := by
            have hω_w : ω gl2Weyl = (detCharGL2 F (nuHalfShift (1 / 2) χ₁) gl2Weyl : ℂ) := by
              have hrel := gl2Weyl_mul_unipotent_mul_weyl (1 : Fˣ)
              have h' := congrArg ω hrel
              simp only [hω_mul, Units.val_one, inv_one] at h'
              have hu1 : ω (gl2Unipotent (1 : F)) = 1 := by
                rw [hω_B ⟨gl2Unipotent 1, gl2Unipotent_mem_twoBlockParabolic 1⟩,
                  borelIndChar_unipotent, Units.val_one]
              have hu_neg : ω (gl2Unipotent (-1 : F)) = 1 := by
                rw [hω_B ⟨gl2Unipotent (-1), gl2Unipotent_mem_twoBlockParabolic (-1)⟩,
                  borelIndChar_unipotent, Units.val_one]
              rw [hu1, hu_neg, mul_one, mul_one] at h'
              have hw_ne : ω gl2Weyl ≠ 0 :=
                fun h0 ↦ by rw [h0, mul_zero] at hω_w_sq; exact zero_ne_one hω_w_sq
              have hcancel : ω gl2Weyl = ω (gl2Diag (-1 : Fˣ) 1) :=
                mul_right_cancel₀ hw_ne (by simpa using h')
              rw [hcancel,
                hω_B ⟨gl2Diag (-1) 1, gl2Diag_mem_twoBlockParabolic (-1) 1⟩, borelIndChar_diag]
              simp [detCharGL2_apply, nuComplexChar_gl1_neg_unit]
            have hfg : f₁.1 (gl2Weyl * gl2Unipotent x) = ω (gl2Weyl * gl2Unipotent x) • f₁.1 1 := by
              have := congrArg (fun v : principalSeriesGL2Carrier (F :=
                F) χ₁ χ₂ ↦ v.1 1) (hact (gl2Weyl * gl2Unipotent x))
              simpa using this
            rw [hfg, hω_mul, hω_w, hω_B ⟨gl2Unipotent x, gl2Unipotent_mem_twoBlockParabolic x⟩,
              borelIndChar_unipotent, Units.val_one, mul_one]
            simp [detCharGL2_apply]
          change TensorProduct.lid ℂ ℂ (f.1 (gl2Weyl * gl2Unipotent x) -
            evOne χ₁ χ₂ f • f₁.1 (gl2Weyl * gl2Unipotent x)) = 0
          rw [h1, h2, map_sub, map_smul, map_smul, map_smul, show TensorProduct.lid ℂ ℂ (f₁.1 1) =
            1 from hf₁_one]
          simp [evOne_apply]; ring
        rw [sub_eq_zero.mp hdiff]; exact S.toSubmodule.smul_mem _ hf₁S
  · -- Case 2: U = zeroIntegralLocalSchwartz F (haarMeasure F)
    obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
    have hϖ_not : (ϖ⁻¹ : F) ∉ valBall F 0 := fun hmem ↦ by
      have hle := mem_valBall_iff_normalizedAbsoluteValue_le.mp hmem
      have hval : (normalizedValuation F ϖ).toAdd = 1 := by
        rw [TauCeti.isUniformizer_def] at hϖ; rw [hϖ]; rfl
      have hq : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by
        exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
      rw [map_inv₀, normalizedAbsoluteValue_coe, hval, _root_.zpow_neg_one, inv_inv, neg_zero,
        zpow_zero] at hle
      exact not_lt_of_ge hle hq
    let φB0 : schwartzSpace F := ⟨(valBall F 0).indicator (fun _ ↦ (1 : ℂ)),
      schwartz_indicator_isCompact_isOpen (isCompact_valBall 0)
        (isOpen_valBall 0) 1⟩
    let φB1 : schwartzSpace F := ⟨((ϖ⁻¹ : F) +ᵥ valBall F 0).indicator (fun _ ↦ (1 : ℂ)),
      schwartz_indicator_isCompact_isOpen ((isCompact_valBall 0).vadd _)
        ((isOpen_valBall 0).vadd _) 1⟩
    let φ₀ : schwartzSpace F := φB0 - φB1
    have hφ₀_int : ∫ x : F, φ₀.1 x ∂(haarMeasure F) = 0 := by
      have h1 : Integrable φB0.1 (haarMeasure F) := schwartz_integrable φB0.2
      have h2 : Integrable φB1.1 (haarMeasure F) := schwartz_integrable φB1.2
      change ∫ x : F, (φB0.1 x - φB1.1 x) ∂(haarMeasure F) = 0
      rw [integral_sub h1 h2, integral_indicator_const _ (isOpen_valBall 0).measurableSet,
        integral_indicator_const _ ((isOpen_valBall 0).vadd _).measurableSet]
      simp [Measure.real, measure_vadd]
    have hφ₀_U : φ₀.1 ∈ U := (hzero φ₀.1).mpr ⟨φ₀.2, hφ₀_int⟩
    obtain ⟨g₀, hg₀S, hg₀_ev, hg₀_res⟩ := hφ₀_U
    have hg₀_eq : g₀ = bruhatExtend χ₁ χ₂ φ₀ := by
      rw [← bruhatExtend_bruhatRestrict hg₀_ev]; congr 1; exact Subtype.ext hg₀_res
    let h₀ : principalSeriesGL2Carrier (F := F) χ₁ χ₂ := principalSeriesGL2 F χ₁ χ₂ gl2Weyl g₀
    have hh₀S : h₀ ∈ S := S.apply_mem_toSubmodule gl2Weyl hg₀S
    have hh₀_ev : evOne χ₁ χ₂ h₀ = 1 := by
      change TensorProduct.lid ℂ ℂ (g₀.1 (1 * gl2Weyl)) = 1
      rw [one_mul, show gl2Weyl = gl2Weyl * gl2Unipotent (0 : F) by simp,
        show TensorProduct.lid ℂ ℂ (g₀.1 (gl2Weyl * gl2Unipotent 0)) =
          φ₀.1 0 from congrFun hg₀_res 0]
      have h0not : (0 : F) ∉ (ϖ⁻¹ : F) +ᵥ valBall F 0 := fun ⟨d, hd, h0d⟩ ↦ by
        change (ϖ⁻¹ : F) + d = 0 at h0d
        exact hϖ_not ((show (ϖ⁻¹ : F) = -d by linear_combination h0d) ▸ neg_mem_valBall hd)
      have h1 : φB0.1 0 = 1 :=
        Set.indicator_of_mem (zero_mem_valBall 0) (fun _ ↦ (1 : ℂ))
      have h2 : φB1.1 0 = 0 := Set.indicator_of_notMem h0not (fun _ ↦ (1 : ℂ))
      change φB0.1 0 - φB1.1 0 = 1; rw [h1, h2, sub_zero]
    let f₁ : principalSeriesGL2Carrier (F := F) χ₁ χ₂ := bruhatExtend χ₁ χ₂ φB0
    let L : principalSeriesGL2Carrier (F := F) χ₁ χ₂ → ℂ := fun v ↦
      ∫ x : F, bruhatRestrict (v - evOne χ₁ χ₂ v • h₀) x ∂(haarMeasure F)
    have hL_ker : ∀ v : principalSeriesGL2Carrier (F := F) χ₁ χ₂, v ∈ S ↔ L v = 0 := fun v ↦ by
      have hv_ev : evOne χ₁ χ₂ (v - evOne χ₁ χ₂ v • h₀) = 0 := by
        rw [map_sub, map_smul, hh₀_ev, smul_eq_mul, mul_one, sub_self]
      constructor
      · intro hvS
        have hmemU : bruhatRestrict (v - evOne χ₁ χ₂ v • h₀) ∈ U :=
          ⟨_, S.toSubmodule.sub_mem hvS (S.toSubmodule.smul_mem _ hh₀S), hv_ev, rfl⟩
        exact ((hzero _).mp hmemU).2
      · intro hLv0
        have hmemU : bruhatRestrict (v - evOne χ₁ χ₂ v • h₀) ∈ U :=
          (hzero _).mpr ⟨bruhatRestrict_mem_localSchwartz_of_evOne_eq_zero hv_ev, hLv0⟩
        obtain ⟨u, huS, hu_ev, hu_res⟩ := hmemU
        have hueq : u = v - evOne χ₁ χ₂ v • h₀ :=
          sub_eq_zero.mp ((bruhatRestrict_eq_zero_iff_of_evOne_eq_zero
            (by rw [map_sub, hu_ev, hv_ev, sub_self])).mp (by
              rw [sub_eq_add_neg, bruhatRestrict_add,
                show -(v - evOne χ₁ χ₂ v • h₀) = (-1 : ℂ) • (v - evOne χ₁ χ₂ v • h₀) by simp,
                bruhatRestrict_smul, hu_res]; funext x; simp))
        have hv_eq : v = u + evOne χ₁ χ₂ v • h₀ := by rw [hueq, sub_add_cancel]
        rw [hv_eq]; exact S.toSubmodule.add_mem huS (S.toSubmodule.smul_mem _ hh₀S)
    have hL_add : ∀ v₁ v₂, L (v₁ + v₂) = L v₁ + L v₂ := fun v₁ v₂ ↦ by
      have hev₁ : evOne χ₁ χ₂ (v₁ - evOne χ₁ χ₂ v₁ • h₀) = 0 := by simp [hh₀_ev]
      have hev₂ : evOne χ₁ χ₂ (v₂ - evOne χ₁ χ₂ v₂ • h₀) = 0 := by simp [hh₀_ev]
      have hsplit : v₁ + v₂ - evOne χ₁ χ₂ (v₁ + v₂) • h₀ =
          (v₁ - evOne χ₁ χ₂ v₁ • h₀) + (v₂ - evOne χ₁ χ₂ v₂ • h₀) := by
        rw [map_add, add_smul]; abel
      simp only [L, hsplit, bruhatRestrict_add]
      exact integral_add
        (schwartz_integrable (bruhatRestrict_mem_localSchwartz_of_evOne_eq_zero hev₁))
        (schwartz_integrable (bruhatRestrict_mem_localSchwartz_of_evOne_eq_zero hev₂))
    have hL_smul : ∀ (c : ℂ) v, L (c • v) = c * L v := fun c v ↦ by
      have hsplit : c • v - evOne χ₁ χ₂ (c • v) • h₀ = c • (v - evOne χ₁ χ₂ v • h₀) := by
        rw [map_smul, smul_sub, smul_smul]; rfl
      simp only [L, hsplit, bruhatRestrict_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    have hL_f₁ : L f₁ = 1 := by
      simp only [L, f₁, evOne_bruhatExtend, zero_smul, sub_zero, bruhatRestrict_bruhatExtend, φB0]
      rw [integral_indicator_const _ (isOpen_valBall 0).measurableSet]
      simp [Measure.real, valBall_zero, haarMeasure_integer]
    let lam : GL (Fin 2) F → ℂ := fun g ↦ L (principalSeriesGL2 F χ₁ χ₂ g f₁)
    have hL_act : ∀ (g : GL (Fin 2) F) (v : principalSeriesGL2Carrier (F := F) χ₁ χ₂),
        L (principalSeriesGL2 F χ₁ χ₂ g v) = lam g * L v := fun g v ↦ by
      have hker : v - L v • f₁ ∈ S := (hL_ker _).mpr (by
        rw [sub_eq_add_neg, hL_add, show -(L v • f₁) = (-L v) • f₁ by simp, hL_smul, hL_f₁]; ring)
      have hgker : L (principalSeriesGL2 F χ₁ χ₂ g (v - L v • f₁)) = 0 :=
        (hL_ker _).mp (S.apply_mem_toSubmodule g hker)
      rw [map_sub, map_smul, sub_eq_add_neg, hL_add,
        show -(L v • principalSeriesGL2 F χ₁ χ₂ g f₁) =
          (-L v) • principalSeriesGL2 F χ₁ χ₂ g f₁ by simp,
        hL_smul] at hgker
      linear_combination hgker
    have hlam_mul : ∀ g₁ g₂, lam (g₁ * g₂) = lam g₁ * lam g₂ := fun g₁ g₂ ↦ by
      change L (principalSeriesGL2 F χ₁ χ₂ (g₁ * g₂) f₁) = _
      rw [map_mul]; exact hL_act g₁ (principalSeriesGL2 F χ₁ χ₂ g₂ f₁)
    have hlam_w_sq : lam gl2Weyl * lam gl2Weyl = 1 := by
      rw [← hlam_mul, gl2Weyl_mul_self]; simpa [lam] using hL_f₁
    have hdual : χ₁.1 = nuComplexChar F 1 1 * χ₂.1 := by
      ext g
      let a : Fˣ := gl1MulEquivUnits F g
      have hg : (gl1MulEquivUnits F).symm a = g :=
        (gl1MulEquivUnits F).symm_apply_apply g
      have hconj : lam (gl2Diag 1 a) = lam (gl2Diag a 1) := by
        rw [← gl2Weyl_mul_gl2Diag_mul_gl2Weyl a 1, hlam_mul, hlam_mul]
        calc lam gl2Weyl * lam (gl2Diag a 1) * lam gl2Weyl
          _ = (lam gl2Weyl * lam gl2Weyl) * lam (gl2Diag a 1) := by ring
          _ = lam (gl2Diag a 1) := by rw [hlam_w_sq, one_mul]
      have hlam_diag : ∀ b d : Fˣ, lam (gl2Diag b d) =
          (borelIndChar χ₁ χ₂ ⟨gl2Diag d b, gl2Diag_mem_twoBlockParabolic d b⟩ : ℂ) *
            (((TauCeti.normalizedAbsoluteValue F ((b⁻¹ * d : Fˣ) : F) : ℝ)⁻¹ : ℝ) : ℂ) :=
              fun b d ↦ by
        have hev : evOne χ₁ χ₂ (principalSeriesGL2 F χ₁ χ₂ (gl2Diag b d) f₁) = 0 := by
          change TensorProduct.lid ℂ ℂ (f₁.1 (1 * gl2Diag b d)) = 0
          rw [one_mul, ← mul_one (gl2Diag b d),
            principalSeriesGL2_parabolic_left χ₁ χ₂ f₁ ⟨gl2Diag b d,
              gl2Diag_mem_twoBlockParabolic b d⟩ 1,
            show TensorProduct.lid ℂ ℂ (f₁.1 1) = 0 from evOne_bruhatExtend _ _ _, mul_zero]
        simp only [lam, L, hev, zero_smul, sub_zero]
        have hres : bruhatRestrict (principalSeriesGL2 F χ₁ χ₂ (gl2Diag b d) f₁) =
            fun x ↦ (borelIndChar χ₁ χ₂ ⟨gl2Diag d b, gl2Diag_mem_twoBlockParabolic d b⟩ : ℂ) *
              (valBall F 0).indicator (fun _ ↦ (1 : ℂ)) (((b⁻¹ * d : Fˣ) : F) * x) :=
                funext fun x ↦ by
          rw [bruhatRestrict_diag, show bruhatRestrict f₁ _ = φB0.1 _ from
            congrFun (bruhatRestrict_bruhatExtend χ₁ χ₂ φB0) _]
          simp [φB0, mul_assoc]
        rw [hres, integral_const_mul, integral_indicator_ball_dilate]
      rw [hlam_diag 1 a, hlam_diag a 1, borelIndChar_diag, borelIndChar_diag] at hconj
      simp only [inv_one, one_mul, mul_one, map_one, Units.val_one, hg] at hconj
      rw [Units.val_inv_eq_inv_val, map_inv₀, NNRat.cast_inv, inv_inv] at hconj
      have hnu1 : (nuComplexChar F 1 1 g : ℂ) =
          ((TauCeti.normalizedAbsoluteValue F (a : F) : ℝ) : ℂ) := by
        rw [← hg, show (1 : ℂ) = ((1 : ℝ) : ℂ) from by norm_num, coe_nuComplexChar_ofReal,
          Real.rpow_one, nuChar_gl1_symm]
      have hnu_pos : (nuComplexChar F 1 (1 / 2 : ℂ) g : ℂ) *
          (((TauCeti.normalizedAbsoluteValue F (a : F) : ℝ)⁻¹ : ℝ) : ℂ) =
          (nuComplexChar F 1 (-(1 / 2 : ℂ)) g : ℂ) := by
        have h1 : (((TauCeti.normalizedAbsoluteValue F (a : F) : ℝ)⁻¹ : ℝ) : ℂ) =
            (nuComplexChar F 1 (-1 : ℂ) g : ℂ) := by rw [← hg, nuComplexChar_gl1_neg_one]
        rw [h1, ← Units.val_mul]
        have hadd := congrArg (fun φ : GL (Fin 1) F →* ℂˣ ↦ (φ g : ℂ))
          (nuComplexChar_add (F := F) (n := 1) (1 / 2 : ℂ) (-1 : ℂ))
        rw [show (1 / 2 : ℂ) + (-1 : ℂ) = -(1 / 2 : ℂ) by ring] at hadd; exact hadd.symm
      have hnu_neg : (nuComplexChar F 1 (-(1 / 2 : ℂ)) g : ℂ) *
          ((TauCeti.normalizedAbsoluteValue F (a : F) : ℝ) : ℂ) =
          (nuComplexChar F 1 (1 / 2 : ℂ) g : ℂ) := by
        rw [← hnu1, ← Units.val_mul]
        have hadd := congrArg (fun φ : GL (Fin 1) F →* ℂˣ ↦ (φ g : ℂ))
          (nuComplexChar_add (F := F) (n := 1) (-(1 / 2 : ℂ)) (1 : ℂ))
        rw [show -(1 / 2 : ℂ) + 1 = 1 / 2 by ring] at hadd; exact hadd.symm
      have hsimp : (nuComplexChar F 1 (-(1 / 2 : ℂ)) g : ℂ) * (χ₁.1 g : ℂ) =
          (nuComplexChar F 1 (1 / 2 : ℂ) g : ℂ) * (χ₂.1 g : ℂ) := by
        linear_combination hconj - (χ₁.1 g : ℂ) * hnu_pos + (χ₂.1 g : ℂ) * hnu_neg
      have hinv : (nuComplexChar F 1 (1 / 2 : ℂ) g : ℂ) *
          (nuComplexChar F 1 (-(1 / 2 : ℂ)) g : ℂ) = 1 := by
        rw [← Units.val_mul, nuComplexChar_neg, MonoidHom.inv_apply, mul_inv_cancel,
          Units.val_one]
      have hadd := congrArg (fun φ : GL (Fin 1) F →* ℂˣ ↦ (φ g : ℂ))
        (nuComplexChar_add (F := F) (n := 1) (1 / 2 : ℂ) (1 / 2 : ℂ))
      rw [add_halves] at hadd
      change (χ₁.1 g : ℂ) = (nuComplexChar F 1 1 g : ℂ) * (χ₂.1 g : ℂ)
      calc (χ₁.1 g : ℂ)
        _ = (nuComplexChar F 1 (1 / 2 : ℂ) g : ℂ) *
              ((nuComplexChar F 1 (-(1 / 2 : ℂ)) g : ℂ) * (χ₁.1 g : ℂ)) := by
            rw [← mul_assoc, hinv, one_mul]
        _ = ((nuComplexChar F 1 (1 / 2 : ℂ) g : ℂ) *
              (nuComplexChar F 1 (1 / 2 : ℂ) g : ℂ)) * (χ₂.1 g : ℂ) := by rw [hsimp]; ring
        _ = (nuComplexChar F 1 1 g : ℂ) * (χ₂.1 g : ℂ) := by
            rw [← Units.val_mul, ← MonoidHom.mul_apply, ← hadd]
    right; right; right; refine ⟨hdual, fun f hf0 ↦ ?_⟩
    rw [hL_ker f]; simp [L, hf0]
  · -- Case 3: U = schwartzSpace F (ker(evOne) ≤ S) ⇒ S = ⊤
    right; left
    refine Subrepresentation.toSubmodule_injective (Submodule.eq_top_iff'.mpr fun v ↦ ?_)
    have hker_sub : ∀ f : principalSeriesGL2Carrier (F := F) χ₁ χ₂, evOne χ₁ χ₂ f = 0 → f ∈ S :=
      fun f hf0 ↦ by
      obtain ⟨u, huS, hu0, hu_res⟩ := htop _ (bruhatRestrict_mem_localSchwartz_of_evOne_eq_zero hf0)
      have hueq : u = f := sub_eq_zero.mp ((bruhatRestrict_eq_zero_iff_of_evOne_eq_zero
        (by rw [map_sub, hu0, hf0, sub_self])).mp (by
          rw [sub_eq_add_neg, bruhatRestrict_add, show -f = (-1 : ℂ) • f by simp,
            bruhatRestrict_smul, hu_res]; funext x; simp))
      exact hueq ▸ huS
    let φB0 : schwartzSpace F := ⟨(valBall F 0).indicator (fun _ ↦ (1 : ℂ)),
      schwartz_indicator_isCompact_isOpen (isCompact_valBall 0)
        (isOpen_valBall 0) 1⟩
    let f₀ : principalSeriesGL2Carrier (F := F) χ₁ χ₂ :=
      principalSeriesGL2 F χ₁ χ₂ gl2Weyl (bruhatExtend χ₁ χ₂ φB0)
    have hf₀S : f₀ ∈ S := S.apply_mem_toSubmodule _ (hker_sub _ (evOne_bruhatExtend _ _ _))
    have hf₀_ev : evOne χ₁ χ₂ f₀ = 1 := by
      have h1 : evOne χ₁ χ₂ f₀ = bruhatRestrict (bruhatExtend χ₁ χ₂ φB0) 0 := by
        simp [evOne_apply, bruhatRestrict_apply, f₀]
      rw [h1, bruhatRestrict_bruhatExtend]; simp [φB0]
    have hdiff_ev : evOne χ₁ χ₂ (v - evOne χ₁ χ₂ v • f₀) = 0 := by simp [hf₀_ev]
    have hmem := S.toSubmodule.add_mem (hker_sub _ hdiff_ev)
      (S.toSubmodule.smul_mem (evOne χ₁ χ₂ v) hf₀S)
    simpa [sub_add_cancel] using hmem

/-- **Irreducibility of unlinked $\mathrm{GL}_2(F)$ principal series:** whenever
$\chi_1 \neq \nu\chi_2$ and $\chi_2 \neq \nu\chi_1$, `principalSeriesGL2 F χ₁ χ₂` is irreducible. -/
theorem isIrreducible_principalSeriesGL2_of_unlinked {χ₁ χ₂ : SmoothGL1Char F}
    (h₁ : χ₁.1 ≠ nuComplexChar F 1 1 * χ₂.1)
    (h₂ : χ₂.1 ≠ nuComplexChar F 1 1 * χ₁.1) :
    (principalSeriesGL2 F χ₁ χ₂).IsIrreducible := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have hnt : Nontrivial (Subrepresentation (principalSeriesGL2 F χ₁ χ₂)) := by
    refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
    obtain ⟨f, hf1⟩ := evOne_surjective χ₁ χ₂ 1
    have h0 : f = 0 := (Submodule.mem_bot ℂ).mp
      (show f ∈ (⊥ : Subrepresentation (principalSeriesGL2 F χ₁ χ₂)).toSubmodule by
        rw [congrArg Subrepresentation.toSubmodule h]; trivial)
    rw [h0, map_zero] at hf1; exact zero_ne_one hf1
  refine ⟨fun S ↦ ?_⟩
  rcases subrep_principalSeriesGL2_trichotomy S with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd h h₂
  · exact absurd h h₁

private lemma exists_ker_radius_gl1 (χ : SmoothGL1Char F) :
    ∃ r : ℤ, 1 ≤ r ∧ ∀ u : Fˣ, (u : F) - 1 ∈ valBall F r →
      χ.1 ((gl1MulEquivUnits F).symm u) = 1 := by
  have hgl1 : Continuous (fun x : Fˣ ↦ (gl1MulEquivUnits F).symm x) :=
    Units.continuous_iff.mpr ⟨continuous_pi fun _ ↦ continuous_pi fun _ ↦ Units.continuous_val,
      continuous_pi fun _ ↦ continuous_pi fun _ ↦ Units.continuous_val.comp continuous_inv⟩
  have hnhds : {x : Fˣ | (gl1MulEquivUnits F).symm x ∈ χ.1.ker} ∈ 𝓝 (1 : Fˣ) :=
    (χ.2.preimage hgl1).mem_nhds (by simp)
  rw [Units.isEmbedding_val₀.nhds_eq_comap, Filter.mem_comap] at hnhds
  obtain ⟨V, hV, hVsub⟩ := hnhds
  obtain ⟨r₀, hr₀⟩ := exists_valBall_subset_of_mem_nhds_zero
    (((continuous_const (y := (1 : F))).add continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using hV))
  refine ⟨max 1 r₀, le_max_left _ _, fun u hu ↦ hVsub ?_⟩
  simpa using hr₀ (valBall_antitone (le_max_right 1 r₀) hu)

private lemma normalizedAbsoluteValue_eq_of_mem_sdiff_valBall {k : ℤ} {x : F}
    (hx : x ∈ valBall F k \ valBall F (k + 1)) :
    TauCeti.normalizedAbsoluteValue F x = (Nat.card 𝓀[F] : ℚ≥0) ^ (-k) := by
  have hx0 : x ≠ 0 := fun h0 ↦ hx.2 (h0 ▸ zero_mem_valBall _)
  have hq : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by
    exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
  let u : Fˣ := Units.mk0 x hx0
  have hle : TauCeti.normalizedAbsoluteValue F (u : F) ≤ (Nat.card 𝓀[F] : ℚ≥0) ^ (-k) :=
    mem_valBall_iff_normalizedAbsoluteValue_le.mp hx.1
  have hgt : (Nat.card 𝓀[F] : ℚ≥0) ^ (-(k + 1)) < TauCeti.normalizedAbsoluteValue F (u : F) :=
    lt_of_not_ge (mt mem_valBall_iff_normalizedAbsoluteValue_le.mpr hx.2)
  change TauCeti.normalizedAbsoluteValue F (u : F) = _
  rw [normalizedAbsoluteValue_coe] at hle hgt ⊢
  rw [zpow_le_zpow_iff_right₀ hq] at hle
  rw [zpow_lt_zpow_iff_right₀ hq] at hgt
  congr 1; omega

/-- **Stabilized Jacquet Whittaker functional** on `principalSeriesGL2 F χ₁ χ₂` for any smooth
unitary additive character $\psi$: the truncated integral over `valBall F (-n)` stabilizes
for all sufficiently large $n \in \mathbb{N}$. -/
theorem exists_jacquetWhittaker [MeasurableSpace F] [BorelSpace F]
    (χ₁ χ₂ : SmoothGL1Char F) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryChar ψ) :
    ∃ W : WhittakerSpace ψ (principalSeriesGL2 F χ₁ χ₂),
      ∀ (φ : schwartzSpace F), W (bruhatExtend χ₁ χ₂ φ) =
        ∫ x : F, φ.1 x * ψ (-x) ∂(haarMeasure F) := by
  obtain ⟨c, hc_triv, x₀, hx₀_ball, hx₀_ne⟩ := exists_conductor hψ
  have hψ_cont : Continuous ψ := (isSmoothUnitaryChar_def ψ).mp hψ |>.1
  obtain ⟨r₁, hr₁, hker₁⟩ := exists_ker_radius_gl1 χ₁
  obtain ⟨r₂, hr₂, hker₂⟩ := exists_ker_radius_gl1 χ₂
  let r : ℤ := max r₁ r₂
  have hr1 : 1 ≤ r := le_trans hr₁ (le_max_left _ _)
  let J : ℕ → principalSeriesGL2Carrier (F := F) χ₁ χ₂ → ℂ := fun n f ↦
    ∫ x in valBall F (-(n : ℤ)), bruhatRestrict f x * ψ (-x) ∂(haarMeasure F)
  have hstab : ∀ f : principalSeriesGL2Carrier (F := F) χ₁ χ₂, ∃ N : ℕ, ∀ n ≥ N, J n f = J N f := by
    intro f
    obtain ⟨N₀, hN₀⟩ := bruhatRestrict_asymptotic f
    let N : ℕ := (max N₀ (r - c)).toNat
    have hstep : ∀ n : ℕ, N ≤ n → J (n + 1) f = J n f := fun n hn ↦ by
      set k : ℤ := -((n + 1 : ℕ) : ℤ)
      have hk1 : k + 1 = -(n : ℤ) := by omega
      set S : Set F := valBall F k \ valBall F (k + 1)
      have hdisj : Disjoint (valBall F (-(n : ℤ))) S := by
        rw [← hk1]; exact disjoint_sdiff_self_right
      have hunion : valBall F k = valBall F (-(n : ℤ)) ∪ S := by
        rw [← hk1, Set.union_sdiff_cancel (valBall_antitone (by omega))]
      have hint_ball : ∀ m : ℤ, IntegrableOn (fun x : F ↦ bruhatRestrict f x * ψ (-x))
          (valBall F m) (haarMeasure F) := fun m ↦
        (((bruhatRestrict_isLocallyConstant f).continuous.mul
          (hψ_cont.comp continuous_neg)).continuousOn).integrableOn_compact
            (isCompact_valBall m)
      have hms_sph : MeasurableSet S :=
        (isOpen_valBall k).measurableSet.diff (isOpen_valBall (k + 1)).measurableSet
      have hint_sph : IntegrableOn (fun x : F ↦ bruhatRestrict f x * ψ (-x))
          S (haarMeasure F) :=
        (hint_ball k).mono_set Set.sdiff_subset
      have hadd : J (n + 1) f = J n f +
          ∫ x in S, bruhatRestrict f x * ψ (-x) ∂(haarMeasure F) := by
        change ∫ x in valBall F k, bruhatRestrict f x * ψ (-x) ∂(haarMeasure F) = _
        rw [hunion]
        exact setIntegral_union hdisj hms_sph (hint_ball _) hint_sph
      rw [hadd]
      have hx₀_mem : x₀ ∈ valBall F (r + k) :=
        valBall_antitone (by omega) hx₀_ball
      have hS_inv : ∀ x : F, x ∈ S ↔ x + x₀ ∈ S := fun x ↦ by
        have hx₀_big : x₀ ∈ valBall F k := valBall_antitone (by omega) hx₀_mem
        have hx₀_mid : x₀ ∈ valBall F (k + 1) := valBall_antitone (by omega) hx₀_mem
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨add_mem_valBall h1 hx₀_big, fun h3 ↦
          h2 ((show x = (x + x₀) - x₀ by ring) ▸ sub_mem_valBall h3 hx₀_mid)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨(show x = (x + x₀) - x₀ by ring) ▸ sub_mem_valBall h1 hx₀_big,
            fun h3 ↦ h2 (add_mem_valBall h3 hx₀_mid)⟩⟩
      have hfn_inv : ∀ x ∈ S, bruhatRestrict f (x + x₀) = bruhatRestrict f x := fun x hx ↦ by
        have hx0 : x ≠ 0 := fun h0 ↦ hx.2 (h0 ▸ zero_mem_valBall _)
        have hx' : x + x₀ ∈ S := (hS_inv x).mp hx
        have hx'0 : x + x₀ ≠ 0 := fun h0 ↦ hx'.2 (h0 ▸ zero_mem_valBall _)
        have hout : ∀ y ∈ S, y ∉ valBall F (-N₀) := fun y hy hmem ↦ by
          have hle := mem_valBall_iff_normalizedAbsoluteValue_le.mp hmem
          rw [normalizedAbsoluteValue_eq_of_mem_sdiff_valBall hy] at hle
          have hq : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by
            exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
          exact not_lt_of_ge hle (zpow_lt_zpow_right₀ hq (by omega))
        change bruhatRestrict f (Units.mk0 (x + x₀) hx'0 : F) =
          bruhatRestrict f (Units.mk0 x hx0 : F)
        rw [hN₀ (Units.mk0 (x + x₀) hx'0) (hout _ hx'), hN₀ (Units.mk0 x hx0) (hout _ hx)]
        have hnorm_eq : TauCeti.normalizedAbsoluteValue F (x + x₀) =
            TauCeti.normalizedAbsoluteValue F x := by
          rw [normalizedAbsoluteValue_eq_of_mem_sdiff_valBall hx',
            normalizedAbsoluteValue_eq_of_mem_sdiff_valBall hx]
        let u : Fˣ := Units.mk0 (x + x₀) hx'0 * (Units.mk0 x hx0)⁻¹
        have hu_sub : (u : F) - 1 ∈ valBall F r := by
          have heq : (u : F) - 1 = x₀ * x⁻¹ := by simp [u]; field_simp [hx0]; ring
          rw [heq, mem_valBall_iff_normalizedAbsoluteValue_le, map_mul, map_inv₀,
            normalizedAbsoluteValue_eq_of_mem_sdiff_valBall hx, ← _root_.zpow_neg, neg_neg]
          have hq : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by
            exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
          have hprod := mul_le_mul_of_nonneg_right
            (mem_valBall_iff_normalizedAbsoluteValue_le.mp hx₀_mem)
            (zero_le (a := (Nat.card 𝓀[F] : ℚ≥0) ^ k))
          rw [← zpow_add₀ (zero_lt_one.trans hq).ne',
            show -(r + k) + k = -r by ring] at hprod
          exact hprod
        have h1eq : χ₁.1 ((gl1MulEquivUnits F).symm (Units.mk0 (x + x₀) hx'0)) =
            χ₁.1 ((gl1MulEquivUnits F).symm (Units.mk0 x hx0)) := by
          have := hker₁ u (valBall_antitone (le_max_left _ _) hu_sub)
          simp only [u, map_mul, map_inv, mul_inv_eq_one] at this; exact this
        have h2eq : χ₂.1 ((gl1MulEquivUnits F).symm (Units.mk0 (x + x₀) hx'0)) =
            χ₂.1 ((gl1MulEquivUnits F).symm (Units.mk0 x hx0)) := by
          have := hker₂ u (valBall_antitone (le_max_right _ _) hu_sub)
          simp only [u, map_mul, map_inv, mul_inv_eq_one] at this; exact this
        simp only [Units.val_mk0, hnorm_eq, h1eq, h2eq]
      have hsph_zero : ∫ x in S, bruhatRestrict f x * ψ (-x) ∂(haarMeasure F) = 0 := by
        have hshift : ∫ x in S, bruhatRestrict f x * ψ (-x) ∂(haarMeasure F) =
            ψ (-x₀) * ∫ x in S, bruhatRestrict f x * ψ (-x) ∂(haarMeasure F) := by
          have heq : (fun x : F ↦ S.indicator (fun y ↦ bruhatRestrict f y * ψ (-y)) (x + x₀)) =
              fun x ↦ ψ (-x₀) * S.indicator (fun y ↦ bruhatRestrict f y * ψ (-y)) x :=
                funext fun x ↦ by
            by_cases hx : x ∈ S
            · rw [Set.indicator_of_mem ((hS_inv x).mp hx), Set.indicator_of_mem hx, hfn_inv x hx,
                neg_add, AddChar.map_add_eq_mul]; ring
            · rw [Set.indicator_of_notMem (mt (hS_inv x).mpr hx), Set.indicator_of_notMem hx,
              mul_zero]
          calc ∫ x in S, bruhatRestrict f x * ψ (-x) ∂(haarMeasure F)
            _ = ∫ x : F, S.indicator (fun y ↦ bruhatRestrict f y * ψ (-y)) x ∂(haarMeasure F) :=
              (integral_indicator hms_sph).symm
            _ = ∫ x : F, S.indicator (fun y ↦ bruhatRestrict f y * ψ (-y)) (x + x₀)
                  ∂(haarMeasure F) := (integral_add_right_eq_self _ x₀).symm
            _ = ψ (-x₀) * ∫ x in S, bruhatRestrict f x * ψ (-x) ∂(haarMeasure F) := by
              rw [heq, integral_const_mul, integral_indicator hms_sph]
        have hne : ψ (-x₀) ≠ 1 := fun h1 ↦ hx₀_ne (by
          have hp : ψ x₀ * ψ (-x₀) = 1 := by
            rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
          rwa [h1, mul_one] at hp)
        exact (mul_eq_zero.mp (show (ψ (-x₀) - 1) * ∫ x in S, bruhatRestrict f x * ψ (-x)
          ∂(haarMeasure F) =
            0 by linear_combination hshift.symm)).resolve_left (sub_ne_zero.mpr hne)
      rw [hsph_zero, add_zero]
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => simp
    | succ d ih => rw [← add_assoc, hstep (N + d) (by omega), ih (by omega)]
  let val : principalSeriesGL2Carrier (F := F) χ₁ χ₂ → ℂ := fun f ↦ J (hstab f).choose f
  have hval_ev : ∀ f : principalSeriesGL2Carrier (F := F) χ₁ χ₂, ∃ N : ℕ, ∀ n ≥ N, J n f = val f :=
    fun f ↦
    ⟨(hstab f).choose, (hstab f).choose_spec⟩
  have hval_eq : ∀ {f : principalSeriesGL2Carrier (F :=
    F) χ₁ χ₂} {z : ℂ}, (∃ N : ℕ, ∀ n ≥ N, J n f = z) → val f = z := by
    rintro f z ⟨N₁, hN₁⟩
    obtain ⟨N₂, hN₂⟩ := hval_ev f
    rw [← hN₂ (max N₁ N₂) (le_max_right _ _), hN₁ (max N₁ N₂) (le_max_left _ _)]
  let hlin : principalSeriesGL2Carrier (F := F) χ₁ χ₂ →ₗ[ℂ] ℂ :=
    { toFun := val
      map_add' := fun f₁ f₂ ↦ by
        obtain ⟨N₁, hN₁⟩ := hval_ev f₁; obtain ⟨N₂, hN₂⟩ := hval_ev f₂
        refine hval_eq ⟨max N₁ N₂, fun n hn ↦ ?_⟩
        have h1 : IntegrableOn (fun x ↦ bruhatRestrict f₁ x * ψ (-x))
            (valBall F (-(n : ℤ))) (haarMeasure F) :=
          (((bruhatRestrict_isLocallyConstant f₁).continuous.mul
            (hψ_cont.comp continuous_neg)).continuousOn).integrableOn_compact
              (isCompact_valBall _)
        have h2 : IntegrableOn (fun x ↦ bruhatRestrict f₂ x * ψ (-x))
            (valBall F (-(n : ℤ))) (haarMeasure F) :=
          (((bruhatRestrict_isLocallyConstant f₂).continuous.mul
            (hψ_cont.comp continuous_neg)).continuousOn).integrableOn_compact
              (isCompact_valBall _)
        simp only [J, bruhatRestrict_add, Pi.add_apply, add_mul]
        rw [integral_add h1 h2]
        exact congrArg₂ (· + ·) (hN₁ n (le_trans (le_max_left _ _) hn))
          (hN₂ n (le_trans (le_max_right _ _) hn))
      map_smul' := fun c f ↦ by
        obtain ⟨N, hN⟩ := hval_ev f
        refine hval_eq ⟨N, fun n hn ↦ ?_⟩
        simp only [J, bruhatRestrict_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
          integral_const_mul, RingHom.id_apply]
        exact congrArg (c * ·) (hN n hn) }
  refine ⟨{ toLinearMap := hlin
            isIntertwining' := fun u ↦ LinearMap.ext fun f ↦ ?_ }, fun φ ↦ ?_⟩
  · have hu_eq : u.1 = gl2Unipotent (u.1.val 0 1) := by
      have hu := (AutomorphicForm.mem_blockUnipotentSubgroup_iff _).mp u.2
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j
      · simpa using hu.1 0 0 rfl
      · simp
      · simpa using hu.2.1 1 0 (by decide)
      · simpa using hu.1 1 1 rfl
    set b : F := u.1.val 0 1
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
      charRep_apply, genericUnipotentChar_apply]
    simp only [hlin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hu_eq, superdiagSum_gl2Unipotent]
    obtain ⟨N₁, hN₁⟩ := hval_ev f
    obtain ⟨kb, hkb⟩ := exists_mem_valBall b
    refine hval_eq ⟨max N₁ kb.natAbs, fun n hn ↦ ?_⟩
    have hb_mem : b ∈ valBall F (-(n : ℤ)) :=
      valBall_antitone (by have := le_trans (le_max_right N₁ kb.natAbs) hn; omega) hkb
    have hms := (isOpen_valBall (F := F) (-(n : ℤ))).measurableSet
    simp only [J]
    rw [← integral_indicator hms, ← integral_add_right_eq_self _ (-b)]
    have hfn : (fun x : F ↦ (valBall F (-(n : ℤ))).indicator
        (fun y ↦ bruhatRestrict (principalSeriesGL2 F χ₁ χ₂ (gl2Unipotent b) f) y * ψ (-y))
          (x + -b)) =
        fun x ↦ ψ b * (valBall F (-(n : ℤ))).indicator
          (fun y ↦ bruhatRestrict f y * ψ (-y)) x := funext fun x ↦ by
      have hiff : x + -b ∈ valBall F (-(n : ℤ)) ↔ x ∈ valBall F (-(n : ℤ)) :=
        ⟨fun h ↦ by simpa [add_assoc] using add_mem_valBall h hb_mem,
         fun h ↦ add_mem_valBall h (neg_mem_valBall hb_mem)⟩
      by_cases hx : x ∈ valBall F (-(n : ℤ))
      · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx, bruhatRestrict_unipotent,
          show x + -b + b = x by ring, show -(x + -b) = b + -x by ring, AddChar.map_add_eq_mul]
        ring
      · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx, mul_zero]
    rw [hfn, integral_const_mul, integral_indicator hms]
    exact congrArg (ψ b * ·) (hN₁ n (le_trans (le_max_left _ _) hn))
  · obtain ⟨M, hsupp⟩ := schwartz_exists_support_bound φ.2
    refine hval_eq ⟨M.toNat, fun n hn ↦ ?_⟩
    simp only [J, bruhatRestrict_bruhatExtend]
    rw [← integral_indicator (isOpen_valBall _).measurableSet]
    congr 1; funext x
    by_cases hx : x ∈ valBall F (-(n : ℤ))
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hsupp x fun h ↦ hx (valBall_antitone (by omega) h),
        zero_mul]

/-- **Genericity of $\mathrm{GL}_2(F)$ principal series:** for every pair of smooth characters
$\chi_1, \chi_2$ and every smooth nontrivial unitary additive character $\psi$,
`principalSeriesGL2 F χ₁ χ₂` is $\psi$-generic. -/
theorem isGeneric_principalSeriesGL2 (χ₁ χ₂ : SmoothGL1Char F) {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryChar ψ) :
    IsGeneric ψ (principalSeriesGL2 F χ₁ χ₂) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  obtain ⟨W, hW⟩ := exists_jacquetWhittaker χ₁ χ₂ hψ
  obtain ⟨c, hc_triv, _, _, _⟩ := exists_conductor hψ
  rw [isGeneric_iff, nontrivial_iff_exists_ne 0]
  refine ⟨W, fun h0 ↦ ?_⟩
  let φ : schwartzSpace F := ⟨(valBall F c).indicator (fun _ ↦ (1 : ℂ)),
    schwartz_indicator_isCompact_isOpen (isCompact_valBall c) (isOpen_valBall c) 1⟩
  have hval := hW φ
  rw [h0] at hval
  have hfn : (fun x : F ↦ φ.1 x * ψ (-x)) = (valBall F c).indicator (fun _ ↦ (1 : ℂ)) :=
    funext fun x ↦ by
      by_cases hx : x ∈ valBall F c
      · rw [Set.indicator_of_mem hx,
          show φ.1 x = 1 from Set.indicator_of_mem hx (fun _ ↦ (1 : ℂ)),
          hc_triv (-x) (neg_mem_valBall hx), mul_one]
      · rw [Set.indicator_of_notMem hx,
          show φ.1 x = 0 from Set.indicator_of_notMem hx (fun _ ↦ (1 : ℂ)), zero_mul]
  rw [hfn, integral_indicator_const _ (isOpen_valBall c).measurableSet, Complex.real_smul,
    mul_one, Measure.real] at hval
  change (0 : ℂ) = _ at hval
  have hpos : (0 : ℝ) < (haarMeasure F (valBall F c)).toReal :=
    ENNReal.toReal_pos
      ((isOpen_valBall c).measure_pos (haarMeasure F) ⟨0, zero_mem_valBall c⟩).ne'
      (isCompact_valBall c).measure_lt_top.ne
  exact hpos.ne' (Complex.ofReal_eq_zero.mp hval.symm)

/-- **Genericity of unlinked $\mathrm{GL}_2(F)$ principal series:** when $\chi_1 \neq \nu\chi_2$
and $\chi_2 \neq \nu\chi_1$, `principalSeriesGL2 F χ₁ χ₂` is $\psi$-generic for every smooth
nontrivial unitary additive character $\psi$. -/
theorem isGeneric_principalSeriesGL2_of_unlinked {χ₁ χ₂ : SmoothGL1Char F}
    (_h₁ : χ₁.1 ≠ nuComplexChar F 1 1 * χ₂.1)
    (_h₂ : χ₂.1 ≠ nuComplexChar F 1 1 * χ₁.1)
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryChar ψ) :
    IsGeneric ψ (principalSeriesGL2 F χ₁ χ₂) :=
  isGeneric_principalSeriesGL2 χ₁ χ₂ hψ

end TrichotomyAndUnlinked


end ZelevinskyLanglands
