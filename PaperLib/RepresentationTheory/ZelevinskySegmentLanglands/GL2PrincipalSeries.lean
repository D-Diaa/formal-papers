module

public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.PrincipalSeriesTrichotomy

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
import TauCeti.NumberTheory.LocalField.Topology

/-!
# Principal Series Classification for $\mathrm{GL}_2(F)$

Under standard Lean axioms, this module completes the unconditional classification of normalized
smooth principal series $\mathrm{Ind}_{B_2}^{\mathrm{GL}_2}(\chi_1 \boxtimes \chi_2)$ over any
non-Archimedean local field $F$ in the linked and dual-linked regimes (building on the unlinked
irreducibility and genericity in `PrincipalSeriesTrichotomy`):

1. **Linked regime** ($\chi_2 = \nu\chi_1$, i.e. $\chi_1 = \nu^{-1/2}\chi$, $\chi_2 =
\nu^{1/2}\chi$):
   unique proper nonzero subrepresentation `detCharSubrepGL2` equivalent to `detCharRepGL2`
   (`detCharSubrepGL2Equiv`, `unique_proper_subrep_principalSeriesGL2_linked`), irreducible generic
   quotient `steinbergGL2` (`isSmooth_steinbergGL2`, `isIrreducible_steinbergGL2`,
   `isGeneric_steinbergGL2`), and nonsplitting (`not_exists_splitting_principalSeriesGL2_linked`).
2. **Dual-linked regime** ($\chi_1 = \nu\chi_2$, i.e. $\chi_1 = \nu^{1/2}\chi$,
   $\chi_2 = \nu^{-1/2}\chi$): $\mathrm{GL}_2(F)$-equivariant Haar-integral surjection
   `dualLinkedIntMap`, unique proper nonzero subrepresentation `dualLinkedSubrepGL2` which is
   irreducible and generic (`unique_proper_subrep_principalSeriesGL2_dualLinked`,
   `isIrreducible_dualLinkedSubrepGL2`, `isGeneric_dualLinkedSubrepGL2`), $1$-dimensional
   non-generic quotient `dualLinkedQuotientEquiv`, and nonsplitting
   (`not_exists_splitting_principalSeriesGL2_dualLinked`).
-/

public section

open Matrix ValuativeRel TauCeti MeasureTheory Filter
open scoped NNReal ENNReal TensorProduct Topology Pointwise

namespace ZelevinskyLanglands

open PaperLib.ZelevinskyLanglands

universe u

/-! ### Section 5: Linked Principal Series and the Steinberg Representation -/

section LinkedAndSteinberg

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma nuComplexChar_two_ne_one : nuComplexChar F 1 (2 : ℂ) ≠ 1 := by
  have h := (nuComplexChar_int_eq_one_iff F le_rfl (2 : ℤ)).not.mpr (by decide)
  simpa using h

private lemma nuHalfShift_neg_half_ne_nu_pos_half (χ : SmoothGL1Char F) :
    (nuHalfShift (-(1 / 2 : ℂ)) χ).1 ≠ nuComplexChar F 1 1 * (nuHalfShift (1 / 2 : ℂ) χ).1 := by
  intro hEq; apply nuComplexChar_two_ne_one F
  simp only [nuHalfShift_val] at hEq
  have hcancel : nuComplexChar F 1 (-(1 / 2 : ℂ)) = nuComplexChar F 1 (3 / 2 : ℂ) := by
    have h1 : nuComplexChar F 1 (-(1 / 2 : ℂ)) * χ.1 = nuComplexChar F 1 (3 / 2 : ℂ) * χ.1 := by
      rw [hEq, ← mul_assoc, ← nuComplexChar_add, show (1 : ℂ) + 1 / 2 = 3 / 2 by ring]
    exact MonoidHom.ext fun g ↦ mul_right_cancel (congrArg (fun φ : GL (Fin 1) F →* ℂˣ ↦ φ g) h1)
  have h2 : nuComplexChar F 1 (2 : ℂ) =
      nuComplexChar F 1 (3 / 2 : ℂ) * (nuComplexChar F 1 (-(1 / 2 : ℂ)))⁻¹ := by
    rw [← nuComplexChar_neg, ← nuComplexChar_add]; congr 1; ring
  rw [h2, hcancel, mul_inv_cancel]

private lemma borelIndChar_val (χ₁ χ₂ : SmoothGL1Char F)
    (p : twoBlockParabolic F 1 1) :
    (borelIndChar χ₁ χ₂ p : ℂ) =
      (twoBlockModularSqrtUnit F 1 1 (twoBlockLeviProj F 1 1 p) : ℂ) *
        (χ₁.1 (twoBlockLeviProj F 1 1 p).1 : ℂ) *
        (χ₂.1 (twoBlockLeviProj F 1 1 p).2 : ℂ) := by
  obtain ⟨a, d, x, hpad⟩ := twoBlockParabolic_eq_diag_mul_unipotent p.2
  have hp_eq : p = ⟨gl2Diag a d, gl2Diag_mem_twoBlockParabolic a d⟩ *
      ⟨gl2Unipotent x, gl2Unipotent_mem_twoBlockParabolic x⟩ := Subtype.ext hpad
  rw [hp_eq, map_mul, borelIndChar_unipotent, mul_one, map_mul, twoBlockLeviProj_gl2Diag,
    twoBlockLeviProj_gl2Unipotent,
    show ((gl1MulEquivUnits F).symm a, (gl1MulEquivUnits F).symm d) * (1, 1) =
      ((gl1MulEquivUnits F).symm a, (gl1MulEquivUnits F).symm d) from mul_one _,
    borelIndChar_diag, twoBlockModularSqrtUnit_apply]
  simp only [Units.val_mul]
  ring

private lemma borelIndChar_linked_eq_det (χ : SmoothGL1Char F)
    (p : twoBlockParabolic F 1 1) :
    borelIndChar (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ) p =
      detCharGL2 F χ p.1 := by
  obtain ⟨a, d, x, hpad⟩ := twoBlockParabolic_eq_diag_mul_unipotent p.2
  have hp_eq : p = ⟨gl2Diag a d, gl2Diag_mem_twoBlockParabolic a d⟩ *
      ⟨gl2Unipotent x, gl2Unipotent_mem_twoBlockParabolic x⟩ := Subtype.ext hpad
  rw [hp_eq, map_mul, borelIndChar_unipotent, mul_one]
  apply Units.ext
  rw [borelIndChar_diag]
  simp only [Subgroup.coe_mul, detCharGL2_apply, nuHalfShift_val, map_mul, det_gl2Diag,
    det_gl2Unipotent, map_one, mul_one, MonoidHom.mul_apply, Units.val_mul]
  have h1 : (nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm a) : ℂ) *
      (nuComplexChar F 1 (-(1 / 2 : ℂ)) ((gl1MulEquivUnits F).symm a) : ℂ) = 1 := by
    rw [← Units.val_mul, ← MonoidHom.mul_apply, ← nuComplexChar_add, add_neg_cancel]
    simp
  have h2 : (nuComplexChar F 1 (-(1 / 2 : ℂ)) ((gl1MulEquivUnits F).symm d) : ℂ) *
      (nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm d) : ℂ) = 1 := by
    rw [← Units.val_mul, ← MonoidHom.mul_apply, ← nuComplexChar_add, neg_add_cancel]
    simp
  linear_combination
    (χ.1 ((gl1MulEquivUnits F).symm a) : ℂ) *
      (χ.1 ((gl1MulEquivUnits F).symm d) : ℂ) *
      (nuComplexChar F 1 (-(1 / 2 : ℂ)) ((gl1MulEquivUnits F).symm d) : ℂ) *
      (nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm d) : ℂ) * h1 +
    (χ.1 ((gl1MulEquivUnits F).symm a) : ℂ) *
      (χ.1 ((gl1MulEquivUnits F).symm d) : ℂ) * h2

private theorem detSectionFun_mem_carrier (χ : SmoothGL1Char F) :
    (fun g : GL (Fin 2) F ↦ (detCharGL2 F χ g : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) ∈
      principalSeriesGL2Carrier (F := F)
        (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ) := by
  refine ⟨fun p g ↦ ?_, ⟨⟨(detCharGL2 F χ).ker, isOpen_ker_detCharGL2 F χ⟩, fun k hk g ↦ ?_⟩⟩
  · rw [map_smul, extTensor_tmul]
    simp only [gl1CharRep_apply, mul_one, Units.smul_def, map_mul, Units.val_mul]
    have htmul :
        (((nuHalfShift (-(1 / 2 : ℂ)) χ).1 (twoBlockLeviProj F 1 1 p).1 : ℂ) ⊗ₜ[ℂ]
          ((nuHalfShift (1 / 2 : ℂ) χ).1 (twoBlockLeviProj F 1 1 p).2 : ℂ)) =
        (((nuHalfShift (-(1 / 2 : ℂ)) χ).1 (twoBlockLeviProj F 1 1 p).1 : ℂ) *
          ((nuHalfShift (1 / 2 : ℂ) χ).1 (twoBlockLeviProj F 1 1 p).2 : ℂ)) •
          ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) :=
      (TensorProduct.lid ℂ ℂ).injective (by simp)
    rw [htmul, smul_smul, smul_smul]
    congr 1
    have hb : (borelIndChar (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ) p : ℂ) =
        (detCharGL2 F χ p.1 : ℂ) := congrArg Units.val (borelIndChar_linked_eq_det F χ p)
    rw [← hb, borelIndChar_val]
    ring
  · have hdet : detCharGL2 F χ (g * k) = detCharGL2 F χ g := by
      rw [map_mul, show detCharGL2 F χ k = 1 from hk, mul_one]
    change (detCharGL2 F χ (g * k) : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) =
      (detCharGL2 F χ g : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))
    rw [hdet]

/-- The canonical determinant section $g \mapsto \chi(\det g) \cdot (1 \otimes 1)$ inside the linked
principal series $\mathrm{Ind}_{B_2}^{\mathrm{GL}_2}(\nu^{-1/2}\chi \boxtimes \nu^{1/2}\chi)$. -/
noncomputable def detSectionGL2 (χ : SmoothGL1Char F) :
    principalSeriesGL2Carrier (F := F)
      (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ) :=
  ⟨fun g ↦ (detCharGL2 F χ g : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)), detSectionFun_mem_carrier F χ⟩

@[simp] lemma detSectionGL2_apply (χ : SmoothGL1Char F) (g : GL (Fin 2) F) :
    (detSectionGL2 F χ).1 g = (detCharGL2 F χ g : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by rfl

@[simp] lemma evOne_detSectionGL2 (χ : SmoothGL1Char F) :
    evOne (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ) (detSectionGL2 F χ) = 1 := by
  simp [evOne_apply]

lemma principalSeriesGL2_detSectionGL2 (χ : SmoothGL1Char F) (g : GL (Fin 2) F) :
    principalSeriesGL2 F (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ) g
        (detSectionGL2 F χ) =
      (detCharGL2 F χ g : ℂ) • detSectionGL2 F χ := by
  apply Subtype.ext; funext h
  change (detCharGL2 F χ (h * g) : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) =
    (detCharGL2 F χ g : ℂ) • ((detCharGL2 F χ h : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)))
  rw [map_mul, Units.val_mul, smul_smul, mul_comm]

/-- The canonical $1$-dimensional determinant subrepresentation inside the linked principal series
$\mathrm{Ind}_{B_2}^{\mathrm{GL}_2}(\nu^{-1/2}\chi \boxtimes \nu^{1/2}\chi)$. -/
noncomputable def detCharSubrepGL2 (χ : SmoothGL1Char F) :
    Subrepresentation
      (principalSeriesGL2 F (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ)) where
  toSubmodule := Submodule.span ℂ {detSectionGL2 F χ}
  apply_mem_toSubmodule g v hv := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, principalSeriesGL2_detSectionGL2, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

lemma mem_detCharSubrepGL2_iff (χ : SmoothGL1Char F)
    (f : principalSeriesGL2Carrier (F := F)
      (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ)) :
    f ∈ detCharSubrepGL2 F χ ↔
      ∀ g : GL (Fin 2) F, f.1 g = (detCharGL2 F χ g : ℂ) • f.1 1 := by
  constructor
  · intro hf g
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    change c • ((detCharGL2 F χ g : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) =
      (detCharGL2 F χ g : ℂ) • (c • ((detCharGL2 F χ 1 : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))))
    rw [map_one, Units.val_one, one_smul, smul_comm]
  · intro hdet
    have heq : f = evOne _ _ f • detSectionGL2 F χ := by
      apply Subtype.ext; funext g
      rw [hdet g, principalSeriesGL2_apply_eq_smul_tmul f 1]
      change (detCharGL2 F χ g : ℂ) • (evOne _ _ f • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) =
        evOne _ _ f • ((detCharGL2 F χ g : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)))
      rw [smul_comm]
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Equivalence between `detCharSubrepGL2 F χ` and the determinant character representation
`detCharRepGL2 F χ`. -/
noncomputable def detCharSubrepGL2Equiv (χ : SmoothGL1Char F) :
    (detCharSubrepGL2 F χ).toRepresentation.Equiv (detCharRepGL2 F χ) where
  toLinearEquiv :=
    { toFun := fun v ↦ evOne _ _ v.1
      map_add' := fun u v ↦ map_add _ u.1 v.1
      map_smul' := fun c v ↦ map_smul _ c v.1
      invFun := fun c ↦ ⟨c • detSectionGL2 F χ, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
      left_inv := fun v ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.2
        apply Subtype.ext; dsimp only
        rw [← hc, map_smul, evOne_detSectionGL2, smul_eq_mul, mul_one]
      right_inv := fun c ↦ by simp }
  isIntertwining' g := by
    ext v
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.2
    change evOne _ _ (principalSeriesGL2 F _ _ g v.1) =
      (detCharGL2 F χ g : ℂ) * evOne _ _ v.1
    rw [← hc, map_smul, principalSeriesGL2_detSectionGL2, smul_smul, map_smul, map_smul,
      evOne_detSectionGL2, smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_comm]

@[simp] lemma detCharSubrepGL2Equiv_apply (χ : SmoothGL1Char F)
    (v : (detCharSubrepGL2 F χ).toSubmodule) :
    detCharSubrepGL2Equiv F χ v =
      evOne (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ) v.1 := by rfl

@[simp] lemma detCharSubrepGL2Equiv_symm_apply (χ : SmoothGL1Char F) (c : ℂ) :
    ((detCharSubrepGL2Equiv F χ).symm c : principalSeriesGL2Carrier (F := F)
      (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ)) =
      c • detSectionGL2 F χ := by rfl

/-- The Steinberg representation $\mathrm{St}_2(\chi)$ of $\mathrm{GL}_2(F)$, realized as the
quotient of $\mathrm{Ind}_{B_2}^{\mathrm{GL}_2}(\nu^{-1/2}\chi \boxtimes \nu^{1/2}\chi)$ by
`detCharSubrepGL2 F χ`. -/
noncomputable def steinbergGL2 (χ : SmoothGL1Char F) :
    Representation ℂ (GL (Fin 2) F)
      (principalSeriesGL2Carrier (F := F)
        (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ) ⧸
        (detCharSubrepGL2 F χ).toSubmodule) :=
  (detCharSubrepGL2 F χ).quotient

lemma steinbergGL2_def (χ : SmoothGL1Char F) :
    steinbergGL2 F χ = (detCharSubrepGL2 F χ).quotient := by rfl

@[simp] lemma steinbergGL2_apply_mk (χ : SmoothGL1Char F) (g : GL (Fin 2) F)
    (v : principalSeriesGL2Carrier (F := F)
      (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ)) :
    steinbergGL2 F χ g (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk
        (principalSeriesGL2 F (nuHalfShift (-(1 / 2 : ℂ)) χ)
          (nuHalfShift (1 / 2 : ℂ) χ) g v) := by rfl

/-- The Steinberg representation `steinbergGL2 F χ` is smooth. -/
theorem isSmooth_steinbergGL2 (χ : SmoothGL1Char F) : (steinbergGL2 F χ).IsSmooth := by
  rw [Representation.isSmooth_iff]; intro x
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hsm := isSmooth_principalSeriesGL2 F (nuHalfShift (-(1 / 2 : ℂ)) χ)
    (nuHalfShift (1 / 2 : ℂ) χ)
  rw [Representation.isSmooth_iff] at hsm
  obtain ⟨K, hK⟩ := hsm v
  refine ⟨K, fun g hg ↦ ?_⟩
  change Submodule.Quotient.mk (principalSeriesGL2 F _ _ g v) = Submodule.Quotient.mk v
  rw [hK g hg]

private lemma detCharSubrepGL2_ne_bot (χ : SmoothGL1Char F) : detCharSubrepGL2 F χ ≠ ⊥ := by
  intro hbot
  have hmem : detSectionGL2 F χ ∈ (detCharSubrepGL2 F χ).toSubmodule :=
    Submodule.subset_span rfl
  rw [congrArg Subrepresentation.toSubmodule hbot] at hmem
  have h0 : detSectionGL2 F χ = 0 := (Submodule.mem_bot ℂ).mp hmem
  have := congrArg (evOne _ _) h0; simp at this

private lemma detCharSubrepGL2_ne_top (χ : SmoothGL1Char F) : detCharSubrepGL2 F χ ≠ ⊤ := by
  intro htop
  let φB0 : schwartzSpace F := ⟨(valBall F 0).indicator (fun _ ↦ (1 : ℂ)),
    schwartz_indicator_isCompact_isOpen (isCompact_valBall 0) (isOpen_valBall 0) 1⟩
  let f := bruhatExtend (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ) φB0
  have hf : f ∈ detCharSubrepGL2 F χ := by
    change f ∈ (detCharSubrepGL2 F χ).toSubmodule
    rw [congrArg Subrepresentation.toSubmodule htop]; trivial
  have h0 : bruhatRestrict f 0 = 0 := by
    have hdet := (mem_detCharSubrepGL2_iff F χ f).mp hf (gl2Weyl * gl2Unipotent 0)
    have hf1 : f.1 1 = 0 := (TensorProduct.lid ℂ ℂ).injective (by
      rw [map_zero]; exact evOne_bruhatExtend _ _ φB0)
    rw [bruhatRestrict_apply, hdet, hf1, smul_zero, map_zero]
  rw [bruhatRestrict_bruhatExtend] at h0
  simp [φB0] at h0

/-- **Unique proper subrepresentation in the linked regime:** `detCharSubrepGL2 F χ` is the unique
proper nonzero subrepresentation of
$\mathrm{Ind}_{B_2}^{\mathrm{GL}_2}(\nu^{-1/2}\chi \boxtimes \nu^{1/2}\chi)$. -/
theorem unique_proper_subrep_principalSeriesGL2_linked (χ : SmoothGL1Char F)
    (S : Subrepresentation
      (principalSeriesGL2 F (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ)))
    (hbot : S ≠ ⊥) (htop : S ≠ ⊤) :
    S = detCharSubrepGL2 F χ := by
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  rcases subrep_principalSeriesGL2_trichotomy S with rfl | rfl | ⟨_, hchar⟩ | ⟨hdual, _⟩
  · exact absurd rfl hbot
  · exact absurd rfl htop
  · refine Subrepresentation.toSubmodule_injective (Submodule.ext fun f ↦ ?_)
    change f ∈ S ↔ f ∈ detCharSubrepGL2 F χ
    rw [hchar f, mem_detCharSubrepGL2_iff]
    have hχ : nuHalfShift (1 / 2 : ℂ) (nuHalfShift (-(1 / 2 : ℂ)) χ) = χ := by
      rw [nuHalfShift_add, add_neg_cancel, nuHalfShift_zero]
    rw [hχ]
  · exact absurd hdual (nuHalfShift_neg_half_ne_nu_pos_half F χ)

/-- Arbitrary-parameter form of `unique_proper_subrep_principalSeriesGL2_linked`: whenever
$\chi_2 = \nu\chi_1$, `principalSeriesGL2 F χ₁ χ₂` has a unique proper nonzero subrepresentation. -/
theorem existsUnique_proper_subrep_principalSeriesGL2_linked {χ₁ χ₂ : SmoothGL1Char F}
    (hlink : χ₂.1 = nuComplexChar F 1 1 * χ₁.1) :
    ∃! S : Subrepresentation (principalSeriesGL2 F χ₁ χ₂), S ≠ ⊥ ∧ S ≠ ⊤ := by
  rcases show ∃ χ : SmoothGL1Char F,
      χ₁ = nuHalfShift (-(1 / 2 : ℂ)) χ ∧ χ₂ = nuHalfShift (1 / 2 : ℂ) χ from
    ⟨nuHalfShift (1 / 2 : ℂ) χ₁, by simp [nuHalfShift_add, neg_add_cancel], Subtype.ext <| by
      simp only [nuHalfShift_val, ← mul_assoc, ← nuComplexChar_add, add_halves]
      exact hlink⟩ with ⟨χ, rfl, rfl⟩
  exact ⟨detCharSubrepGL2 F χ, ⟨detCharSubrepGL2_ne_bot F χ, detCharSubrepGL2_ne_top F χ⟩,
    fun S ⟨hb, ht⟩ ↦ unique_proper_subrep_principalSeriesGL2_linked F χ S hb ht⟩

/-- **Irreducibility of the $\mathrm{GL}_2(F)$ Steinberg representation.** -/
theorem isIrreducible_steinbergGL2 (χ : SmoothGL1Char F) : (steinbergGL2 F χ).IsIrreducible := by
  have hnt : Nontrivial (Subrepresentation (steinbergGL2 F χ)) := by
    refine ⟨⟨⊥, ⊤, fun h ↦ detCharSubrepGL2_ne_top F χ ?_⟩⟩
    refine Subrepresentation.toSubmodule_injective (Submodule.eq_top_iff'.mpr fun v ↦ ?_)
    have hmem : (Submodule.Quotient.mk v : _ ⧸ (detCharSubrepGL2 F χ).toSubmodule) ∈
        (⊥ : Subrepresentation (steinbergGL2 F χ)).toSubmodule := by
      rw [congrArg Subrepresentation.toSubmodule h]; trivial
    have hv : (Submodule.Quotient.mk v : _ ⧸ (detCharSubrepGL2 F χ).toSubmodule) = 0 :=
      (Submodule.mem_bot ℂ).mp hmem
    exact (Submodule.Quotient.mk_eq_zero _).mp hv
  refine ⟨fun T ↦ ?_⟩
  let q := (detCharSubrepGL2 F χ).toSubmodule.mkQ
  let P : Subrepresentation
      (principalSeriesGL2 F (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ)) :=
    { toSubmodule := T.toSubmodule.comap q
      apply_mem_toSubmodule := fun g v hv ↦ T.apply_mem_toSubmodule g hv }
  have hle : detCharSubrepGL2 F χ ≤ P := fun v hv ↦ by
    change q v ∈ T.toSubmodule
    have hqv : q v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hv
    rw [hqv]; exact T.toSubmodule.zero_mem
  have hPbot : P ≠ ⊥ := fun h0 ↦ detCharSubrepGL2_ne_bot F χ (le_antisymm (h0 ▸ hle) bot_le)
  by_cases hPtop : P = ⊤
  · right; refine Subrepresentation.toSubmodule_injective (Submodule.eq_top_iff'.mpr fun x ↦ ?_)
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hvP : v ∈ P.toSubmodule := by rw [congrArg Subrepresentation.toSubmodule hPtop]; trivial
    exact hvP
  · left
    have hPeq : P = detCharSubrepGL2 F χ :=
      unique_proper_subrep_principalSeriesGL2_linked F χ P hPbot hPtop
    refine Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_)
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hv : v ∈ (detCharSubrepGL2 F χ).toSubmodule := by
      have hvP : v ∈ P.toSubmodule := hx
      rwa [congrArg Subrepresentation.toSubmodule hPeq] at hvP
    exact (Submodule.Quotient.mk_eq_zero _).mpr hv

/-- **Nonsplitting of the linked principal series short exact sequence:** there is no
$\mathrm{GL}_2(F)$-equivariant retraction of
$\mathrm{Ind}_{B_2}^{\mathrm{GL}_2}(\nu^{-1/2}\chi \boxtimes \nu^{1/2}\chi)$ onto
`detCharSubrepGL2 F χ`. -/
theorem not_exists_splitting_principalSeriesGL2_linked (χ : SmoothGL1Char F) :
    ¬ ∃ r : Representation.IntertwiningMap
        (principalSeriesGL2 F (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ))
        (detCharSubrepGL2 F χ).toRepresentation,
      ∀ v : (detCharSubrepGL2 F χ).toSubmodule, r v.1 = v := by
  rintro ⟨r, hr⟩
  let K : Subrepresentation
      (principalSeriesGL2 F (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ)) :=
    { toSubmodule := LinearMap.ker r.toLinearMap
      apply_mem_toSubmodule := fun g v hv ↦ by
        change r (principalSeriesGL2 F _ _ g v) = 0
        have hint : r (principalSeriesGL2 F _ _ g v) =
            (detCharSubrepGL2 F χ).toRepresentation g (r v) :=
          LinearMap.congr_fun (r.isIntertwining' g) v
        rw [hint, show r v = 0 from hv, map_zero] }
  have hsec_not : detSectionGL2 F χ ∉ K := fun hmem ↦ by
    have h0 : r (detSectionGL2 F χ) = 0 := hmem
    have h1 : r (detSectionGL2 F χ) = ⟨detSectionGL2 F χ, Submodule.subset_span rfl⟩ :=
      hr ⟨detSectionGL2 F χ, Submodule.subset_span rfl⟩
    have h2 : detSectionGL2 F χ = 0 := congrArg Subtype.val (h1.symm.trans h0)
    have := congrArg (evOne _ _) h2; simp at this
  have hKtop : K ≠ ⊤ := fun ht ↦ hsec_not (by
    change detSectionGL2 F χ ∈ K.toSubmodule
    rw [congrArg Subrepresentation.toSubmodule ht]; trivial)
  have hKbot : K ≠ ⊥ := by
    intro hb
    apply detCharSubrepGL2_ne_top F χ
    refine Subrepresentation.toSubmodule_injective (Submodule.eq_top_iff'.mpr fun v ↦ ?_)
    have hdiff : v - (r v).1 ∈ K.toSubmodule := by
      change r (v - (r v).1) = 0
      rw [map_sub, hr (r v), sub_self]
    rw [congrArg Subrepresentation.toSubmodule hb] at hdiff
    have h0 : v - (r v).1 = 0 := (Submodule.mem_bot ℂ).mp hdiff
    rw [sub_eq_zero.mp h0]; exact (r v).2
  have hKeq : K = detCharSubrepGL2 F χ :=
    unique_proper_subrep_principalSeriesGL2_linked F χ K hKbot hKtop
  have hsec_in : detSectionGL2 F χ ∈ K.toSubmodule := by
    rw [congrArg Subrepresentation.toSubmodule hKeq]
    exact Submodule.subset_span rfl
  exact hsec_not hsec_in

/-- **Genericity of the Steinberg representation:** `steinbergGL2 F χ` is $\psi$-generic for every
smooth nontrivial unitary additive character $\psi$ of $F$. -/
theorem isGeneric_steinbergGL2 (χ : SmoothGL1Char F) {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryChar ψ) :
    IsGeneric ψ (steinbergGL2 F χ) := by
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  obtain ⟨W, hW⟩ := exists_jacquetWhittaker
    (nuHalfShift (-(1 / 2 : ℂ)) χ) (nuHalfShift (1 / 2 : ℂ) χ) hψ
  obtain ⟨c, hc_triv, x₀, _, hx₀_ne⟩ := exists_conductor hψ
  have hW_sec : W (detSectionGL2 F χ) = 0 := by
    have hint := Representation.IntertwiningMap.isIntertwining _ _ W
      ⟨gl2Unipotent x₀, gl2Unipotent_mem_maxUnipotent x₀⟩ (detSectionGL2 F χ)
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, charRep_apply,
      genericUnipotentChar_apply, superdiagSum_gl2Unipotent,
      principalSeriesGL2_detSectionGL2, detCharGL2_apply, det_gl2Unipotent, map_one,
      Units.val_one, one_smul] at hint
    exact (mul_eq_zero.mp (show (ψ x₀ - 1) * W (detSectionGL2 F χ) = 0 by
      linear_combination hint.symm)).resolve_left (sub_ne_zero.mpr hx₀_ne)
  have hker : (detCharSubrepGL2 F χ).toSubmodule ≤ LinearMap.ker W.toLinearMap := fun v hv ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    change W (a • detSectionGL2 F χ) = 0
    rw [map_smul, hW_sec, smul_zero]
  let Wbar : WhittakerSpace ψ (steinbergGL2 F χ) :=
    { toLinearMap := (detCharSubrepGL2 F χ).toSubmodule.liftQ W.toLinearMap hker
      isIntertwining' := fun u ↦ by
        refine LinearMap.ext fun x ↦ ?_
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact Representation.IntertwiningMap.isIntertwining _ _ W u v }
  rw [isGeneric_iff, nontrivial_iff_exists_ne 0]
  refine ⟨Wbar, fun h0 ↦ ?_⟩
  let φ : schwartzSpace F := ⟨(valBall F c).indicator (fun _ ↦ (1 : ℂ)),
    schwartz_indicator_isCompact_isOpen (isCompact_valBall c) (isOpen_valBall c) 1⟩
  have hval : ∫ x : F, φ.1 x * ψ (-x) ∂(haarMeasure F) = 0 := by
    rw [← hW φ]
    change Wbar (Submodule.Quotient.mk (bruhatExtend _ _ φ)) = 0
    rw [h0]; rfl
  have hfn : (fun x : F ↦ φ.1 x * ψ (-x)) = (valBall F c).indicator (fun _ ↦ (1 : ℂ)) :=
    funext fun x ↦ by
      by_cases hx : x ∈ valBall F c
      · rw [Set.indicator_of_mem hx (fun _ ↦ (1 : ℂ)),
          show φ.1 x = 1 from Set.indicator_of_mem hx (fun _ ↦ (1 : ℂ)),
          hc_triv (-x) (neg_mem_valBall hx), mul_one]
      · rw [Set.indicator_of_notMem hx (fun _ ↦ (1 : ℂ)),
          show φ.1 x = 0 from Set.indicator_of_notMem hx (fun _ ↦ (1 : ℂ)), zero_mul]
  rw [hfn, integral_indicator_const _ (isOpen_valBall c).measurableSet, Complex.real_smul,
    mul_one, Measure.real, haarMeasure_valBall] at hval
  have hpos : (0 : ℝ) < (((Nat.card 𝓀[F] : ℝ≥0∞) ^ c)⁻¹).toReal := by
    have hq0 : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
    have hqtop : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    exact ENNReal.toReal_pos
      (ENNReal.inv_ne_zero.mpr (ENNReal.zpow_lt_top hq0 hqtop _).ne)
      (ENNReal.inv_ne_top.mpr (ENNReal.zpow_pos hq0 hqtop _).ne')
  exact hpos.ne' (Complex.ofReal_eq_zero.mp hval)

end LinkedAndSteinberg

/-! ### Section 6: Dual-Linked Principal Series and the Haar-Integral Intertwiner -/

section DualLinked

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private def valSphere (n : ℤ) : Set F :=
  valBall F n \ valBall F (n + 1)

private lemma isOpen_valSphere (n : ℤ) : IsOpen (valSphere F n) :=
  (isOpen_valBall n).sdiff (isCompact_valBall (n + 1)).isClosed

private lemma isCompact_valSphere (n : ℤ) : IsCompact (valSphere F n) :=
  (isCompact_valBall n).diff (isOpen_valBall (n + 1))

private lemma mem_valSphere_iff_normalizedAbsoluteValue_eq {n : ℤ} {x : F} :
    x ∈ valSphere F n ↔
      TauCeti.normalizedAbsoluteValue F x = (Nat.card 𝓀[F] : ℚ≥0) ^ (-n) := by
  have hq : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by
    exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
  have hq0 : (Nat.card 𝓀[F] : ℚ≥0) ≠ 0 := (zero_lt_one.trans hq).ne'
  by_cases hx : x = 0
  · subst hx
    simp only [valSphere, Set.mem_sdiff, zero_mem_valBall, not_true_eq_false, and_false,
      map_zero, false_iff]
    exact (zpow_ne_zero (-n) hq0).symm
  · let u : Fˣ := Units.mk0 x hx
    change (u : F) ∈ valBall F n \ valBall F (n + 1) ↔
      TauCeti.normalizedAbsoluteValue F (u : F) = (Nat.card 𝓀[F] : ℚ≥0) ^ (-n)
    simp only [Set.mem_sdiff, mem_valBall_iff_normalizedAbsoluteValue_le,
      normalizedAbsoluteValue_coe, zpow_le_zpow_iff_right₀ hq,
      (zpow_right_strictMono₀ hq).injective.eq_iff]
    omega

private lemma haarMeasure_singleton_zero [MeasurableSpace F] [BorelSpace F] :
    haarMeasure F ({0} : Set F) = 0 := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
  have hϖ_val : (normalizedValuation F ϖ).toAdd = 1 := by
    rw [TauCeti.isUniformizer_def] at hϖ; rw [hϖ]; rfl
  have hsmul : ((ϖ : Fˣ) : F) • ({0} : Set F) = {0} := by
    ext x; simp
  have heq : haarMeasure F ({0} : Set F) =
      (TauCeti.normalizedAbsoluteValue F (ϖ : F) : ℝ≥0∞) * haarMeasure F ({0} : Set F) := by
    simpa [hsmul] using haarMeasure_smul_units (F := F) ϖ {0}
  have hne_top : haarMeasure F ({0} : Set F) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (measure_mono (Set.singleton_subset_iff.mpr (zero_mem_valBall 0))).trans
        (by rw [valBall_zero, haarMeasure_integer])
  have hlt : (TauCeti.normalizedAbsoluteValue F (ϖ : F) : ℝ≥0∞) < 1 := by
    have hq : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by
      exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
    have hrat : TauCeti.normalizedAbsoluteValue F (ϖ : F) < 1 := by
      rw [normalizedAbsoluteValue_coe, hϖ_val, _root_.zpow_neg_one]
      exact inv_lt_one_of_one_lt₀ hq
    rw [← ENNReal.coe_nnratCast, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    exact_mod_cast hrat
  by_contra hne0
  have hstrict :
      haarMeasure F ({0} : Set F) * (TauCeti.normalizedAbsoluteValue F (ϖ : F) : ℝ≥0∞) <
        haarMeasure F ({0} : Set F) * 1 :=
    ENNReal.mul_lt_mul_right hne0 hne_top hlt
  rw [mul_comm, mul_one, ← heq] at hstrict
  exact lt_irrefl _ hstrict

private lemma isLocallyConstant_normalizedAbsoluteValue_units :
    IsLocallyConstant (fun u : Fˣ ↦ (TauCeti.normalizedAbsoluteValue F (u : F) : ℝ≥0)) := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro u
  let n : ℤ := (normalizedValuation F u).toAdd
  have hu : u ∈ Units.val ⁻¹' valSphere F n := by
    change (u : F) ∈ valSphere F n
    rw [mem_valSphere_iff_normalizedAbsoluteValue_eq, normalizedAbsoluteValue_coe]
  filter_upwards [((isOpen_valSphere F n).preimage Units.continuous_val).mem_nhds hu]
    with v hv
  have hv' := (mem_valSphere_iff_normalizedAbsoluteValue_eq (F := F)).mp hv
  have hu' := (mem_valSphere_iff_normalizedAbsoluteValue_eq (F := F)).mp hu
  rw [hv', hu']

private lemma continuous_normalizedAbsoluteValue_units :
    Continuous (fun u : Fˣ ↦ (TauCeti.normalizedAbsoluteValue F (u : F) : ℝ≥0)) :=
  (isLocallyConstant_normalizedAbsoluteValue_units F).continuous

private lemma measurableEmbedding_unitsVal [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] :
    MeasurableEmbedding (Units.val : Fˣ → F) := by
  have hrange : Set.range (Units.val : Fˣ → F) = {x : F | x ≠ 0} := by
    ext x; exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.ne_zero, fun hx ↦ ⟨Units.mk0 x hx, rfl⟩⟩
  have hoe : Topology.IsOpenEmbedding (Units.val : Fˣ → F) :=
    ⟨Units.isEmbedding_val₀, by rw [hrange]; exact isOpen_ne⟩
  exact hoe.measurableEmbedding

private noncomputable def mulHaarWeight (u : Fˣ) : ℝ≥0∞ :=
  ((TauCeti.normalizedAbsoluteValue F (u : F) : ℝ≥0) : ℝ≥0∞)

private lemma mulHaarWeight_ne_zero (u : Fˣ) : mulHaarWeight F u ≠ 0 := by
  unfold mulHaarWeight
  exact_mod_cast (TauCeti.normalizedAbsoluteValue F).ne_zero_iff.mpr u.ne_zero

private lemma mulHaarWeight_ne_top (u : Fˣ) : mulHaarWeight F u ≠ ⊤ :=
  ENNReal.coe_ne_top

private lemma measurable_mulHaarWeight [MeasurableSpace Fˣ] [BorelSpace Fˣ] :
    Measurable (mulHaarWeight F) :=
  (ENNReal.continuous_coe.comp (continuous_normalizedAbsoluteValue_units F)).measurable

private lemma mulHaarWeight_mul (a b : Fˣ) :
    mulHaarWeight F (a * b) = mulHaarWeight F a * mulHaarWeight F b := by
  simp only [mulHaarWeight, Units.val_mul, map_mul, NNRat.cast_mul, ENNReal.coe_mul]

private lemma mulHaarWeight_inv (u : Fˣ) :
    mulHaarWeight F u⁻¹ = (mulHaarWeight F u)⁻¹ := by
  have hne : (TauCeti.normalizedAbsoluteValue F (u : F) : ℝ≥0) ≠ 0 := by
    exact_mod_cast (TauCeti.normalizedAbsoluteValue F).ne_zero_iff.mpr u.ne_zero
  simp only [mulHaarWeight, Units.val_inv_eq_inv_val, map_inv₀, NNRat.cast_inv,
    ENNReal.coe_inv hne]

private noncomputable def mulHaar [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace Fˣ] : Measure Fˣ :=
  ((haarMeasure F).comap Units.val).withDensity (mulHaarWeight F)⁻¹

private lemma haarMeasure_eq_map_unitsVal_withDensity [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] :
    haarMeasure F =
      Measure.map (Units.val : Fˣ → F) ((mulHaar F).withDensity (mulHaarWeight F)) := by
  have hme := measurableEmbedding_unitsVal F
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hme.measurable hs, withDensity_apply _ (hme.measurable hs),
    mulHaar, setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_mulHaarWeight F).inv
      (measurable_mulHaarWeight F) (hme.measurable hs)]
  have h1 : ∀ u : Fˣ, ((mulHaarWeight F)⁻¹ * mulHaarWeight F) u = 1 := fun u ↦
    ENNReal.inv_mul_cancel (mulHaarWeight_ne_zero F u) (mulHaarWeight_ne_top F u)
  simp_rw [h1]
  rw [setLIntegral_const, one_mul,
    Measure.comap_apply _ hme.injective hme.measurableSet_image' _ (hme.measurable hs)]
  have hs_split : s = (Units.val '' (Units.val ⁻¹' s)) ∪ (s ∩ {0}) := by
    ext x
    simp only [Set.mem_union, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_singleton_iff]
    by_cases hx : x = 0
    · subst hx
      exact ⟨fun h ↦ Or.inr ⟨h, rfl⟩,
        fun h ↦ h.elim (fun ⟨u, _, hu⟩ ↦ (u.ne_zero hu).elim) (·.1)⟩
    · exact ⟨fun h ↦ Or.inl ⟨Units.mk0 x hx, h, rfl⟩,
        fun h ↦ h.elim (fun ⟨u, hu, hux⟩ ↦ hux ▸ hu) (·.1)⟩
  have h0 : haarMeasure F (s ∩ {0}) = 0 :=
    le_antisymm ((measure_mono Set.inter_subset_right).trans (haarMeasure_singleton_zero F).le)
      bot_le
  have hle : haarMeasure F s ≤ haarMeasure F (Units.val '' (Units.val ⁻¹' s)) := by
    calc haarMeasure F s
        = haarMeasure F (Units.val '' (Units.val ⁻¹' s) ∪ s ∩ {0}) := congrArg _ hs_split
      _ ≤ haarMeasure F (Units.val '' (Units.val ⁻¹' s)) + haarMeasure F (s ∩ {0}) :=
          measure_union_le _ _
      _ = haarMeasure F (Units.val '' (Units.val ⁻¹' s)) := by rw [h0, add_zero]
  exact le_antisymm hle (measure_mono (Set.image_preimage_subset Units.val s))

private lemma isMulLeftInvariant_mulHaar [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] :
    (mulHaar F).IsMulLeftInvariant := by
  have hme := measurableEmbedding_unitsVal F
  refine ⟨fun a ↦ Measure.ext fun E hE ↦ ?_⟩
  have hcomap_map :
      Measure.map (a * ·) ((haarMeasure F).comap Units.val) =
        (mulHaarWeight F a)⁻¹ • ((haarMeasure F).comap Units.val) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (measurable_const_mul a) hs,
      Measure.comap_apply _ hme.injective hme.measurableSet_image' _ ((measurable_const_mul a) hs),
      smul_apply, smul_eq_mul,
      Measure.comap_apply _ hme.injective hme.measurableSet_image' _ hs]
    have himg : Units.val '' ((a * ·) ⁻¹' s) = ((a⁻¹ : Fˣ) : F) • (Units.val '' s) := by
      ext x; simp only [Set.mem_image, Set.mem_preimage, Set.mem_smul_set]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨((a * u : Fˣ) : F), ⟨a * u, hu, rfl⟩, ?_⟩
        change ((a⁻¹ : Fˣ) : F) * ((a * u : Fˣ) : F) = (u : F)
        rw [← Units.val_mul, inv_mul_cancel_left]
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨a⁻¹ * u, by simpa using hu, ?_⟩
        change ((a⁻¹ * u : Fˣ) : F) = ((a⁻¹ : Fˣ) : F) * (u : F)
        rw [Units.val_mul]
    rw [himg, haarMeasure_smul_units, ← mulHaarWeight_inv]
    rfl
  rw [Measure.map_apply (measurable_const_mul a) hE, mulHaar,
    withDensity_apply _ ((measurable_const_mul a) hE), withDensity_apply _ hE]
  have hf_meas : Measurable (fun v : Fˣ ↦ (mulHaarWeight F (a⁻¹ * v))⁻¹) :=
    ((measurable_mulHaarWeight F).comp (measurable_const_mul a⁻¹)).inv
  have hcomp :
      ∫⁻ u in (a * ·) ⁻¹' E, (mulHaarWeight F)⁻¹ u ∂((haarMeasure F).comap Units.val) =
        ∫⁻ v in E, (mulHaarWeight F (a⁻¹ * v))⁻¹
          ∂(Measure.map (a * ·) ((haarMeasure F).comap Units.val)) := by
    rw [setLIntegral_map hE hf_meas (measurable_const_mul a)]
    simp only [inv_mul_cancel_left, Pi.inv_apply]
  rw [hcomp, hcomap_map, Measure.restrict_smul, lintegral_smul_measure]
  have hwt : ∀ v : Fˣ, (mulHaarWeight F (a⁻¹ * v))⁻¹ =
      mulHaarWeight F a * (mulHaarWeight F)⁻¹ v := fun v ↦ by
    rw [Pi.inv_apply, mulHaarWeight_mul, mulHaarWeight_inv,
      ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr (mulHaarWeight_ne_top F a)))
        (Or.inl (ENNReal.inv_ne_top.mpr (mulHaarWeight_ne_zero F a))), inv_inv]
  simp_rw [hwt]
  rw [lintegral_const_mul _ (measurable_mulHaarWeight F).inv, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (mulHaarWeight_ne_zero F a) (mulHaarWeight_ne_top F a), one_mul]

private lemma image_preimage_valSphere_zero :
    Units.val '' (Units.val ⁻¹' valSphere F 0 : Set Fˣ) = valSphere F 0 := by
  ext x; simp only [Set.mem_image, Set.mem_preimage]
  refine ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun hx ↦ ?_⟩
  exact ⟨Units.mk0 x (fun h0 ↦ (h0 ▸ hx).2 (zero_mem_valBall 1)), hx, rfl⟩

private lemma isHaarMeasure_mulHaar [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] :
    (mulHaar F).IsHaarMeasure := by
  have _ : (mulHaar F).IsMulLeftInvariant := isMulLeftInvariant_mulHaar F
  have hme := measurableEmbedding_unitsVal F
  let K : Set Fˣ := Units.val ⁻¹' valSphere F 0
  have himgK : Units.val '' K = valSphere F 0 := image_preimage_valSphere_zero F
  have hK_comp : IsCompact K :=
    Units.isEmbedding_val₀.isCompact_iff.mpr (himgK ▸ isCompact_valSphere F 0)
  have hK_open : IsOpen K := (isOpen_valSphere F 0).preimage Units.continuous_val
  have h1K : (1 : Fˣ) ∈ K := by
    change (1 : F) ∈ valSphere F 0
    rw [mem_valSphere_iff_normalizedAbsoluteValue_eq, map_one, neg_zero, zpow_zero]
  have hK_int : (interior K).Nonempty := by rw [hK_open.interior_eq]; exact ⟨1, h1K⟩
  have hK_meas : mulHaar F K = haarMeasure F (valSphere F 0) := by
    rw [mulHaar, withDensity_apply _ hK_open.measurableSet]
    have hconst : ∀ u ∈ K, (mulHaarWeight F)⁻¹ u = 1 := fun u hu ↦ by
      have h1 : TauCeti.normalizedAbsoluteValue F (u : F) = 1 := by
        simpa using (mem_valSphere_iff_normalizedAbsoluteValue_eq (F := F)).mp hu
      simp [Pi.inv_apply, mulHaarWeight, h1]
    rw [setLIntegral_congr_fun hK_open.measurableSet hconst, setLIntegral_const, one_mul,
      Measure.comap_apply _ hme.injective hme.measurableSet_image' _ hK_open.measurableSet, himgK]
  have hK_ne0 : mulHaar F K ≠ 0 := by
    rw [hK_meas]
    exact ((isOpen_valSphere F 0).measure_pos (haarMeasure F) ⟨1, h1K⟩).ne'
  have hK_netop : mulHaar F K ≠ ⊤ := by
    rw [hK_meas]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (measure_mono Set.sdiff_subset).trans (by rw [valBall_zero, haarMeasure_integer])
  exact Measure.isHaarMeasure_of_isCompact_nonempty_interior (mulHaar F) K
    hK_comp hK_int hK_ne0 hK_netop

private lemma isInvInvariant_mulHaar [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] :
    (mulHaar F).IsInvInvariant := by
  have _ : (mulHaar F).IsHaarMeasure := isHaarMeasure_mulHaar F
  have _ : SecondCountableTopology Fˣ := Units.isEmbedding_val₀.secondCountableTopology
  let ν : Measure Fˣ := Measure.map Inv.inv (mulHaar F)
  have hν_left : ν.IsMulLeftInvariant := by
    refine ⟨fun a ↦ ?_⟩
    change Measure.map (a * ·) (Measure.map Inv.inv (mulHaar F)) = Measure.map Inv.inv (mulHaar F)
    rw [Measure.map_map (measurable_const_mul a) measurable_inv]
    have hcomm : (a * ·) ∘ (Inv.inv : Fˣ → Fˣ) = Inv.inv ∘ (a⁻¹ * ·) := by
      funext u; simp [mul_comm]
    rw [hcomm, ← Measure.map_map measurable_inv (measurable_const_mul a⁻¹),
      map_mul_left_eq_self]
  have hν_fin : IsFiniteMeasureOnCompacts ν := by
    refine ⟨fun C hC ↦ ?_⟩
    rw [Measure.map_apply measurable_inv hC.isClosed.measurableSet]
    exact ((Homeomorph.inv Fˣ).isCompact_preimage.mpr hC).measure_lt_top
  have hsmul : ν = ν.haarScalarFactor (mulHaar F) • mulHaar F :=
    Measure.isMulLeftInvariant_eq_smul ν (mulHaar F)
  let K : Set Fˣ := Units.val ⁻¹' valSphere F 0
  have hK_open : IsOpen K := (isOpen_valSphere F 0).preimage Units.continuous_val
  have hK_inv : Inv.inv ⁻¹' K = K := by
    ext u
    simp only [K, Set.mem_preimage, mem_valSphere_iff_normalizedAbsoluteValue_eq,
      Units.val_inv_eq_inv_val, map_inv₀, neg_zero, zpow_zero, inv_eq_one]
  have h1K : (1 : Fˣ) ∈ K := by
    change (1 : F) ∈ valSphere F 0
    rw [mem_valSphere_iff_normalizedAbsoluteValue_eq, map_one, neg_zero, zpow_zero]
  have hK_ne0 : mulHaar F K ≠ 0 := (hK_open.measure_pos (mulHaar F) ⟨1, h1K⟩).ne'
  have hK_netop : mulHaar F K ≠ ⊤ :=
    (Units.isEmbedding_val₀.isCompact_iff.mpr
      (image_preimage_valSphere_zero F ▸ isCompact_valSphere F 0)).measure_lt_top.ne
  have hνK : ν K = mulHaar F K := by
    rw [Measure.map_apply measurable_inv hK_open.measurableSet, hK_inv]
  have hfac_eq : ((ν.haarScalarFactor (mulHaar F) : ℝ≥0∞)) * mulHaar F K =
      1 * mulHaar F K := by
    have := congrArg (fun μ : Measure Fˣ ↦ μ K) hsmul
    rw [hνK, smul_apply, ENNReal.smul_def, smul_eq_mul] at this
    simpa [one_mul] using this.symm
  have hfac_enn : (ν.haarScalarFactor (mulHaar F) : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj hK_ne0 hK_netop).mp hfac_eq
  have hfac : ν.haarScalarFactor (mulHaar F) = 1 := by exact_mod_cast hfac_enn
  rw [hfac, one_smul] at hsmul
  exact ⟨hsmul⟩

private lemma integral_inv_sq_mul_inv [MeasurableSpace F] [BorelSpace F]
    {φ : F → ℂ} :
    ∫ x : F, (((TauCeti.normalizedAbsoluteValue F x : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) * φ x⁻¹
        ∂(haarMeasure F) =
      ∫ x : F, φ x ∂(haarMeasure F) := by
  let _ : MeasurableSpace Fˣ := borel Fˣ
  have _ : BorelSpace Fˣ := ⟨rfl⟩
  have _ : (mulHaar F).IsInvInvariant := isInvInvariant_mulHaar F
  have hme := measurableEmbedding_unitsVal F
  have hd_meas : Measurable (mulHaarWeight F) := measurable_mulHaarWeight F
  have hd_lt : ∀ᵐ u ∂(mulHaar F), mulHaarWeight F u < ⊤ :=
    Filter.Eventually.of_forall fun u ↦ (mulHaarWeight_ne_top F u).lt_top
  have hmeas_eq := haarMeasure_eq_map_unitsVal_withDensity F
  have hLHS : ∫ x : F, (((TauCeti.normalizedAbsoluteValue F x : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) * φ x⁻¹
        ∂(haarMeasure F) =
      ∫ u : Fˣ, (mulHaarWeight F u).toReal •
        ((((TauCeti.normalizedAbsoluteValue F (u : F) : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) * φ (u : F)⁻¹)
        ∂(mulHaar F) := by
    rw [hmeas_eq, hme.integral_map, integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt]
  have hRHS : ∫ x : F, φ x ∂(haarMeasure F) =
      ∫ u : Fˣ, (mulHaarWeight F u).toReal • φ (u : F) ∂(mulHaar F) := by
    rw [hmeas_eq, hme.integral_map, integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt]
  rw [hLHS, hRHS]
  have hsimp : ∀ u : Fˣ,
      (mulHaarWeight F u).toReal •
        ((((TauCeti.normalizedAbsoluteValue F (u : F) : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) * φ (u : F)⁻¹) =
      (mulHaarWeight F u⁻¹).toReal • φ ((u⁻¹ : Fˣ) : F) := fun u ↦ by
    rw [Units.val_inv_eq_inv_val]
    simp only [mulHaarWeight, Units.val_inv_eq_inv_val, map_inv₀, ENNReal.coe_toReal,
      Complex.real_smul, NNRat.cast_inv, NNReal.coe_inv, Complex.ofReal_inv, Complex.ofReal_pow]
    have hcast : (((TauCeti.normalizedAbsoluteValue F (u : F) : ℝ≥0) : ℝ) : ℂ) =
        ((TauCeti.normalizedAbsoluteValue F (u : F) : ℝ) : ℂ) := by norm_cast
    rw [hcast]
    have hne : ((TauCeti.normalizedAbsoluteValue F (u : F) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by
        exact_mod_cast (TauCeti.normalizedAbsoluteValue F).ne_zero_iff.mpr u.ne_zero)
    field_simp [hne]
  simp_rw [hsimp]
  exact integral_inv_eq_self (fun u : Fˣ ↦ (mulHaarWeight F u).toReal • φ (u : F)) (mulHaar F)

private lemma bruhatRestrict_integrable_dualLinked [MeasurableSpace F] [BorelSpace F]
    (χ : SmoothGL1Char F)
    (f : principalSeriesGL2Carrier (F := F)
      (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ)) :
    Integrable (bruhatRestrict f) (haarMeasure F) := by
  let _ : MeasurableSpace Fˣ := borel Fˣ
  have _ : BorelSpace Fˣ := ⟨rfl⟩
  have _ : (mulHaar F).IsInvInvariant := isInvInvariant_mulHaar F
  obtain ⟨N, hN⟩ := bruhatRestrict_asymptotic f
  let B : Set F := valBall F (-N)
  have hB_open : IsOpen B := isOpen_valBall (-N)
  have hB_comp : IsCompact B := isCompact_valBall (-N)
  have h1 : Integrable (B.indicator (bruhatRestrict f)) (haarMeasure F) := by
    have hmem : B.indicator (bruhatRestrict f) ∈ schwartzSpace F := by
      rw [mem_schwartzSpace_iff]
      refine ⟨?_,
        HasCompactSupport.of_support_subset_isCompact hB_comp Set.support_indicator_subset⟩
      rw [IsLocallyConstant.iff_eventually_eq]; intro x
      by_cases hx : x ∈ B
      · filter_upwards [hB_open.mem_nhds hx, (bruhatRestrict_isLocallyConstant f).eventually_eq x]
          with y hy hfy
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx, hfy]
      · filter_upwards [hB_comp.isClosed.isOpen_compl.mem_nhds hx] with y hy
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
    exact schwartz_integrable hmem
  have h2 : Integrable (Bᶜ.indicator (bruhatRestrict f)) (haarMeasure F) := by
    have htail : Bᶜ.indicator (bruhatRestrict f) =
        (evOne _ _ f * (χ.1 ((gl1MulEquivUnits F).symm (-1 : Fˣ)) : ℂ)) •
          Bᶜ.indicator (fun x : F ↦ (((TauCeti.normalizedAbsoluteValue F x : ℝ)⁻¹ ^ 2 : ℝ) : ℂ))
            := by
      funext x; by_cases hx : x ∈ B
      · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      · have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ zero_mem_valBall (-N))
        let u : Fˣ := Units.mk0 x hx0
        have hfu := hN u hx
        simp only [Set.indicator_of_mem (Set.mem_compl hx), Pi.smul_apply, smul_eq_mul,
          nuHalfShift_val, MonoidHom.mul_apply, Units.val_mul] at hfu ⊢
        rw [show x = (u : F) from rfl, hfu]
        have hχinv : ((χ.1 ((gl1MulEquivUnits F).symm u) : ℂ))⁻¹ *
            (χ.1 ((gl1MulEquivUnits F).symm u) : ℂ) = 1 :=
          inv_mul_cancel₀ (Units.ne_zero _)
        have hnu_neg1 :
            (nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm (-1 : Fˣ)) : ℂ) = 1 := by
          rw [nuComplexChar_gl1_neg_unit, Units.val_one]
        have hnu_u :
            ((nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm u) : ℂ))⁻¹ *
              (nuComplexChar F 1 (-(1 / 2 : ℂ)) ((gl1MulEquivUnits F).symm u) : ℂ) =
            (((TauCeti.normalizedAbsoluteValue F (u : F) : ℝ)⁻¹ : ℝ) : ℂ) := by
          rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, ← MonoidHom.inv_apply,
            ← nuComplexChar_neg, ← MonoidHom.mul_apply, ← nuComplexChar_add,
            show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = (-1 : ℂ) by ring, nuComplexChar_gl1_neg_one]
        rw [hnu_neg1, one_mul, mul_inv]
        have hprod :
            (((TauCeti.normalizedAbsoluteValue F x : ℝ)⁻¹ : ℝ) : ℂ) *
              (((TauCeti.normalizedAbsoluteValue F x : ℝ)⁻¹ : ℝ) : ℂ) =
            (((TauCeti.normalizedAbsoluteValue F x : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        have hgoal :
            (((TauCeti.normalizedAbsoluteValue F (u : F) : ℝ)⁻¹ : ℝ) : ℂ) *
              (χ.1 ((gl1MulEquivUnits F).symm (-1 : Fˣ)) : ℂ) *
              (((nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm u) : ℂ))⁻¹ *
                (χ.1 ((gl1MulEquivUnits F).symm u) : ℂ)⁻¹) *
              ((nuComplexChar F 1 (-(1 / 2 : ℂ)) ((gl1MulEquivUnits F).symm u) : ℂ) *
                (χ.1 ((gl1MulEquivUnits F).symm u) : ℂ)) *
              evOne _ _ f =
            evOne _ _ f * (χ.1 ((gl1MulEquivUnits F).symm (-1 : Fˣ)) : ℂ) *
              (((TauCeti.normalizedAbsoluteValue F (u : F) : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
          calc _ = evOne _ _ f * (χ.1 ((gl1MulEquivUnits F).symm (-1 : Fˣ)) : ℂ) *
                (((TauCeti.normalizedAbsoluteValue F (u : F) : ℝ)⁻¹ : ℝ) : ℂ) *
                (((nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm u) : ℂ))⁻¹ *
                  (nuComplexChar F 1 (-(1 / 2 : ℂ)) ((gl1MulEquivUnits F).symm u) : ℂ)) *
                ((χ.1 ((gl1MulEquivUnits F).symm u) : ℂ)⁻¹ *
                  (χ.1 ((gl1MulEquivUnits F).symm u) : ℂ)) := by ring
            _ = evOne _ _ f * (χ.1 ((gl1MulEquivUnits F).symm (-1 : Fˣ)) : ℂ) *
                ((((TauCeti.normalizedAbsoluteValue F (u : F) : ℝ)⁻¹ : ℝ) : ℂ) *
                  (((TauCeti.normalizedAbsoluteValue F (u : F) : ℝ)⁻¹ : ℝ) : ℂ)) := by
              rw [hnu_u, hχinv, mul_one]; ring
            _ = _ := by rw [show (u : F) = x from rfl, hprod]
        exact hgoal
    rw [htail]
    refine Integrable.smul _ ?_
    have hme := measurableEmbedding_unitsVal F
    have hlc : IsLocallyConstant
        (Bᶜ.indicator (fun x : F ↦ (((TauCeti.normalizedAbsoluteValue F x : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)))
          := by
      rw [IsLocallyConstant.iff_eventually_eq]; intro x
      by_cases hx : x ∈ B
      · filter_upwards [hB_open.mem_nhds hx] with y hy
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy),
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      · have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ zero_mem_valBall (-N))
        let u : Fˣ := Units.mk0 x hx0
        let n : ℤ := (normalizedValuation F u).toAdd
        have hxs : x ∈ valSphere F n := by
          rw [mem_valSphere_iff_normalizedAbsoluteValue_eq]
          exact normalizedAbsoluteValue_coe u
        filter_upwards [hB_comp.isClosed.isOpen_compl.mem_nhds hx,
          (isOpen_valSphere F n).mem_nhds hxs] with y hy hys
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx,
          (mem_valSphere_iff_normalizedAbsoluteValue_eq (F := F)).mp hys,
          (mem_valSphere_iff_normalizedAbsoluteValue_eq (F := F)).mp hxs]
    have hmeas : AEStronglyMeasurable
        (Bᶜ.indicator (fun x : F ↦ (((TauCeti.normalizedAbsoluteValue F x : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)))
        (haarMeasure F) := hlc.continuous.measurable.aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, haarMeasure_eq_map_unitsVal_withDensity F,
      lintegral_map' hlc.continuous.measurable.eNorm.aemeasurable hme.measurable.aemeasurable]
    have hd_meas : Measurable (mulHaarWeight F) := measurable_mulHaarWeight F
    change ∫⁻ a : Fˣ,
      ((fun x ↦ ‖Bᶜ.indicator (fun x ↦
        (((TauCeti.normalizedAbsoluteValue F x : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)) x‖ₑ) ∘ Units.val) a
        ∂((mulHaar F).withDensity (mulHaarWeight F)) < ⊤
    rw [lintegral_withDensity_eq_lintegral_mul _ hd_meas
      (hlc.continuous.measurable.eNorm.comp hme.measurable)]
    have hpt : ∀ u : Fˣ,
        mulHaarWeight F u * ‖Bᶜ.indicator (fun x : F ↦
          (((TauCeti.normalizedAbsoluteValue F x : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)) (u : F)‖ₑ ≤
        mulHaarWeight F u⁻¹ *
          (valBall F (N + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((u⁻¹ : Fˣ) : F) :=
          fun u ↦ by
      by_cases hu : (u : F) ∈ B
      · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hu)]
      · have hinv_in : ((u⁻¹ : Fˣ) : F) ∈ valBall F (N + 1) := by
          rw [mem_valBall_iff_normalizedAbsoluteValue_le, normalizedAbsoluteValue_coe,
            map_inv, toAdd_inv]
          have hq : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by
            exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
          have hlt : (normalizedValuation F u).toAdd < -N := by
            by_contra hge; apply hu; rw [mem_valBall_iff_normalizedAbsoluteValue_le,
              normalizedAbsoluteValue_coe]; exact zpow_le_zpow_right₀ hq.le (by omega)
          exact zpow_le_zpow_right₀ hq.le (by omega)
        rw [Set.indicator_of_mem (Set.mem_compl hu), Set.indicator_of_mem hinv_in, mul_one]
        have hu_nn : (TauCeti.normalizedAbsoluteValue F (u : F) : ℝ≥0) ≠ 0 := by
          exact_mod_cast (TauCeti.normalizedAbsoluteValue F).ne_zero_iff.mpr u.ne_zero
        have henorm :
            ‖(((TauCeti.normalizedAbsoluteValue F (u : F) : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)‖ₑ =
            (mulHaarWeight F u)⁻¹ ^ 2 := by
          rw [eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg (by positivity),
            mulHaarWeight, ← ENNReal.coe_inv hu_nn, ← ENNReal.coe_pow]
          congr 1
        rw [henorm, mulHaarWeight_inv, sq, ← mul_assoc,
          ENNReal.mul_inv_cancel (mulHaarWeight_ne_zero F u) (mulHaarWeight_ne_top F u), one_mul]
    calc ∫⁻ u : Fˣ, mulHaarWeight F u * ‖Bᶜ.indicator _ (u : F)‖ₑ ∂(mulHaar F)
      _ ≤ ∫⁻ u : Fˣ, mulHaarWeight F u⁻¹ *
            (valBall F (N + 1)).indicator (fun _ ↦ 1) ((u⁻¹ : Fˣ) : F)
          ∂(mulHaar F) := lintegral_mono hpt
      _ = ∫⁻ u : Fˣ, mulHaarWeight F u * (valBall F (N + 1)).indicator (fun _ ↦ 1) (u : F)
          ∂(mulHaar F) :=
        lintegral_inv_eq_self (fun u : Fˣ ↦ mulHaarWeight F u * (valBall F (N +
          1)).indicator (fun _ ↦ 1) (u : F))
      _ = haarMeasure F (valBall F (N + 1)) := by
        symm
        rw [← one_mul (haarMeasure F _),
          ← lintegral_indicator_const (isOpen_valBall (N + 1)).measurableSet,
          haarMeasure_eq_map_unitsVal_withDensity F,
          lintegral_map' (measurable_const.indicator
            (isOpen_valBall (N + 1)).measurableSet).aemeasurable hme.measurable.aemeasurable]
        change ∫⁻ a : Fˣ,
          (((valBall F (N + 1)).indicator fun _ ↦ (1 : ℝ≥0∞)) ∘ Units.val) a
            ∂((mulHaar F).withDensity (mulHaarWeight F)) = _
        rw [lintegral_withDensity_eq_lintegral_mul _ hd_meas
          ((measurable_const.indicator (isOpen_valBall (N + 1)).measurableSet).comp
            hme.measurable)]
        rfl
      _ < ⊤ := (isCompact_valBall (N + 1)).measure_lt_top
  have hsum : bruhatRestrict f =
    B.indicator (bruhatRestrict f) + Bᶜ.indicator (bruhatRestrict f) := by
    funext x; by_cases hx : x ∈ B <;> simp [hx]
  rw [hsum]; exact h1.add h2

private noncomputable def dualLinkedIntLinearMap [MeasurableSpace F] [BorelSpace F]
    (χ : SmoothGL1Char F) :
    principalSeriesGL2Carrier (F := F)
      (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ) →ₗ[ℂ] ℂ where
  toFun f := ∫ x : F, bruhatRestrict f x ∂(haarMeasure F)
  map_add' f₁ f₂ := by
    rw [bruhatRestrict_add]
    exact integral_add (bruhatRestrict_integrable_dualLinked F χ f₁)
      (bruhatRestrict_integrable_dualLinked F χ f₂)
  map_smul' c f := by
    rw [bruhatRestrict_smul]; simp [integral_const_mul]

/-- The canonical $\mathrm{GL}_2(F)$-equivariant Haar-integral surjection
$\mathrm{Ind}_{B_2}^{\mathrm{GL}_2}(\nu^{1/2}\chi \boxtimes \nu^{-1/2}\chi) \to \chi \circ \det$
given by $f \mapsto \int_F f(w u(x))\,dx$. -/
noncomputable def dualLinkedIntMap (χ : SmoothGL1Char F) :
    Representation.IntertwiningMap
      (principalSeriesGL2 F (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ))
      (detCharRepGL2 F χ) where
  toLinearMap :=
    let _ : MeasurableSpace F := borel F
    have _ : BorelSpace F := ⟨rfl⟩
    dualLinkedIntLinearMap F χ
  isIntertwining' g := by
    let _ : MeasurableSpace F := borel F
    have _ : BorelSpace F := ⟨rfl⟩
    let I := dualLinkedIntLinearMap F χ
    have hI_unip : ∀ (b : F) (f : _), I (principalSeriesGL2 F _ _ (gl2Unipotent b) f) =
        (detCharGL2 F χ (gl2Unipotent b) : ℂ) * I f := fun b f ↦ by
      change ∫ x : F, bruhatRestrict (principalSeriesGL2 F _ _ (gl2Unipotent b) f) x
          ∂(haarMeasure F) =
        (detCharGL2 F χ (gl2Unipotent b) : ℂ) * ∫ x : F, bruhatRestrict f x ∂(haarMeasure F)
      simp only [detCharGL2_apply, det_gl2Unipotent, map_one, Units.val_one, one_mul,
        bruhatRestrict_unipotent]
      exact integral_add_right_eq_self (bruhatRestrict f) b
    have hI_diag : ∀ (a d : Fˣ) (f : _), I (principalSeriesGL2 F _ _ (gl2Diag a d) f) =
        (detCharGL2 F χ (gl2Diag a d) : ℂ) * I f := fun a d f ↦ by
      change ∫ x : F, bruhatRestrict (principalSeriesGL2 F _ _ (gl2Diag a d) f) x
          ∂(haarMeasure F) =
        (detCharGL2 F χ (gl2Diag a d) : ℂ) * ∫ x : F, bruhatRestrict f x ∂(haarMeasure F)
      have hres : bruhatRestrict (principalSeriesGL2 F _ _ (gl2Diag a d) f) =
          fun x ↦ (borelIndChar (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ)
            ⟨gl2Diag d a, gl2Diag_mem_twoBlockParabolic d a⟩ : ℂ) *
            bruhatRestrict f (((a⁻¹ * d : Fˣ) : F) * x) := funext fun x ↦ by
        rw [bruhatRestrict_diag]; simp [Units.val_inv_eq_inv_val, mul_assoc]
      rw [hres, integral_const_mul]
      have hcov : ∫ x : F, bruhatRestrict f (((a⁻¹ * d : Fˣ) : F) * x) ∂(haarMeasure F) =
          (((TauCeti.normalizedAbsoluteValue F (((a⁻¹ * d : Fˣ) : F)) : ℝ)⁻¹ : ℝ) : ℂ) *
            ∫ x : F, bruhatRestrict f x ∂(haarMeasure F) := by
        let t : Fˣ := a⁻¹ * d
        have hsc : Measure.map (fun x : F ↦ (t : F) * x) (haarMeasure F) =
            (((TauCeti.normalizedAbsoluteValue F (t : F) : ℝ≥0)⁻¹ : ℝ≥0)
              : ℝ≥0∞) • haarMeasure F := by
          refine Measure.ext fun s hs ↦ ?_
          rw [Measure.map_apply (continuous_const_mul (t : F)).measurable hs,
            show (fun x : F ↦ (t : F) * x) ⁻¹' s = ((t⁻¹ : Fˣ) : F) • s by
              ext x; simp only [Set.mem_preimage, Set.mem_smul_set]
              exact ⟨fun hx ↦ ⟨(t : F) * x, hx, by simp⟩,
                by rintro ⟨y, hy, rfl⟩; simpa using hy⟩,
            haarMeasure_smul_units, Units.val_inv_eq_inv_val, map_inv₀]
          simp only [smul_apply, smul_eq_mul]
          congr 1
          norm_cast
        let hhe := (Homeomorph.mulLeft₀ (t : F) t.ne_zero).toMeasurableEquiv
        have h1 : ∫ y : F, bruhatRestrict f y ∂(Measure.map hhe (haarMeasure F)) =
            ∫ x : F, bruhatRestrict f (hhe x) ∂(haarMeasure F) :=
          integral_map_equiv hhe (bruhatRestrict f)
        change ∫ x : F, bruhatRestrict f (hhe x) ∂(haarMeasure F) = _
        rw [← h1, show Measure.map hhe (haarMeasure F) =
            Measure.map (fun x : F ↦ (t : F) * x) (haarMeasure F) from rfl,
          hsc, integral_smul_measure, ENNReal.coe_toReal, NNReal.coe_inv, Complex.real_smul]
        congr 1
      rw [hcov, ← mul_assoc]
      congr 1
      rw [borelIndChar_diag]
      simp only [nuHalfShift_val, detCharGL2_apply, det_gl2Diag, map_mul, MonoidHom.mul_apply,
        Units.val_mul, Units.val_inv_eq_inv_val, map_inv₀]
      have hnu_d :
          (nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm d) : ℂ) *
            (nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm d) : ℂ) =
          ((TauCeti.normalizedAbsoluteValue F (d : F) : ℝ) : ℂ) := by
        rw [← Units.val_mul, ← MonoidHom.mul_apply, ← nuComplexChar_add, add_halves,
          show (1 : ℂ) = ((1 : ℝ) : ℂ) from by norm_num, coe_nuComplexChar_ofReal,
          Real.rpow_one, nuChar_gl1_symm]
      have hnu_a :
          (nuComplexChar F 1 (-(1 / 2 : ℂ)) ((gl1MulEquivUnits F).symm a) : ℂ) *
            (nuComplexChar F 1 (-(1 / 2 : ℂ)) ((gl1MulEquivUnits F).symm a) : ℂ) =
          (((TauCeti.normalizedAbsoluteValue F (a : F) : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [← Units.val_mul, ← MonoidHom.mul_apply, ← nuComplexChar_add,
          show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = (-1 : ℂ) by ring, nuComplexChar_gl1_neg_one]
      have ha_ne : ((TauCeti.normalizedAbsoluteValue F (a : F) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by
          exact_mod_cast (TauCeti.normalizedAbsoluteValue F).ne_zero_iff.mpr a.ne_zero)
      have hd_ne : ((TauCeti.normalizedAbsoluteValue F (d : F) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by
          exact_mod_cast (TauCeti.normalizedAbsoluteValue F).ne_zero_iff.mpr d.ne_zero)
      calc _ = ((nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm d) : ℂ) *
                (nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm d) : ℂ)) *
              ((nuComplexChar F 1 (-(1 / 2 : ℂ)) ((gl1MulEquivUnits F).symm a) : ℂ) *
                (nuComplexChar F 1 (-(1 / 2 : ℂ)) ((gl1MulEquivUnits F).symm a) : ℂ)) *
              (((TauCeti.normalizedAbsoluteValue F (a : F) : ℝ) *
                (TauCeti.normalizedAbsoluteValue F (d : F) : ℝ)⁻¹ : ℝ) : ℂ) *
              ((χ.1 ((gl1MulEquivUnits F).symm a) : ℂ) *
                (χ.1 ((gl1MulEquivUnits F).symm d) : ℂ)) := by
            push_cast; rw [mul_inv, inv_inv]; ring
        _ = _ := by
            rw [hnu_d, hnu_a]; push_cast
            field_simp [ha_ne, hd_ne]
            exact div_self (mul_ne_zero hd_ne ha_ne)
    have hI_weyl : ∀ f, I (principalSeriesGL2 F _ _ gl2Weyl f) =
        (detCharGL2 F χ gl2Weyl : ℂ) * I f := fun f ↦ by
      change ∫ x : F, bruhatRestrict (principalSeriesGL2 F _ _ gl2Weyl f) x ∂(haarMeasure F) =
        (detCharGL2 F χ gl2Weyl : ℂ) * ∫ x : F, bruhatRestrict f x ∂(haarMeasure F)
      simp only [detCharGL2_apply, det_gl2Weyl]
      have hae : bruhatRestrict (principalSeriesGL2 F _ _ gl2Weyl f) =ᵐ[haarMeasure F]
          fun x : F ↦ (χ.1 ((gl1MulEquivUnits F).symm (-1 : Fˣ)) : ℂ) *
            ((((TauCeti.normalizedAbsoluteValue F x : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) *
              bruhatRestrict f x⁻¹) := by
        have hne0 : ∀ᵐ x : F ∂(haarMeasure F), x ≠ 0 := by
          rw [ae_iff]
          simpa using haarMeasure_singleton_zero F
        filter_upwards [hne0] with x hx
        let u : Fˣ := Units.mk0 x hx
        have hres := bruhatRestrict_weyl_of_ne_zero f u
        simp only [nuHalfShift_val, MonoidHom.mul_apply, Units.val_mul] at hres
        rw [show (u : F) = x from rfl] at hres
        rw [hres]
        have hχinv : ((χ.1 ((gl1MulEquivUnits F).symm u) : ℂ))⁻¹ *
            (χ.1 ((gl1MulEquivUnits F).symm u) : ℂ) = 1 :=
          inv_mul_cancel₀ (Units.ne_zero _)
        have hnu_neg1 :
            (nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm (-1 : Fˣ)) : ℂ) = 1 := by
          rw [nuComplexChar_gl1_neg_unit, Units.val_one]
        have hnu_u :
            ((nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm u) : ℂ))⁻¹ *
              (nuComplexChar F 1 (-(1 / 2 : ℂ)) ((gl1MulEquivUnits F).symm u) : ℂ) =
            (((TauCeti.normalizedAbsoluteValue F x : ℝ)⁻¹ : ℝ) : ℂ) := by
          rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, ← MonoidHom.inv_apply,
            ← nuComplexChar_neg, ← MonoidHom.mul_apply, ← nuComplexChar_add,
            show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = (-1 : ℂ) by ring, nuComplexChar_gl1_neg_one]; rfl
        rw [hnu_neg1, one_mul, mul_inv]
        have hprod :
            (((TauCeti.normalizedAbsoluteValue F x : ℝ)⁻¹ : ℝ) : ℂ) *
              (((TauCeti.normalizedAbsoluteValue F x : ℝ)⁻¹ : ℝ) : ℂ) =
            (((TauCeti.normalizedAbsoluteValue F x : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        calc _ = (χ.1 ((gl1MulEquivUnits F).symm (-1 : Fˣ)) : ℂ) *
              ((((TauCeti.normalizedAbsoluteValue F x : ℝ)⁻¹ : ℝ) : ℂ) *
                (((nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm u) : ℂ))⁻¹ *
                  (nuComplexChar F 1 (-(1 / 2 : ℂ)) ((gl1MulEquivUnits F).symm u) : ℂ))) *
              ((χ.1 ((gl1MulEquivUnits F).symm u) : ℂ)⁻¹ *
                (χ.1 ((gl1MulEquivUnits F).symm u) : ℂ)) *
              bruhatRestrict f x⁻¹ := by ring
          _ = _ := by rw [hnu_u, hχinv, mul_one, hprod]; ring
      rw [integral_congr_ae hae, integral_const_mul, integral_inv_sq_mul_inv F]
    refine LinearMap.ext fun f ↦ ?_
    change I (principalSeriesGL2 F _ _ g f) = (detCharGL2 F χ g : ℂ) * I f
    rcases gl2_bruhat_decomp g with hp | ⟨p, hp, x, rfl⟩
    · obtain ⟨a, d, y, rfl⟩ := twoBlockParabolic_eq_diag_mul_unipotent hp
      rw [map_mul, mul_apply_eq_comp, hI_diag, hI_unip, map_mul, Units.val_mul, mul_assoc]
    · obtain ⟨a, d, y, rfl⟩ := twoBlockParabolic_eq_diag_mul_unipotent hp
      rw [map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
        mul_apply_eq_comp, hI_diag, hI_unip, hI_weyl, hI_unip, map_mul, map_mul, map_mul,
        Units.val_mul, Units.val_mul, Units.val_mul]
      ring

lemma dualLinkedIntMap_apply [MeasurableSpace F] [BorelSpace F] (χ : SmoothGL1Char F)
    (f : principalSeriesGL2Carrier (F := F)
      (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ)) :
    dualLinkedIntMap F χ f = ∫ x : F, bruhatRestrict f x ∂(haarMeasure F) := by
  have hms : (‹MeasurableSpace F› : MeasurableSpace F) = borel F := BorelSpace.measurable_eq
  subst hms
  rfl

lemma dualLinkedIntMap_surjective (χ : SmoothGL1Char F) :
    Function.Surjective (dualLinkedIntMap F χ) := by
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  let φB0 : schwartzSpace F := ⟨(valBall F 0).indicator (fun _ ↦ (1 : ℂ)),
    schwartz_indicator_isCompact_isOpen (isCompact_valBall 0) (isOpen_valBall 0) 1⟩
  let f₀ := bruhatExtend (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ) φB0
  have hf₀ : dualLinkedIntMap F χ f₀ = 1 := by
    rw [dualLinkedIntMap_apply, bruhatRestrict_bruhatExtend]
    change ∫ x : F, (valBall F 0).indicator (fun _ ↦ (1 : ℂ)) x ∂(haarMeasure F) = 1
    rw [integral_indicator_const _ (isOpen_valBall 0).measurableSet, Complex.real_smul,
      mul_one, Measure.real, valBall_zero, haarMeasure_integer]
    simp
  exact fun z ↦ ⟨z • f₀, by rw [map_smul, hf₀, smul_eq_mul, mul_one]⟩

/-- The canonical codimension-$1$ subrepresentation of the dual-linked principal series
$\mathrm{Ind}_{B_2}^{\mathrm{GL}_2}(\nu^{1/2}\chi \boxtimes \nu^{-1/2}\chi)$, defined as the
kernel of `dualLinkedIntMap F χ`. -/
noncomputable def dualLinkedSubrepGL2 (χ : SmoothGL1Char F) :
    Subrepresentation
      (principalSeriesGL2 F (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ)) where
  toSubmodule := LinearMap.ker (dualLinkedIntMap F χ).toLinearMap
  apply_mem_toSubmodule g v hv := by
    change dualLinkedIntMap F χ (principalSeriesGL2 F _ _ g v) = 0
    have hint : dualLinkedIntMap F χ (principalSeriesGL2 F _ _ g v) =
        detCharRepGL2 F χ g (dualLinkedIntMap F χ v) :=
      LinearMap.congr_fun ((dualLinkedIntMap F χ).isIntertwining' g) v
    rw [hint, show dualLinkedIntMap F χ v = 0 from hv, map_zero]

@[simp] lemma mem_dualLinkedSubrepGL2_iff (χ : SmoothGL1Char F)
    (f : principalSeriesGL2Carrier (F := F)
      (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ)) :
    f ∈ dualLinkedSubrepGL2 F χ ↔ dualLinkedIntMap F χ f = 0 := Iff.rfl

private lemma exists_dualLinked_zero_int_section [MeasurableSpace F] [BorelSpace F]
    (χ : SmoothGL1Char F) :
    ∃ g₀ : principalSeriesGL2Carrier (F := F)
      (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ),
      evOne _ _ g₀ = 0 ∧
      (∫ x : F, bruhatRestrict g₀ x ∂(haarMeasure F) = 0) ∧
      bruhatRestrict g₀ 0 = 1 := by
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
    schwartz_indicator_isCompact_isOpen (isCompact_valBall 0) (isOpen_valBall 0) 1⟩
  let φB1 : schwartzSpace F := ⟨((ϖ⁻¹ : F) +ᵥ valBall F 0).indicator (fun _ ↦ (1 : ℂ)),
    schwartz_indicator_isCompact_isOpen ((isCompact_valBall 0).vadd _)
      ((isOpen_valBall 0).vadd _) 1⟩
  let g₀ := bruhatExtend (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ) (φB0 - φB1)
  refine ⟨g₀, evOne_bruhatExtend _ _ _, ?_, ?_⟩
  · rw [bruhatRestrict_bruhatExtend]
    change ∫ x : F, (φB0.1 x - φB1.1 x) ∂(haarMeasure F) = 0
    rw [integral_sub (schwartz_integrable φB0.2) (schwartz_integrable φB1.2),
      integral_indicator_const _ (isOpen_valBall 0).measurableSet,
      integral_indicator_const _ ((isOpen_valBall 0).vadd _).measurableSet]
    simp [Measure.real, measure_vadd]
  · rw [bruhatRestrict_bruhatExtend]
    have h0not : (0 : F) ∉ (ϖ⁻¹ : F) +ᵥ valBall F 0 := fun ⟨d, hd, h0d⟩ ↦ by
      dsimp only [vadd_eq_add] at h0d
      exact hϖ_not ((show (ϖ⁻¹ : F) = -d by linear_combination h0d) ▸ neg_mem_valBall hd)
    have h1 : φB0.1 0 = 1 := Set.indicator_of_mem (zero_mem_valBall 0) (fun _ ↦ (1 : ℂ))
    have h2 : φB1.1 0 = 0 := Set.indicator_of_notMem h0not (fun _ ↦ (1 : ℂ))
    change φB0.1 0 - φB1.1 0 = 1; rw [h1, h2, sub_zero]

private lemma dualLinkedSubrepGL2_ne_bot (χ : SmoothGL1Char F) : dualLinkedSubrepGL2 F χ ≠ ⊥ := by
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  obtain ⟨f₀, _, hf₀_int, hf₀_at0⟩ := exists_dualLinked_zero_int_section F χ
  have hf₀_mem : f₀ ∈ (dualLinkedSubrepGL2 F χ).toSubmodule := by
    change dualLinkedIntMap F χ f₀ = 0; rw [dualLinkedIntMap_apply, hf₀_int]
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
    have hres : bruhatRestrict f₀ 0 = 0 := by rw [h0]; rfl
    exact one_ne_zero (hf₀_at0.symm.trans hres)
  intro hb
  rw [congrArg Subrepresentation.toSubmodule hb] at hf₀_mem
  exact hf₀_ne ((Submodule.mem_bot ℂ).mp hf₀_mem)

private lemma dualLinkedSubrepGL2_ne_top (χ : SmoothGL1Char F) : dualLinkedSubrepGL2 F χ ≠ ⊤ := by
  intro ht
  obtain ⟨f, hf1⟩ := dualLinkedIntMap_surjective F χ 1
  have hmem : f ∈ (dualLinkedSubrepGL2 F χ).toSubmodule := by
    rw [congrArg Subrepresentation.toSubmodule ht]; trivial
  have h0 : dualLinkedIntMap F χ f = 0 := hmem
  exact one_ne_zero (hf1.symm.trans h0)

/-- **Unique proper subrepresentation in the dual-linked regime:** `dualLinkedSubrepGL2 F χ` is the
unique proper nonzero subrepresentation of
$\mathrm{Ind}_{B_2}^{\mathrm{GL}_2}(\nu^{1/2}\chi \boxtimes \nu^{-1/2}\chi)$. -/
theorem unique_proper_subrep_principalSeriesGL2_dualLinked (χ : SmoothGL1Char F)
    (S : Subrepresentation
      (principalSeriesGL2 F (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ)))
    (hbot : S ≠ ⊥) (htop : S ≠ ⊤) :
    S = dualLinkedSubrepGL2 F χ := by
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  rcases subrep_principalSeriesGL2_trichotomy S with rfl | rfl | ⟨hlink, _⟩ | ⟨_, hzero⟩
  · exact absurd rfl hbot
  · exact absurd rfl htop
  · exact absurd hlink (nuHalfShift_neg_half_ne_nu_pos_half F χ)
  · obtain ⟨g₀, hg₀_ev, hg₀_int, hg₀_at0⟩ := exists_dualLinked_zero_int_section F χ
    have hg₀S : g₀ ∈ S.toSubmodule := (hzero g₀ hg₀_ev).mpr hg₀_int
    have hg₀K : g₀ ∈ (dualLinkedSubrepGL2 F χ).toSubmodule := by
      change dualLinkedIntMap F χ g₀ = 0; rw [dualLinkedIntMap_apply, hg₀_int]
    let h₀ := principalSeriesGL2 F (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ)
      gl2Weyl g₀
    have hh₀S : h₀ ∈ S.toSubmodule := S.apply_mem_toSubmodule gl2Weyl hg₀S
    have hh₀K : h₀ ∈ (dualLinkedSubrepGL2 F χ).toSubmodule :=
      (dualLinkedSubrepGL2 F χ).apply_mem_toSubmodule gl2Weyl hg₀K
    have hh₀_ev : evOne _ _ h₀ = 1 := by
      change TensorProduct.lid ℂ ℂ (g₀.1 (1 * gl2Weyl)) = 1
      rw [one_mul, show gl2Weyl = gl2Weyl * gl2Unipotent (0 : F) by simp]
      exact hg₀_at0
    refine Subrepresentation.toSubmodule_injective (Submodule.ext fun f ↦ ?_)
    have hdiff_ev : evOne _ _ (f - evOne _ _ f • h₀) = 0 := by
      rw [map_sub, map_smul, hh₀_ev, smul_eq_mul, mul_one, sub_self]
    have hSiff : f ∈ S.toSubmodule ↔ f - evOne _ _ f • h₀ ∈ S.toSubmodule :=
      ⟨fun hf ↦ S.toSubmodule.sub_mem hf (S.toSubmodule.smul_mem _ hh₀S),
       fun hd ↦ by
         convert S.toSubmodule.add_mem hd (S.toSubmodule.smul_mem (evOne _ _ f) hh₀S) using 1
         abel⟩
    have hKiff : f ∈ (dualLinkedSubrepGL2 F χ).toSubmodule ↔
        f - evOne _ _ f • h₀ ∈ (dualLinkedSubrepGL2 F χ).toSubmodule :=
      ⟨fun hf ↦ (dualLinkedSubrepGL2 F χ).toSubmodule.sub_mem hf
          ((dualLinkedSubrepGL2 F χ).toSubmodule.smul_mem _ hh₀K),
       fun hd ↦ by
         convert (dualLinkedSubrepGL2 F χ).toSubmodule.add_mem hd
           ((dualLinkedSubrepGL2 F χ).toSubmodule.smul_mem (evOne _ _ f) hh₀K) using 1
         abel⟩
    rw [hSiff, hKiff]
    change f - evOne _ _ f • h₀ ∈ S ↔ dualLinkedIntMap F χ (f - evOne _ _ f • h₀) = 0
    rw [hzero _ hdiff_ev, dualLinkedIntMap_apply]

/-- Arbitrary-parameter form of `unique_proper_subrep_principalSeriesGL2_dualLinked`: whenever
$\chi_1 = \nu\chi_2$, `principalSeriesGL2 F χ₁ χ₂` has a unique proper nonzero subrepresentation. -/
theorem existsUnique_proper_subrep_principalSeriesGL2_dualLinked {χ₁ χ₂ : SmoothGL1Char F}
    (hdual : χ₁.1 = nuComplexChar F 1 1 * χ₂.1) :
    ∃! S : Subrepresentation (principalSeriesGL2 F χ₁ χ₂), S ≠ ⊥ ∧ S ≠ ⊤ := by
  rcases show ∃ χ : SmoothGL1Char F,
      χ₁ = nuHalfShift (1 / 2 : ℂ) χ ∧ χ₂ = nuHalfShift (-(1 / 2 : ℂ)) χ from
    ⟨nuHalfShift (1 / 2 : ℂ) χ₂, Subtype.ext <| by
      simp only [nuHalfShift_val, ← mul_assoc, ← nuComplexChar_add, add_halves]
      exact hdual,
      by simp [nuHalfShift_add, neg_add_cancel]⟩ with ⟨χ, rfl, rfl⟩
  exact ⟨dualLinkedSubrepGL2 F χ,
    ⟨dualLinkedSubrepGL2_ne_bot F χ, dualLinkedSubrepGL2_ne_top F χ⟩,
    fun S ⟨hb, ht⟩ ↦ unique_proper_subrep_principalSeriesGL2_dualLinked F χ S hb ht⟩

/-- **Irreducibility of the dual-linked subrepresentation `dualLinkedSubrepGL2 F χ`.** -/
theorem isIrreducible_dualLinkedSubrepGL2 (χ : SmoothGL1Char F) :
    (dualLinkedSubrepGL2 F χ).toRepresentation.IsIrreducible := by
  have hnt : Nontrivial (Subrepresentation (dualLinkedSubrepGL2 F χ).toRepresentation) := by
    refine ⟨⟨⊥, ⊤, fun h ↦ dualLinkedSubrepGL2_ne_bot F χ ?_⟩⟩
    refine Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_)
    have hmem : (⟨v, hv⟩ : (dualLinkedSubrepGL2 F χ).toSubmodule) ∈
        (⊥ : Subrepresentation (dualLinkedSubrepGL2 F χ).toRepresentation).toSubmodule := by
      rw [congrArg Subrepresentation.toSubmodule h]; trivial
    have h0 : (⟨v, hv⟩ : (dualLinkedSubrepGL2 F χ).toSubmodule) = 0 :=
      (Submodule.mem_bot ℂ).mp hmem
    exact congrArg Subtype.val h0
  refine ⟨fun T ↦ ?_⟩
  let P : Subrepresentation
      (principalSeriesGL2 F (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ)) :=
    { toSubmodule := T.toSubmodule.map (dualLinkedSubrepGL2 F χ).toSubmodule.subtype
      apply_mem_toSubmodule := fun g _ ⟨v, hvT, hvx⟩ ↦ by
        subst hvx
        exact ⟨⟨principalSeriesGL2 F _ _ g v.1,
          (dualLinkedSubrepGL2 F χ).apply_mem_toSubmodule g v.2⟩,
          T.apply_mem_toSubmodule g hvT, rfl⟩ }
  have hPle : P ≤ dualLinkedSubrepGL2 F χ := by
    rintro _ ⟨v, _, rfl⟩; exact v.2
  have hPtop : P ≠ ⊤ := fun ht ↦ dualLinkedSubrepGL2_ne_top F χ (top_unique (ht ▸ hPle))
  by_cases hPbot : P = ⊥
  · left
    refine Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_)
    have hvP : v.1 ∈ P.toSubmodule := ⟨v, hv, rfl⟩
    rw [congrArg Subrepresentation.toSubmodule hPbot] at hvP
    have hv0 : v.1 = 0 := (Submodule.mem_bot ℂ).mp hvP
    exact Subtype.ext hv0
  · right
    have hPeq : P = dualLinkedSubrepGL2 F χ :=
      unique_proper_subrep_principalSeriesGL2_dualLinked F χ P hPbot hPtop
    refine Subrepresentation.toSubmodule_injective (Submodule.eq_top_iff'.mpr fun v ↦ ?_)
    have hvP : v.1 ∈ P.toSubmodule := by
      rw [congrArg Subrepresentation.toSubmodule hPeq]; exact v.2
    obtain ⟨w, hwT, hwv⟩ := hvP
    exact (Subtype.ext hwv) ▸ hwT

/-- **Genericity of the dual-linked subrepresentation `dualLinkedSubrepGL2 F χ`.** -/
theorem isGeneric_dualLinkedSubrepGL2 (χ : SmoothGL1Char F) {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryChar ψ) :
    IsGeneric ψ (dualLinkedSubrepGL2 F χ).toRepresentation := by
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  obtain ⟨W, hW⟩ := exists_jacquetWhittaker
    (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ) hψ
  obtain ⟨c, hc_triv, x₀, _, hx₀_ne⟩ := exists_conductor hψ
  let Wres : WhittakerSpace ψ (dualLinkedSubrepGL2 F χ).toRepresentation :=
    { toLinearMap := W.toLinearMap.comp (dualLinkedSubrepGL2 F χ).toSubmodule.subtype
      isIntertwining' := fun u ↦ by
        ext v; exact Representation.IntertwiningMap.isIntertwining _ _ W u v.1 }
  rw [isGeneric_iff, nontrivial_iff_exists_ne 0]
  refine ⟨Wres, fun h0 ↦ ?_⟩
  let φ0 : schwartzSpace F := ⟨(valBall F c).indicator (fun _ ↦ (1 : ℂ)),
    schwartz_indicator_isCompact_isOpen (isCompact_valBall c) (isOpen_valBall c) 1⟩
  let φ1 : schwartzSpace F := ⟨(x₀ +ᵥ valBall F c).indicator (fun _ ↦ (1 : ℂ)),
    schwartz_indicator_isCompact_isOpen ((isCompact_valBall c).vadd _)
      ((isOpen_valBall c).vadd _) 1⟩
  let φ : schwartzSpace F := φ0 - φ1
  let f := bruhatExtend (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ) φ
  have hf_mem : f ∈ (dualLinkedSubrepGL2 F χ).toSubmodule := by
    change dualLinkedIntMap F χ f = 0
    rw [dualLinkedIntMap_apply, bruhatRestrict_bruhatExtend]
    change ∫ x : F, (φ0.1 x - φ1.1 x) ∂(haarMeasure F) = 0
    rw [integral_sub (schwartz_integrable φ0.2) (schwartz_integrable φ1.2),
      integral_indicator_const _ (isOpen_valBall c).measurableSet,
      integral_indicator_const _ ((isOpen_valBall c).vadd _).measurableSet]
    simp [Measure.real, measure_vadd]
  have hval : ∫ x : F, φ.1 x * ψ (-x) ∂(haarMeasure F) = 0 := by
    rw [← hW φ]; change Wres ⟨f, hf_mem⟩ = 0; rw [h0]; rfl
  have hfn0 : (fun x : F ↦ φ0.1 x * ψ (-x)) = (valBall F c).indicator (fun _ ↦ (1 : ℂ)) :=
    funext fun x ↦ by
      by_cases hx : x ∈ valBall F c
      · rw [Set.indicator_of_mem hx (fun _ ↦ (1 : ℂ)),
          show φ0.1 x = 1 from Set.indicator_of_mem hx (fun _ ↦ (1 : ℂ)),
          hc_triv (-x) (neg_mem_valBall hx), mul_one]
      · rw [Set.indicator_of_notMem hx (fun _ ↦ (1 : ℂ)),
          show φ0.1 x = 0 from Set.indicator_of_notMem hx (fun _ ↦ (1 : ℂ)), zero_mul]
  have hfn1 : (fun x : F ↦ φ1.1 x * ψ (-x)) =
      (x₀ +ᵥ valBall F c).indicator (fun _ ↦ ψ (-x₀)) := funext fun x ↦ by
    by_cases hx : x ∈ x₀ +ᵥ valBall F c
    · obtain ⟨d, hd, rfl⟩ := hx
      have hmem : x₀ + d ∈ x₀ +ᵥ valBall F c := ⟨d, hd, rfl⟩
      dsimp only [vadd_eq_add]
      rw [Set.indicator_of_mem hmem (fun _ ↦ ψ (-x₀)),
        show φ1.1 (x₀ + d) = 1 from Set.indicator_of_mem hmem (fun _ ↦ (1 : ℂ)),
        one_mul, neg_add, AddChar.map_add_eq_mul, hc_triv (-d) (neg_mem_valBall hd), mul_one]
    · rw [Set.indicator_of_notMem hx (fun _ ↦ ψ (-x₀)),
        show φ1.1 x = 0 from Set.indicator_of_notMem hx (fun _ ↦ (1 : ℂ)), zero_mul]
  have hsub : ∀ x : F, φ.1 x * ψ (-x) = φ0.1 x * ψ (-x) - φ1.1 x * ψ (-x) := fun x ↦ by
    change (φ0.1 x - φ1.1 x) * ψ (-x) = φ0.1 x * ψ (-x) - φ1.1 x * ψ (-x); ring
  have hint0 : Integrable (fun x : F ↦ φ0.1 x * ψ (-x)) (haarMeasure F) := by
    rw [hfn0]; exact schwartz_integrable φ0.2
  have hint1 : Integrable (fun x : F ↦ φ1.1 x * ψ (-x)) (haarMeasure F) := by
    rw [hfn1]
    exact schwartz_integrable
      (schwartz_indicator_isCompact_isOpen ((isCompact_valBall c).vadd _)
        ((isOpen_valBall c).vadd _) (ψ (-x₀)))
  simp_rw [hsub] at hval
  rw [integral_sub hint0 hint1, hfn0, hfn1,
    integral_indicator_const _ (isOpen_valBall c).measurableSet,
    integral_indicator_const _ ((isOpen_valBall c).vadd _).measurableSet,
    Complex.real_smul, Complex.real_smul, mul_one, Measure.real, Measure.real, measure_vadd,
    haarMeasure_valBall] at hval
  have hfact : ((((Nat.card 𝓀[F] : ℝ≥0∞) ^ c)⁻¹).toReal : ℂ) * (1 - ψ (-x₀)) = 0 := by
    linear_combination hval
  have hpos : ((((Nat.card 𝓀[F] : ℝ≥0∞) ^ c)⁻¹).toReal : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (ne_of_gt ?_)
    have hq0 : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
    have hqtop : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    exact ENNReal.toReal_pos
      (ENNReal.inv_ne_zero.mpr (ENNReal.zpow_lt_top hq0 hqtop _).ne)
      (ENNReal.inv_ne_top.mpr (ENNReal.zpow_pos hq0 hqtop _).ne')
  have hne : 1 - ψ (-x₀) ≠ 0 := fun h1 ↦ hx₀_ne (by
    have hneg : ψ (-x₀) = 1 := (sub_eq_zero.mp h1).symm
    have hprod : ψ x₀ * ψ (-x₀) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rwa [hneg, mul_one] at hprod)
  exact (mul_ne_zero hpos hne) hfact

/-- Equivalence between the $1$-dimensional quotient of the dual-linked principal series by
`dualLinkedSubrepGL2 F χ` and the non-generic determinant character representation
`detCharRepGL2 F χ`. -/
noncomputable def dualLinkedQuotientEquiv (χ : SmoothGL1Char F) :
    (dualLinkedSubrepGL2 F χ).quotient.Equiv (detCharRepGL2 F χ) where
  toLinearEquiv :=
    LinearEquiv.ofBijective
      ((dualLinkedSubrepGL2 F χ).toSubmodule.liftQ (dualLinkedIntMap F χ).toLinearMap le_rfl)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
        fun z ↦ by
          obtain ⟨f, hf⟩ := dualLinkedIntMap_surjective F χ z
          exact ⟨Submodule.Quotient.mk f, hf⟩⟩
  isIntertwining' g := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact LinearMap.congr_fun ((dualLinkedIntMap F χ).isIntertwining' g) v

@[simp] lemma dualLinkedQuotientEquiv_apply (χ : SmoothGL1Char F)
    (f : principalSeriesGL2Carrier (F := F)
      (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ)) :
    dualLinkedQuotientEquiv F χ (Submodule.Quotient.mk f) = dualLinkedIntMap F χ f := by rfl

/-- **Nonsplitting of the dual-linked principal series short exact sequence:** there is no
$\mathrm{GL}_2(F)$-equivariant section of `dualLinkedIntMap F χ`. -/
theorem not_exists_splitting_principalSeriesGL2_dualLinked (χ : SmoothGL1Char F) :
    ¬ ∃ s : Representation.IntertwiningMap (detCharRepGL2 F χ)
        (principalSeriesGL2 F (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ)),
      ∀ z : ℂ, dualLinkedIntMap F χ (s z) = z := by
  rintro ⟨s, hs⟩
  let R : Subrepresentation
      (principalSeriesGL2 F (nuHalfShift (1 / 2 : ℂ) χ) (nuHalfShift (-(1 / 2 : ℂ)) χ)) :=
    { toSubmodule := LinearMap.range s.toLinearMap
      apply_mem_toSubmodule := fun g _ ⟨z, hzx⟩ ↦ by
        subst hzx
        exact ⟨detCharRepGL2 F χ g z, LinearMap.congr_fun (s.isIntertwining' g) z⟩ }
  have hRbot : R ≠ ⊥ := fun hb ↦ by
    have hmem : s 1 ∈ R.toSubmodule := ⟨1, rfl⟩
    rw [congrArg Subrepresentation.toSubmodule hb] at hmem
    have h0 : s 1 = 0 := (Submodule.mem_bot ℂ).mp hmem
    have h1 := hs 1; rw [h0, map_zero] at h1; exact zero_ne_one h1
  have hRtop : R ≠ ⊤ := fun ht ↦ by
    obtain ⟨v, hvK, hv0⟩ : ∃ v ∈ (dualLinkedSubrepGL2 F χ).toSubmodule, v ≠ 0 := by
      by_contra h; push Not at h
      exact dualLinkedSubrepGL2_ne_bot F χ
        (Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).mpr h))
    have hvR : v ∈ R.toSubmodule := by
      rw [congrArg Subrepresentation.toSubmodule ht]; trivial
    obtain ⟨z, hz⟩ := hvR
    have hz' : s z = v := hz
    have hz0 : z = 0 := by rw [← hs z, hz']; exact hvK
    exact hv0 (by rw [← hz', hz0, map_zero])
  have hReq : R = dualLinkedSubrepGL2 F χ :=
    unique_proper_subrep_principalSeriesGL2_dualLinked F χ R hRbot hRtop
  have hmem : s 1 ∈ (dualLinkedSubrepGL2 F χ).toSubmodule := by
    have h1 : s 1 ∈ R.toSubmodule := ⟨1, rfl⟩
    rwa [congrArg Subrepresentation.toSubmodule hReq] at h1
  have h0 : dualLinkedIntMap F χ (s 1) = 0 := hmem
  exact one_ne_zero ((hs 1).symm.trans h0)

end DualLinked

end ZelevinskyLanglands
