module

public import PaperLib.AlgebraicGeometry.BridgelandStability.CoveringGroup
public import PaperLib.AlgebraicGeometry.BridgelandStability.SupportWallCrossing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Induced Bridgeland Stability Conditions, Generalized Metric, and Invariant Loci

This module develops the theory of pullback Bridgeland pre-stability conditions along exact
functors together with Bridgeland's generalized metric on `BridgelandPreStability D`, Polishchuk's
pullback criterion, and exact autoequivalence invariant loci.

## Main declarations

- `CategoryTheory.Triangulated.BridgelandPreStability.edist`,
  `CategoryTheory.Triangulated.BridgelandPreStability.instEMetricSpace`,
  `CategoryTheory.Triangulated.BridgelandPreStability.edist_def`,
  `CategoryTheory.Triangulated.BridgelandPreStability.slicing_edist_le_edist`,
  `CategoryTheory.Triangulated.BridgelandPreStability.abs_log_mass_div_le_edist`,
  `CategoryTheory.Triangulated.BridgelandPreStability.eq_of_edist_eq_zero`:
  Bridgeland's generalized metric on `BridgelandPreStability D`.
- `CategoryTheory.Functor.SatisfiesInd`, `CategoryTheory.Triangulated.Slicing.pullbackSlice`,
  `CategoryTheory.Triangulated.BridgelandPreStability.InPullbackDomain`,
  `CategoryTheory.Triangulated.BridgelandPreStability.pullback`,
  `CategoryTheory.Triangulated.BridgelandPreStability.pullback_actRight`,
  `CategoryTheory.Triangulated.BridgelandPreStability.edist_pullback_le`,
  `CategoryTheory.Triangulated.BridgelandPreStability.continuous_pullback`,
  `CategoryTheory.Triangulated.BridgelandPreStability.inPullbackDomain_of_exists_cutoff_triangle`,
  `CategoryTheory.Triangulated.BridgelandPreStability.isClosed_inPullbackDomain`:
  condition `(Ind)`, exact-functor pullback `F⁻¹ σ'`, `GL̃⁺(2, ℝ)` equivariance, 1-Lipschitz
  continuity, Polishchuk's pullback criterion, and closedness of the pullback domain `Dom(F⁻¹)`.
- `CategoryTheory.Triangulated.Slicing.mapEquiv`,
  `CategoryTheory.Triangulated.BridgelandPreStability.mapEquiv`,
  `CategoryTheory.Triangulated.BridgelandPreStability.edist_mapEquiv`,
  `CategoryTheory.Triangulated.BridgelandPreStability.isometry_mapEquiv`,
  `CategoryTheory.Triangulated.BridgelandPreStability.invariantStabilitySet`,
  `CategoryTheory.Triangulated.BridgelandPreStability.isClosed_invariantStabilitySet`,
  `CategoryTheory.Triangulated.BridgelandPreStability.homeomorphInvariantOfLocalHomeomorph`:
  exact autoequivalence isometric action, closed invariant locus `Γ_G`, and local-homeomorphism
  restriction on `d < 1 / 2` balls.
-/

@[expose] public section

open scoped ENNReal Topology

namespace CategoryTheory
open Category Limits Preadditive Pretriangulated Triangulated ZeroObject
open TauCeti (TriangulatedK0)
universe w w' v u v' u'

/-! ### Section 1: Bridgeland's generalized metric on `BridgelandPreStability D` -/

namespace Triangulated.BridgelandPreStability
section GeneralizedMetric
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [EssentiallySmall.{w} D]

/-- Bridgeland's generalized metric distance on `BridgelandPreStability D`. -/
noncomputable def edist (σ₁ σ₂ : BridgelandPreStability D) : ℝ≥0∞ :=
  ⨆ (E : D) (hE : ¬ IsZero E),
    max (max (ENNReal.ofReal |σ₂.slicing.topPhase E hE - σ₁.slicing.topPhase E hE|)
      (ENNReal.ofReal |σ₂.slicing.botPhase E hE - σ₁.slicing.botPhase E hE|))
      (ENNReal.ofReal |Real.log (σ₂.mass E / σ₁.mass E)|)

/-- Definitional expansion of `BridgelandPreStability.edist`. -/
theorem edist_def (σ₁ σ₂ : BridgelandPreStability D) :
    σ₁.edist σ₂ = ⨆ (E : D) (hE : ¬ IsZero E),
      max (max (ENNReal.ofReal |σ₂.slicing.topPhase E hE - σ₁.slicing.topPhase E hE|)
        (ENNReal.ofReal |σ₂.slicing.botPhase E hE - σ₁.slicing.botPhase E hE|))
        (ENNReal.ofReal |Real.log (σ₂.mass E / σ₁.mass E)|) := rfl

/-- Reflexivity of Bridgeland's generalized metric. -/
@[simp, grind =] theorem edist_self (σ : BridgelandPreStability D) : σ.edist σ = 0 := by
  rw [edist]; refine iSup₂_eq_bot.mpr fun E hE ↦ ?_
  rw [sub_self, sub_self, abs_zero, ENNReal.ofReal_zero, max_self,
    div_self (σ.mass_pos_iff.mpr hE).ne', Real.log_one, abs_zero, ENNReal.ofReal_zero, max_self]
  rfl

/-- Symmetry of Bridgeland's generalized metric. -/
theorem edist_comm (σ₁ σ₂ : BridgelandPreStability D) : σ₁.edist σ₂ = σ₂.edist σ₁ := by
  rw [edist, edist]; refine iSup_congr fun E ↦ iSup_congr fun hE ↦ ?_
  have hlog : |Real.log (σ₂.mass E / σ₁.mass E)| = |Real.log (σ₁.mass E / σ₂.mass E)| := by
    rw [← inv_div, Real.log_inv, abs_neg]
  rw [abs_sub_comm (σ₂.slicing.topPhase E hE), abs_sub_comm (σ₂.slicing.botPhase E hE), hlog]

private lemma edist_term_le (σ₁ σ₂ : BridgelandPreStability D) (E : D) (hE : ¬ IsZero E) :
    max (max (ENNReal.ofReal |σ₂.slicing.topPhase E hE - σ₁.slicing.topPhase E hE|)
      (ENNReal.ofReal |σ₂.slicing.botPhase E hE - σ₁.slicing.botPhase E hE|))
      (ENNReal.ofReal |Real.log (σ₂.mass E / σ₁.mass E)|) ≤ σ₁.edist σ₂ :=
  le_iSup₂ (f := fun (E : D) (hE : ¬ IsZero E) ↦
    max (max (ENNReal.ofReal |σ₂.slicing.topPhase E hE - σ₁.slicing.topPhase E hE|)
      (ENNReal.ofReal |σ₂.slicing.botPhase E hE - σ₁.slicing.botPhase E hE|))
      (ENNReal.ofReal |Real.log (σ₂.mass E / σ₁.mass E)|)) E hE

/-- Triangle inequality for Bridgeland's generalized metric. -/
theorem edist_triangle (σ₁ σ₂ σ₃ : BridgelandPreStability D) :
    σ₁.edist σ₃ ≤ σ₁.edist σ₂ + σ₂.edist σ₃ := by
  rw [edist]; refine iSup₂_le fun E hE ↦ ?_
  let a₁₂ := max (max |σ₂.slicing.topPhase E hE - σ₁.slicing.topPhase E hE|
      |σ₂.slicing.botPhase E hE - σ₁.slicing.botPhase E hE|) |Real.log (σ₂.mass E / σ₁.mass E)|
  let a₂₃ := max (max |σ₃.slicing.topPhase E hE - σ₂.slicing.topPhase E hE|
      |σ₃.slicing.botPhase E hE - σ₂.slicing.botPhase E hE|) |Real.log (σ₃.mass E / σ₂.mass E)|
  have hm₁ := σ₁.mass_pos_iff.mpr hE
  have hm₂ := σ₂.mass_pos_iff.mpr hE
  have hm₃ := σ₃.mass_pos_iff.mpr hE
  have htop : |σ₃.slicing.topPhase E hE - σ₁.slicing.topPhase E hE| ≤ a₁₂ + a₂₃ := by
    have h := abs_sub_le (σ₃.slicing.topPhase E hE) (σ₂.slicing.topPhase E hE)
      (σ₁.slicing.topPhase E hE)
    linarith [le_trans (le_max_left _ _) (le_max_left (max _ _) _ : _ ≤ a₁₂),
      le_trans (le_max_left _ _) (le_max_left (max _ _) _ : _ ≤ a₂₃)]
  have hbot : |σ₃.slicing.botPhase E hE - σ₁.slicing.botPhase E hE| ≤ a₁₂ + a₂₃ := by
    have h := abs_sub_le (σ₃.slicing.botPhase E hE) (σ₂.slicing.botPhase E hE)
      (σ₁.slicing.botPhase E hE)
    linarith [le_trans (le_max_right _ _) (le_max_left (max _ _) _ : _ ≤ a₁₂),
      le_trans (le_max_right _ _) (le_max_left (max _ _) _ : _ ≤ a₂₃)]
  have hlog : |Real.log (σ₃.mass E / σ₁.mass E)| ≤ a₁₂ + a₂₃ := by
    have hdiv : σ₃.mass E / σ₁.mass E = (σ₃.mass E / σ₂.mass E) * (σ₂.mass E / σ₁.mass E) := by
      rw [div_mul_div_cancel₀ hm₂.ne']
    rw [hdiv, Real.log_mul (div_pos hm₃ hm₂).ne' (div_pos hm₂ hm₁).ne']
    linarith [abs_add_le (Real.log (σ₃.mass E / σ₂.mass E)) (Real.log (σ₂.mass E / σ₁.mass E)),
      (le_max_right _ _ : |Real.log (σ₂.mass E / σ₁.mass E)| ≤ a₁₂),
      (le_max_right _ _ : |Real.log (σ₃.mass E / σ₂.mass E)| ≤ a₂₃)]
  have ha₁₂ : 0 ≤ a₁₂ := le_trans (abs_nonneg _) (le_max_right _ _)
  have ha₂₃ : 0 ≤ a₂₃ := le_trans (abs_nonneg _) (le_max_right _ _)
  have hlhs : max (max (ENNReal.ofReal |σ₃.slicing.topPhase E hE - σ₁.slicing.topPhase E hE|)
      (ENNReal.ofReal |σ₃.slicing.botPhase E hE - σ₁.slicing.botPhase E hE|))
      (ENNReal.ofReal |Real.log (σ₃.mass E / σ₁.mass E)|) ≤ ENNReal.ofReal (a₁₂ + a₂₃) :=
    max_le (max_le (ENNReal.ofReal_le_ofReal htop) (ENNReal.ofReal_le_ofReal hbot))
      (ENNReal.ofReal_le_ofReal hlog)
  have heq12 : ENNReal.ofReal a₁₂ =
      max (max (ENNReal.ofReal |σ₂.slicing.topPhase E hE - σ₁.slicing.topPhase E hE|)
        (ENNReal.ofReal |σ₂.slicing.botPhase E hE - σ₁.slicing.botPhase E hE|))
        (ENNReal.ofReal |Real.log (σ₂.mass E / σ₁.mass E)|) := by
    dsimp [a₁₂]; rw [ENNReal.ofReal_max, ENNReal.ofReal_max]
  have heq23 : ENNReal.ofReal a₂₃ =
      max (max (ENNReal.ofReal |σ₃.slicing.topPhase E hE - σ₂.slicing.topPhase E hE|)
        (ENNReal.ofReal |σ₃.slicing.botPhase E hE - σ₂.slicing.botPhase E hE|))
        (ENNReal.ofReal |Real.log (σ₃.mass E / σ₂.mass E)|) := by
    dsimp [a₂₃]; rw [ENNReal.ofReal_max, ENNReal.ofReal_max]
  refine hlhs.trans ?_
  rw [ENNReal.ofReal_add ha₁₂ ha₂₃, heq12, heq23]
  exact add_le_add (edist_term_le σ₁ σ₂ E hE) (edist_term_le σ₂ σ₃ E hE)

/-- The slicing distance `σ₁.slicing.edist σ₂.slicing` is bounded above by `σ₁.edist σ₂`. -/
theorem slicing_edist_le_edist (σ₁ σ₂ : BridgelandPreStability D) :
    σ₁.slicing.edist σ₂.slicing ≤ σ₁.edist σ₂ := by
  rw [Slicing.edist_def]; refine iSup₂_le fun E hE ↦ ?_
  rw [ENNReal.ofReal_max, abs_sub_comm (σ₁.slicing.topPhase E hE),
    abs_sub_comm (σ₁.slicing.botPhase E hE)]
  exact le_trans (le_max_left _ _) (edist_term_le σ₁ σ₂ E hE)

/-- For every nonzero `E : D`, `ENNReal.ofReal |Real.log (σ₂.mass E / σ₁.mass E)| ≤ σ₁.edist σ₂`. -/
theorem abs_log_mass_div_le_edist (σ₁ σ₂ : BridgelandPreStability D) {E : D} (hE : ¬ IsZero E) :
    ENNReal.ofReal |Real.log (σ₂.mass E / σ₁.mass E)| ≤ σ₁.edist σ₂ :=
  le_trans (le_max_right _ _) (edist_term_le σ₁ σ₂ E hE)

section TriangulatedMetric
variable [IsTriangulated D]

/-- Separation of Bridgeland's generalized metric: if `σ₁.edist σ₂ = 0`, then `σ₁ = σ₂`. -/
theorem eq_of_edist_eq_zero {σ₁ σ₂ : BridgelandPreStability D}
    (h : σ₁.edist σ₂ = 0) : σ₁ = σ₂ := by
  have hslicing : σ₁.slicing = σ₂.slicing :=
    Slicing.edist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp ((slicing_edist_le_edist σ₁ σ₂).trans h.le))
  have hmass : ∀ {E : D}, ¬ IsZero E → σ₁.mass E = σ₂.mass E := fun {E} hE ↦ by
    have h0 : ENNReal.ofReal |Real.log (σ₂.mass E / σ₁.mass E)| ≤ 0 :=
      (abs_log_mass_div_le_edist σ₁ σ₂ hE).trans h.le
    have hlog0 : Real.log (σ₂.mass E / σ₁.mass E) = 0 :=
      abs_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp h0))
    have hm₁ := σ₁.mass_pos_iff.mpr hE
    have hm₂ := σ₂.mass_pos_iff.mpr hE
    have hdiv1 : σ₂.mass E / σ₁.mass E = 1 := by
      rcases Real.log_eq_zero.mp hlog0 with h0' | h1 | hneg
      · exact ((div_pos hm₂ hm₁).ne' h0').elim
      · exact h1
      · linarith [div_pos hm₂ hm₁]
    exact ((div_eq_one_iff_eq hm₁.ne').mp hdiv1).symm
  have hsemi : ∀ {φ : ℝ} {A : D}, σ₁.slicing.slice φ A → ¬ IsZero A →
      σ₁.charge (TriangulatedK0.of A) = σ₂.charge (TriangulatedK0.of A) := fun {φ A} hA hA0 ↦ by
    obtain ⟨m₁, hm₁, hZ₁⟩ := σ₁.exists_pos_charge_eq φ hA hA0
    obtain ⟨m₂, hm₂, hZ₂⟩ := σ₂.exists_pos_charge_eq φ (hslicing ▸ hA) hA0
    have hexp_norm : ‖Complex.exp (Real.pi * (φ : ℂ) * Complex.I)‖ = 1 := by
      rw [show (Real.pi * (φ : ℂ) * Complex.I) = ((Real.pi * φ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hm₁_eq : m₁ = σ₁.mass A := by
      rw [σ₁.mass_eq_norm_charge_of_slice hA, hZ₁, norm_mul, hexp_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm₁]
    have hm₂_eq : m₂ = σ₂.mass A := by
      rw [σ₂.mass_eq_norm_charge_of_slice (hslicing ▸ hA), hZ₂, norm_mul, hexp_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm₂]
    rw [hZ₁, hZ₂, hm₁_eq, hm₂_eq, hmass hA0]
  refine BridgelandPreStability.ext (TriangulatedK0.hom_ext fun X ↦ ?_) hslicing
  let T := (σ₁.slicing.exists_harderNarasimhan X).some
  rw [triangulatedK0_of_tower T, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hsemi (T.grade_mem i) (T.not_isZero_grade i)

/-- Extended metric space structure on `BridgelandPreStability D` induced by Bridgeland's
generalized metric `edist σ₁ σ₂`. -/
noncomputable instance instEMetricSpace : EMetricSpace (BridgelandPreStability D) where
  edist := BridgelandPreStability.edist
  edist_self := BridgelandPreStability.edist_self
  edist_comm := BridgelandPreStability.edist_comm
  edist_triangle := BridgelandPreStability.edist_triangle
  toUniformSpace := uniformSpaceOfEDist BridgelandPreStability.edist
    BridgelandPreStability.edist_self BridgelandPreStability.edist_comm
    BridgelandPreStability.edist_triangle
  uniformity_edist := rfl
  eq_of_edist_eq_zero := eq_of_edist_eq_zero

/-- The typeclass `EDist.edist` on `BridgelandPreStability D` coincides definitionally with
`BridgelandPreStability.edist`. -/
@[simp, grind =] theorem edist_eq_edist (σ₁ σ₂ : BridgelandPreStability D) :
    EDist.edist σ₁ σ₂ = σ₁.edist σ₂ := rfl

end TriangulatedMetric
end GeneralizedMetric
end Triangulated.BridgelandPreStability

/-! ### Section 2: Condition `(Ind)` and exact-functor pullback `F⁻¹ σ'` -/

namespace Functor
section SatisfiesInd
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]

/-- Condition `(Ind)`: vanishing of `Hom_D(F A, F B)` forces vanishing of `Hom_C(A, B)`. -/
def SatisfiesInd (F : C ⥤ D) : Prop :=
  ∀ ⦃A B : C⦄, (∀ g : F.obj A ⟶ F.obj B, g = 0) → ∀ f : A ⟶ B, f = 0

/-- Definitional expansion of `Functor.SatisfiesInd`. -/
theorem satisfiesInd_def (F : C ⥤ D) :
    F.SatisfiesInd = (∀ ⦃A B : C⦄, (∀ g : F.obj A ⟶ F.obj B, g = 0) → ∀ f : A ⟶ B, f = 0) := rfl

/-- Characterization of `Functor.SatisfiesInd`. -/
@[grind =] theorem satisfiesInd_iff {F : C ⥤ D} :
    F.SatisfiesInd ↔ ∀ ⦃A B : C⦄, (∀ g : F.obj A ⟶ F.obj B, g = 0) → ∀ f : A ⟶ B, f = 0 := Iff.rfl

/-- Every faithful functor preserving zero morphisms satisfies condition `(Ind)`. -/
theorem SatisfiesInd.of_faithful (F : C ⥤ D) [F.Faithful] [F.PreservesZeroMorphisms] :
    F.SatisfiesInd := fun _ _ h0 f ↦ F.map_injective (by rw [F.map_zero]; exact h0 (F.map f))

/-- Condition `(Ind)` is preserved under functor composition. -/
theorem SatisfiesInd.comp {E : Type*} [Category* E] [HasZeroMorphisms E]
    {F : C ⥤ D} {G : D ⥤ E} (hF : F.SatisfiesInd) (hG : G.SatisfiesInd) :
    (F ⋙ G).SatisfiesInd := fun _ _ h0 f ↦
  hF (fun g ↦ hG (fun h ↦ h0 h) g) f

/-- If `F` satisfies `(Ind)` and `F.obj A` is zero, then `A` is zero. -/
theorem SatisfiesInd.isZero_of_map_isZero {F : C ⥤ D} (hF : F.SatisfiesInd) {A : C}
    (hA : IsZero (F.obj A)) : IsZero A :=
  (IsZero.iff_id_eq_zero A).mpr (hF (fun g ↦ hA.eq_of_src g 0) (𝟙 A))

/-- For a triangulated functor `F : C ⥤ D`, condition `(Ind)` implies that `F` reflects
isomorphisms. -/
theorem SatisfiesInd.reflectsIsomorphisms {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] (hF : F.SatisfiesInd) :
    F.ReflectsIsomorphisms where
  reflects {A B} f hf := by
    obtain ⟨K, g, h, hT⟩ := distinguished_cocone_triangle f
    have hFT := F.map_distinguished _ hT
    have hFK : IsZero (F.obj K) := (Triangle.isZero₃_iff_isIso₁ _ hFT).mpr hf
    exact (Triangle.isZero₃_iff_isIso₁ _ hT).mp (hF.isZero_of_map_isZero hFK)

end SatisfiesInd
end Functor

namespace Triangulated
section PullbackSetup
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Pullback of the phase-`φ` slice `P'.slice φ` along a functor `F : C ⥤ D`. -/
def Slicing.pullbackSlice (F : C ⥤ D) (P' : Slicing D) (φ : ℝ) : ObjectProperty C :=
  (P'.slice φ).inverseImage F

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- Membership characterization for `Slicing.pullbackSlice`. -/
@[simp, grind =] theorem Slicing.pullbackSlice_iff (F : C ⥤ D) (P' : Slicing D) (φ : ℝ) (E : C) :
    P'.pullbackSlice F φ E ↔ P'.slice φ (F.obj E) := Iff.rfl

/-- `Slicing.pullbackSlice F P' φ` is closed under isomorphisms. -/
instance Slicing.instIsClosedUnderIsomorphismsPullbackSlice (F : C ⥤ D) (P' : Slicing D) (φ : ℝ) :
    (P'.pullbackSlice F φ).IsClosedUnderIsomorphisms :=
  inferInstanceAs ((P'.slice φ).inverseImage F).IsClosedUnderIsomorphisms

/-- `Slicing.pullbackSlice F P' φ` contains zero objects when `F` preserves zero morphisms. -/
instance Slicing.instContainsZeroPullbackSlice (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (P' : Slicing D) (φ : ℝ) : (P'.pullbackSlice F φ).ContainsZero :=
  inferInstanceAs ((P'.slice φ).inverseImage F).ContainsZero

/-- Pushforward of a `pullbackSlice F P'`-tower along a triangulated functor `F` satisfying `(Ind)`
yields a Harder–Narasimhan tower of `F.obj E` in `P'`. -/
noncomputable def HarderNarasimhanTower.mapPullback {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hInd : F.SatisfiesInd) {P' : Slicing D} {E : C}
    (T : HarderNarasimhanTower (P'.pullbackSlice F) E) :
    HarderNarasimhanTower P'.slice (F.obj E) where
  length := T.length
  obj i := F.obj (T.obj i)
  grade i := F.obj (T.grade i)
  phase := T.phase
  isZero_zero := F.map_isZero T.isZero_zero
  isoLast := F.mapIso T.isoLast
  phase_strictAnti := T.phase_strictAnti
  grade_mem := T.grade_mem
  not_isZero_grade i hZ := T.not_isZero_grade i (hInd.isZero_of_map_isZero hZ)
  mor₁ i := F.map (T.mor₁ i)
  mor₂ i := F.map (T.mor₂ i)
  mor₃ i := F.map (T.mor₃ i) ≫ (F.commShiftIso (1 : ℤ)).hom.app (T.obj i.castSucc)
  distinguished i := F.map_distinguished _ (T.distinguished i)

namespace BridgelandPreStability
section PullbackDefs
variable [EssentiallySmall.{w'} D]

/-- The pullback domain `Dom(F⁻¹)` of `σ' : BridgelandPreStability D` along a triangulated
functor `F : C ⥤ D`: every `E : C` admits a HN tower for `σ'.slicing.pullbackSlice F`. -/
def InPullbackDomain (F : C ⥤ D) (σ' : BridgelandPreStability D) : Prop :=
  ∀ E : C, Nonempty (HarderNarasimhanTower (σ'.slicing.pullbackSlice F) E)

/-- Definitional expansion of `BridgelandPreStability.InPullbackDomain`. -/
theorem inPullbackDomain_def (F : C ⥤ D) (σ' : BridgelandPreStability D) :
    σ'.InPullbackDomain F =
      (∀ E : C, Nonempty (HarderNarasimhanTower (σ'.slicing.pullbackSlice F) E)) := rfl

/-- Characterization of `BridgelandPreStability.InPullbackDomain`. -/
@[grind =] theorem inPullbackDomain_iff {F : C ⥤ D} {σ' : BridgelandPreStability D} :
    σ'.InPullbackDomain F ↔
      ∀ E : C, Nonempty (HarderNarasimhanTower (σ'.slicing.pullbackSlice F) E) := Iff.rfl

variable [EssentiallySmall.{w} C]

/-- Pullback Bridgeland pre-stability condition `F⁻¹ σ'` on `C` for a triangulated functor `F`
satisfying `(Ind)` and `σ' ∈ Dom(F⁻¹)`. -/
noncomputable def pullback (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (σ' : BridgelandPreStability D) (hInd : F.SatisfiesInd) (hdom : σ'.InPullbackDomain F) :
    BridgelandPreStability C where
  charge := σ'.charge.comp (TriangulatedK0.map F)
  slicing :=
    { slice := σ'.slicing.pullbackSlice F
      slice_shift := fun n φ X ↦ by
        rw [Slicing.pullbackSlice_iff, Slicing.pullbackSlice_iff]
        have hIso : σ'.slicing.slice (φ + n) (F.obj (X⟦n⟧)) ↔
            σ'.slicing.slice (φ + n) ((F.obj X)⟦n⟧) :=
          (σ'.slicing.slice (φ + n)).prop_iff_of_iso ((F.commShiftIso n).app X)
        exact hIso.trans (σ'.slicing.slice_shift n φ (F.obj X))
      hom_eq_zero := fun φ₁ φ₂ hφ X Y hX hY f ↦
        hInd (fun g ↦ σ'.slicing.hom_eq_zero hφ hX hY g) f
      exists_harderNarasimhan := hdom }
  exists_pos_charge_eq φ E hslice hE := by
    have hFE : ¬ IsZero (F.obj E) := fun hZ ↦ hE (hInd.isZero_of_map_isZero hZ)
    obtain ⟨m, hm, hZ⟩ := σ'.exists_pos_charge_eq φ hslice hFE
    exact ⟨m, hm, by simpa [AddMonoidHom.comp_apply, TriangulatedK0.map_of] using hZ⟩

/-- Central charge evaluation for the pullback `σ'.pullback F hInd hdom`. -/
@[simp, grind =] theorem pullback_charge_apply (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (σ' : BridgelandPreStability D) (hInd : F.SatisfiesInd) (hdom : σ'.InPullbackDomain F)
    (x : TriangulatedK0 C) :
    (σ'.pullback F hInd hdom).charge x = σ'.charge (TriangulatedK0.map F x) := rfl

/-- Slice formula for the pullback `σ'.pullback F hInd hdom`. -/
@[simp, grind =] theorem pullback_slicing_slice (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (σ' : BridgelandPreStability D) (hInd : F.SatisfiesInd) (hdom : σ'.InPullbackDomain F)
    (φ : ℝ) :
    (σ'.pullback F hInd hdom).slicing.slice φ = σ'.slicing.pullbackSlice F φ := rfl

/-- Maximal Harder–Narasimhan phase of `E` in `F⁻¹ σ'` agrees with that of `F.obj E` in `σ'`. -/
@[simp, grind =] theorem pullback_topPhase (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (σ' : BridgelandPreStability D) (hInd : F.SatisfiesInd) (hdom : σ'.InPullbackDomain F)
    {E : C} (hE : ¬ IsZero E) :
    (σ'.pullback F hInd hdom).slicing.topPhase E hE =
      σ'.slicing.topPhase (F.obj E) (fun hZ ↦ hE (hInd.isZero_of_map_isZero hZ)) := by
  let T := ((σ'.pullback F hInd hdom).slicing.exists_harderNarasimhan E).some
  have hFE : ¬ IsZero (F.obj E) := fun hZ ↦ hE (hInd.isZero_of_map_isZero hZ)
  rw [(σ'.pullback F hInd hdom).slicing.topPhase_eq_tower_phase hE T,
    σ'.slicing.topPhase_eq_tower_phase hFE (T.mapPullback hInd)]
  rfl

/-- Minimal Harder–Narasimhan phase of `E` in `F⁻¹ σ'` agrees with that of `F.obj E` in `σ'`. -/
@[simp, grind =] theorem pullback_botPhase (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (σ' : BridgelandPreStability D) (hInd : F.SatisfiesInd) (hdom : σ'.InPullbackDomain F)
    {E : C} (hE : ¬ IsZero E) :
    (σ'.pullback F hInd hdom).slicing.botPhase E hE =
      σ'.slicing.botPhase (F.obj E) (fun hZ ↦ hE (hInd.isZero_of_map_isZero hZ)) := by
  let T := ((σ'.pullback F hInd hdom).slicing.exists_harderNarasimhan E).some
  have hFE : ¬ IsZero (F.obj E) := fun hZ ↦ hE (hInd.isZero_of_map_isZero hZ)
  rw [(σ'.pullback F hInd hdom).slicing.botPhase_eq_tower_phase hE T,
    σ'.slicing.botPhase_eq_tower_phase hFE (T.mapPullback hInd)]
  rfl

/-- Bridgeland mass of `E` in `F⁻¹ σ'` agrees with the mass of `F.obj E` in `σ'`. -/
@[simp, grind =] theorem pullback_mass [IsTriangulated D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (σ' : BridgelandPreStability D)
    (hInd : F.SatisfiesInd) (hdom : σ'.InPullbackDomain F) (E : C) :
    (σ'.pullback F hInd hdom).mass E = σ'.mass (F.obj E) := by
  let T := ((σ'.pullback F hInd hdom).slicing.exists_harderNarasimhan E).some
  rw [(σ'.pullback F hInd hdom).mass_def, σ'.mass_eq_sum_tower (T.mapPullback hInd)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖σ'.charge (TriangulatedK0.map F (TriangulatedK0.of (T.grade i)))‖ = _
  rw [TriangulatedK0.map_of]; rfl

omit [EssentiallySmall.{w} C] in
/-- `InPullbackDomain F` is invariant under Bridgeland's right action of
`UniversalCoverGL2Pos`. -/
theorem InPullbackDomain.actRight {F : C ⥤ D} {σ' : BridgelandPreStability D}
    (hdom : σ'.InPullbackDomain F) (g : Complex.UniversalCoverGL2Pos) :
    (σ'.actRight g).InPullbackDomain F := fun E ↦
  let T := (hdom E).some
  ⟨{ length := T.length, obj := T.obj, grade := T.grade, phase := fun i ↦ g⁻¹.phaseMap (T.phase i),
     isZero_zero := T.isZero_zero, isoLast := T.isoLast,
     phase_strictAnti := fun _ _ hij ↦ g⁻¹.strictMono_phaseMap (T.phase_strictAnti hij),
     grade_mem := fun i ↦ by
       rw [Slicing.pullbackSlice_iff, actRight_slicing_slice, g.phaseMap_inv_phaseMap]
       exact T.grade_mem i,
     not_isZero_grade := T.not_isZero_grade, mor₁ := T.mor₁, mor₂ := T.mor₂, mor₃ := T.mor₃,
     distinguished := T.distinguished }⟩

/-- Equivariance of pullback under Bridgeland's right action of `UniversalCoverGL2Pos`:
`F⁻¹ (σ'.actRight g) = (F⁻¹ σ').actRight g`. -/
theorem pullback_actRight (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (σ' : BridgelandPreStability D) (hInd : F.SatisfiesInd) (hdom : σ'.InPullbackDomain F)
    (g : Complex.UniversalCoverGL2Pos) :
    (σ'.actRight g).pullback F hInd (hdom.actRight g) =
      (σ'.pullback F hInd hdom).actRight g :=
  BridgelandPreStability.ext (AddMonoidHom.ext fun _ ↦ rfl) (Slicing.ext (funext fun φ ↦ by
    ext X
    rw [pullback_slicing_slice, Slicing.pullbackSlice_iff, actRight_slicing_slice,
      actRight_slicing_slice, pullback_slicing_slice, Slicing.pullbackSlice_iff]))

section PullbackMetricAndClosedness
variable [IsTriangulated D]

/-- Exact-functor pullback `F⁻¹` is 1-Lipschitz
(`edist (F⁻¹ σ₁') (F⁻¹ σ₂') ≤ edist σ₁' σ₂'`) on `Dom(F⁻¹)`. -/
theorem edist_pullback_le (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (hInd : F.SatisfiesInd)
    {σ₁' σ₂' : BridgelandPreStability D} (h₁ : σ₁'.InPullbackDomain F)
    (h₂ : σ₂'.InPullbackDomain F) :
    (σ₁'.pullback F hInd h₁).edist (σ₂'.pullback F hInd h₂) ≤ σ₁'.edist σ₂' := by
  rw [edist_def]; refine iSup₂_le fun E hE ↦ ?_
  have hFE : ¬ IsZero (F.obj E) := fun hZ ↦ hE (hInd.isZero_of_map_isZero hZ)
  rw [pullback_topPhase, pullback_topPhase, pullback_botPhase, pullback_botPhase,
    pullback_mass, pullback_mass]
  exact edist_term_le σ₁' σ₂' (F.obj E) hFE

/-- The pullback map `F⁻¹ : Dom(F⁻¹) → BridgelandPreStability C` is continuous (indeed
1-Lipschitz) with respect to Bridgeland's generalized metric. -/
theorem continuous_pullback [IsTriangulated C] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hInd : F.SatisfiesInd) :
    Continuous (fun σ' : {σ' : BridgelandPreStability D // σ'.InPullbackDomain F} ↦
      σ'.1.pullback F hInd σ'.2) :=
  (LipschitzWith.of_edist_le fun σ₁' σ₂' ↦ edist_pullback_le F hInd σ₁'.2 σ₂'.2).continuous

omit [EssentiallySmall.{w} C] in
private noncomputable def towerSnoc {slice : ℝ → ObjectProperty C} {E E' A : C}
    (T : HarderNarasimhanTower slice E) {ψ : ℝ} (hψ : ∀ i : Fin T.length, ψ < T.phase i)
    (hA : slice ψ A) (hA0 : ¬ IsZero A) {u : E ⟶ E'} {v : E' ⟶ A} {w : A ⟶ E⟦(1 : ℤ)⟧}
    (hΔ : Triangle.mk u v w ∈ distTriang C) : HarderNarasimhanTower slice E' :=
  let objFn (i : Fin (T.length + 1 + 1)) : C :=
    if hi : i.1 ≤ T.length then T.obj ⟨i.1, Nat.lt_succ_of_le hi⟩ else E'
  let gradeFn (i : Fin (T.length + 1)) : C := if hi : i.1 < T.length then T.grade ⟨i.1, hi⟩ else A
  have hc_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) :
      objFn i.castSucc = T.obj (⟨i.1, hi⟩ : Fin T.length).castSucc := dite_eq_left hi.le
  have hs_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) :
      objFn i.succ = T.obj (⟨i.1, hi⟩ : Fin T.length).succ := dite_eq_left (Nat.succ_le_of_lt hi)
  have hc_ge {i : Fin (T.length + 1)} (hi : ¬ i.1 < T.length) :
      objFn i.castSucc = T.obj (Fin.last T.length) :=
    (dite_eq_left (Nat.le_of_lt_succ i.2)).trans (congr_arg T.obj (Fin.ext (by dsimp; omega)))
  have hs_ge {i : Fin (T.length + 1)} (hi : ¬ i.1 < T.length) : objFn i.succ = E' :=
    dite_eq_right (by dsimp; omega)
  have hg_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) : gradeFn i = T.grade ⟨i.1, hi⟩ :=
    dite_eq_left hi
  have hg_ge {i : Fin (T.length + 1)} (hi : ¬ i.1 < T.length) : gradeFn i = A := dite_eq_right hi
  { length := T.length + 1, obj := objFn, grade := gradeFn,
    phase := fun i ↦ if hi : i.1 < T.length then T.phase ⟨i.1, hi⟩ else ψ,
    isZero_zero := by simpa [objFn] using T.isZero_zero,
    isoLast := eqToIso (dite_eq_right (Nat.not_le_of_gt (Nat.lt_succ_self T.length))),
    phase_strictAnti := fun i j hij ↦ by
      by_cases hj : j.1 < T.length
      · simpa [Nat.lt_trans hij hj, hj] using T.phase_strictAnti (Fin.mk_lt_mk.mpr hij)
      · simpa [Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.2), hj] using hψ ⟨i.1, by omega⟩,
    grade_mem := fun i ↦ by dsimp [gradeFn]; split_ifs with hi; exacts [T.grade_mem ⟨i.1, hi⟩, hA],
    not_isZero_grade := fun i ↦ by
      dsimp [gradeFn]; split_ifs with hi; exacts [T.not_isZero_grade ⟨i.1, hi⟩, hA0],
    mor₁ := fun i ↦ if hi : i.1 < T.length then
        eqToHom (hc_lt hi) ≫ T.mor₁ ⟨i.1, hi⟩ ≫ eqToHom (hs_lt hi).symm
      else eqToHom (hc_ge hi) ≫ T.isoLast.hom ≫ u ≫ eqToHom (hs_ge hi).symm,
    mor₂ := fun i ↦ if hi : i.1 < T.length then
        eqToHom (hs_lt hi) ≫ T.mor₂ ⟨i.1, hi⟩ ≫ eqToHom (hg_lt hi).symm
      else eqToHom (hs_ge hi) ≫ v ≫ eqToHom (hg_ge hi).symm,
    mor₃ := fun i ↦ if hi : i.1 < T.length then
        eqToHom (hg_lt hi) ≫ T.mor₃ ⟨i.1, hi⟩ ≫ (eqToHom (hc_lt hi).symm)⟦(1 : ℤ)⟧'
      else eqToHom (hg_ge hi) ≫ w ≫ (T.isoLast.inv ≫ eqToHom (hc_ge hi).symm)⟦(1 : ℤ)⟧',
    distinguished := fun i ↦ by
      by_cases hi : i.1 < T.length <;> simp only [hi, ↓reduceDIte]
      · exact isomorphic_distinguished _ (T.distinguished ⟨i.1, hi⟩) _
          (Triangle.isoMk _ _ (eqToIso (hc_lt hi)) (eqToIso (hs_lt hi)) (eqToIso (hg_lt hi))
            (by simp) (by simp) (by dsimp; rw [assoc, assoc, ← Functor.map_comp]; simp))
      · exact isomorphic_distinguished _ hΔ _
          (Triangle.isoMk _ _ (eqToIso (hc_ge hi) ≪≫ T.isoLast) (eqToIso (hs_ge hi))
            (eqToIso (hg_ge hi)) (by simp) (by simp)
            (by dsimp; rw [assoc, assoc, ← Functor.map_comp]; simp)) }

omit [EssentiallySmall.{w} C] [EssentiallySmall.{w'} D] [IsTriangulated D] in
private def towerInit {slice : ℝ → ObjectProperty D} {E : D} (T : HarderNarasimhanTower slice E)
    (hm : 1 < T.length) :
    HarderNarasimhanTower slice (T.obj (⟨T.length - 1, Nat.sub_lt (by omega) zero_lt_one⟩ :
      Fin T.length).castSucc) where
  length := T.length - 1; obj j := T.obj (Fin.castLE (by omega) j)
  grade j := T.grade (Fin.castLE (Nat.sub_le _ _) j)
  phase j := T.phase (Fin.castLE (Nat.sub_le _ _) j); isZero_zero := T.isZero_zero
  isoLast := eqToIso (congr_arg T.obj (Fin.ext rfl))
  phase_strictAnti _ _ hij := T.phase_strictAnti (Fin.mk_lt_mk.mpr hij)
  grade_mem j := T.grade_mem (Fin.castLE (Nat.sub_le _ _) j)
  not_isZero_grade j := T.not_isZero_grade (Fin.castLE (Nat.sub_le _ _) j)
  mor₁ j := T.mor₁ (Fin.castLE (Nat.sub_le _ _) j)
  mor₂ j := T.mor₂ (Fin.castLE (Nat.sub_le _ _) j)
  mor₃ j := T.mor₃ (Fin.castLE (Nat.sub_le _ _) j)
  distinguished j := T.distinguished (Fin.castLE (Nat.sub_le _ _) j)

omit [EssentiallySmall.{w} C] [EssentiallySmall.{w'} D] [IsTriangulated D] in
private lemma towerLast_distinguished {slice : ℝ → ObjectProperty D} {E : D}
    (T : HarderNarasimhanTower slice E) (hm : 1 < T.length) :
    let idx : Fin T.length := ⟨T.length - 1, Nat.sub_lt (by omega) zero_lt_one⟩
    have hsucc : T.obj idx.succ = T.obj (Fin.last T.length) :=
      congr_arg T.obj (Fin.ext (by dsimp [idx]; omega))
    Triangle.mk (T.mor₁ idx ≫ eqToHom hsucc ≫ T.isoLast.hom)
      (T.isoLast.inv ≫ eqToHom hsucc.symm ≫ T.mor₂ idx) (T.mor₃ idx) ∈ distTriang D := by
  intro idx hsucc
  exact isomorphic_distinguished _ (T.distinguished idx) _
    (Triangle.isoMk _ _ (Iso.refl _) (eqToIso hsucc ≪≫ T.isoLast).symm (Iso.refl _)
      (by simp) (by simp) (by simp))

omit [EssentiallySmall.{w} C] in
private lemma inPullbackDomain_of_exists_last_lift (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hInd : F.SatisfiesInd) (σ' : BridgelandPreStability D)
    (hlift : ∀ (E : C) (T' : HarderNarasimhanTower σ'.slicing.slice (F.obj E)) (hm : 1 < T'.length),
      let idx : Fin T'.length := ⟨T'.length - 1, Nat.sub_lt (by omega) zero_lt_one⟩
      ∃ (X Y : C) (u : X ⟶ E) (v : E ⟶ Y) (w : Y ⟶ X⟦(1 : ℤ)⟧),
        Triangle.mk u v w ∈ distTriang C ∧
          Nonempty (F.obj X ≅ T'.obj idx.castSucc) ∧ Nonempty (F.obj Y ≅ T'.grade idx)) :
    σ'.InPullbackDomain F := by
  suffices h : ∀ (m : ℕ) (E : C) (T' : HarderNarasimhanTower σ'.slicing.slice (F.obj E)),
      T'.length = m → Nonempty (HarderNarasimhanTower (σ'.slicing.pullbackSlice F) E) from
    fun E ↦ h _ E (σ'.slicing.exists_harderNarasimhan (F.obj E)).some rfl
  intro m; induction m with
  | zero =>
    intro E T' hm
    have hE0 : IsZero E := hInd.isZero_of_map_isZero (by
      by_contra hnz; exact (hm ▸ (σ'.slicing.tower_length_pos_iff T').mpr hnz).false)
    exact ⟨{
      length := 0, obj := fun _ ↦ 0, grade := Fin.elim0, phase := Fin.elim0
      isZero_zero := Limits.isZero_zero C, isoLast := (Limits.isZero_zero C).iso hE0
      phase_strictAnti := fun i ↦ Fin.elim0 i, grade_mem := fun i ↦ Fin.elim0 i
      not_isZero_grade := fun i ↦ Fin.elim0 i, mor₁ := fun i ↦ Fin.elim0 i
      mor₂ := fun i ↦ Fin.elim0 i, mor₃ := fun i ↦ Fin.elim0 i
      distinguished := fun i ↦ Fin.elim0 i }⟩
  | succ m' ih =>
    intro E T' hm
    rcases Nat.eq_zero_or_pos m' with rfl | hm'
    · have hm1 : 0 < T'.length := by omega
      have : IsIso (T'.mor₂ ⟨0, hm1⟩) :=
        (Triangle.isZero₁_iff_isIso₂ _ (T'.distinguished ⟨0, hm1⟩)).mp T'.isZero_zero
      let eE : F.obj E ≅ T'.grade ⟨0, hm1⟩ := T'.isoLast.symm ≪≫
        eqToIso (congr_arg T'.obj (Fin.ext (by dsimp; omega)).symm) ≪≫ asIso (T'.mor₂ ⟨0, hm1⟩)
      exact ⟨{
        length := 1, obj := fun i ↦ if i.1 = 0 then 0 else E, grade := fun _ ↦ E
        phase := fun _ ↦ T'.phase ⟨0, hm1⟩, isZero_zero := Limits.isZero_zero C
        isoLast := Iso.refl E, phase_strictAnti := fun _ _ hij ↦ by omega
        grade_mem := fun _ ↦ (σ'.slicing.slice _).prop_of_iso eE.symm (T'.grade_mem ⟨0, hm1⟩)
        not_isZero_grade := fun _ hZ ↦
          T'.not_isZero_grade ⟨0, hm1⟩ ((F.map_isZero hZ).of_iso eE.symm)
        mor₁ := fun _ ↦ 0, mor₂ := fun ⟨0, _⟩ ↦ 𝟙 E, mor₃ := fun _ ↦ 0
        distinguished := fun ⟨0, _⟩ ↦ contractible_distinguished₁ E }⟩
    · have hmgt : 1 < T'.length := by omega
      obtain ⟨X, Y, u, v, w, hΔ, ⟨eX⟩, ⟨eY⟩⟩ := hlift E T' hmgt
      let idx : Fin T'.length := ⟨T'.length - 1, Nat.sub_lt (by omega) zero_lt_one⟩
      let pre : HarderNarasimhanTower σ'.slicing.slice (F.obj X) :=
        { towerInit T' hmgt with isoLast := (towerInit T' hmgt).isoLast ≪≫ eX.symm }
      obtain ⟨TX⟩ := ih X pre (by dsimp [pre, towerInit]; omega)
      have hψ : ∀ i : Fin TX.length, T'.phase idx < TX.phase i := fun i ↦ by
        change T'.phase idx < (TX.mapPullback hInd).phase i
        rw [σ'.slicing.tower_phase_eq (TX.mapPullback hInd) pre i]
        exact T'.phase_strictAnti (Fin.mk_lt_mk.mpr
          (i.cast (σ'.slicing.tower_length_eq (TX.mapPullback hInd) pre)).2)
      exact ⟨towerSnoc TX hψ ((σ'.slicing.slice _).prop_of_iso eY.symm (T'.grade_mem idx))
        (fun hZ ↦ T'.not_isZero_grade idx ((F.map_isZero hZ).of_iso eY.symm)) hΔ⟩

omit [EssentiallySmall.{w} C] in
/-- **Polishchuk Pullback Criterion**: if `F : C ⥤ D` satisfies `(Ind)` and for every `φ : ℝ` and
`E : C` there exists a distinguished triangle `A ⟶ E ⟶ B ⟶ A⟦1⟧` with `F(A) ∈ P'(> φ)` and
`F(B) ∈ P'(≤ φ)`, then `σ' ∈ Dom(F⁻¹)`. -/
theorem inPullbackDomain_of_exists_cutoff_triangle (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hInd : F.SatisfiesInd) (σ' : BridgelandPreStability D)
    (hcut : ∀ (φ : ℝ) (E : C), ∃ (A B : C) (u : A ⟶ E) (v : E ⟶ B) (w : B ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk u v w ∈ distTriang C ∧
        σ'.slicing.sliceIoi φ (F.obj A) ∧ σ'.slicing.sliceIic φ (F.obj B)) :
    σ'.InPullbackDomain F := by
  refine inPullbackDomain_of_exists_last_lift F hInd σ' fun E T' hm ↦ ?_
  let idx : Fin T'.length := ⟨T'.length - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  obtain ⟨X, Y, u, v, w, hΔ, hX_ioi, hY_iic⟩ := hcut (T'.phase idx) E
  have hle₁ : (σ'.slicing.tStructure (T'.phase idx)).IsLE (F.obj X) 0 := by
    refine ⟨?_⟩; rw [Slicing.tStructure_le, Int.cast_zero, sub_zero]; exact hX_ioi
  have hge₁ : (σ'.slicing.tStructure (T'.phase idx)).IsGE (F.obj Y) 1 := by
    refine ⟨?_⟩; rw [Slicing.tStructure_ge, Int.cast_one, add_sub_cancel_right]; exact hY_iic
  have hle₂ : (σ'.slicing.tStructure (T'.phase idx)).IsLE (T'.obj idx.castSucc) 0 := by
    refine ⟨?_⟩; rw [Slicing.tStructure_le, Int.cast_zero, sub_zero]
    exact ⟨towerInit T' hm, fun j ↦ T'.phase_strictAnti (Fin.mk_lt_mk.mpr j.2)⟩
  have hge₂ : (σ'.slicing.tStructure (T'.phase idx)).IsGE (T'.grade idx) 1 := by
    refine ⟨?_⟩; rw [Slicing.tStructure_ge, Int.cast_one, add_sub_cancel_right]
    exact σ'.slicing.slice_le_sliceIic le_rfl _ (T'.grade_mem idx)
  obtain ⟨eΔ, _⟩ := (σ'.slicing.tStructure (T'.phase idx)).triangle_iso_exists
    (F.map_distinguished _ hΔ) (towerLast_distinguished T' hm) (Iso.refl (F.obj E)) 0 1
    hle₁ hge₁ hle₂ hge₂
  exact ⟨X, Y, u, v, w, hΔ, ⟨Triangle.π₁.mapIso eΔ⟩, ⟨Triangle.π₃.mapIso eΔ⟩⟩

omit [EssentiallySmall.{w'} D] [IsTriangulated D] in
private lemma sliceIoi_of_slicing_edist_lt {P₁ P₂ : Slicing D} {δ : ℝ} (hδ : 0 < δ)
    (hd : P₁.edist P₂ < ENNReal.ofReal δ) {φ c : ℝ} (hc : c < φ - δ) {A : D}
    (hA : P₂.slice φ A) : P₁.sliceIoi c A := by
  by_cases hA0 : IsZero A
  · exact (P₁.sliceIoi c).prop_of_isZero hA0
  · let T := (P₁.exists_harderNarasimhan A).some
    refine ⟨T, fun i ↦ ?_⟩
    have hbot : P₁.botPhase A hA0 ≤ T.phase i := by
      rw [P₁.botPhase_eq_tower_phase hA0 T]
      exact T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2))
    have hle : ENNReal.ofReal |P₁.botPhase A hA0 - P₂.botPhase A hA0| < ENNReal.ofReal δ :=
      (le_trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
        (le_iSup₂ (f := fun (X : D) (hX : ¬ IsZero X) ↦ ENNReal.ofReal
          (max |P₁.topPhase X hX - P₂.topPhase X hX| |P₁.botPhase X hX - P₂.botPhase X hX|))
          A hA0)).trans_lt (by rwa [← Slicing.edist_def])
    have habs : |P₁.botPhase A hA0 - φ| < δ := by
      rw [← P₂.botPhase_eq_of_slice hA0 hA]; exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hle
    linarith [(abs_lt.mp habs).1, hbot]

omit [EssentiallySmall.{w'} D] [IsTriangulated D] in
private lemma sliceIic_of_slicing_edist_lt {P₁ P₂ : Slicing D} {δ : ℝ} (hδ : 0 < δ)
    (hd : P₁.edist P₂ < ENNReal.ofReal δ) {φ c : ℝ} (hc : φ + δ < c) {A : D}
    (hA : P₂.slice φ A) : P₁.sliceIic c A := by
  by_cases hA0 : IsZero A
  · exact (P₁.sliceIic c).prop_of_isZero hA0
  · let T := (P₁.exists_harderNarasimhan A).some
    refine ⟨T, fun i ↦ ?_⟩
    have htop : T.phase i ≤ P₁.topPhase A hA0 := by
      rw [P₁.topPhase_eq_tower_phase hA0 T]
      exact T.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
    have hle : ENNReal.ofReal |P₁.topPhase A hA0 - P₂.topPhase A hA0| < ENNReal.ofReal δ :=
      (le_trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        (le_iSup₂ (f := fun (X : D) (hX : ¬ IsZero X) ↦ ENNReal.ofReal
          (max |P₁.topPhase X hX - P₂.topPhase X hX| |P₁.botPhase X hX - P₂.botPhase X hX|))
          A hA0)).trans_lt (by rwa [← Slicing.edist_def])
    have habs : |P₁.topPhase A hA0 - φ| < δ := by
      rw [← P₂.topPhase_eq_of_slice hA0 hA]; exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hle
    linarith [(abs_lt.mp habs).2, htop]

/-- If `F : C ⥤ D` satisfies `(Ind)`, then the pullback domain
`Dom(F⁻¹) = {σ' | σ'.InPullbackDomain F}` is closed in `BridgelandPreStability D`. -/
theorem isClosed_inPullbackDomain [IsTriangulated C] (F : C ⥤ D) [F.CommShift ℤ]
    [F.IsTriangulated] (hInd : F.SatisfiesInd) :
    IsClosed {σ' : BridgelandPreStability D | σ'.InPullbackDomain F} := by
  rw [← closure_eq_iff_isClosed]; refine subset_antisymm ?_ subset_closure
  intro σ' hlim; rw [EMetric.mem_closure_iff] at hlim
  refine inPullbackDomain_of_exists_last_lift F hInd σ' fun E T' hm ↦ ?_
  let idx : Fin T'.length := ⟨T'.length - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  let prev : Fin T'.length := ⟨T'.length - 2, by omega⟩
  have hprev_gt : T'.phase idx < T'.phase prev := T'.phase_strictAnti (Fin.mk_lt_mk.mpr (by omega))
  let δ : ℝ := (T'.phase prev - T'.phase idx) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let c : ℝ := (T'.phase prev + T'.phase idx) / 2
  obtain ⟨σ'_s, hdom_s, hd_lt⟩ := hlim (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  have hsd : σ'_s.slicing.edist σ'.slicing < ENNReal.ofReal δ :=
    (slicing_edist_le_edist σ'_s σ').trans_lt (by rw [edist_comm]; exact hd_lt)
  have hpre_le : (σ'_s.slicing.tStructure c).IsLE (T'.obj idx.castSucc) 0 := by
    suffices ∀ (k : ℕ) (hk : k ≤ T'.length - 1),
        (σ'_s.slicing.tStructure c).IsLE (T'.obj ⟨k, by omega⟩) 0 from this (T'.length - 1) le_rfl
    intro k; induction k with
    | zero => intro _; exact (σ'_s.slicing.tStructure c).isLE_of_isZero T'.isZero_zero 0
    | succ k ih =>
      intro hk
      let jFin : Fin T'.length := ⟨k, by omega⟩
      have hj_ph : T'.phase prev ≤ T'.phase jFin :=
        T'.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (by omega))
      have hG_le : (σ'_s.slicing.tStructure c).IsLE (T'.grade jFin) 0 := by
        refine ⟨?_⟩; rw [Slicing.tStructure_le, Int.cast_zero, sub_zero]
        exact sliceIoi_of_slicing_edist_lt hδ hsd (by dsimp [c, δ]; linarith) (T'.grade_mem jFin)
      exact (σ'_s.slicing.tStructure c).isLE₂ _ (T'.distinguished jFin) 0
        (ih (Nat.le_of_succ_le hk)) hG_le
  have hlast_ge : (σ'_s.slicing.tStructure c).IsGE (T'.grade idx) 1 := by
    refine ⟨?_⟩; rw [Slicing.tStructure_ge, Int.cast_one, add_sub_cancel_right]
    exact sliceIic_of_slicing_edist_lt hδ hsd (by dsimp [c, δ]; linarith) (T'.grade_mem idx)
  obtain ⟨X, Y, hX, hY, u, v, w, hΔ⟩ :=
    ((σ'_s.pullback F hInd hdom_s).slicing.tStructure c).exists_triangle_zero_one E
  have hFX_le : (σ'_s.slicing.tStructure c).IsLE (F.obj X) 0 := by
    rcases hX with ⟨TX, hTX⟩; refine ⟨?_⟩; rw [Slicing.tStructure_le, Int.cast_zero, sub_zero]
    exact ⟨TX.mapPullback hInd, fun i ↦ by
      simpa only [HarderNarasimhanTower.mapPullback, Int.cast_zero, sub_zero] using hTX i⟩
  have hFY_ge : (σ'_s.slicing.tStructure c).IsGE (F.obj Y) 1 := by
    rcases hY with ⟨TY, hTY⟩; refine ⟨?_⟩
    rw [Slicing.tStructure_ge, Int.cast_one, add_sub_cancel_right]
    exact ⟨TY.mapPullback hInd, fun i ↦ by
      simpa only [HarderNarasimhanTower.mapPullback, Int.cast_one, add_sub_cancel_right]
        using hTY i⟩
  obtain ⟨eΔ, _⟩ := (σ'_s.slicing.tStructure c).triangle_iso_exists
    (F.map_distinguished _ hΔ) (towerLast_distinguished T' hm) (Iso.refl (F.obj E)) 0 1
    hFX_le hFY_ge hpre_le hlast_ge
  exact ⟨X, Y, u, v, w, hΔ, ⟨Triangle.π₁.mapIso eΔ⟩, ⟨Triangle.π₃.mapIso eΔ⟩⟩

end PullbackMetricAndClosedness
end PullbackDefs
end BridgelandPreStability
end PullbackSetup

/-! ### Section 3: Exact autoequivalence isometric action and invariant loci -/

section AutoequivalenceAction
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

private lemma Slicing.topPhase_congr (P : Slicing D) {E E' : D} (e : E ≅ E')
    (hE : ¬ IsZero E) (hE' : ¬ IsZero E') : P.topPhase E hE = P.topPhase E' hE' := by
  let T := (P.exists_harderNarasimhan E).some
  exact (P.topPhase_eq_tower_phase hE T).trans
    (P.topPhase_eq_tower_phase hE' { T with isoLast := T.isoLast ≪≫ e }).symm

private lemma Slicing.botPhase_congr (P : Slicing D) {E E' : D} (e : E ≅ E')
    (hE : ¬ IsZero E) (hE' : ¬ IsZero E') : P.botPhase E hE = P.botPhase E' hE' := by
  let T := (P.exists_harderNarasimhan E).some
  exact (P.botPhase_eq_tower_phase hE T).trans
    (P.botPhase_eq_tower_phase hE' { T with isoLast := T.isoLast ≪≫ e }).symm

/-- Derived `CommShift ℤ` structure on `Φ.inverse` from `Φ.functor.CommShift ℤ`. -/
noncomputable local instance instEquivInverseCommShift (Φ : D ≌ D) [Φ.functor.CommShift ℤ] :
    Φ.inverse.CommShift ℤ :=
  Φ.commShiftInverse ℤ

/-- Derived `Equivalence.CommShift ℤ` structure on `Φ` from `Φ.functor.CommShift ℤ`. -/
local instance instEquivCommShiftOfFunctor (Φ : D ≌ D) [Φ.functor.CommShift ℤ] :
    Φ.CommShift ℤ :=
  Φ.commShift_of_functor ℤ

/-- Derived `Equivalence.IsTriangulated` structure on `Φ` from `Φ.functor.IsTriangulated`. -/
local instance instEquivIsTriangulatedOfFunctor (Φ : D ≌ D) [Φ.functor.CommShift ℤ]
    [ht : Φ.functor.IsTriangulated] : Φ.IsTriangulated :=
  Equivalence.IsTriangulated.mk' Φ ht

/-- Pushforward of a slicing `P` along a triangulated autoequivalence `Φ : D ≌ D`:
`(P.mapEquiv Φ).slice φ X ↔ P.slice φ (Φ.inverse.obj X)`. -/
noncomputable def Slicing.mapEquiv (Φ : D ≌ D) [Φ.functor.CommShift ℤ] [Φ.functor.IsTriangulated]
    (P : Slicing D) : Slicing D where
  slice φ := (P.slice φ).inverseImage Φ.inverse
  slice_shift n φ X := by
    have hIso : P.slice (φ + n) (Φ.inverse.obj (X⟦n⟧)) ↔
        P.slice (φ + n) ((Φ.inverse.obj X)⟦n⟧) :=
      (P.slice (φ + n)).prop_iff_of_iso ((Φ.inverse.commShiftIso n).app X)
    exact hIso.trans (P.slice_shift n φ (Φ.inverse.obj X))
  hom_eq_zero φ₁ φ₂ hφ X Y hX hY f :=
    Φ.inverse.map_injective (by
      rw [Functor.map_zero]; exact P.hom_eq_zero hφ hX hY (Φ.inverse.map f))
  exists_harderNarasimhan E := by
    let T := (P.exists_harderNarasimhan (Φ.inverse.obj E)).some
    exact ⟨{
      length := T.length
      obj i := Φ.functor.obj (T.obj i)
      grade i := Φ.functor.obj (T.grade i)
      phase := T.phase
      isZero_zero := Φ.functor.map_isZero T.isZero_zero
      isoLast := Φ.functor.mapIso T.isoLast ≪≫ Φ.counitIso.app E
      phase_strictAnti := T.phase_strictAnti
      grade_mem i := (P.slice (T.phase i)).prop_of_iso (Φ.unitIso.app (T.grade i)) (T.grade_mem i)
      not_isZero_grade i hZ := T.not_isZero_grade i
        ((Φ.inverse.map_isZero hZ).of_iso (Φ.unitIso.app (T.grade i)))
      mor₁ i := Φ.functor.map (T.mor₁ i)
      mor₂ i := Φ.functor.map (T.mor₂ i)
      mor₃ i := Φ.functor.map (T.mor₃ i) ≫
        (Φ.functor.commShiftIso (1 : ℤ)).hom.app (T.obj i.castSucc)
      distinguished i := Φ.functor.map_distinguished _ (T.distinguished i) }⟩

/-- Slice characterization for `Slicing.mapEquiv`. -/
@[simp, grind =] theorem Slicing.mapEquiv_slice (Φ : D ≌ D) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (P : Slicing D) (φ : ℝ) (X : D) :
    (P.mapEquiv Φ).slice φ X ↔ P.slice φ (Φ.inverse.obj X) := Iff.rfl

/-- Pushforward of a Harder–Narasimhan tower along a triangulated autoequivalence `Φ`. -/
private noncomputable def HarderNarasimhanTower.mapEquiv (Φ : D ≌ D) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] {P : Slicing D} {E : D}
    (T : HarderNarasimhanTower P.slice (Φ.inverse.obj E)) :
    HarderNarasimhanTower (P.mapEquiv Φ).slice E where
  length := T.length
  obj i := Φ.functor.obj (T.obj i)
  grade i := Φ.functor.obj (T.grade i)
  phase := T.phase
  isZero_zero := Φ.functor.map_isZero T.isZero_zero
  isoLast := Φ.functor.mapIso T.isoLast ≪≫ Φ.counitIso.app E
  phase_strictAnti := T.phase_strictAnti
  grade_mem i := (P.slice (T.phase i)).prop_of_iso (Φ.unitIso.app (T.grade i)) (T.grade_mem i)
  not_isZero_grade i hZ := T.not_isZero_grade i
    ((Φ.inverse.map_isZero hZ).of_iso (Φ.unitIso.app (T.grade i)))
  mor₁ i := Φ.functor.map (T.mor₁ i)
  mor₂ i := Φ.functor.map (T.mor₂ i)
  mor₃ i := Φ.functor.map (T.mor₃ i) ≫ (Φ.functor.commShiftIso (1 : ℤ)).hom.app (T.obj i.castSucc)
  distinguished i := Φ.functor.map_distinguished _ (T.distinguished i)

namespace BridgelandPreStability
variable [EssentiallySmall.{w} D]

/-- Left action of a triangulated autoequivalence `Φ : D ≌ D` on `BridgelandPreStability D`:
`(σ.mapEquiv Φ).charge = σ.charge ∘ [Φ⁻¹]` and `(σ.mapEquiv Φ).slicing = σ.slicing.mapEquiv Φ`. -/
noncomputable def mapEquiv (Φ : D ≌ D) [Φ.functor.CommShift ℤ] [Φ.functor.IsTriangulated]
    (σ : BridgelandPreStability D) : BridgelandPreStability D where
  charge := σ.charge.comp (TriangulatedK0.map Φ.inverse)
  slicing := σ.slicing.mapEquiv Φ
  exists_pos_charge_eq φ E hslice hE := by
    have hinv : ¬ IsZero (Φ.inverse.obj E) := fun hZ ↦
      hE ((Φ.functor.map_isZero hZ).of_iso (Φ.counitIso.app E).symm)
    obtain ⟨m, hm, hZ⟩ := σ.exists_pos_charge_eq φ hslice hinv
    exact ⟨m, hm, by simpa [AddMonoidHom.comp_apply, TriangulatedK0.map_of] using hZ⟩

/-- Central charge evaluation for `BridgelandPreStability.mapEquiv`. -/
@[simp, grind =] theorem mapEquiv_charge_apply (Φ : D ≌ D) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (σ : BridgelandPreStability D) (x : TriangulatedK0 D) :
    (σ.mapEquiv Φ).charge x = σ.charge (TriangulatedK0.map Φ.inverse x) := rfl

/-- Slice characterization for `BridgelandPreStability.mapEquiv`. -/
@[simp, grind =] theorem mapEquiv_slicing_slice (Φ : D ≌ D) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (σ : BridgelandPreStability D) (φ : ℝ) (X : D) :
    (σ.mapEquiv Φ).slicing.slice φ X ↔ σ.slicing.slice φ (Φ.inverse.obj X) := Iff.rfl

/-- Maximal phase under `mapEquiv Φ`. -/
@[simp, grind =] theorem mapEquiv_topPhase (Φ : D ≌ D) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (σ : BridgelandPreStability D) {E : D} (hE : ¬ IsZero E) :
    (σ.mapEquiv Φ).slicing.topPhase E hE =
      σ.slicing.topPhase (Φ.inverse.obj E)
        (fun hZ ↦ hE ((Φ.functor.map_isZero hZ).of_iso (Φ.counitIso.app E).symm)) := by
  let T := (σ.slicing.exists_harderNarasimhan (Φ.inverse.obj E)).some
  have hinv : ¬ IsZero (Φ.inverse.obj E) := fun hZ ↦
    hE ((Φ.functor.map_isZero hZ).of_iso (Φ.counitIso.app E).symm)
  rw [(σ.mapEquiv Φ).slicing.topPhase_eq_tower_phase hE (T.mapEquiv Φ),
    σ.slicing.topPhase_eq_tower_phase hinv T]
  rfl

/-- Minimal phase under `mapEquiv Φ`. -/
@[simp, grind =] theorem mapEquiv_botPhase (Φ : D ≌ D) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (σ : BridgelandPreStability D) {E : D} (hE : ¬ IsZero E) :
    (σ.mapEquiv Φ).slicing.botPhase E hE =
      σ.slicing.botPhase (Φ.inverse.obj E)
        (fun hZ ↦ hE ((Φ.functor.map_isZero hZ).of_iso (Φ.counitIso.app E).symm)) := by
  let T := (σ.slicing.exists_harderNarasimhan (Φ.inverse.obj E)).some
  have hinv : ¬ IsZero (Φ.inverse.obj E) := fun hZ ↦
    hE ((Φ.functor.map_isZero hZ).of_iso (Φ.counitIso.app E).symm)
  rw [(σ.mapEquiv Φ).slicing.botPhase_eq_tower_phase hE (T.mapEquiv Φ),
    σ.slicing.botPhase_eq_tower_phase hinv T]
  rfl

/-- Bridgeland mass under `mapEquiv Φ`. -/
@[simp, grind =] theorem mapEquiv_mass [IsTriangulated D] (Φ : D ≌ D) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (σ : BridgelandPreStability D) (E : D) :
    (σ.mapEquiv Φ).mass E = σ.mass (Φ.inverse.obj E) := by
  let T := (σ.slicing.exists_harderNarasimhan (Φ.inverse.obj E)).some
  have h₁ := (σ.mapEquiv Φ).mass_eq_sum_tower (T.mapEquiv Φ)
  have h₂ := σ.mass_def (Φ.inverse.obj E)
  rw [h₁, h₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmap : (σ.mapEquiv Φ).charge (TriangulatedK0.of ((T.mapEquiv Φ).grade i)) =
      σ.charge (TriangulatedK0.of (T.grade i)) := by
    change σ.charge (TriangulatedK0.map Φ.inverse
      (TriangulatedK0.of (Φ.functor.obj (T.grade i)))) = _
    rw [TriangulatedK0.map_of]
    exact congr_arg σ.charge (TriangulatedK0.of_congr (Φ.unitIso.app (T.grade i)).symm)
  exact congr_arg norm hmap

/-- Commutativity of the left autoequivalence action with Bridgeland's right `GL̃⁺(2, ℝ)` action. -/
theorem mapEquiv_actRight (Φ : D ≌ D) [Φ.functor.CommShift ℤ] [Φ.functor.IsTriangulated]
    (σ : BridgelandPreStability D) (g : Complex.UniversalCoverGL2Pos) :
    (σ.actRight g).mapEquiv Φ = (σ.mapEquiv Φ).actRight g :=
  BridgelandPreStability.ext (AddMonoidHom.ext fun _ ↦ rfl) (Slicing.ext (funext fun φ ↦ by
    ext X; simp [mapEquiv_slicing_slice, actRight_slicing_slice]))

/-- Every exact autoequivalence `Φ : D ≌ D` acts isometrically on `BridgelandPreStability D`. -/
theorem edist_mapEquiv [IsTriangulated D] (Φ : D ≌ D) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] (σ₁ σ₂ : BridgelandPreStability D) :
    (σ₁.mapEquiv Φ).edist (σ₂.mapEquiv Φ) = σ₁.edist σ₂ := by
  apply le_antisymm
  · rw [edist_def]; refine iSup₂_le fun E hE ↦ ?_
    have hinv : ¬ IsZero (Φ.inverse.obj E) := fun hZ ↦
      hE ((Φ.functor.map_isZero hZ).of_iso (Φ.counitIso.app E).symm)
    rw [mapEquiv_topPhase, mapEquiv_topPhase, mapEquiv_botPhase, mapEquiv_botPhase,
      mapEquiv_mass, mapEquiv_mass]
    exact edist_term_le σ₁ σ₂ (Φ.inverse.obj E) hinv
  · rw [edist_def]; refine iSup₂_le fun E hE ↦ ?_
    have hFE : ¬ IsZero (Φ.functor.obj E) := fun hZ ↦
      hE ((Φ.inverse.map_isZero hZ).of_iso (Φ.unitIso.app E))
    have htop : ∀ σ : BridgelandPreStability D,
        (σ.mapEquiv Φ).slicing.topPhase (Φ.functor.obj E) hFE = σ.slicing.topPhase E hE :=
      fun σ ↦ by
        rw [mapEquiv_topPhase]
        exact σ.slicing.topPhase_congr (Φ.unitIso.app E).symm _ hE
    have hbot : ∀ σ : BridgelandPreStability D,
        (σ.mapEquiv Φ).slicing.botPhase (Φ.functor.obj E) hFE = σ.slicing.botPhase E hE :=
      fun σ ↦ by
        rw [mapEquiv_botPhase]
        exact σ.slicing.botPhase_congr (Φ.unitIso.app E).symm _ hE
    have hmass : ∀ σ : BridgelandPreStability D,
        (σ.mapEquiv Φ).mass (Φ.functor.obj E) = σ.mass E := fun σ ↦ by
      rw [mapEquiv_mass]; exact σ.mass_congr (Φ.unitIso.app E).symm
    have hle := edist_term_le (σ₁.mapEquiv Φ) (σ₂.mapEquiv Φ) (Φ.functor.obj E) hFE
    rwa [htop σ₁, htop σ₂, hbot σ₁, hbot σ₂, hmass σ₁, hmass σ₂] at hle

/-- `mapEquiv Φ` is an `Isometry` of `BridgelandPreStability D`. -/
theorem isometry_mapEquiv [IsTriangulated D] (Φ : D ≌ D) [Φ.functor.CommShift ℤ]
    [Φ.functor.IsTriangulated] : Isometry (fun σ : BridgelandPreStability D ↦ σ.mapEquiv Φ) :=
  edist_mapEquiv Φ

/-- The invariant locus `Γ_G` of a family `{Φ_g}_{g ∈ ι}` of exact autoequivalences of `D`. -/
def invariantStabilitySet {ι : Type*} (Φ : ι → (D ≌ D))
    [∀ g : ι, (Φ g).functor.CommShift ℤ]
    [∀ g : ι, (Φ g).functor.IsTriangulated] :
    Set (BridgelandPreStability D) :=
  {σ | ∀ g, σ.mapEquiv (Φ g) = σ}

/-- Membership characterization for `invariantStabilitySet`. -/
@[simp, grind =] theorem mem_invariantStabilitySet_iff {ι : Type*} (Φ : ι → (D ≌ D))
    [∀ g : ι, (Φ g).functor.CommShift ℤ]
    [∀ g : ι, (Φ g).functor.IsTriangulated]
    (σ : BridgelandPreStability D) :
    σ ∈ invariantStabilitySet Φ ↔ ∀ g, σ.mapEquiv (Φ g) = σ := Iff.rfl

/-- The invariant locus `Γ_G` is closed in `BridgelandPreStability D`. -/
theorem isClosed_invariantStabilitySet [IsTriangulated D] {ι : Type*} (Φ : ι → (D ≌ D))
    [∀ g : ι, (Φ g).functor.CommShift ℤ]
    [∀ g : ι, (Φ g).functor.IsTriangulated] :
    IsClosed (invariantStabilitySet Φ) := by
  have heq : invariantStabilitySet Φ = ⋂ g : ι, {σ | σ.mapEquiv (Φ g) = σ} := by
    ext σ; simp [invariantStabilitySet]
  rw [heq]
  exact isClosed_iInter fun g ↦ isClosed_eq (isometry_mapEquiv (Φ g)).continuous continuous_id

/-- On an open neighborhood `U` contained in the open ball `B(σ₀, 1 / 2)` around an invariant
stability condition `σ₀ ∈ Γ_G`, any local homeomorphism `Z_map : U ≃ₜ V_U` intertwining the
autoequivalence action `{Φ_g}` with an action `ρ` on `V` and satisfying Bridgeland's separation
property (`edist σ₁ σ₂ < 1 → Z_map σ₁ = Z_map σ₂ → σ₁ = σ₂`) restricts to a homeomorphism from
`U ∩ Γ_G` onto `V_U ∩ V^G`. -/
noncomputable def homeomorphInvariantOfLocalHomeomorph [IsTriangulated D] {ι : Type*}
    (Φ : ι → (D ≌ D)) [∀ g : ι, (Φ g).functor.CommShift ℤ]
    [∀ g : ι, (Φ g).functor.IsTriangulated]
    {V : Type*} [TopologicalSpace V] (ρ : ι → V → V)
    {U : Set (BridgelandPreStability D)} {V_U : Set V}
    {σ₀ : BridgelandPreStability D} (hσ₀ : σ₀ ∈ invariantStabilitySet Φ)
    (hball : ∀ σ ∈ U, σ.edist σ₀ < ENNReal.ofReal (1 / 2))
    (Z : BridgelandPreStability D → V)
    (hZ_equiv : ∀ g σ, Z (σ.mapEquiv (Φ g)) = ρ g (Z σ))
    (hZ_sep : ∀ σ₁ σ₂, σ₁.edist σ₂ < 1 → Z σ₁ = Z σ₂ → σ₁ = σ₂)
    (e : U ≃ₜ V_U) (he : ∀ σ : U, (e σ : V) = Z σ.1) :
    (U ∩ invariantStabilitySet Φ : Set (BridgelandPreStability D)) ≃ₜ
      (V_U ∩ {v : V | ∀ g, ρ g v = v} : Set V) := by
  have hmem_iff : ∀ σ : U, σ.1 ∈ invariantStabilitySet Φ ↔ ∀ g, ρ g (e σ : V) = (e σ : V) := by
    intro σ; constructor
    · intro hinv g; rw [he σ, ← hZ_equiv g σ.1, hinv g]
    · intro hfix g
      have hdist : (σ.1.mapEquiv (Φ g)).edist σ.1 < 1 := by
        calc (σ.1.mapEquiv (Φ g)).edist σ.1
            ≤ (σ.1.mapEquiv (Φ g)).edist σ₀ + σ₀.edist σ.1 := edist_triangle _ _ _
          _ = (σ.1.mapEquiv (Φ g)).edist (σ₀.mapEquiv (Φ g)) + σ.1.edist σ₀ := by
              rw [hσ₀ g, edist_comm σ₀ σ.1]
          _ = σ.1.edist σ₀ + σ.1.edist σ₀ := by rw [edist_mapEquiv]
          _ < ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) :=
              ENNReal.add_lt_add (hball σ.1 σ.2) (hball σ.1 σ.2)
          _ = 1 := by
              rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      exact hZ_sep _ _ hdist (by rw [hZ_equiv, ← he σ, hfix g, he σ])
  exact
    { toFun := fun ⟨σ, hU, hG⟩ ↦ ⟨(e ⟨σ, hU⟩ : V), (e ⟨σ, hU⟩).2, (hmem_iff ⟨σ, hU⟩).mp hG⟩
      invFun := fun ⟨v, hV, hG⟩ ↦ ⟨(e.symm ⟨v, hV⟩ : BridgelandPreStability D), (e.symm ⟨v, hV⟩).2,
        (hmem_iff (e.symm ⟨v, hV⟩)).mpr (by simpa using hG)⟩
      left_inv := fun ⟨σ, hU, _⟩ ↦ by
        apply Subtype.ext; dsimp; exact congr_arg Subtype.val (e.symm_apply_apply ⟨σ, hU⟩)
      right_inv := fun ⟨v, hV, _⟩ ↦ by
        apply Subtype.ext; dsimp; exact congr_arg Subtype.val (e.apply_symm_apply ⟨v, hV⟩)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp
          (e.continuous.comp (Continuous.subtype_mk continuous_subtype_val fun x ↦ x.2.1))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp
          (e.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val fun x ↦ x.2.1)) }

end BridgelandPreStability
end AutoequivalenceAction

/-! ### Section 4: Nontrivial witnesses on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` -/

section InducedWitnesses
open BridgelandPreStability
attribute [local instance] HasDerivedCategory.standard

/-- Canonical `EssentiallySmall` instance on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
local instance instEssentiallySmallBoundedDerivedRatInduced :
    EssentiallySmall.{1} (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :=
  essentiallySmallSelf.{0} _

/-- Positive witness: the identity functor on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`
satisfies condition `(Ind)`. -/
theorem satisfiesInd_id_boundedDerivedRat :
    (𝟭 (DerivedCategory.Bounded (FGModuleCat.{0} ℚ))).SatisfiesInd :=
  Functor.SatisfiesInd.of_faithful _

/-- Positive witness: the shift functor `⟦1⟧` on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`
satisfies condition `(Ind)`. -/
theorem satisfiesInd_shift_boundedDerivedRat :
    (shiftFunctor (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) (1 : ℤ)).SatisfiesInd :=
  Functor.SatisfiesInd.of_faithful _

/-- Negative witness: the constant zero functor on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`
fails condition `(Ind)` because `ℚ[0]` is a nonzero object. -/
theorem not_satisfiesInd_const_zero_boundedDerivedRat :
    ¬ ((Functor.const (DerivedCategory.Bounded (FGModuleCat.{0} ℚ))).obj
      (0 : DerivedCategory.Bounded (FGModuleCat.{0} ℚ))).SatisfiesInd := by
  intro hInd
  exact hasSupportProperty_boundedDerivedRatPreStability.1
    (hInd.isZero_of_map_isZero (Limits.isZero_zero _))

/-- Metric witness: on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`, shifting the canonical
stability condition `σ` by `rotate 1` (`scaledRotate 1 1 zero_lt_one`) produces a stability
condition at Bridgeland distance exactly `1`. -/
theorem edist_shiftScale_boundedDerivedRat_eq_one :
    let σ := boundedDerivedRatPreStability
    σ.edist (σ.actRight (Complex.UniversalCoverGL2Pos.rotate 1)) = 1 := by
  intro σ
  let g := Complex.UniversalCoverGL2Pos.rotate 1
  have htop : ∀ (E : DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) (hE : ¬ IsZero E),
      (σ.actRight g).slicing.topPhase E hE - σ.slicing.topPhase E hE = -1 := fun E hE ↦ by
    rw [actRight_def, smul_slicing, Slicing.smul_topPhase]
    simp [g]
  have hbot : ∀ (E : DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) (hE : ¬ IsZero E),
      (σ.actRight g).slicing.botPhase E hE - σ.slicing.botPhase E hE = -1 := fun E hE ↦ by
    rw [actRight_def, smul_slicing, Slicing.smul_botPhase]
    simp [g]
  have hmass : ∀ (E : DerivedCategory.Bounded (FGModuleCat.{0} ℚ)),
      (σ.actRight g).mass E = σ.mass E := fun E ↦ by
    let T := (σ.slicing.exists_harderNarasimhan E).some
    let T' : HarderNarasimhanTower (σ.actRight g).slicing.slice E :=
      { T with
        phase := fun i ↦ g⁻¹.phaseMap (T.phase i)
        phase_strictAnti := fun _ _ hij ↦ g⁻¹.strictMono_phaseMap (T.phase_strictAnti hij)
        grade_mem := fun i ↦ by
          rw [actRight_slicing_slice, g.phaseMap_inv_phaseMap]
          exact T.grade_mem i }
    rw [(σ.actRight g).mass_eq_sum_tower T', σ.mass_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnorm : ∀ z : ℂ, ‖g.linEquiv.symm z‖ = ‖z‖ := fun z ↦ by
      have hg : g.linEquiv.symm z = (g⁻¹).linEquiv z := rfl
      have hrot : g⁻¹ = Complex.UniversalCoverGL2Pos.rotate (-1) := by simp [g]
      rw [hg, hrot, Complex.UniversalCoverGL2Pos.rotate_def,
        Complex.UniversalCoverGL2Pos.scaledRotate_linEquiv_apply, Complex.ofReal_one, one_mul,
        norm_mul, show (Real.pi * ((-1 : ℝ) : ℂ) * Complex.I) =
          ((Real.pi * (-1 : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hnorm (σ.charge (TriangulatedK0.of (T.grade i)))
  apply le_antisymm
  · rw [edist_def]; refine iSup₂_le fun E hE ↦ ?_
    rw [htop E hE, hbot E hE, hmass E, div_self (σ.mass_pos_iff.mpr hE).ne', Real.log_one]
    norm_num
  · have hX : ¬ IsZero boundedDerivedRatLineObj :=
      hasSupportProperty_boundedDerivedRatPreStability.1
    have hle := edist_term_le σ (σ.actRight g) boundedDerivedRatLineObj hX
    rw [htop boundedDerivedRatLineObj hX, hbot boundedDerivedRatLineObj hX,
      hmass boundedDerivedRatLineObj, div_self (σ.mass_pos_iff.mpr hX).ne', Real.log_one] at hle
    simpa using hle

/-- Pullback witness: pulling back `boundedDerivedRatPreStability` along the identity functor
recovers `boundedDerivedRatPreStability` itself. -/
theorem pullback_id_boundedDerivedRat :
    ∃ hdom : boundedDerivedRatPreStability.InPullbackDomain
        (𝟭 (DerivedCategory.Bounded (FGModuleCat.{0} ℚ))),
      boundedDerivedRatPreStability.pullback (𝟭 _) satisfiesInd_id_boundedDerivedRat hdom =
        boundedDerivedRatPreStability := by
  let hdom : boundedDerivedRatPreStability.InPullbackDomain
      (𝟭 (DerivedCategory.Bounded (FGModuleCat.{0} ℚ))) :=
    fun E ↦ boundedDerivedRatPreStability.slicing.exists_harderNarasimhan E
  refine ⟨hdom, BridgelandPreStability.ext (TriangulatedK0.hom_ext fun X ↦ ?_)
    (Slicing.ext (funext fun φ ↦ ?_))⟩
  · rw [pullback_charge_apply, TriangulatedK0.map_of]; rfl
  · ext X; rfl

end InducedWitnesses

end Triangulated

end CategoryTheory
