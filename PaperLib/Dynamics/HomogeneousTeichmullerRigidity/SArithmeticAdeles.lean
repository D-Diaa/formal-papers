module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticLocal
public import TauCeti.NumberTheory.NumberField.SUnits.Lattice

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

/-!
# $S$-Adelic Strong Approximation and Blichfeldt–Minkowski Geometry of Numbers

standard Lean axioms $S$-adelic approximation and geometry of numbers over a number field $F$
with a finite
place set $S$ containing all archimedean places:

1. Coordinate helpers `sAdeleAtInf`, `sAdeleAtFin` and real positive scalars `realScale` in
   `w.Completion`.
2. Simultaneous $S$-adele approximation / cocompactness of $\mathcal{O}_{F, S}$ inside
   `SAdele F S` (`exists_bound_forall_exists_sub_sInteger_le`,
   `exists_isCompact_forall_exists_sub_sInteger_mem`).
3. Blichfeldt–Minkowski first theorem for the global $S$-height `sHeight`
   (`exists_nonzero_sHeight_le`) and attainment of the minimum of `sHeight` on
   $\mathcal{O}_{F, S}^n \setminus \{0\}$ (`exists_min_sHeight_sInteger`).
-/

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology ValuativeRel
open scoped ENNReal Matrix MatrixGroups Pointwise

namespace Dynamics

@[expose] public section

section SAdeleHelpers

variable {F : Type*} [Field F] [NumberField F]

/-- Evaluation of an $S$-adele at an infinite place `w`, typed as `w.Completion`. -/
def sAdeleAtInf {S : Finset (NumberFieldPlace F)}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    (a : SAdele F S) (w : InfinitePlace F) : w.Completion :=
  a ⟨Sum.inl w, hS w⟩

/-- Evaluation of an $S$-adele at a finite place `p ∈ finitePlacesFinset S`, typed as
`p.1.adicCompletion F`. -/
def sAdeleAtFin {S : Finset (NumberFieldPlace F)}
    (a : SAdele F S) (p : finitePlacesFinset S) : p.1.adicCompletion F :=
  a ⟨Sum.inr p.1, mem_finitePlacesFinset.mp p.2⟩

/-- Real scalar embedded into the archimedean completion `w.Completion`. -/
noncomputable def realScale (w : InfinitePlace F) (r : ℝ) : w.Completion := by
  classical
  exact if hw : w.IsReal then
    (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm r
  else
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (InfinitePlace.not_isReal_iff_isComplex.mp hw)).symm (r : ℂ)

end SAdeleHelpers

end

public section

section RealScaleProps

variable {F : Type*} [Field F]

lemma realScale_of_isReal {w : InfinitePlace F} (hw : w.IsReal) (r : ℝ) :
    realScale w r = (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm r := by
  classical
  simp [realScale, hw]

lemma realScale_of_isComplex {w : InfinitePlace F} (hw : w.IsComplex) (r : ℝ) :
    realScale w r = (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm (r : ℂ) := by
  classical
  have hnot : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw
  simp [realScale, hnot]

lemma norm_realScale (w : InfinitePlace F) (r : ℝ) : ‖realScale w r‖ = |r| := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · rw [realScale_of_isReal hw]
    let he := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    have h0 : he.symm 0 = 0 :=
      map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm
    have hdist := he.symm.isometry.dist_eq r 0
    change ‖he.symm r‖ = |r|
    simpa only [dist_zero_right, h0, Real.norm_eq_abs] using hdist
  · rw [realScale_of_isComplex hw]
    let he := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw
    have h0 : he.symm 0 = 0 :=
      map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm
    have hdist := he.symm.isometry.dist_eq (r : ℂ) 0
    change ‖he.symm (r : ℂ)‖ = |r|
    simpa only [dist_zero_right, h0, Complex.norm_real, Real.norm_eq_abs] using hdist

lemma localScalarNorm_realScale [NumberField F] (w : InfinitePlace F) {r : ℝ} (hr : 0 ≤ r) :
    localScalarNorm (.inl w : NumberFieldPlace F) (realScale w r) = r ^ w.mult := by
  rw [localScalarNorm_inl, norm_realScale, abs_of_nonneg hr]

lemma realScale_ne_zero (w : InfinitePlace F) {r : ℝ} (hr : r ≠ 0) :
    realScale w r ≠ 0 := by
  intro h0
  have hn := norm_realScale w r
  rw [h0, norm_zero] at hn
  exact hr (abs_eq_zero.mp hn.symm)

@[simp] lemma realScale_one (w : InfinitePlace F) : realScale w 1 = 1 := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · rw [realScale_of_isReal hw, map_one]
  · rw [realScale_of_isComplex hw, Complex.ofReal_one, map_one]

lemma realScale_mul (w : InfinitePlace F) (r s : ℝ) :
    realScale w (r * s) = realScale w r * realScale w s := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · rw [realScale_of_isReal hw, realScale_of_isReal hw, realScale_of_isReal hw, map_mul]
  · rw [realScale_of_isComplex hw, realScale_of_isComplex hw, realScale_of_isComplex hw,
      Complex.ofReal_mul, map_mul]

lemma realScale_inv (w : InfinitePlace F) (r : ℝ) :
    realScale w r⁻¹ = (realScale w r)⁻¹ := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · rw [realScale_of_isReal hw, realScale_of_isReal hw, map_inv₀]
  · rw [realScale_of_isComplex hw, realScale_of_isComplex hw, Complex.ofReal_inv, map_inv₀]

end RealScaleProps

/-! ### 4. Cocompact approximation of $S$-adeles by $\mathcal{O}_{F, S}$ -/

section CocompactSAdele

variable {F : Type*} [Field F] [NumberField F]

/-- **Simultaneous $S$-adele approximation by $\mathcal{O}_{F, S}$**: there is a constant
$C_{\mathrm{inf}} \ge 0$ depending only on $F$ such that every $S$-adele $a$ can be translated by
an $S$-integer $r \in \mathcal{O}_{F, S}$ to have norm $\le C_{\mathrm{inf}}$ at every infinite
place and lie in $\mathcal{O}_p$ at every finite place $p \in S$. -/
theorem exists_bound_forall_exists_sub_sInteger_le
    (S : Finset (NumberFieldPlace F))
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S) :
    ∃ C_inf : ℝ, 0 ≤ C_inf ∧
      ∀ a : SAdele F S, ∃ r : (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F,
        (∀ w : InfinitePlace F,
          ‖sAdeleAtInf hS a w - algebraMap F w.Completion (r : F)‖ ≤ C_inf) ∧
        (∀ p : finitePlacesFinset S,
          sAdeleAtFin a p - algebraMap F (p.1.adicCompletion F) (r : F) ∈
            p.1.adicCompletionIntegers F) := by
  classical
  let b := mixedEmbedding.latticeBasis F
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let K_inf : Set (InfiniteAdeleRing F) := e.symm '' parallelepiped b
  have hK_inf_comp : IsCompact K_inf :=
    b.parallelepiped.isCompact.image (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm F)
  have hcont_sum : Continuous fun z : InfiniteAdeleRing F ↦ ∑ w : InfinitePlace F, ‖z w‖ := by
    fun_prop
  obtain ⟨C₀, hC₀⟩ := hK_inf_comp.exists_bound_of_continuousOn hcont_sum.continuousOn
  let C_inf : ℝ := max C₀ 0
  refine ⟨C_inf, le_max_right _ _, fun a ↦ ?_⟩
  have hfin_set : { p : HeightOneSpectrum (RingOfIntegers F) | p ∈ finitePlacesFinset S }.Finite :=
    (finitePlacesFinset S).finite_toSet
  let af : FiniteAdeleRing (RingOfIntegers F) F := RestrictedProduct.mk
    (fun p ↦ if hp : p ∈ finitePlacesFinset S then sAdeleAtFin a ⟨p, hp⟩ else 0)
    (by
      filter_upwards [hfin_set.compl_mem_cofinite] with p hp
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hp
      simp only [hp, ↓reduceDIte]
      exact zero_mem _)
  obtain ⟨x, hx⟩ := FiniteAdeleRing.exists_forall_sub_algebraMap_mem_adicCompletionIntegers af
  have hxR : x ∈ (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F := by
    intro p hp
    have hp' : p ∉ finitePlacesFinset S := by rwa [← Finset.mem_coe, coe_finitePlacesFinset]
    have hpx := hx p
    have hafp : af p = 0 := by
      change (if hp : p ∈ finitePlacesFinset S then
        sAdeleAtFin a ⟨p, hp⟩ else (0 : p.adicCompletion F)) = 0
      simp [hp']
    rw [hafp, zero_sub] at hpx
    have hmem := neg_mem hpx
    rw [neg_neg, HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, p.valuedAdicCompletion_eq_valuation' x] at hmem
    exact hmem
  let ainf : InfiniteAdeleRing F := fun w ↦ sAdeleAtInf hS a w
  obtain ⟨y, hy⟩ := InfiniteAdeleRing.exists_sub_algebraMap_integer_mem_parallelepiped F
    (ainf - algebraMap F (InfiniteAdeleRing F) x)
  have hyR : algebraMap (RingOfIntegers F) F y ∈
      (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F := fun p _ ↦
    p.valuation_le_one y
  let r : (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F :=
    ⟨x + algebraMap (RingOfIntegers F) F y, add_mem hxR hyR⟩
  refine ⟨r, fun w ↦ ?_, fun p ↦ ?_⟩
  · let z : InfiniteAdeleRing F := ainf - algebraMap F (InfiniteAdeleRing F) (r : F)
    have hzK : z ∈ K_inf := by
      refine ⟨_, hy, ?_⟩
      change e.symm (e (ainf - algebraMap F (InfiniteAdeleRing F) x -
        algebraMap F (InfiniteAdeleRing F) (algebraMap (RingOfIntegers F) F y))) = z
      rw [e.symm_apply_apply]
      simp only [z, r, map_add]
      abel
    have hsum_le : ∑ w' : InfinitePlace F, ‖z w'‖ ≤ C_inf := by
      have h0 := hC₀ z hzK
      have hnonneg : 0 ≤ ∑ w' : InfinitePlace F, ‖z w'‖ :=
        Finset.sum_nonneg fun w' _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnonneg] at h0
      exact h0.trans (le_max_left _ _)
    have hw_le : ‖z w‖ ≤ ∑ w' : InfinitePlace F, ‖z w'‖ :=
      Finset.single_le_sum (fun w' _ ↦ norm_nonneg (z w')) (Finset.mem_univ w)
    have hzw : z w = sAdeleAtInf hS a w - algebraMap F w.Completion (r : F) := rfl
    rw [← hzw]
    exact hw_le.trans hsum_le
  · have hpx := hx p.1
    have hafp : af p.1 = sAdeleAtFin a p := by
      change (if hp : p.1 ∈ finitePlacesFinset S then
        sAdeleAtFin a ⟨p.1, hp⟩ else (0 : p.1.adicCompletion F)) = _
      simp [p.2]
    rw [hafp] at hpx
    have hy_int : algebraMap F (p.1.adicCompletion F) (algebraMap (RingOfIntegers F) F y) ∈
        p.1.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers,
        HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self_apply, p.1.valuedAdicCompletion_eq_valuation']
      exact p.1.valuation_le_one y
    have hsub : sAdeleAtFin a p - algebraMap F (p.1.adicCompletion F) (r : F) =
        (sAdeleAtFin a p - algebraMap F (p.1.adicCompletion F) x) -
          algebraMap F (p.1.adicCompletion F) (algebraMap (RingOfIntegers F) F y) := by
      simp only [r, map_add]
      ring
    rw [hsub]
    exact sub_mem hpx hy_int

private def archClosedBall (w : InfinitePlace F) (C : ℝ) : Set w.Completion :=
  { x : w.Completion | ‖x‖ ≤ C }

omit [NumberField F] in
private lemma isCompact_archClosedBall (w : InfinitePlace F) (C : ℝ) :
    IsCompact (archClosedBall w C) := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · let he := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    have hpre : archClosedBall w C = he ⁻¹' Metric.closedBall (0 : ℝ) C := by
      ext x
      simp only [archClosedBall, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall,
        dist_zero_right]
      have h0 : he 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal hw)
      have hd := he.isometry.dist_eq x 0
      have hx : ‖he x‖ = ‖x‖ := by simpa only [dist_zero_right, h0] using hd
      rw [hx]
    rw [hpre]
    exact he.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall 0 C)
  · let he := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw
    have hpre : archClosedBall w C = he ⁻¹' Metric.closedBall (0 : ℂ) C := by
      ext x
      simp only [archClosedBall, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall,
        dist_zero_right]
      have h0 : he 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)
      have hd := he.isometry.dist_eq x 0
      have hx : ‖he x‖ = ‖x‖ := by simpa only [dist_zero_right, h0] using hd
      rw [hx]
    rw [hpre]
    exact he.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall 0 C)

private noncomputable def sAdeleCompactBox (C_inf : ℝ) :
    (v : NumberFieldPlace F) → Set (NumberFieldCompletion F v)
  | .inl w => archClosedBall w C_inf
  | .inr p => (p.adicCompletionIntegers F : Set (p.adicCompletion F))

/-- Compact fundamental representative set for `SAdele F S` modulo $\mathcal{O}_{F, S}$. -/
theorem exists_isCompact_forall_exists_sub_sInteger_mem
    (S : Finset (NumberFieldPlace F))
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S) :
    ∃ D : Set (SAdele F S), IsCompact D ∧
      ∀ a : SAdele F S, ∃ r : (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F,
        a - toSAdele F S (r : F) ∈ D := by
  obtain ⟨C_inf, _, happrox⟩ := exists_bound_forall_exists_sub_sInteger_le S hS
  refine ⟨Set.univ.pi (fun v : S ↦ sAdeleCompactBox C_inf v.1),
    isCompact_univ_pi fun ⟨v, _⟩ ↦ ?_, fun a ↦ ?_⟩
  · cases v with
    | inl w =>
      exact isCompact_archClosedBall w C_inf
    | inr p =>
      have _ : Finite (RingOfIntegers F ⧸ p.asIdeal) :=
        Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
      change IsCompact (p.adicCompletionIntegers F : Set (p.adicCompletion F))
      have heq : (p.adicCompletionIntegers F : Set (p.adicCompletion F)) =
          (fun x : Unit → p.adicCompletion F ↦ x ()) ''
            TauCeti.integerBox (p.adicCompletion F) Unit := by
        ext x
        simp only [Set.mem_image, TauCeti.mem_integerBox]
        refine ⟨fun hx ↦ ⟨fun _ ↦ x, fun _ ↦ ?_, rfl⟩, ?_⟩
        · rw [p.integer_eq_adicCompletionIntegers]; exact hx
        · rintro ⟨f, hf, rfl⟩
          have h := hf ()
          rw [p.integer_eq_adicCompletionIntegers] at h
          exact h
      rw [heq]
      exact TauCeti.isCompact_integerBox.image (continuous_apply ())
  · obtain ⟨r, hinf, hfin⟩ := happrox a
    refine ⟨r, fun ⟨v, hv⟩ _ ↦ ?_⟩
    cases v with
    | inl w =>
      exact hinf w
    | inr p =>
      exact hfin ⟨p, mem_finitePlacesFinset.mpr hv⟩

end CocompactSAdele

/-! ### 4b. Archimedean and unified local additive Haar scaling -/

section ArchimedeanHaarScaling

private lemma isAddHaarMeasure_map_addHomeo {G H : Type*}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsAddHaarMeasure]
    (φ : G ≃ₜ H) (hφ_add : ∀ x y, φ (x + y) = φ x + φ y) :
    (μ.map φ).IsAddHaarMeasure := by
  have hφ_map (T : Set H) : (μ.map φ) T = μ (φ ⁻¹' T) := by
    have hme : (φ : G → H) = φ.toMeasurableEquiv := rfl
    rw [hme, φ.toMeasurableEquiv.map_apply]
  have _ : (μ.map φ).IsAddLeftInvariant := ⟨fun a ↦ by
    ext T hT
    rw [Measure.map_apply (continuous_const_add a).measurable hT, hφ_map, hφ_map]
    have hpre : φ ⁻¹' ((a + ·) ⁻¹' T) = (φ.symm a + ·) ⁻¹' (φ ⁻¹' T) := by
      ext x
      simp only [Set.mem_preimage, hφ_add, Homeomorph.apply_symm_apply]
    rw [hpre, measure_preimage_add]⟩
  have _ : IsFiniteMeasureOnCompacts (μ.map φ) := ⟨fun K hK ↦ by
    rw [hφ_map]
    exact (φ.isCompact_preimage.mpr hK).measure_lt_top⟩
  have _ : Measure.IsOpenPosMeasure (μ.map φ) := ⟨fun U hU hUne ↦ by
    rw [hφ_map]
    exact (hU.preimage φ.continuous).measure_ne_zero μ (hUne.preimage φ.surjective)⟩
  exact ⟨⟩

private lemma addHaar_image_mulVec_of_isometryRingEquiv {F 𝕜 : Type*} [Field F] [RCLike 𝕜]
    (w : InfinitePlace F) {n : ℕ}
    [MeasurableSpace (Fin n → w.Completion)] [BorelSpace (Fin n → w.Completion)]
    (μ : Measure (Fin n → w.Completion)) [μ.IsAddHaarMeasure]
    (e : w.Completion ≃+* 𝕜) (he : w.Completion ≃ᵢ 𝕜) (h_eq : ∀ x, he x = e x)
    (h : GL (Fin n) w.Completion) (s : Set (Fin n → w.Completion)) :
    μ ((h : Matrix (Fin n) (Fin n) w.Completion).mulVec '' s) =
      ENNReal.ofReal |(LinearMap.restrictScalars ℝ
        (Matrix.toLin' ((h : Matrix (Fin n) (Fin n) w.Completion).map e))).det| * μ s := by
  let φ : (Fin n → w.Completion) ≃ₜ (Fin n → 𝕜) :=
    Homeomorph.piCongrRight fun _ ↦ he.toHomeomorph
  let _ : MeasurableSpace (Fin n → 𝕜) := borel _
  have _ : BorelSpace (Fin n → 𝕜) := ⟨rfl⟩
  have _ : (μ.map φ).IsAddHaarMeasure :=
    isAddHaarMeasure_map_addHomeo μ φ fun x y ↦ funext fun i ↦ by
      change he (x i + y i) = he (x i) + he (y i)
      simp only [h_eq, map_add]
  let M : Matrix (Fin n) (Fin n) 𝕜 := (h : Matrix (Fin n) (Fin n) w.Completion).map e
  have hM_eq : φ '' ((h : Matrix (Fin n) (Fin n) w.Completion).mulVec '' s) =
      ((Matrix.toLin' M).restrictScalars ℝ) '' (φ '' s) := by
    ext y
    simp only [Set.mem_image, exists_exists_and_eq_and]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    have hcomm : φ ((h : Matrix (Fin n) (Fin n) w.Completion).mulVec x) =
        ((Matrix.toLin' M).restrictScalars ℝ) (φ x) := by
      funext i
      change he (∑ j, (h : Matrix (Fin n) (Fin n) w.Completion) i j * x j) =
        ∑ j, e ((h : Matrix (Fin n) (Fin n) w.Completion) i j) * he (x j)
      simp only [h_eq, map_sum, map_mul]
    rw [hcomm]
  have hmeas_eq (T : Set (Fin n → w.Completion)) : μ.map φ (φ '' T) = μ T := by
    have hme : (φ : (Fin n → w.Completion) → (Fin n → 𝕜)) = φ.toMeasurableEquiv := rfl
    rw [hme, φ.toMeasurableEquiv.map_apply]
    exact congrArg μ (Set.preimage_image_eq _ φ.injective)
  have hscale := Measure.addHaar_image_linearMap (μ.map φ)
    ((Matrix.toLin' M).restrictScalars ℝ) (φ '' s)
  rwa [← hM_eq, hmeas_eq, hmeas_eq] at hscale

/-- Archimedean additive Haar scaling at an infinite place `w`. -/
theorem addHaar_image_mulVec_infinitePlace {F : Type*} [Field F]
    (w : InfinitePlace F) {n : ℕ}
    [MeasurableSpace (Fin n → w.Completion)] [BorelSpace (Fin n → w.Completion)]
    (μ : Measure (Fin n → w.Completion)) [μ.IsAddHaarMeasure]
    (h : GL (Fin n) w.Completion) (s : Set (Fin n → w.Completion)) :
    μ ((h : Matrix (Fin n) (Fin n) w.Completion).mulVec '' s) =
      ENNReal.ofReal (‖(h : Matrix (Fin n) (Fin n) w.Completion).det‖ ^ w.mult) * μ s := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    let he := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    rw [addHaar_image_mulVec_of_isometryRingEquiv w μ e he (fun _ ↦ rfl) h s]
    congr 2
    rw [show (Matrix.toLin' ((h : Matrix (Fin n) (Fin n) w.Completion).map e)).restrictScalars ℝ =
        Matrix.toLin' ((h : Matrix (Fin n) (Fin n) w.Completion).map e) from rfl,
      LinearMap.det_toLin', hw.mult_eq_one, pow_one, ← Real.norm_eq_abs]
    have hdetM : ((h : Matrix (Fin n) (Fin n) w.Completion).map e).det =
        e (h : Matrix (Fin n) (Fin n) w.Completion).det :=
      (RingHom.map_det (e : w.Completion →+* ℝ) _).symm
    rw [hdetM]
    have hhe0 : he 0 = 0 := map_zero e
    change ‖he (h : Matrix (Fin n) (Fin n) w.Completion).det‖ = _
    simpa only [dist_zero_right, hhe0] using
      he.isometry.dist_eq (h : Matrix (Fin n) (Fin n) w.Completion).det 0
  · let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
    let he := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw
    rw [addHaar_image_mulVec_of_isometryRingEquiv w μ e he (fun _ ↦ rfl) h s]
    congr 2
    rw [LinearMap.det_restrictScalars_eq_normSq, LinearMap.det_toLin', Complex.normSq_eq_norm_sq,
      abs_of_nonneg (by positivity), hw.mult_eq_two]
    have hdetM : ((h : Matrix (Fin n) (Fin n) w.Completion).map e).det =
        e (h : Matrix (Fin n) (Fin n) w.Completion).det :=
      (RingHom.map_det (e : w.Completion →+* ℂ) _).symm
    rw [hdetM]
    have hhe0 : he 0 = 0 := map_zero e
    have hnorm : ‖e (h : Matrix (Fin n) (Fin n) w.Completion).det‖ =
        ‖(h : Matrix (Fin n) (Fin n) w.Completion).det‖ := by
      change ‖he (h : Matrix (Fin n) (Fin n) w.Completion).det‖ = _
      simpa only [dist_zero_right, hhe0] using
        he.isometry.dist_eq (h : Matrix (Fin n) (Fin n) w.Completion).det 0
    exact congrArg (· ^ 2) hnorm

/-- Unified local additive Haar scaling at any place $v$ of $F$. -/
theorem addHaar_image_mulVec_local {F : Type*} [Field F] [NumberField F]
    (v : NumberFieldPlace F) {n : ℕ}
    [m : MeasurableSpace (Fin n → NumberFieldCompletion F v)]
    [b : BorelSpace (Fin n → NumberFieldCompletion F v)]
    (μ : Measure (Fin n → NumberFieldCompletion F v)) [hμ : μ.IsAddHaarMeasure]
    (h : GL (Fin n) (NumberFieldCompletion F v))
    (s : Set (Fin n → NumberFieldCompletion F v)) :
    μ ((h : Matrix (Fin n) (Fin n) (NumberFieldCompletion F v)).mulVec '' s) =
      ENNReal.ofReal (localScalarNorm v
        (h : Matrix (Fin n) (Fin n) (NumberFieldCompletion F v)).det) * μ s := by
  cases v with
  | inl w => exact @addHaar_image_mulVec_infinitePlace F _ w n m b μ hμ h s
  | inr p => exact @addHaar_image_mulVec_adicCompletion F _ _ p n m b μ hμ h s

end ArchimedeanHaarScaling

/-! ### 5. Blichfeldt–Minkowski geometry of numbers and height minimizer -/

section GeometryOfNumbersHelpers

variable {F : Type*} [Field F] [NumberField F]

omit [NumberField F] in
private lemma isCompact_l2Ball_infinitePlace (w : InfinitePlace F) (n : ℕ) (r : ℝ) :
    IsCompact { x : Fin n → w.Completion |
      ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ ≤ r } := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · let he := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    let φ : (Fin n → w.Completion) ≃ₜ EuclideanSpace ℝ (Fin n) :=
      (Homeomorph.piCongrRight fun _ ↦ he.toHomeomorph).trans (PiLp.homeomorph 2 _).symm
    have hpre : { x : Fin n → w.Completion |
        ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ ≤ r } =
        φ ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      have h0 : he 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal hw)
      have hnorm : ‖φ x‖ = ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ := by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hd := he.isometry.dist_eq (x i) 0
        have hi : ‖he (x i)‖ = ‖x i‖ := by simpa only [dist_zero_right, h0] using hd
        exact congrArg (· ^ 2) hi
      rw [hnorm]
    rw [hpre]
    exact φ.isCompact_preimage.mpr (isCompact_closedBall 0 r)
  · let he := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw
    let φ : (Fin n → w.Completion) ≃ₜ EuclideanSpace ℂ (Fin n) :=
      (Homeomorph.piCongrRight fun _ ↦ he.toHomeomorph).trans (PiLp.homeomorph 2 _).symm
    have hpre : { x : Fin n → w.Completion |
        ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ ≤ r } =
        φ ⁻¹' Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) r := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      have h0 : he 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)
      have hnorm : ‖φ x‖ = ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ := by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hd := he.isometry.dist_eq (x i) 0
        have hi : ‖he (x i)‖ = ‖x i‖ := by simpa only [dist_zero_right, h0] using hd
        exact congrArg (· ^ 2) hi
      rw [hnorm]
    rw [hpre]
    exact φ.isCompact_preimage.mpr (isCompact_closedBall 0 r)

private def minkowskiLocalBall {n : ℕ} (r : ℝ) :
    (v : NumberFieldPlace F) → Set (Fin n → NumberFieldCompletion F v)
  | .inl w => { x : Fin n → w.Completion |
      ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ ≤ r }
  | .inr p => { x : Fin n → p.adicCompletion F | ‖x‖ ≤ 1 }

private lemma isCompact_minkowskiLocalBall {n : ℕ} (r : ℝ) (v : NumberFieldPlace F) :
    IsCompact (minkowskiLocalBall (F := F) (n := n) r v) := by
  cases v with
  | inl w =>
    exact isCompact_l2Ball_infinitePlace w n r
  | inr p =>
    have _ : Finite (RingOfIntegers F ⧸ p.asIdeal) :=
      Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
    change IsCompact { x : Fin n → p.adicCompletion F | ‖x‖ ≤ 1 }
    have heq : { x : Fin n → p.adicCompletion F | ‖x‖ ≤ 1 } =
        TauCeti.integerBox (p.adicCompletion F) (Fin n) := by
      ext x
      simp only [Set.mem_ofPred_eq, TauCeti.mem_integerBox,
        pi_norm_le_iff_of_nonneg zero_le_one, mem_adicCompletion_integer_iff_norm_le_one]
    rw [heq]
    exact TauCeti.isCompact_integerBox

private noncomputable def minkowskiScaleFactor (n : ℕ) (r : ℝ) : NumberFieldPlace F → ℝ
  | .inl w => r ^ (n * w.mult)
  | .inr _ => 1

private noncomputable def minkowskiDiffBound (r : ℝ) : NumberFieldPlace F → ℝ
  | .inl w => (2 * r) ^ w.mult
  | .inr _ => 1

omit [NumberField F] in
private lemma measure_minkowskiLocalBall_one_pos_inf {n : ℕ} (w : InfinitePlace F)
    [MeasurableSpace (Fin n → w.Completion)]
    (μ : Measure (Fin n → w.Completion)) [μ.IsAddHaarMeasure] :
    0 < μ { x : Fin n → w.Completion |
      ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ ≤ 1 } := by
  let U : Set (Fin n → w.Completion) :=
    (PiLp.homeomorph 2 fun _ : Fin n ↦ w.Completion).symm ⁻¹'
      Metric.ball (0 : WithLp 2 (Fin n → w.Completion)) 1
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.preimage (PiLp.homeomorph 2 _).symm.continuous
  have hU_sub : U ⊆ { x : Fin n → w.Completion |
      ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ ≤ 1 } := fun x hx ↦ by
    simp only [U, Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hx
    exact le_of_lt hx
  have h0 : (PiLp.homeomorph 2 fun _ : Fin n ↦ w.Completion).symm 0 = 0 := rfl
  have hU_ne : U.Nonempty := ⟨0, by simp [U, h0]⟩
  exact (hU_open.measure_pos μ hU_ne).trans_le (measure_mono hU_sub)

private lemma measure_minkowskiLocalBall_one_pos_fin {n : ℕ}
    (p : HeightOneSpectrum (RingOfIntegers F))
    [MeasurableSpace (Fin n → p.adicCompletion F)]
    (μ : Measure (Fin n → p.adicCompletion F)) [μ.IsAddHaarMeasure] :
    0 < μ { x : Fin n → p.adicCompletion F | ‖x‖ ≤ 1 } := by
  have _ : Finite (RingOfIntegers F ⧸ p.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  have heq : { x : Fin n → p.adicCompletion F | ‖x‖ ≤ 1 } =
      TauCeti.integerBox (p.adicCompletion F) (Fin n) := by
    ext x
    simp only [Set.mem_ofPred_eq, TauCeti.mem_integerBox,
      pi_norm_le_iff_of_nonneg zero_le_one, mem_adicCompletion_integer_iff_norm_le_one]
  rw [heq]
  exact TauCeti.isOpen_integerBox.measure_pos μ
    ⟨0, TauCeti.mem_integerBox.mpr fun _ ↦ zero_mem _⟩

private lemma measure_minkowskiLocalBall_one_pos {n : ℕ} (v : NumberFieldPlace F)
    [m : MeasurableSpace (Fin n → NumberFieldCompletion F v)]
    (μ : Measure (Fin n → NumberFieldCompletion F v)) [hμ : μ.IsAddHaarMeasure] :
    0 < μ (minkowskiLocalBall (F := F) (n := n) 1 v) := by
  cases v with
  | inl w => exact @measure_minkowskiLocalBall_one_pos_inf F _ n w m μ hμ
  | inr p => exact @measure_minkowskiLocalBall_one_pos_fin F _ _ n p m μ hμ

omit [NumberField F] in
private lemma measure_minkowskiLocalBall_scale_inf {n : ℕ} (w : InfinitePlace F)
    [MeasurableSpace (Fin n → w.Completion)] [BorelSpace (Fin n → w.Completion)]
    (μ : Measure (Fin n → w.Completion)) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) :
    μ { x : Fin n → w.Completion |
        ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ ≤ r } =
      ENNReal.ofReal (r ^ (n * w.mult)) *
        μ { x : Fin n → w.Completion |
          ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ ≤ 1 } := by
  let c : w.Completionˣ := Units.mk0 (realScale w r) (realScale_ne_zero w hr.ne')
  let sc : GL (Fin n) w.Completion := Matrix.GeneralLinearGroup.scalar (Fin n) c
  have hc_norm : ‖(c : w.Completion)‖ = r := by
    simp only [c, Units.val_mk0, norm_realScale, abs_of_pos hr]
  have hBr : { x : Fin n → w.Completion |
      ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ ≤ r } =
      (sc : Matrix (Fin n) (Fin n) w.Completion).mulVec ''
        { x : Fin n → w.Completion |
          ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ ≤ 1 } := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hx
      refine ⟨(c⁻¹ : w.Completion) • x, ?_, ?_⟩
      · have hsm : (WithLp.equiv 2 (Fin n → w.Completion)).symm
            ((c⁻¹ : w.Completion) • x) =
            (c⁻¹ : w.Completion) • (WithLp.equiv 2 (Fin n → w.Completion)).symm x := rfl
        rw [hsm, norm_smul, norm_inv, hc_norm]
        exact (inv_mul_le_iff₀ hr).mpr (by simpa using hx)
      · funext i
        simp [sc, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    · rintro ⟨y, hy, rfl⟩
      have hsm : (WithLp.equiv 2 (Fin n → w.Completion)).symm
          ((sc : Matrix (Fin n) (Fin n) w.Completion).mulVec y) =
          (c : w.Completion) • (WithLp.equiv 2 (Fin n → w.Completion)).symm y := by
        ext i
        simp [sc, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
      rw [hsm, norm_smul, hc_norm]
      exact (mul_le_mul_of_nonneg_left hy hr.le).trans_eq (mul_one r)
  have hsc_det : ‖(sc : Matrix (Fin n) (Fin n) w.Completion).det‖ ^ w.mult =
      r ^ (n * w.mult) := by
    simp only [sc, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      norm_pow, hc_norm, pow_mul]
  rw [hBr, addHaar_image_mulVec_infinitePlace w μ sc, hsc_det]

private lemma measure_minkowskiLocalBall_scale {n : ℕ} (v : NumberFieldPlace F)
    [m : MeasurableSpace (Fin n → NumberFieldCompletion F v)]
    [b : BorelSpace (Fin n → NumberFieldCompletion F v)]
    (μ : Measure (Fin n → NumberFieldCompletion F v)) [hμ : μ.IsAddHaarMeasure]
    {r : ℝ} (hr : 0 < r) :
    μ (minkowskiLocalBall (F := F) (n := n) r v) =
      ENNReal.ofReal (minkowskiScaleFactor n r v) *
        μ (minkowskiLocalBall (F := F) (n := n) 1 v) := by
  cases v with
  | inl w => exact @measure_minkowskiLocalBall_scale_inf F _ n w m b μ hμ r hr
  | inr p =>
    change μ { x : Fin n → p.adicCompletion F | ‖x‖ ≤ 1 } =
      ENNReal.ofReal 1 * μ { x : Fin n → p.adicCompletion F | ‖x‖ ≤ 1 }
    rw [ENNReal.ofReal_one, one_mul]

private lemma measure_mulVec_minkowskiLocalBall {n : ℕ} (v : NumberFieldPlace F)
    [MeasurableSpace (Fin n → NumberFieldCompletion F v)]
    [BorelSpace (Fin n → NumberFieldCompletion F v)]
    (μ : Measure (Fin n → NumberFieldCompletion F v)) [μ.IsAddHaarMeasure]
    (g : GL (Fin n) (NumberFieldCompletion F v)) {r : ℝ} (hr : 0 < r) :
    μ (((g⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _).mulVec ''
        minkowskiLocalBall (F := F) (n := n) r v) =
      ENNReal.ofReal ((localScalarNorm v (g : Matrix (Fin n) (Fin n) _).det)⁻¹ *
        minkowskiScaleFactor n r v) * μ (minkowskiLocalBall (F := F) (n := n) 1 v) := by
  rw [addHaar_image_mulVec_local v μ g⁻¹]
  have hdet_inv : localScalarNorm v
      (((g⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _).det) =
      (localScalarNorm v (g : Matrix (Fin n) (Fin n) _).det)⁻¹ := by
    rw [← localScalarNorm_inv]
    congr 1
    have hm := congrArg Matrix.det (Units.mul_inv g)
    rw [Matrix.det_mul, Matrix.det_one] at hm
    exact eq_inv_of_mul_eq_one_right hm
  rw [hdet_inv, measure_minkowskiLocalBall_scale v μ hr, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (localScalarNorm_nonneg _ _))]

omit [NumberField F] in
private lemma localVecNorm_sub_le_minkowskiDiffBound_inf {n : ℕ} (w : InfinitePlace F) {r : ℝ}
    {y₁ y₂ : Fin n → w.Completion}
    (h₁ : ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm y₁‖ ≤ r)
    (h₂ : ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm y₂‖ ≤ r) :
    ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm (y₁ - y₂)‖ ^ w.mult ≤ (2 * r) ^ w.mult := by
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  have hsub : (WithLp.equiv 2 (Fin n → w.Completion)).symm (y₁ - y₂) =
      (WithLp.equiv 2 (Fin n → w.Completion)).symm y₁ -
      (WithLp.equiv 2 (Fin n → w.Completion)).symm y₂ := rfl
  rw [hsub]
  calc ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm y₁ -
          (WithLp.equiv 2 (Fin n → w.Completion)).symm y₂‖
      ≤ ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm y₁‖ +
        ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm y₂‖ := norm_sub_le _ _
    _ ≤ r + r := add_le_add h₁ h₂
    _ = 2 * r := by ring

private lemma localVecNorm_sub_le_minkowskiDiffBound_fin {n : ℕ}
    (p : HeightOneSpectrum (RingOfIntegers F))
    {y₁ y₂ : Fin n → p.adicCompletion F} (h₁ : ‖y₁‖ ≤ 1) (h₂ : ‖y₂‖ ≤ 1) :
    ‖y₁ - y₂‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Pi.sub_apply, sub_eq_add_neg]
  refine (norm_add_le_max_adicCompletion p _ _).trans ?_
  rw [norm_neg]
  exact max_le ((norm_le_pi_norm y₁ i).trans h₁) ((norm_le_pi_norm y₂ i).trans h₂)

private lemma localVecNorm_sub_le_minkowskiDiffBound {n : ℕ} (v : NumberFieldPlace F) {r : ℝ}
    {y₁ y₂ : Fin n → NumberFieldCompletion F v}
    (h₁ : y₁ ∈ minkowskiLocalBall (F := F) (n := n) r v)
    (h₂ : y₂ ∈ minkowskiLocalBall (F := F) (n := n) r v) :
    localVecNorm v (y₁ - y₂) ≤ minkowskiDiffBound r v := by
  cases v with
  | inl w => exact localVecNorm_sub_le_minkowskiDiffBound_inf w h₁ h₂
  | inr p => exact localVecNorm_sub_le_minkowskiDiffBound_fin p h₁ h₂

private noncomputable def minHeightBound (R_u M : ℝ) (dF : ℕ) : NumberFieldPlace F → ℝ
  | .inl w => Real.exp (R_u + ((w.mult : ℝ) / (dF : ℝ)) * Real.log M)
  | .inr _ => Real.exp R_u

private def minHeightLocalBox {n : ℕ} (R_u M : ℝ) (dF : ℕ) :
    (v : NumberFieldPlace F) → Set (Fin n → NumberFieldCompletion F v)
  | .inl w => { y : Fin n → w.Completion |
      ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm y‖ ^ w.mult ≤
        Real.exp (R_u + ((w.mult : ℝ) / (dF : ℝ)) * Real.log M) }
  | .inr p => { y : Fin n → p.adicCompletion F | ‖y‖ ≤ Real.exp R_u }

private lemma mem_minHeightLocalBox_iff {n : ℕ} (R_u M : ℝ) (dF : ℕ)
    (v : NumberFieldPlace F) (y : Fin n → NumberFieldCompletion F v) :
    y ∈ minHeightLocalBox (F := F) (n := n) R_u M dF v ↔
      localVecNorm v y ≤ minHeightBound R_u M dF v := by
  cases v <;> rfl

private lemma isCompact_minHeightLocalBox {n : ℕ} (R_u M : ℝ) (dF : ℕ)
    (v : NumberFieldPlace F) :
    IsCompact (minHeightLocalBox (F := F) (n := n) R_u M dF v) := by
  cases v with
  | inl w =>
    let C : ℝ := Real.exp (R_u + ((w.mult : ℝ) / (dF : ℝ)) * Real.log M)
    have hC_pos : 0 < C := Real.exp_pos _
    let rad : ℝ := C ^ (1 / (w.mult : ℝ))
    change IsCompact { y : Fin n → w.Completion |
      ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm y‖ ^ w.mult ≤ C }
    have heq : { y : Fin n → w.Completion |
        ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm y‖ ^ w.mult ≤ C } =
        { y : Fin n → w.Completion |
          ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm y‖ ≤ rad } := by
      ext y
      simp only [Set.mem_ofPred_eq]
      have hw_pos : (0 : ℝ) < w.mult :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero InfinitePlace.mult_ne_zero)
      constructor
      · intro hy
        have h1 := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hy
          (by positivity : 0 ≤ 1 / (w.mult : ℝ))
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
          mul_one_div_cancel hw_pos.ne', Real.rpow_one] at h1
        exact h1
      · intro hy
        have h1 := Real.rpow_le_rpow (norm_nonneg _) hy hw_pos.le
        rw [Real.rpow_natCast, ← Real.rpow_mul hC_pos.le,
          one_div_mul_cancel hw_pos.ne', Real.rpow_one] at h1
        exact h1
    rw [heq]
    exact isCompact_l2Ball_infinitePlace w n rad
  | inr p =>
    have _ : Finite (RingOfIntegers F ⧸ p.asIdeal) :=
      Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[p.adicCompletion F]
    have hϖ_ne : (ϖ : p.adicCompletion F) ≠ 0 := fun h0 ↦ hϖ.ne_zero (Subtype.ext h0)
    have hq_gt : (1 : ℝ) < Nat.card 𝓀[p.adicCompletion F] := by
      exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[p.adicCompletion F])
    obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq_gt).eventually
      (Filter.eventually_gt_atTop (Real.exp R_u))).exists
    change IsCompact { y : Fin n → p.adicCompletion F | ‖y‖ ≤ Real.exp R_u }
    have hsub : { y : Fin n → p.adicCompletion F | ‖y‖ ≤ Real.exp R_u } ⊆
        (TauCeti.scaledIntegerBox (Fin n) (ϖ : p.adicCompletion F) m : Set _) := by
      intro y hy
      rw [SetLike.mem_coe, TauCeti.mem_scaledIntegerBox]
      intro i
      rw [mem_adicCompletion_integer_iff_norm_le_one, norm_mul, norm_pow]
      have hϖ_norm : ‖(ϖ : p.adicCompletion F)‖ = (Nat.card 𝓀[p.adicCompletion F] : ℝ)⁻¹ := by
        rw [← p.coe_normalizedAbsoluteValue_adicCompletion,
          TauCeti.normalizedAbsoluteValue_irreducible hϖ]
        simp
      rw [hϖ_norm, inv_pow]
      have hyi : ‖y i‖ ≤ Real.exp R_u := (norm_le_pi_norm y i).trans hy
      have hpos : (0 : ℝ) < (Nat.card 𝓀[p.adicCompletion F] : ℝ) ^ m := by positivity
      exact (inv_mul_le_iff₀ hpos).mpr (by rw [mul_one]; exact hyi.trans hm.le)
    have hclosed : IsClosed { y : Fin n → p.adicCompletion F | ‖y‖ ≤ Real.exp R_u } :=
      isClosed_le continuous_norm continuous_const
    exact (TauCeti.isCompact_scaledIntegerBox hϖ_ne m).of_isClosed_subset hclosed hsub

end GeometryOfNumbersHelpers

section GeometryOfNumbers

/-- **Blichfeldt–Minkowski first theorem over $\mathcal{O}_{F, S}$**: there exists a constant
$C_{\mathrm{mink}} > 0$ depending only on $(n, F, S)$ such that for every
$h \in \prod_{v \in S} \mathrm{GL}_n(F_v)$, some nonzero $x \in \mathcal{O}_{F, S}^n$ satisfies
`sHeight h x ≤ C_mink * (sDetNorm h) ^ (1 / n : ℝ)`. -/
theorem exists_nonzero_sHeight_le {n : ℕ} (hn : 1 ≤ n)
    (F : Type*) [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F))
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S) :
    ∃ C_mink : ℝ, 0 < C_mink ∧
      ∀ h : ∀ v : S, GL (Fin n) (NumberFieldCompletion F v.1),
        ∃ x : Fin n → (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F,
          x ≠ 0 ∧ sHeight h (fun i ↦ (x i : F)) ≤ C_mink * (sDetNorm h) ^ (1 / (n : ℝ)) := by
  classical
  let R := (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F
  let _ : ∀ v : NumberFieldPlace F, MeasurableSpace (Fin n → NumberFieldCompletion F v) :=
    fun _ ↦ borel _
  have _ : ∀ v : NumberFieldPlace F, BorelSpace (Fin n → NumberFieldCompletion F v) :=
    fun _ ↦ ⟨rfl⟩
  have _ : BorelSpace (SAdeleVec n F S) := Pi.borelSpace
  let μ_v : ∀ v : S, Measure (Fin n → NumberFieldCompletion F v.1) := fun _ ↦ Measure.addHaar
  let μ : Measure (SAdeleVec n F S) := Measure.pi μ_v
  have _ : μ.IsAddHaarMeasure := ⟨⟩
  -- Compact fundamental box `D_n` for `SAdeleVec n F S` modulo `R^n`.
  obtain ⟨D_1, hD_1_comp, hD_1_cov⟩ := exists_isCompact_forall_exists_sub_sInteger_mem S hS
  let swapHomeo : SAdeleVec n F S ≃ₜ (Fin n → SAdele F S) :=
    { toFun := fun z i v ↦ z v i
      invFun := fun y v i ↦ y i v
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun i ↦ continuous_pi fun v ↦
        (continuous_apply i).comp (continuous_apply v)
      continuous_invFun := continuous_pi fun v ↦ continuous_pi fun i ↦
        (continuous_apply v).comp (continuous_apply i) }
  let D_n : Set (SAdeleVec n F S) := swapHomeo ⁻¹' (Set.univ.pi fun _ : Fin n ↦ D_1)
  have hD_n_comp : IsCompact D_n :=
    swapHomeo.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ hD_1_comp)
  have hD_n_cov : ∀ z : SAdeleVec n F S, ∃ x : Fin n → R,
      z - toSAdeleVec n F S (fun i ↦ (x i : F)) ∈ D_n := by
    intro z
    choose rx hrx using fun i : Fin n ↦ hD_1_cov (fun v ↦ z v i)
    refine ⟨rx, fun i _ ↦ ?_⟩
    exact hrx i
  let B (r : ℝ) : Set (SAdeleVec n F S) :=
    Set.univ.pi fun v : S ↦ minkowskiLocalBall (F := F) (n := n) r v.1
  have hB0_pos : 0 < μ (B 1) := by
    rw [Measure.pi_pi, pos_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
    exact (measure_minkowskiLocalBall_one_pos v.1 (μ_v v)).ne'
  have hB0_lt_top : μ (B 1) < ⊤ :=
    (isCompact_univ_pi fun v : S ↦ isCompact_minkowskiLocalBall 1 v.1).measure_lt_top
  have hD_lt_top : μ D_n < ⊤ := hD_n_comp.measure_lt_top
  let dF : ℕ := Module.finrank ℚ F
  have hdF_pos : 0 < dF := Module.finrank_pos
  have hB0_real_pos : 0 < (μ (B 1)).toReal := ENNReal.toReal_pos hB0_pos.ne' hB0_lt_top.ne
  let κ : ℝ := 2 * (μ D_n).toReal / (μ (B 1)).toReal + 1
  have hκ_pos : 0 < κ := by positivity
  let C_mink : ℝ := (2 : ℝ) ^ dF * κ ^ (1 / (n : ℝ))
  refine ⟨C_mink, by positivity, fun h ↦ ?_⟩
  have hdet_pos : 0 < sDetNorm h := sDetNorm_pos h
  let r : ℝ := (κ * sDetNorm h) ^ (1 / ((n : ℝ) * (dF : ℝ)))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (mul_pos hκ_pos hdet_pos) _
  let T_h : SAdeleVec n F S ≃ₜ SAdeleVec n F S :=
    Homeomorph.piCongrRight fun v ↦
      { toFun := (h v : Matrix (Fin n) (Fin n) _).mulVec
        invFun := (((h v)⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _).mulVec
        left_inv := fun x ↦ by
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mulVec]
        right_inv := fun x ↦ by
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.one_mulVec]
        continuous_toFun := continuous_const.matrix_mulVec continuous_id
        continuous_invFun := continuous_const.matrix_mulVec continuous_id }
  let U : Set (SAdeleVec n F S) := T_h ⁻¹' B r
  have hU_comp : IsCompact U :=
    T_h.isCompact_preimage.mpr (isCompact_univ_pi fun v : S ↦ isCompact_minkowskiLocalBall r v.1)
  have hμU : μ U = ENNReal.ofReal (r ^ (n * dF) / sDetNorm h) * μ (B 1) := by
    have hU_eq : U = Set.univ.pi fun v : S ↦
        (((h v)⁻¹ : GL (Fin n) (NumberFieldCompletion F v.1)) : Matrix (Fin n) (Fin n) _).mulVec ''
          minkowskiLocalBall (F := F) (n := n) r v.1 := by
      ext z
      simp only [U, Set.mem_preimage, B, Set.mem_univ_pi, Set.mem_image]
      refine forall_congr' fun v ↦ ⟨fun hz ↦ ?_, ?_⟩
      · change (h v : Matrix (Fin n) (Fin n) _).mulVec (z v) ∈
          minkowskiLocalBall (F := F) (n := n) r v.1 at hz
        exact ⟨(h v : Matrix (Fin n) (Fin n) _).mulVec (z v), hz, by
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mulVec]⟩
      · rintro ⟨y, hy, hyz⟩
        change (h v : Matrix (Fin n) (Fin n) _).mulVec (z v) ∈
          minkowskiLocalBall (F := F) (n := n) r v.1
        rw [← hyz, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec]
        exact hy
    rw [hU_eq, Measure.pi_pi]
    have hfactor : ∀ v : S,
        μ_v v ((((h v)⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _).mulVec ''
            minkowskiLocalBall (F := F) (n := n) r v.1) =
          ENNReal.ofReal ((localScalarNorm v.1
            (h v : Matrix (Fin n) (Fin n) _).det)⁻¹ * minkowskiScaleFactor n r v.1) *
            μ_v v (minkowskiLocalBall (F := F) (n := n) 1 v.1) :=
      fun v ↦ measure_mulVec_minkowskiLocalBall v.1 (μ_v v) (h v) hr_pos
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, ← Measure.pi_pi]
    congr 1
    rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ ↦ by
      refine mul_nonneg (inv_nonneg.mpr (localScalarNorm_nonneg _ _)) ?_
      cases v.1 with
      | inl w => simp only [minkowskiScaleFactor]; positivity
      | inr p => simp only [minkowskiScaleFactor]; exact zero_le_one)]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_comm, div_eq_mul_inv]
    congr 1
    rw [← Fintype.prod_equiv (sPlaceEquiv hS)
      (fun u ↦ minkowskiScaleFactor n r (sPlaceEquiv hS u).1)
      (fun v ↦ minkowskiScaleFactor n r v.1) (fun _ ↦ rfl),
      Fintype.prod_sum_type]
    have hfin1 : ∏ _p : finitePlacesFinset S, (1 : ℝ) = 1 := Finset.prod_const_one
    change (∏ w : InfinitePlace F, r ^ (n * w.mult)) *
      (∏ _p : finitePlacesFinset S, (1 : ℝ)) = r ^ (n * dF)
    rw [hfin1, mul_one, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, InfinitePlace.sum_mult_eq]
  have hr_pow : r ^ (n * dF) = κ * sDetNorm h := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hκ_pos hdet_pos).le]
    have hne : (n : ℝ) * (dF : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr hdF_pos.ne')
    rw [Nat.cast_mul, one_div_mul_cancel hne, Real.rpow_one]
  have hμU_gt : μ D_n < μ U := by
    rw [hμU, hr_pow, mul_div_cancel_right₀ _ hdet_pos.ne']
    have hκ_gt : (μ D_n).toReal < κ * (μ (B 1)).toReal := by
      have h1 : κ * (μ (B 1)).toReal = 2 * (μ D_n).toReal + (μ (B 1)).toReal := by
        dsimp [κ]
        field_simp [hB0_real_pos.ne']
      linarith [ENNReal.toReal_nonneg (a := μ D_n)]
    rw [← ENNReal.ofReal_toReal hD_lt_top.ne, ← ENNReal.ofReal_toReal hB0_lt_top.ne,
      ← ENNReal.ofReal_mul hκ_pos.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hκ_pos hB0_real_pos)).mpr hκ_gt
  have hUD_comp : IsCompact (U - D_n) := by
    rw [show U - D_n = (fun p : SAdeleVec n F S × SAdeleVec n F S ↦ p.1 - p.2) '' (U ×ˢ D_n) by
      ext z; simp [Set.mem_sub]]
    exact (hU_comp.prod hD_n_comp).image continuous_sub
  have hfinI : { x : Fin n → R | toSAdeleVec n F S (fun i ↦ (x i : F)) ∈ U - D_n }.Finite :=
    finite_preimage_toSAdeleVec_of_isCompact hS hUD_comp
  let I : Finset (Fin n → R) := hfinI.toFinset
  have hU_sub : U ⊆ ⋃ x ∈ I, (toSAdeleVec n F S (fun i ↦ (x i : F)) + ·) '' D_n := by
    intro z hzU
    obtain ⟨x, hxD⟩ := hD_n_cov z
    have hxI : x ∈ I := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨z, hzU, z - toSAdeleVec n F S (fun i ↦ (x i : F)), hxD, sub_sub_cancel z _⟩
    exact Set.mem_biUnion hxI ⟨z - toSAdeleVec n F S (fun i ↦ (x i : F)), hxD, add_sub_cancel _ _⟩
  have hnot_disj : ¬ Set.PairwiseDisjoint (I : Set (Fin n → R))
      (fun x ↦ ((-toSAdeleVec n F S (fun i ↦ (x i : F)) + ·) '' U) ∩ D_n) := by
    intro hdisj
    have hmeas_piece : ∀ x ∈ I, MeasurableSet
        (((-toSAdeleVec n F S (fun i ↦ (x i : F)) + ·) '' U) ∩ D_n) := fun x _ ↦
      ((hU_comp.image (continuous_const_add _)).isClosed.measurableSet).inter
        hD_n_comp.isClosed.measurableSet
    have hle : μ U ≤ μ D_n := by
      calc μ U ≤ μ (⋃ x ∈ I, U ∩ ((toSAdeleVec n F S (fun i ↦ (x i : F)) + ·) '' D_n)) :=
            measure_mono fun z hz ↦ by
              obtain ⟨x, hxI, hzx⟩ := Set.mem_iUnion₂.mp (hU_sub hz)
              exact Set.mem_iUnion₂.mpr ⟨x, hxI, hz, hzx⟩
        _ ≤ ∑ x ∈ I, μ (U ∩ ((toSAdeleVec n F S (fun i ↦ (x i : F)) + ·) '' D_n)) :=
            measure_biUnion_finset_le I _
        _ = ∑ x ∈ I, μ (((-toSAdeleVec n F S (fun i ↦ (x i : F)) + ·) '' U) ∩ D_n) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hshift : ((-toSAdeleVec n F S (fun i ↦ (x i : F)) + ·) '' U) ∩ D_n =
                (toSAdeleVec n F S (fun i ↦ (x i : F)) + ·) ⁻¹'
                  (U ∩ ((toSAdeleVec n F S (fun i ↦ (x i : F)) + ·) '' D_n)) := by
              ext y
              simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
              constructor
              · rintro ⟨⟨u, hu, huy⟩, hyD⟩
                have hu_eq : toSAdeleVec n F S (fun i ↦ (x i : F)) + y = u := by
                  rw [← huy]; abel
                exact ⟨hu_eq ▸ hu, y, hyD, rfl⟩
              · rintro ⟨hyU, d, hd, hdy⟩
                refine ⟨⟨toSAdeleVec n F S (fun i ↦ (x i : F)) + y, hyU, by abel⟩, ?_⟩
                have : d = y := add_left_cancel hdy
                rwa [← this]
            rw [hshift, measure_preimage_add]
        _ = μ (⋃ x ∈ I, ((-toSAdeleVec n F S (fun i ↦ (x i : F)) + ·) '' U) ∩ D_n) :=
            (measure_biUnion_finset hdisj hmeas_piece).symm
        _ ≤ μ D_n := measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)
    exact not_le_of_gt hμU_gt hle
  have ⟨x₁, x₂, hne, hnd⟩ : ∃ x₁ x₂ : Fin n → R, x₁ ≠ x₂ ∧
      ¬ Disjoint (((-toSAdeleVec n F S (fun i ↦ (x₁ i : F)) + ·) '' U) ∩ D_n)
        (((-toSAdeleVec n F S (fun i ↦ (x₂ i : F)) + ·) '' U) ∩ D_n) := by
    by_contra h
    apply hnot_disj
    intro x₁ _ x₂ _ hne
    by_contra hnd
    exact h ⟨x₁, x₂, hne, hnd⟩
  rw [Set.not_disjoint_iff] at hnd
  obtain ⟨y, ⟨⟨u₁, hu₁, hu₁_eq⟩, -⟩, ⟨⟨u₂, hu₂, hu₂_eq⟩, -⟩⟩ := hnd
  dsimp only at hu₁_eq hu₂_eq
  refine ⟨x₁ - x₂, sub_ne_zero.mpr hne, ?_⟩
  have hdiff_eq : toSAdeleVec n F S (fun i ↦ ((x₁ - x₂) i : F)) = u₁ - u₂ := by
    have h1 : u₁ = toSAdeleVec n F S (fun i ↦ (x₁ i : F)) + y := by
      rw [← hu₁_eq]; abel
    have h2 : u₂ = toSAdeleVec n F S (fun i ↦ (x₂ i : F)) + y := by
      rw [← hu₂_eq]; abel
    funext v i
    have hsub := congrFun (congrFun (show u₁ - u₂ =
      toSAdeleVec n F S (fun i ↦ (x₁ i : F)) - toSAdeleVec n F S (fun i ↦ (x₂ i : F)) by
        rw [h1, h2]; abel) v) i
    change toNumberFieldCompletion F v.1 ((x₁ i : F) - (x₂ i : F)) = u₁ v i - u₂ v i
    rw [map_sub]
    simpa only [toSAdeleVec_apply, Pi.sub_apply] using hsub.symm
  have hloc_bound : ∀ v : S,
      localVecNorm v.1 ((h v : Matrix (Fin n) (Fin n) _).mulVec
        (toSAdeleVec n F S (fun i ↦ ((x₁ - x₂) i : F)) v)) ≤
      minkowskiDiffBound r v.1 := by
    intro v
    have hlin : (h v : Matrix (Fin n) (Fin n) _).mulVec
        (toSAdeleVec n F S (fun i ↦ ((x₁ - x₂) i : F)) v) =
        (h v : Matrix (Fin n) (Fin n) _).mulVec (u₁ v) -
        (h v : Matrix (Fin n) (Fin n) _).mulVec (u₂ v) := by
      rw [hdiff_eq, Pi.sub_apply, Matrix.mulVec_sub]
    rw [hlin]
    exact localVecNorm_sub_le_minkowskiDiffBound v.1
      (hu₁ v (Set.mem_univ _)) (hu₂ v (Set.mem_univ _))
  calc sHeight h (fun i ↦ ((x₁ - x₂) i : F))
      ≤ ∏ v : S, minkowskiDiffBound r v.1 :=
        Finset.prod_le_prod₀ (fun v _ ↦ localVecNorm_nonneg _ _) (fun v _ ↦ hloc_bound v)
    _ = (2 * r) ^ dF := by
        rw [← Fintype.prod_equiv (sPlaceEquiv hS)
          (fun u ↦ minkowskiDiffBound r (sPlaceEquiv hS u).1)
          (fun v ↦ minkowskiDiffBound r v.1) (fun _ ↦ rfl),
          Fintype.prod_sum_type]
        change (∏ w : InfinitePlace F, (2 * r) ^ w.mult) *
          (∏ _p : finitePlacesFinset S, (1 : ℝ)) = (2 * r) ^ dF
        rw [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    _ = C_mink * (sDetNorm h) ^ (1 / (n : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast r dF,
          ← Real.rpow_mul (mul_pos hκ_pos hdet_pos).le]
        have hexp : 1 / ((n : ℝ) * (dF : ℝ)) * (dF : ℝ) = 1 / (n : ℝ) := by
          have hd : (dF : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdF_pos.ne'
          field_simp [hd]
        rw [hexp, Real.mul_rpow hκ_pos.le hdet_pos.le, ← mul_assoc]

/-- **Attainment of the minimum of `sHeight`** on $\mathcal{O}_{F, S}^n \setminus \{0\}$. -/
theorem exists_min_sHeight_sInteger {n : ℕ} (hn : 1 ≤ n)
    (F : Type*) [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F))
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    (h : ∀ v : S, GL (Fin n) (NumberFieldCompletion F v.1)) :
    ∃ x₀ : Fin n → (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F,
      x₀ ≠ 0 ∧ ∀ x : Fin n → (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F,
        x ≠ 0 → sHeight h (fun i ↦ (x₀ i : F)) ≤ sHeight h (fun i ↦ (x i : F)) := by
  classical
  let R := (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F
  let S_f := finitePlacesFinset S
  let e₀ : Fin n → R := Pi.single ⟨0, hn⟩ 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp [e₀] at this
  let M : ℝ := sHeight h (fun i ↦ (e₀ i : F))
  have hM_pos : 0 < M :=
    sHeight_pos h (fun h0 ↦ he₀_ne (funext fun i ↦ Subtype.ext (congrFun h0 i)))
  obtain ⟨R_u, _, hSUnit⟩ := TauCeti.NumberField.SUnit.exists_forall_abs_log_sub_le S_f
  let dF : ℕ := Module.finrank ℚ F
  have hdF_pos : 0 < dF := Module.finrank_pos
  have hK_comp : IsCompact (Set.univ.pi fun v : S ↦
      minHeightLocalBox (F := F) (n := n) R_u M dF v.1) :=
    isCompact_univ_pi fun v ↦ isCompact_minHeightLocalBox R_u M dF v.1
  let T_h : SAdeleVec n F S ≃ₜ SAdeleVec n F S :=
    Homeomorph.piCongrRight fun v ↦
      { toFun := (h v : Matrix (Fin n) (Fin n) _).mulVec
        invFun := (((h v)⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _).mulVec
        left_inv := fun x ↦ by
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mulVec]
        right_inv := fun x ↦ by
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.one_mulVec]
        continuous_toFun := continuous_const.matrix_mulVec continuous_id
        continuous_invFun := continuous_const.matrix_mulVec continuous_id }
  let K_box : Set (SAdeleVec n F S) :=
    T_h ⁻¹' (Set.univ.pi fun v : S ↦ minHeightLocalBox (F := F) (n := n) R_u M dF v.1)
  have hfin_box : { y : Fin n → R | toSAdeleVec n F S (fun i ↦ (y i : F)) ∈ K_box }.Finite :=
    finite_preimage_toSAdeleVec_of_isCompact hS (T_h.isCompact_preimage.mpr hK_comp)
  have hrescale : ∀ x : Fin n → R, x ≠ 0 → sHeight h (fun i ↦ (x i : F)) ≤ M →
      ∃ y : Fin n → R, y ≠ 0 ∧ toSAdeleVec n F S (fun i ↦ (y i : F)) ∈ K_box ∧
        sHeight h (fun i ↦ (y i : F)) = sHeight h (fun i ↦ (x i : F)) := by
    intro x hx hxM
    have hxF : (fun i ↦ (x i : F)) ≠ 0 :=
      fun h0 ↦ hx (funext fun i ↦ Subtype.ext (congrFun h0 i))
    have hH_pos : 0 < sHeight h (fun i ↦ (x i : F)) := sHeight_pos h hxF
    let L : S → ℝ := fun v ↦ localVecNorm v.1
      ((h v : Matrix (Fin n) (Fin n) _).mulVec (toSAdeleVec n F S (fun i ↦ (x i : F)) v))
    have hL_pos : ∀ v : S, 0 < L v := fun v ↦ localVecNorm_pos <| by
      intro h0
      have hmul := Matrix.mulVec_injective_of_isUnit (h v).isUnit
        (h0.trans (Matrix.mulVec_zero _).symm)
      apply hxF
      funext i
      exact (toNumberFieldCompletion F v.1).injective
        (by simpa [toSAdeleVec_apply] using congrFun hmul i)
    have hsum_log : ∑ v : S, Real.log (L v) = Real.log (sHeight h (fun i ↦ (x i : F))) := by
      rw [← Real.log_prod (fun v _ ↦ (hL_pos v).ne')]
      rfl
    let z : InfinitePlace F → ℝ := fun w ↦
      -(Real.log (L ⟨.inl w, hS w⟩) - ((w.mult : ℝ) / (dF : ℝ)) *
        Real.log (sHeight h (fun i ↦ (x i : F))))
    let z' : HeightOneSpectrum (RingOfIntegers F) → ℝ := fun p ↦
      if hp : p ∈ S_f then -Real.log (L ⟨.inr p, mem_finitePlacesFinset.mp hp⟩) else 0
    have hsum_zero : ∑ w : InfinitePlace F, z w + ∑ p ∈ S_f, z' p = 0 := by
      have hinf_sum : ∑ w : InfinitePlace F, z w =
          -(∑ w : InfinitePlace F, Real.log (L ⟨.inl w, hS w⟩)) +
            Real.log (sHeight h (fun i ↦ (x i : F))) := by
        simp only [z, neg_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
          ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
        have hd : (dF : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdF_pos.ne'
        rw [div_self hd, one_mul]
        ring
      have hfin_sum : ∑ p ∈ S_f, z' p =
          -∑ p : S_f, Real.log (L ⟨.inr p.1, mem_finitePlacesFinset.mp p.2⟩) := by
        rw [← Finset.sum_coe_sort, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [z', p.2]
      rw [hinf_sum, hfin_sum]
      have hsum_eq : (∑ w : InfinitePlace F, Real.log (L ⟨.inl w, hS w⟩)) +
          ∑ p : S_f, Real.log (L ⟨.inr p.1, mem_finitePlacesFinset.mp p.2⟩) =
          Real.log (sHeight h (fun i ↦ (x i : F))) := by
        rw [← hsum_log, ← Fintype.sum_equiv (sPlaceEquiv hS)
          (fun u ↦ Real.log (L (sPlaceEquiv hS u))) (fun v ↦ Real.log (L v)) (fun _ ↦ rfl),
          Fintype.sum_sum_type]
        rfl
      linarith
    obtain ⟨u, hu_inf, hu_fin⟩ := hSUnit z z' hsum_zero
    let u' : (finitePlacesOf (S : Set (NumberFieldPlace F))).unit F :=
      ⟨u.1, by rw [← coe_finitePlacesFinset]; exact u.2⟩
    let uR : Rˣ := Set.unitEquivUnitsInteger _ F u'
    have huR_coe : ((uR : R) : F) = ((u : Fˣ) : F) :=
      Set.val_unitEquivUnitsInteger_apply_coe _ F u'
    let y : Fin n → R := (uR : R) • x
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hx
      funext i
      have hi := congrFun hy0 i
      simp only [y, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      have hmul := congrArg (((uR⁻¹ : Rˣ) : R) * ·) hi
      simpa [← mul_assoc] using hmul
    have hy_coe : (fun i ↦ (y i : F)) = ((uR : R) : F) • (fun i ↦ (x i : F)) := by
      funext i; rfl
    refine ⟨y, hy_ne, fun ⟨v, hv⟩ _ ↦ ?_, by rw [hy_coe, sHeight_smul_sUnit hS]⟩
    have hmulVec_eq : (h ⟨v, hv⟩ : Matrix (Fin n) (Fin n) _).mulVec
        (toSAdeleVec n F S (fun i ↦ (y i : F)) ⟨v, hv⟩) =
        toNumberFieldCompletion F v ((u : Fˣ) : F) •
          (h ⟨v, hv⟩ : Matrix (Fin n) (Fin n) _).mulVec
            (toSAdeleVec n F S (fun i ↦ (x i : F)) ⟨v, hv⟩) := by
      rw [← Matrix.mulVec_smul]
      congr 1
      funext i
      change toNumberFieldCompletion F v (((uR : R) : F) * (x i : F)) =
        toNumberFieldCompletion F v ((u : Fˣ) : F) * toNumberFieldCompletion F v (x i : F)
      rw [huR_coe, map_mul]
    have hloc_eq : localVecNorm v ((h ⟨v, hv⟩ : Matrix (Fin n) (Fin n) _).mulVec
        (toSAdeleVec n F S (fun i ↦ (y i : F)) ⟨v, hv⟩)) =
        localScalarNorm v (toNumberFieldCompletion F v ((u : Fˣ) : F)) * L ⟨v, hv⟩ := by
      rw [hmulVec_eq, localVecNorm_smul]
    change (h ⟨v, hv⟩ : Matrix (Fin n) (Fin n) _).mulVec
      (toSAdeleVec n F S (fun i ↦ (y i : F)) ⟨v, hv⟩) ∈
      minHeightLocalBox (F := F) (n := n) R_u M dF v
    rw [mem_minHeightLocalBox_iff, hloc_eq, localScalarNorm_toNumberFieldCompletion]
    cases v with
    | inl w =>
      change TauCeti.GlobalNumberFields.normalizedAbsValue (.inr w) ((u : Fˣ) : F) *
          L ⟨.inl w, hv⟩ ≤ Real.exp (R_u + ((w.mult : ℝ) / (dF : ℝ)) * Real.log M)
      rw [TauCeti.GlobalNumberFields.normalizedAbsValue_inr]
      have hw_pos : 0 < w ((u : Fˣ) : F) := InfinitePlace.pos_iff.mpr (u : Fˣ).ne_zero
      have hlog_le : Real.log (w ((u : Fˣ) : F) ^ w.mult * L ⟨.inl w, hv⟩) ≤
          R_u + ((w.mult : ℝ) / (dF : ℝ)) * Real.log M := by
        rw [Real.log_mul (pow_pos hw_pos _).ne' (hL_pos _).ne', Real.log_pow]
        have habs := (abs_le.mp (hu_inf w)).2
        have hlogM : Real.log (sHeight h (fun i ↦ (x i : F))) ≤ Real.log M :=
          Real.log_le_log hH_pos hxM
        have hmult_nonneg : 0 ≤ (w.mult : ℝ) / (dF : ℝ) := by positivity
        have hzw : z w = -(Real.log (L ⟨.inl w, hv⟩) - ((w.mult : ℝ) / (dF : ℝ)) *
            Real.log (sHeight h (fun i ↦ (x i : F)))) := rfl
        nlinarith
      calc w ((u : Fˣ) : F) ^ w.mult * L ⟨.inl w, hv⟩
          = Real.exp (Real.log (w ((u : Fˣ) : F) ^ w.mult * L ⟨.inl w, hv⟩)) :=
            (Real.exp_log (mul_pos (pow_pos hw_pos _) (hL_pos _))).symm
        _ ≤ Real.exp (R_u + ((w.mult : ℝ) / (dF : ℝ)) * Real.log M) :=
            Real.exp_le_exp.mpr hlog_le
    | inr p =>
      change TauCeti.GlobalNumberFields.normalizedAbsValue (.inl p) ((u : Fˣ) : F) *
          L ⟨.inr p, hv⟩ ≤ Real.exp R_u
      have hpS : p ∈ S_f := mem_finitePlacesFinset.mpr hv
      have hp_pos : 0 < FinitePlace.mk p ((u : Fˣ) : F) :=
        FinitePlace.pos_iff.mpr (u : Fˣ).ne_zero
      have hval_eq : TauCeti.GlobalNumberFields.normalizedAbsValue (.inl p) ((u : Fˣ) : F) =
          FinitePlace.mk p ((u : Fˣ) : F) := by
        rw [TauCeti.GlobalNumberFields.normalizedAbsValue_inl, FinitePlace.mk_apply,
          FinitePlace.norm_embedding]
      rw [hval_eq]
      have hlog_le : Real.log (FinitePlace.mk p ((u : Fˣ) : F) * L ⟨.inr p, hv⟩) ≤ R_u := by
        rw [Real.log_mul hp_pos.ne' (hL_pos _).ne']
        have habs := (abs_le.mp (hu_fin p hpS)).2
        have hzp : z' p = -Real.log (L ⟨.inr p, hv⟩) := by simp [z', hpS]
        linarith
      calc FinitePlace.mk p ((u : Fˣ) : F) * L ⟨.inr p, hv⟩
          = Real.exp (Real.log (FinitePlace.mk p ((u : Fˣ) : F) * L ⟨.inr p, hv⟩)) :=
            (Real.exp_log (mul_pos hp_pos (hL_pos _))).symm
        _ ≤ Real.exp R_u := Real.exp_le_exp.mpr hlog_le
  let cand : Finset (Fin n → R) := hfin_box.toFinset.filter (fun y ↦ y ≠ 0)
  have hcand_ne : cand.Nonempty := by
    obtain ⟨y₀, hy₀_ne, hy₀_mem, _⟩ := hrescale e₀ he₀_ne le_rfl
    exact ⟨y₀, Finset.mem_filter.mpr ⟨hfin_box.mem_toFinset.mpr hy₀_mem, hy₀_ne⟩⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := Finset.exists_min_image cand
    (fun y ↦ sHeight h (fun i ↦ (y i : F))) hcand_ne
  refine ⟨x₀, (Finset.mem_filter.mp hx₀_mem).2, fun x hx ↦ ?_⟩
  by_cases hxM : sHeight h (fun i ↦ (x i : F)) ≤ M
  · obtain ⟨y, hy_ne, hy_box, hy_eq⟩ := hrescale x hx hxM
    rw [← hy_eq]
    exact hx₀_min y (Finset.mem_filter.mpr ⟨hfin_box.mem_toFinset.mpr hy_box, hy_ne⟩)
  · obtain ⟨y₀, hy₀_ne, hy₀_mem, hy₀_eq⟩ := hrescale e₀ he₀_ne le_rfl
    have hleM : sHeight h (fun i ↦ (x₀ i : F)) ≤ M := by
      calc sHeight h (fun i ↦ (x₀ i : F))
          ≤ sHeight h (fun i ↦ (y₀ i : F)) :=
            hx₀_min y₀ (Finset.mem_filter.mpr ⟨hfin_box.mem_toFinset.mpr hy₀_mem, hy₀_ne⟩)
        _ = M := hy₀_eq
    exact hleM.trans (le_of_not_ge hxM)

end GeometryOfNumbers

end

end Dynamics
