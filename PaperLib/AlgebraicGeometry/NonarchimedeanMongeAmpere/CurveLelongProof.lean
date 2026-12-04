module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveBranchSep
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.HorizMultFinal
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveLelong
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurvePunctured

import PaperLib.AlgebraicGeometry.Cohomology.ProperFiniteness
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelLattice
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetricExistence
import PaperLib.AlgebraicGeometry.Picard.Ample
import PaperLib.AlgebraicGeometry.Variety.AffineProper
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree

/-!
# Gubler Local Semipositivity on Proper Regular Curves: Weil-Reciprocity Proof

Helper reductions, common branch-separated dominating model construction, and Artinian `-log` norm
decompositions leading to `isVerticallyNefOver_of_isLocallyGloballySemipositive_curve`.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.CurveBranchSep AlgebraicGeometry.CurveDegree
open AlgebraicGeometry.CurveHorizontalMult AlgebraicGeometry.CurveHorizontalMultBridge
open AlgebraicGeometry.CurveHorizontalMultFinal
open AlgebraicGeometry.CurveHorizontalMultLocal AlgebraicGeometry.CurveHorizontalMultScheme
open AlgebraicGeometry.CurveLelong AlgebraicGeometry.CurvePunctured
open AlgebraicGeometry.CurveWeilCurve AlgebraicGeometry.FiberMultiplicity
open AlgebraicGeometry.GraphCompactification
open scoped TensorProduct

namespace AlgebraicGeometry.CurveLelongProof

section ShrinkShilov

/-- Given an open neighborhood `W` of `p₀` with `reductionCenter h𝒳 p₀ = η₀`, we can shrink `W`
to an open neighborhood `W' ⊆ W` of `p₀` avoiding a chosen family of points `p_η` (`η ≠ η₀`) with
`reductionCenter h𝒳 (p_η) = η`. -/
theorem exists_open_shrink_avoid_other_shilov {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    [T2Space (X.BerkovichAnalytification K)]
    [Finite (topSpecialFiberPoints K 𝒳)]
    {W : Set (X.BerkovichAnalytification K)} (hW : IsOpen W)
    {p₀ : X.BerkovichAnalytification K} (hp₀W : p₀ ∈ W) {η₀ : topSpecialFiberPoints K 𝒳}
    (hp₀_red : reductionCenter h𝒳 p₀ = η₀.1)
    (pOf : topSpecialFiberPoints K 𝒳 → X.BerkovichAnalytification K)
    (hpOf_red : ∀ η, reductionCenter h𝒳 (pOf η) = η.1) :
    ∃ W' : Set (X.BerkovichAnalytification K),
      IsOpen W' ∧ p₀ ∈ W' ∧ W' ⊆ W ∧
      ∀ η : topSpecialFiberPoints K 𝒳, η ≠ η₀ → pOf η ∉ W' := by
  classical
  let bad : Set (X.BerkovichAnalytification K) :=
    ⋃ (η : topSpecialFiberPoints K 𝒳) (_ : η ≠ η₀), ({pOf η} : Set _)
  have hbad_fin : bad.Finite :=
    Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_singleton _
  have hbad_cl : IsClosed bad := hbad_fin.isClosed
  have hp₀_not_bad : p₀ ∉ bad := by
    rw [Set.mem_iUnion₂]
    rintro ⟨η, hη, rfl⟩
    exact hη (Subtype.ext ((hpOf_red η).symm.trans hp₀_red))
  refine ⟨W \ bad, hW.sdiff hbad_cl, ⟨hp₀W, hp₀_not_bad⟩, Set.sdiff_subset, fun η hη hmem ↦ ?_⟩
  exact hmem.2 (Set.mem_iUnion₂.mpr ⟨η, hη, rfl⟩)

end ShrinkShilov

section CommonDominatingModel

/-- Any three integral proper flat models `(𝒳₁, 𝒳₂, 𝒳₃)` of a regular proper integral curve `X`
over `K` admit a common dominating projective integral proper flat branch-separated model
`(𝒳''', j''')` with ample line bundle `A'''`. -/
theorem exists_common_branchSeparated_projectiveModel_three {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳₁ 𝒳₂ 𝒳₃ : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsRegular X] [X.IsProperVarietyOver K]
    [hO₁ : Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [hO₂ : Scheme.Over 𝒳₂ (Spec (.of (NormedField.valuationSubring K)))]
    [hO₃ : Scheme.Over 𝒳₃ (Spec (.of (NormedField.valuationSubring K)))]
    {j₁ : X ⟶ 𝒳₁} {j₂ : X ⟶ 𝒳₂} {j₃ : X ⟶ 𝒳₃}
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (h𝒳₂ : IsProperFlatModelOver K X 𝒳₂ j₂)
    (h𝒳₃ : IsProperFlatModelOver K X 𝒳₃ j₃)
    (hdim : X.varietyDim K = 1) :
    ∃ (𝒳' : Scheme.{u}) (_ : 𝒳'.Over (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒳') (j' : X ⟶ 𝒳') (_ : IsProperFlatModelOver K X 𝒳' j')
      (A' : InvertibleSheaf 𝒳')
      (π₁ : 𝒳' ⟶ 𝒳₁) (π₂ : 𝒳' ⟶ 𝒳₂) (π₃ : 𝒳' ⟶ 𝒳₃),
      IsProper π₁ ∧ IsProper π₂ ∧ IsProper π₃ ∧
      π₁ ≫ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) =
        𝒳' ↘ Spec (.of (NormedField.valuationSubring K)) ∧
      π₂ ≫ (𝒳₂ ↘ Spec (.of (NormedField.valuationSubring K))) =
        𝒳' ↘ Spec (.of (NormedField.valuationSubring K)) ∧
      π₃ ≫ (𝒳₃ ↘ Spec (.of (NormedField.valuationSubring K))) =
        𝒳' ↘ Spec (.of (NormedField.valuationSubring K)) ∧
      j' ≫ π₁ = j₁ ∧ j' ≫ π₂ = j₂ ∧ j' ≫ π₃ = j₃ ∧
      (LineBundleClass.mk A').IsAmple ∧
      (∀ η' ∈ topSpecialFiberPoints K 𝒳', ∀ p q : X.BerkovichAnalytification K,
        reductionCenter (h𝒳 := ‹IsProperFlatModelOver K X 𝒳' j'›) p = η' →
        reductionCenter (h𝒳 := ‹IsProperFlatModelOver K X 𝒳' j'›) q = η' → p = q) := by
  let R := NormedField.valuationSubring K
  have _ : IsProper (X ↘ Spec (.of K)) := h𝒳₁.isProper_over
  have _ : LocallyOfFiniteType (X ↘ Spec (.of K)) := h𝒳₁.isProper_over.toLocallyOfFiniteType
  let 𝒳s : Fin 3 → Scheme.{u} := fun i ↦
    match i with
    | 0 => 𝒳₁
    | 1 => 𝒳₂
    | 2 => 𝒳₃
  let hOv : ∀ i : Fin 3, Scheme.Over (𝒳s i) (Spec (.of R)) := fun i ↦
    match i with
    | 0 => hO₁
    | 1 => hO₂
    | 2 => hO₃
  let js : ∀ i : Fin 3, X ⟶ 𝒳s i := fun i ↦
    match i with
    | 0 => j₁
    | 1 => j₂
    | 2 => j₃
  have hMod : ∀ i : Fin 3, @IsProperFlatModelOver K _ _ X _ (𝒳s i) (hOv i) (js i) := fun i ↦
    match i with
    | 0 => h𝒳₁
    | 1 => h𝒳₂
    | 2 => h𝒳₃
  obtain ⟨𝒴₀, _, _, j₀, h𝒴₀, π₀, hπ₀_prop, hπ₀_over, hπ₀_comm⟩ :=
    exists_common_integral_model K 𝒳s hOv js hMod
  obtain ⟨𝒴₁, _, _, jY₁, h𝒴₁, g₁, hg₁_prop, hg₁_over, hg₁_comm, hProj₁⟩ :=
    AlgebraicGeometry.exists_projective_dominating_model_of_curve h𝒴₀ hdim
  obtain ⟨A₁, hA₁⟩ := AlgebraicGeometry.exists_ample_on_projectiveModel (R := R) (Y := 𝒴₁)
  have hA₁' : (LineBundleClass.mk A₁).IsAmple := InvertibleSheaf.isAmple_iff.mp hA₁
  obtain ⟨𝒳', _, _, π_bs, _, j', h𝒳', A', hπ_fin, _, hπ_over, hπ_comm, hA', hsep⟩ :=
    exists_branchSeparated_projectiveModel h𝒴₁ hdim A₁ hA₁'
  have _ : IsProper π_bs := inferInstance
  refine ⟨𝒳', inferInstance, inferInstance, j', h𝒳', A',
    π_bs ≫ g₁ ≫ π₀ 0, π_bs ≫ g₁ ≫ π₀ 1, π_bs ≫ g₁ ≫ π₀ 2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hA', hsep⟩
  · have _ := hπ₀_prop 0; exact inferInstance
  · have _ := hπ₀_prop 1; exact inferInstance
  · have _ := hπ₀_prop 2; exact inferInstance
  · rw [Category.assoc, Category.assoc, hπ₀_over 0, hg₁_over, hπ_over]
  · rw [Category.assoc, Category.assoc, hπ₀_over 1, hg₁_over, hπ_over]
  · rw [Category.assoc, Category.assoc, hπ₀_over 2, hg₁_over, hπ_over]
  · rw [← Category.assoc, ← Category.assoc, hπ_comm, hg₁_comm, hπ₀_comm 0]
  · rw [← Category.assoc, ← Category.assoc, hπ_comm, hg₁_comm, hπ₀_comm 1]
  · rw [← Category.assoc, ← Category.assoc, hπ_comm, hg₁_comm, hπ₀_comm 2]

end CommonDominatingModel

section LogNormArtinian

open spectralNorm in
/-- Logarithmic version of `CurveLelong.norm_det_mulLeft_artinian` for a unit `u` modulo every
maximal ideal of a finite `K`-algebra `Q` (`‖det_K(mulLeft u)‖ ≠ 0`). -/
theorem neg_log_norm_det_mulLeft_artinian
    {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (Q : Type u) [CommRing Q] [Algebra K Q] [Module.Finite K Q] :
    ∃ (_ : Fintype (MaximalSpectrum Q)) (w : MaximalSpectrum Q → ℕ),
      (∀ 𝔪, 1 ≤ w 𝔪) ∧
      Module.finrank K Q =
        ∑ 𝔪 : MaximalSpectrum Q, w 𝔪 * Module.finrank K (Q ⧸ 𝔪.asIdeal) ∧
      ∀ u : Q, IsUnit u →
        -Real.log ‖(LinearMap.mulLeft K u).det‖ =
          ∑ 𝔪 : MaximalSpectrum Q,
            (w 𝔪 * Module.finrank K (Q ⧸ 𝔪.asIdeal) : ℝ) *
              (-Real.log (let _ := Ideal.Quotient.field 𝔪.asIdeal
                spectralNorm K (Q ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal u))) := by
  classical
  obtain ⟨_, w, hw1, hfin, hdet⟩ := norm_det_mulLeft_artinian (K := K) Q
  refine ⟨inferInstance, w, hw1, hfin, fun u hu ↦ ?_⟩
  rw [hdet u]
  have hne : ∀ 𝔪 ∈ (Finset.univ : Finset (MaximalSpectrum Q)),
      (let _ := Ideal.Quotient.field 𝔪.asIdeal
       spectralNorm K (Q ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal u) ^
         (w 𝔪 * Module.finrank K (Q ⧸ 𝔪.asIdeal))) ≠ 0 := by
    intro 𝔪 _
    let _ : Field (Q ⧸ 𝔪.asIdeal) := Ideal.Quotient.field 𝔪.asIdeal
    have _ : Module.Finite K (Q ⧸ 𝔪.asIdeal) := Module.Finite.quotient K _
    have hu_q : Ideal.Quotient.mk 𝔪.asIdeal u ≠ 0 :=
      (hu.map (Ideal.Quotient.mk 𝔪.asIdeal)).ne_zero
    have hsp_ne : spectralNorm K (Q ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal u) ≠ 0 := by
      intro h0
      have hpow : spectralNorm K (Q ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal u) ^
          Module.finrank K (Q ⧸ 𝔪.asIdeal) = 0 := by
        rw [h0, zero_pow (Module.finrank_pos (R := K) (M := Q ⧸ 𝔪.asIdeal)).ne']
      rw [← CurveLelong.norm_algebraNorm_eq_spectralNorm_pow (K := K) (L := Q ⧸ 𝔪.asIdeal)] at hpow
      rw [norm_eq_zero] at hpow
      exact hu_q (Algebra.norm_eq_zero_iff.mp hpow)
    exact pow_ne_zero _ hsp_ne
  rw [Real.log_prod hne, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun 𝔪 _ ↦ ?_
  rw [Real.log_pow, neg_mul_eq_mul_neg, Nat.cast_mul]

open spectralNorm in
/-- **CRT Uniqueness for Artinian `-log` Multiplicities**: any multiplicity function `w` satisfying
the conclusion of `neg_log_norm_det_mulLeft_artinian` is uniquely determined on every maximal
ideal `𝔪` by `w 𝔪 * finrank K (Q ⧸ 𝔪.asIdeal) = finrank K (Q ⧸ 𝔪.asIdeal ^ n)` for any
nilpotency exponent `n` of `nilradical Q`. -/
theorem neg_log_norm_det_mulLeft_artinian_unique
    {K : Type u} [NontriviallyNormedField K]
    (Q : Type u) [CommRing Q] [Algebra K Q] [Module.Finite K Q]
    [Fintype (MaximalSpectrum Q)] (w : MaximalSpectrum Q → ℕ)
    (hdet : ∀ u : Q, IsUnit u →
      -Real.log ‖(LinearMap.mulLeft K u).det‖ =
        ∑ 𝔪 : MaximalSpectrum Q,
          (w 𝔪 * Module.finrank K (Q ⧸ 𝔪.asIdeal) : ℝ) *
            (-Real.log (let _ := Ideal.Quotient.field 𝔪.asIdeal
              spectralNorm K (Q ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal u))))
    {n : ℕ} (hn : nilradical Q ^ n = ⊥) (𝔪₀ : MaximalSpectrum Q) :
    w 𝔪₀ * Module.finrank K (Q ⧸ 𝔪₀.asIdeal) = Module.finrank K (Q ⧸ 𝔪₀.asIdeal ^ n) := by
  classical
  have _ : IsArtinianRing Q := IsArtinianRing.of_finite K Q
  have hQ_nt : Nontrivial Q := RingHom.domain_nontrivial (Ideal.Quotient.mk 𝔪₀.asIdeal)
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    rw [h0, pow_zero] at hn
    exact Ideal.IsMaximal.ne_top 𝔪₀.isMaximal
      (eq_top_iff.mpr (by rw [← Ideal.one_eq_top, hn]; exact bot_le))
  let hQ_equiv : Q ≃ₐ[K] ∀ 𝔪 : MaximalSpectrum Q, Q ⧸ 𝔪.asIdeal ^ n :=
    (((AlgEquiv.quotientBot Q Q).symm.trans
        (Ideal.quotientEquivAlgOfEq Q hn.symm)).trans
      (IsArtinianRing.quotNilradicalPowEquivPi Q n)).restrictScalars K
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one K
  have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  let v : ∀ 𝔪 : MaximalSpectrum Q, Q ⧸ 𝔪.asIdeal ^ n := fun 𝔪 ↦
    if 𝔪 = 𝔪₀ then algebraMap K (Q ⧸ 𝔪.asIdeal ^ n) ϖ else 1
  let u₀ : Q := hQ_equiv.symm v
  have hv_unit : ∀ 𝔪, IsUnit (v 𝔪) := fun 𝔪 ↦ by
    by_cases h𝔪 : 𝔪 = 𝔪₀
    · simp only [v, h𝔪, ↓reduceIte]
      exact (IsUnit.mk0 ϖ hϖ_ne).map (algebraMap K (Q ⧸ 𝔪.asIdeal ^ n))
    · simp only [v, h𝔪, ↓reduceIte]
      exact isUnit_one
  have hu₀_unit : IsUnit u₀ := by
    change IsUnit (hQ_equiv.symm v)
    have hpi : IsUnit v := Pi.isUnit_iff.mpr hv_unit
    exact hpi.map hQ_equiv.symm.toRingHom
  have hpow_le : ∀ 𝔪 : MaximalSpectrum Q, 𝔪.asIdeal ^ n ≤ 𝔪.asIdeal := fun _ ↦
    Ideal.pow_le_self (by omega)
  have hu₀_mod : ∀ 𝔪 : MaximalSpectrum Q,
      Ideal.Quotient.mk 𝔪.asIdeal u₀ =
        if 𝔪 = 𝔪₀ then algebraMap K (Q ⧸ 𝔪.asIdeal) ϖ else 1 := fun 𝔪 ↦ by
    have hmk : Ideal.Quotient.mk (𝔪.asIdeal ^ n) u₀ = v 𝔪 := by
      change (hQ_equiv (hQ_equiv.symm v)) 𝔪 = v 𝔪
      rw [hQ_equiv.apply_symm_apply]
    have hq := congrArg (Ideal.Quotient.factor (hpow_le 𝔪)) hmk
    have hl : Ideal.Quotient.factor (hpow_le 𝔪) (Ideal.Quotient.mk (𝔪.asIdeal ^ n) u₀) =
        Ideal.Quotient.mk 𝔪.asIdeal u₀ := rfl
    rw [hl] at hq
    rw [hq]
    by_cases h𝔪 : 𝔪 = 𝔪₀
    · simp only [v, h𝔪, ↓reduceIte]
      rfl
    · simp only [v, h𝔪, ↓reduceIte, map_one]
  let V := ∀ 𝔪 : MaximalSpectrum Q, Q ⧸ 𝔪.asIdeal ^ n
  let T : V →ₗ[K] V :=
    (hQ_equiv.toLinearEquiv : Q →ₗ[K] V) ∘ₗ (LinearMap.mulLeft K u₀) ∘ₗ
      (hQ_equiv.symm : V →ₗ[K] Q)
  have hT_apply : ∀ (x : V) (𝔪 : MaximalSpectrum Q), T x 𝔪 = v 𝔪 * x 𝔪 := fun x 𝔪 ↦ by
    change (hQ_equiv (u₀ * hQ_equiv.symm x)) 𝔪 = v 𝔪 * x 𝔪
    have hx : hQ_equiv (hQ_equiv.symm x) = x := hQ_equiv.apply_symm_apply x
    have hu : hQ_equiv u₀ = v := hQ_equiv.apply_symm_apply v
    rw [map_mul, hx, hu]
    rfl
  let W : Submodule K V := LinearMap.ker (LinearMap.proj 𝔪₀ : V →ₗ[K] Q ⧸ 𝔪₀.asIdeal ^ n)
  have hW_inv : ∀ x ∈ W, T x ∈ W := fun x hx ↦ by
    change T x 𝔪₀ = 0
    rw [hT_apply x 𝔪₀, show x 𝔪₀ = 0 from hx, mul_zero]
  have hTW_id : T.restrict hW_inv = LinearMap.id := by
    refine LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext (funext fun 𝔪 ↦ ?_)
    rw [LinearMap.id_apply, LinearMap.restrict_apply, Subtype.coe_mk, hT_apply x 𝔪]
    by_cases h𝔪 : 𝔪 = 𝔪₀
    · subst h𝔪
      have hx0 : x 𝔪 = 0 := hx
      rw [hx0, mul_zero]
      exact hx0.symm
    · simp only [v, h𝔪, ↓reduceIte, one_mul]
  let p0 : V →ₗ[K] (Q ⧸ 𝔪₀.asIdeal ^ n) := LinearMap.proj 𝔪₀
  have hp0_surj : Function.Surjective p0 := fun y ↦ ⟨Pi.single 𝔪₀ y, Pi.single_eq_same _ _⟩
  let eQ : (V ⧸ W) ≃ₗ[K] (Q ⧸ 𝔪₀.asIdeal ^ n) :=
    (Submodule.quotEquivOfEq W (LinearMap.ker p0) rfl).trans
      (LinearMap.quotKerEquivOfSurjective p0 hp0_surj)
  have hQ_conj : W.mapQ W T hW_inv =
      (eQ.symm : (Q ⧸ 𝔪₀.asIdeal ^ n) →ₗ[K] (V ⧸ W)) ∘ₗ
        (ϖ • LinearMap.id) ∘ₗ
        (eQ : (V ⧸ W) →ₗ[K] (Q ⧸ 𝔪₀.asIdeal ^ n)) := by
    refine LinearMap.ext fun q ↦ ?_
    induction q using Submodule.Quotient.induction_on with | _ x =>
    apply eQ.injective
    have heq : ∀ z : V, eQ (W.mkQ z) = z 𝔪₀ := fun _ ↦ rfl
    change eQ (W.mkQ (T x)) = eQ (eQ.symm (ϖ • eQ (W.mkQ x)))
    rw [eQ.apply_symm_apply, heq, heq, hT_apply x 𝔪₀]
    simp [v, Algebra.smul_def]
  have hT_det : T.det = ϖ ^ Module.finrank K (Q ⧸ 𝔪₀.asIdeal ^ n) := by
    have hdet := LinearMap.det_eq_det_mul_det W T hW_inv
    have hTW_det : (T.restrict hW_inv).det = 1 := by rw [hTW_id, LinearMap.det_id]
    have hcomp_det :
        (eQ.symm.toLinearMap ∘ₗ (ϖ • LinearMap.id) ∘ₗ eQ.toLinearMap).det =
          (ϖ • (LinearMap.id : (Q ⧸ 𝔪₀.asIdeal ^ n) →ₗ[K] _)).det := by
      exact LinearMap.det_conj (ϖ • LinearMap.id) eQ.symm
    rw [hdet, hTW_det, one_mul, hQ_conj, hcomp_det, LinearMap.det_smul, LinearMap.det_id,
      mul_one]
  have hu₀_det : (LinearMap.mulLeft K u₀).det =
      ϖ ^ Module.finrank K (Q ⧸ 𝔪₀.asIdeal ^ n) := by
    have h1 : T.det = (LinearMap.mulLeft K u₀).det := by
      exact LinearMap.det_conj (LinearMap.mulLeft K u₀) hQ_equiv.toLinearEquiv
    exact h1.symm.trans hT_det
  have hsum := hdet u₀ hu₀_unit
  rw [hu₀_det, norm_pow, Real.log_pow, neg_mul_eq_mul_neg] at hsum
  let _ : Field (Q ⧸ 𝔪₀.asIdeal) := Ideal.Quotient.field 𝔪₀.asIdeal
  have _ : Module.Finite K (Q ⧸ 𝔪₀.asIdeal) := Module.Finite.quotient K _
  have hsp_ϖ : spectralNorm K (Q ⧸ 𝔪₀.asIdeal) (Ideal.Quotient.mk 𝔪₀.asIdeal u₀) = ‖ϖ‖ := by
    simp only [hu₀_mod 𝔪₀, ↓reduceIte]
    exact spectralNorm_extends ϖ
  have hrhs : (∑ 𝔪 : MaximalSpectrum Q,
      (w 𝔪 * Module.finrank K (Q ⧸ 𝔪.asIdeal) : ℝ) *
        (-Real.log (let _ := Ideal.Quotient.field 𝔪.asIdeal
          spectralNorm K (Q ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal u₀)))) =
      (w 𝔪₀ * Module.finrank K (Q ⧸ 𝔪₀.asIdeal) : ℝ) * (-Real.log ‖ϖ‖) := by
    calc (∑ 𝔪 : MaximalSpectrum Q,
          (w 𝔪 * Module.finrank K (Q ⧸ 𝔪.asIdeal) : ℝ) *
            (-Real.log (let _ := Ideal.Quotient.field 𝔪.asIdeal
              spectralNorm K (Q ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal u₀))))
        = (w 𝔪₀ * Module.finrank K (Q ⧸ 𝔪₀.asIdeal) : ℝ) *
            (-Real.log (let _ := Ideal.Quotient.field 𝔪₀.asIdeal
              spectralNorm K (Q ⧸ 𝔪₀.asIdeal) (Ideal.Quotient.mk 𝔪₀.asIdeal u₀))) := by
          refine Finset.sum_eq_single_of_mem 𝔪₀ (Finset.mem_univ 𝔪₀) fun 𝔪 _ hne ↦ ?_
          let _ : Field (Q ⧸ 𝔪.asIdeal) := Ideal.Quotient.field 𝔪.asIdeal
          have _ : Module.Finite K (Q ⧸ 𝔪.asIdeal) := Module.Finite.quotient K _
          rw [hu₀_mod 𝔪]
          simp [hne, spectralNorm_one]
      _ = (w 𝔪₀ * Module.finrank K (Q ⧸ 𝔪₀.asIdeal) : ℝ) * (-Real.log ‖ϖ‖) := by
          simp only [hsp_ϖ]
  rw [hrhs] at hsum
  have hlog_ne : -Real.log ‖ϖ‖ ≠ 0 := by
    have hlt : Real.log ‖ϖ‖ < 0 := Real.log_neg hϖ0 hϖ1
    linarith
  have hcast : ((w 𝔪₀ * Module.finrank K (Q ⧸ 𝔪₀.asIdeal) : ℕ) : ℝ) =
      (Module.finrank K (Q ⧸ 𝔪₀.asIdeal ^ n) : ℝ) := by
    exact_mod_cast mul_right_cancel₀ hlog_ne hsum.symm
  exact Nat.cast_injective hcast

end LogNormArtinian

section WeilLogIdentity

theorem isUnit_quot_of_nonvanishing_sup {C : Scheme.{u}} {U : C.Opens}
    (hU : IsAffineOpen U) {f g : Γ(C, U)} (hsup : C.basicOpen f ⊔ C.basicOpen g = U) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {f}) g) := by
  have hspan : Ideal.span ({f, g} : Set Γ(C, U)) = ⊤ := by
    rw [← hU.iSup_basicOpen_eq_self_iff (s := ({f, g} : Set Γ(C, U)))]
    refine le_antisymm (iSup_le fun x ↦ C.basicOpen_le x.1) ?_
    conv_lhs => rw [← hsup]
    exact sup_le (le_iSup_of_le ⟨f, Set.mem_insert f {g}⟩ le_rfl)
      (le_iSup_of_le ⟨g, Set.mem_insert_of_mem f (Set.mem_singleton g)⟩ le_rfl)
  have h1 : (1 : Γ(C, U)) ∈ Ideal.span ({f, g} : Set Γ(C, U)) := hspan ▸ Submodule.mem_top
  rw [Set.pair_comm, ← Set.singleton_union, Ideal.span_union, Submodule.mem_sup] at h1
  obtain ⟨u, hu, v, hv, huv⟩ := h1
  rw [Ideal.mem_span_singleton] at hu hv
  obtain ⟨c, rfl⟩ := hu
  obtain ⟨d, rfl⟩ := hv
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (Ideal.span {f}) c) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {f})), Ideal.Quotient.eq]
  change g * c - 1 ∈ Ideal.span {f}
  have heq : g * c - 1 = -(f * d) := by linear_combination huv
  rw [heq]
  exact neg_mem (Ideal.mem_span_singleton.mpr ⟨d, rfl⟩)

theorem neg_log_norm_det_mul_three {K : Type u} [NontriviallyNormedField K]
    {Q₁ Q₂ Q₃ : Type u} [CommRing Q₁] [Algebra K Q₁] [Module.Finite K Q₁]
    [CommRing Q₂] [Algebra K Q₂] [Module.Finite K Q₂]
    [CommRing Q₃] [Algebra K Q₃] [Module.Finite K Q₃]
    {u₁ : Q₁} {u₂ : Q₂} {u₃ : Q₃}
    (h₁ : IsUnit u₁) (h₂ : IsUnit u₂) (h₃ : IsUnit u₃) :
    -Real.log ‖(LinearMap.mulLeft K u₁).det *
        (LinearMap.mulLeft K u₂).det *
        (LinearMap.mulLeft K u₃).det‖ =
      (-Real.log ‖(LinearMap.mulLeft K u₁).det‖) +
      (-Real.log ‖(LinearMap.mulLeft K u₂).det‖) +
      (-Real.log ‖(LinearMap.mulLeft K u₃).det‖) := by
  have hd : ∀ {Q : Type u} [CommRing Q] [Algebra K Q] [Module.Finite K Q]
      {u : Q}, IsUnit u → ‖(LinearMap.mulLeft K u).det‖ ≠ 0 := by
    intro Q _ _ _ u hu
    rw [norm_ne_zero_iff]
    intro h0
    have hcomp : (LinearMap.mulLeft K u).comp (LinearMap.mulLeft K ((hu.unit⁻¹ : Qˣ) : Q)) =
        LinearMap.id := by
      ext x
      change (hu.unit : Q) * (((hu.unit⁻¹ : Qˣ) : Q) * x) = x
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have hdet1 : (LinearMap.mulLeft K u).det *
        (LinearMap.mulLeft K ((hu.unit⁻¹ : Qˣ) : Q)).det = 1 := by
      rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
    rw [h0, zero_mul] at hdet1
    exact zero_ne_one hdet1
  rw [norm_mul, norm_mul, Real.log_mul (mul_ne_zero (hd h₁) (hd h₂)) (hd h₃),
    Real.log_mul (hd h₁) (hd h₂)]
  ring

theorem closed_singleton_of_ne_genericPoint_curve {κ : Type u} [Field κ] {V : Scheme.{u}}
    [V.Over (Spec (.of κ))] [IsIntegral V] [LocallyOfFiniteType (V ↘ Spec (.of κ))]
    (hdim : V.varietyDim κ = 1) {v : V} (hv : v ≠ genericPoint V) :
    IsClosed ({v} : Set V) := by
  rw [← closure_eq_iff_isClosed]
  refine subset_antisymm (fun w hw ↦ ?_) subset_closure
  by_contra hwv
  have hvw : v ⤳ w := specializes_iff_mem_closure.mpr hw
  have hgv : genericPoint V ⤳ v := genericPoint_specializes v
  let cw : IrreducibleCloseds V := ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
  let cv : IrreducibleCloseds V := ⟨closure {v}, isIrreducible_singleton.closure, isClosed_closure⟩
  let cg : IrreducibleCloseds V :=
    ⟨closure {genericPoint V}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hchain1 : cw < cv := by
    refine lt_of_le_of_ne
      ((isClosed_closure.closure_subset_iff).mpr (Set.singleton_subset_iff.mpr hw)) fun heq ↦ ?_
    have hv_cl : v ∈ closure {w} := by
      have : v ∈ (cv : Set V) := subset_closure rfl
      rwa [← heq] at this
    exact hwv (hvw.antisymm (specializes_iff_mem_closure.mpr hv_cl)).eq.symm
  have hchain2 : cv < cg := by
    refine lt_of_le_of_ne
      ((isClosed_closure.closure_subset_iff).mpr
        (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hgv))) fun heq ↦ ?_
    have hg_cl : genericPoint V ∈ closure {v} := by
      have : genericPoint V ∈ (cg : Set V) := subset_closure rfl
      rwa [← heq] at this
    exact hv (hgv.antisymm (specializes_iff_mem_closure.mpr hg_cl)).eq.symm
  have hkd1 : topologicalKrullDim V = (1 : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hdim]; rfl
  have hle_one : ∀ c : IrreducibleCloseds V, Order.height c ≤ (1 : ℕ∞) := fun c ↦ by
    have hkd_le : (Order.height c : WithBot ℕ∞) ≤ topologicalKrullDim V :=
      Order.height_le_krullDim c
    rw [hkd1] at hkd_le
    exact WithBot.coe_le_coe.mp hkd_le
  have hlt_top : ∀ c : IrreducibleCloseds V, Order.height c < ⊤ := fun c ↦
    lt_of_le_of_lt (hle_one c) (by decide)
  have hlt1 : Order.height cw < Order.height cv := Order.height_strictMono hchain1 (hlt_top cw)
  have hlt2 : Order.height cv < Order.height cg := Order.height_strictMono hchain2 (hlt_top cv)
  obtain ⟨nw, hnw⟩ := WithTop.ne_top_iff_exists.mp (hlt_top cw).ne
  obtain ⟨nv, hnv⟩ := WithTop.ne_top_iff_exists.mp (hlt_top cv).ne
  obtain ⟨ng, hng⟩ := WithTop.ne_top_iff_exists.mp (hlt_top cg).ne
  have hng1 : ng ≤ 1 := by
    have := hle_one cg; rw [← hng] at this; exact WithTop.coe_le_coe.mp this
  have h12 : nw < nv := by rw [← hnw, ← hnv] at hlt1; exact WithTop.coe_lt_coe.mp hlt1
  have h23 : nv < ng := by rw [← hnv, ← hng] at hlt2; exact WithTop.coe_lt_coe.mp hlt2
  omega

/-- The Berkovich point over a closed point `x : X` with the spectral norm on `κ(x)`. -/
@[expose] def closedPointBerkovich {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (x : X) (hx : IsClosed ({x} : Set X)) :
    X.BerkovichAnalytification K :=
  let _ : Algebra K (X.residueField x) := X.residueFieldBaseAlgebra K x
  have _ : FiniteDimensional K (X.residueField x) :=
    Scheme.finiteDimensional_residueField_of_isClosed K hx
  have _ : Algebra.IsAlgebraic K (X.residueField x) := Algebra.IsAlgebraic.of_finite K _
  let _ : NormedField (X.residueField x) := spectralNorm.normedField K (X.residueField x)
  { point := x
    seminorm :=
      { toFun := spectralNorm K (X.residueField x)
        map_zero' := spectralNorm_zero
        map_one' := spectralNorm_one
        add_le' := fun a b ↦ norm_add_le a b
        neg' := fun a ↦ norm_neg a
        map_mul' := fun a b ↦ norm_mul a b }
    isUltrametric := fun a b ↦ isNonarchimedean_spectralNorm (K := K) (L := X.residueField x) a b
    extends_norm := fun c ↦ by
      have halg : X.residueFieldFromBase K x c =
          @algebraMap K (X.residueField x) _ _ (X.residueFieldBaseAlgebra K x) c := by
        rw [Scheme.residueFieldBaseAlgebra_eq_compHom K X x, Algebra.compHom_algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply, Scheme.residueFieldFromBase_eq_Γevaluation]
        rfl
      change spectralNorm K (X.residueField x) (X.residueFieldFromBase K x c) = ‖c‖
      rw [halg]
      exact spectralNorm_extends c }

theorem closedPointBerkovich_point {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (x : X) (hx : IsClosed ({x} : Set X)) :
    (closedPointBerkovich (K := K) x hx).point = x := rfl

theorem closedPointBerkovich_evalNorm_eq_spectralNorm {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (hdim : X.varietyDim K = 1) {U : X.Opens} (hU : IsAffineOpen U)
    (J : Ideal Γ(X, U))
    (hfinQ : let _ : Algebra K Γ(X, U) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U le_top).hom.toAlgebra
      Module.Finite K (Γ(X, U) ⧸ J))
    (𝔪 : MaximalSpectrum (Γ(X, U) ⧸ J)) :
    let B := Γ(X, U)
    let Q := B ⧸ J
    let _ : Algebra K B :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U le_top).hom.toAlgebra
    let 𝔪₀ : Ideal B := 𝔪.asIdeal.comap (Ideal.Quotient.mk J)
    have h𝔪₀ : 𝔪₀.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    let xU : U := (hU.isoSpec.inv ⟨𝔪₀, h𝔪₀.isPrime⟩ : U)
    let x : X := xU.1
    ∃ hx_cl : IsClosed ({x} : Set X),
      let q := closedPointBerkovich (K := K) x hx_cl
      q.point = x ∧
      ∀ u : B,
        X.evalNorm K U u q =
          let _ := Ideal.Quotient.field 𝔪.asIdeal
          spectralNorm K (Q ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal (Ideal.Quotient.mk J u)) := by
  classical
  intro B Q _ 𝔪₀ h𝔪₀ xU x
  let _ : Module.Finite K Q := hfinQ
  let _ : Algebra K Q := inferInstance
  let _ : Field (Q ⧸ 𝔪.asIdeal) := Ideal.Quotient.field 𝔪.asIdeal
  let _ : Algebra K (Q ⧸ 𝔪.asIdeal) := inferInstance
  have _ : FiniteDimensional K (Q ⧸ 𝔪.asIdeal) := Module.Finite.quotient K _
  have hU_ne : Nonempty U := ⟨xU⟩
  have _ : IsFractionRing B X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  have hx_eq_fromSpec : hU.fromSpec ⟨𝔪₀, h𝔪₀.isPrime⟩ = x := rfl
  have hx_ne : x ≠ genericPoint X := by
    intro hx_eq
    have h𝔪_bot : 𝔪₀ = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      by_contra hv0
      have hv_gen : X.germToFunctionField U v ≠ 0 := fun h0 ↦
        hv0 (Scheme.germToFunctionField_injective X U (h0.trans (map_zero _).symm))
      have hgen_mem : genericPoint X ∈ X.basicOpen v := by
        rw [X.mem_basicOpen v (genericPoint X) ((genericPoint_spec X).mem_open_set_iff U.isOpen
          |>.mpr (by simpa using hU_ne))]
        exact isUnit_iff_ne_zero.mpr hv_gen
      have hx_mem : x ∈ X.basicOpen v := hx_eq.symm ▸ hgen_mem
      have hspec_mem : ⟨𝔪₀, h𝔪₀.isPrime⟩ ∈ PrimeSpectrum.basicOpen v := by
        rw [← hU.fromSpec_preimage_basicOpen v]
        change hU.fromSpec ⟨𝔪₀, h𝔪₀.isPrime⟩ ∈ X.basicOpen v
        rw [hx_eq_fromSpec]
        exact hx_mem
      exact hspec_mem hv
    have _ : IsDomain B :=
      Function.Injective.isDomain _ (IsFractionRing.injective B X.functionField)
    have hmax_bot : (⊥ : Ideal B).IsMaximal := h𝔪_bot ▸ h𝔪₀
    let _ : Field (B ⧸ (⊥ : Ideal B)) := Ideal.Quotient.field ⊥
    let _ : Algebra K X.functionField := X.functionFieldBaseAlgebra K
    have _ : IsScalarTower K B X.functionField :=
      IsScalarTower.of_algebraMap_eq' (Scheme.baseRingToFunctionField_eq_comp_appLE K X U)
    have hmap_eq : Ideal.map (Ideal.Quotient.mk J) 𝔪₀ = 𝔪.asIdeal :=
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective 𝔪.asIdeal
    let eQ : (Q ⧸ 𝔪.asIdeal) ≃ₐ[K] (B ⧸ 𝔪₀) :=
      { __ := (Ideal.quotEquivOfEq hmap_eq.symm).trans
          (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.le_comap_of_map_le (by simp)))
        commutes' := fun _ ↦ rfl }
    have _ : FiniteDimensional K B := by
      let eB : (B ⧸ (⊥ : Ideal B)) ≃ₐ[K] B :=
        { __ := RingEquiv.quotientBot B
          commutes' := fun _ ↦ rfl }
      let eB' : (B ⧸ 𝔪₀) ≃ₐ[K] (B ⧸ (⊥ : Ideal B)) :=
        { __ := Ideal.quotEquivOfEq h𝔪_bot
          commutes' := fun _ ↦ rfl }
      exact (eQ.trans (eB'.trans eB)).toLinearEquiv.finiteDimensional
    let eFrac : B ≃ₐ[K] X.functionField :=
      AlgEquiv.ofBijective ((Algebra.ofId B X.functionField).restrictScalars K)
        ⟨IsFractionRing.injective B X.functionField, fun y ↦ by
          obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) y
          have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
          have hbot_inv : (RingEquiv.quotientBot B).symm b = Ideal.Quotient.mk ⊥ b := rfl
          have hbu : IsUnit b := by
            have hq : IsUnit (Ideal.Quotient.mk (⊥ : Ideal B) b) :=
              isUnit_iff_ne_zero.mpr fun h0 ↦
                hb_ne (by simpa [Ideal.Quotient.eq_zero_iff_mem] using h0)
            exact (hq.map (RingEquiv.quotientBot B).toRingHom)
          exact ⟨a * hbu.unit⁻¹.1, by simp [map_mul, div_eq_mul_inv]⟩⟩
    have _ : FiniteDimensional K X.functionField := eFrac.toLinearEquiv.finiteDimensional
    have halg : Algebra.IsAlgebraic K X.functionField := Algebra.IsAlgebraic.of_finite K _
    have htr0 : Algebra.trdeg K X.functionField = 0 := _root_.trdeg_eq_zero
    have htr1 : Algebra.trdeg K X.functionField = (1 : Cardinal) := by
      rw [← Scheme.cast_varietyDim_eq_trdeg_functionField K (X := X), hdim, Nat.cast_one]
    exact one_ne_zero (htr1.symm.trans htr0)
  have hx_cl : IsClosed ({x} : Set X) := closed_singleton_of_ne_genericPoint_curve hdim hx_ne
  refine ⟨hx_cl, closedPointBerkovich_point x hx_cl, fun u ↦ ?_⟩
  let q := closedPointBerkovich (K := K) x hx_cl
  change X.evalNorm K U u q =
    spectralNorm K (Q ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal (Ideal.Quotient.mk J u))
  rw [X.evalNorm_of_mem u (by rw [closedPointBerkovich_point]; exact xU.2)]
  have hker : ∀ v ∈ 𝔪₀, X.evaluation U x xU.2 v = 0 := by
    intro v hv
    have hnot : x ∉ X.basicOpen v := by
      intro hmem
      have hspec_mem : ⟨𝔪₀, h𝔪₀.isPrime⟩ ∈ PrimeSpectrum.basicOpen v := by
        rw [← hU.fromSpec_preimage_basicOpen v]
        change hU.fromSpec ⟨𝔪₀, h𝔪₀.isPrime⟩ ∈ X.basicOpen v
        rw [hx_eq_fromSpec]
        exact hmem
      exact hspec_mem hv
    have hnu : ¬ IsUnit (X.presheaf.germ U x xU.2 v) := (X.mem_basicOpen v x xU.2).not.mp hnot
    exact (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  let _ : Algebra K (X.residueField x) := X.residueFieldBaseAlgebra K x
  have _ : FiniteDimensional K (X.residueField x) :=
    Scheme.finiteDimensional_residueField_of_isClosed K hx_cl
  have _ : Algebra.IsAlgebraic K (X.residueField x) := Algebra.IsAlgebraic.of_finite K _
  let evAlg : B →ₐ[K] X.residueField x :=
    { toRingHom := (X.evaluation U x xU.2).hom
      commutes' := fun c ↦ by
        change (X.evaluation U x xU.2).hom
            (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U le_top) c) =
            @algebraMap K (X.residueField x) _ _ (X.residueFieldBaseAlgebra K x) c
        have halg : X.residueFieldFromBase K x c =
            @algebraMap K (X.residueField x) _ _ (X.residueFieldBaseAlgebra K x) c := by
          rw [Scheme.residueFieldBaseAlgebra_eq_compHom K X x, Algebra.compHom_algebraMap_apply,
            Algebra.algebraMap_self, RingHom.id_apply, Scheme.residueFieldFromBase_eq_Γevaluation]
          rfl
        rw [← halg, Scheme.residueFieldFromBase_eq_Γevaluation K X x]
        have hcomp : (X ↘ Spec (.of K)).appLE ⊤ U le_top ≫ X.evaluation U x xU.2 =
            (X ↘ Spec (.of K)).appTop ≫ X.Γevaluation x := by
          dsimp only [Scheme.Hom.appLE, Scheme.evaluation, Scheme.Γevaluation]
          rw [Category.assoc, TopCat.Presheaf.germ_res_assoc]
          rfl
        exact congrArg
          (fun f : CommRingCat.Hom _ _ ↦ f.hom ((Scheme.ΓSpecIso (.of K)).inv c)) hcomp }
  have hmap_eq : Ideal.map (Ideal.Quotient.mk J) 𝔪₀ = 𝔪.asIdeal :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective 𝔪.asIdeal
  let eQ : (Q ⧸ 𝔪.asIdeal) ≃ₐ[K] (B ⧸ 𝔪₀) :=
    { __ := (Ideal.quotEquivOfEq hmap_eq.symm).trans
        (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.le_comap_of_map_le (by simp)))
      commutes' := fun _ ↦ rfl }
  let φB : (B ⧸ 𝔪₀) →ₐ[K] X.residueField x :=
    Ideal.Quotient.liftₐ 𝔪₀ evAlg hker
  let φ : (Q ⧸ 𝔪.asIdeal) →ₐ[K] X.residueField x := φB.comp eQ.toAlgHom
  let _ : NormedField (X.residueField x) := spectralNorm.normedField K (X.residueField x)
  let abs : AbsoluteValue (Q ⧸ 𝔪.asIdeal) ℝ :=
    { toFun := fun z ↦ spectralNorm K (X.residueField x) (φ z)
      map_mul' := fun a b ↦ by
        rw [map_mul]
        exact norm_mul (φ a) (φ b)
      nonneg' := fun a ↦ norm_nonneg (φ a)
      eq_zero' := fun a ↦ by
        change ‖φ a‖ = 0 ↔ a = 0
        rw [norm_eq_zero, map_eq_zero_iff φ φ.injective]
      add_le' := fun a b ↦ by
        rw [map_add]
        exact norm_add_le (φ a) (φ b) }
  have habs_ext : ∀ c : K, abs (algebraMap K (Q ⧸ 𝔪.asIdeal) c) = ‖c‖ := fun c ↦ by
    change spectralNorm K (X.residueField x) (φ (algebraMap K (Q ⧸ 𝔪.asIdeal) c)) = ‖c‖
    rw [AlgHom.commutes]
    exact spectralNorm_extends c
  have huniq := spectralNorm_unique_field_norm_ext (K := K) (L := Q ⧸ 𝔪.asIdeal)
    (f := abs) habs_ext (Ideal.Quotient.mk 𝔪.asIdeal (Ideal.Quotient.mk J u))
  have hφu : φ (Ideal.Quotient.mk 𝔪.asIdeal (Ideal.Quotient.mk J u)) = X.evaluation U x xU.2 u :=
    rfl
  change spectralNorm K (X.residueField x) (X.evaluation U x xU.2 u) = _
  rw [← hφu]
  exact huniq

end WeilLogIdentity

section ComponentDegAlgebra

private lemma eulerDegree_mul_of_isIntegral_curve (k : Type u) [Field k] {C : Scheme.{u}}
    [C.Over (Spec (.of k))] [IsIntegral C] [IsProper (C ↘ Spec (.of k))]
    (hdim : C.varietyDim k = 1) (a b : LineBundleClass C) :
    LineBundleClass.eulerDegree k (a * b) =
      LineBundleClass.eulerDegree k a + LineBundleClass.eulerDegree k b := by
  have hkrull : topologicalKrullDim C = 1 := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k, hdim]; rfl
  have _ : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (C ↘ Spec (.of k))).mpr hkrull.le
  have _ : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    Scheme.Modules.finiteDimensional_cohomology_invertibleSheaf_of_isProper
      (InvertibleSheaf.trivial C) 0
  have _ : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_invertibleSheaf_of_isProper
      (InvertibleSheaf.trivial C) 1
  exact LineBundleClass.eulerDegree_mul_of_isIntegral k a b

private lemma with_topSpecialFiberComponent {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳) {P : Prop}
    (hP : ∀ (V : Scheme.{u})
      [V.Over (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
      [IsIntegral V] (ι : V ⟶ 𝒳) [IsClosedImmersion ι],
      IsProper (V ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) →
      ι (genericPoint V) = η →
      V.varietyDim (IsLocalRing.ResidueField (NormedField.valuationSubring K)) = 1 →
      (∀ ℰ : InvertibleSheaf 𝒳, specialFiberComponentDeg K 𝒳 hη.choose ℰ =
        InvertibleSheaf.eulerDegree
          (IsLocalRing.ResidueField (NormedField.valuationSubring K))
          ((InvertibleSheaf.pullback ι).obj ℰ)) →
      P) : P := by
  let V := (exists_integral_specialFiber_component K 𝒳 hη.choose).choose
  let spec1 := (exists_integral_specialFiber_component K 𝒳 hη.choose).choose_spec
  let _ : V.Over (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) :=
    spec1.choose
  let _ : IsIntegral V := spec1.choose_spec.choose
  let ι := spec1.choose_spec.choose_spec.choose
  let spec2 := spec1.choose_spec.choose_spec.choose_spec
  let _ : IsClosedImmersion ι := spec2.choose
  exact hP V ι spec2.choose_spec.1 spec2.choose_spec.2.2.1
    (Nat.cast_injective (spec2.choose_spec.2.2.2.trans hη.choose_spec))
    (fun _ ↦ rfl)

theorem specialFiberComponentDeg_congr_mk {K : Type u} [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))] {η : 𝒳}
    (hη : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) η =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    {ℰ₁ ℰ₂ : InvertibleSheaf 𝒳} (h : LineBundleClass.mk ℰ₁ = LineBundleClass.mk ℰ₂) :
    specialFiberComponentDeg K 𝒳 hη ℰ₁ = specialFiberComponentDeg K 𝒳 hη ℰ₂ := by
  let spec1 := (exists_integral_specialFiber_component K 𝒳 hη).choose_spec
  let _ := spec1.choose
  let ι := spec1.choose_spec.choose_spec.choose
  have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj ℰ₁) =
      LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj ℰ₂) := by
    rw [← LineBundleClass.pullback_mk, h, LineBundleClass.pullback_mk]
  change InvertibleSheaf.eulerDegree _ ((InvertibleSheaf.pullback ι).obj ℰ₁) =
    InvertibleSheaf.eulerDegree _ ((InvertibleSheaf.pullback ι).obj ℰ₂)
  rw [← LineBundleClass.eulerDegree_mk, hmk, LineBundleClass.eulerDegree_mk]

theorem specialFiberComponentDeg_tensorProduct {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳) (ℰ₁ ℰ₂ : InvertibleSheaf 𝒳) :
    specialFiberComponentDeg K 𝒳 hη.choose (ℰ₁.tensorProduct ℰ₂) =
      specialFiberComponentDeg K 𝒳 hη.choose ℰ₁ +
        specialFiberComponentDeg K 𝒳 hη.choose ℰ₂ := by
  refine with_topSpecialFiberComponent 𝒳 hη fun V _ _ ι _ _ _ hVdim hdeg ↦ ?_
  let κ := IsLocalRing.ResidueField (NormedField.valuationSubring K)
  rw [hdeg (ℰ₁.tensorProduct ℰ₂), hdeg ℰ₁, hdeg ℰ₂,
    ← LineBundleClass.eulerDegree_mk κ
      ((InvertibleSheaf.pullback ι).obj (ℰ₁.tensorProduct ℰ₂)),
    ← LineBundleClass.eulerDegree_mk κ ((InvertibleSheaf.pullback ι).obj ℰ₁),
    ← LineBundleClass.eulerDegree_mk κ ((InvertibleSheaf.pullback ι).obj ℰ₂),
    ← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct,
    ← LineBundleClass.pullbackHom_apply, map_mul,
    LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
    LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
    eulerDegree_mul_of_isIntegral_curve κ hVdim]

theorem specialFiberComponentDeg_trivial {K : Type u} [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {η : 𝒳} (hη : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) η =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) :
    specialFiberComponentDeg K 𝒳 hη (InvertibleSheaf.trivial 𝒳) = 0 := by
  let spec1 := (exists_integral_specialFiber_component K 𝒳 hη).choose_spec
  let _ := spec1.choose
  let ι := spec1.choose_spec.choose_spec.choose
  have hpb : LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj (InvertibleSheaf.trivial 𝒳)) =
      1 := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_trivial,
      ← LineBundleClass.pullbackHom_apply, map_one]
  change InvertibleSheaf.eulerDegree _
      ((InvertibleSheaf.pullback ι).obj (InvertibleSheaf.trivial 𝒳)) = 0
  rw [← LineBundleClass.eulerDegree_mk, hpb, LineBundleClass.eulerDegree_one]

theorem specialFiberComponentDeg_npow {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳) (ℰ : InvertibleSheaf 𝒳) (n : ℕ) :
    specialFiberComponentDeg K 𝒳 hη.choose (ℰ.npow n) =
      (n : ℤ) * specialFiberComponentDeg K 𝒳 hη.choose ℰ := by
  induction n with
  | zero =>
    have htriv : LineBundleClass.mk (ℰ.npow 0) =
        LineBundleClass.mk (InvertibleSheaf.trivial 𝒳) := by
      rw [InvertibleSheaf.mk_npow, pow_zero, LineBundleClass.mk_trivial]
    rw [specialFiberComponentDeg_congr_mk 𝒳 hη.choose htriv,
      specialFiberComponentDeg_trivial 𝒳 hη.choose, Nat.cast_zero, zero_mul]
  | succ n ih =>
    have hmk : LineBundleClass.mk (ℰ.npow (n + 1)) =
        LineBundleClass.mk ((ℰ.npow n).tensorProduct ℰ) := by
      rw [InvertibleSheaf.mk_npow, LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow,
        pow_succ]
    rw [specialFiberComponentDeg_congr_mk 𝒳 hη.choose hmk,
      specialFiberComponentDeg_tensorProduct 𝒳 hη (ℰ.npow n) ℰ, ih]
    push_cast
    ring

theorem specialFiberComponentDeg_dual {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳) (ℰ : InvertibleSheaf 𝒳) :
    specialFiberComponentDeg K 𝒳 hη.choose ℰ.dual =
      -specialFiberComponentDeg K 𝒳 hη.choose ℰ := by
  have htriv : LineBundleClass.mk (ℰ.tensorProduct ℰ.dual) =
      LineBundleClass.mk (InvertibleSheaf.trivial 𝒳) :=
    LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒳).ι.mapIso
        (InvertibleSheaf.tensorDualIso ℰ)⟩
  have hsum : specialFiberComponentDeg K 𝒳 hη.choose ℰ +
      specialFiberComponentDeg K 𝒳 hη.choose ℰ.dual = 0 := by
    rw [← specialFiberComponentDeg_tensorProduct 𝒳 hη ℰ ℰ.dual,
      specialFiberComponentDeg_congr_mk 𝒳 hη.choose htriv,
      specialFiberComponentDeg_trivial 𝒳 hη.choose]
  linarith

private lemma isGloballyGenerated_pullback' {Y₁ Y₂ : Scheme.{u}} (f : Y₁ ⟶ Y₂)
    {L : InvertibleSheaf Y₂} (hL : L.IsGloballyGenerated) :
    ((InvertibleSheaf.pullback f).obj L).IsGloballyGenerated := by
  rw [InvertibleSheaf.isGloballyGenerated_iff] at hL ⊢
  intro x
  obtain ⟨s, hs⟩ := hL (f x)
  exact ⟨f.pullbackSections L.obj ⊤ s,
    (Scheme.Modules.nonvanishingLocus_pullbackSections f L.obj ⊤ s).symm ▸ hs⟩

theorem specialFiberComponentDeg_nonneg_of_isGloballyGenerated {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳) {M : InvertibleSheaf 𝒳}
    (hM : M.IsGloballyGenerated) :
    0 ≤ specialFiberComponentDeg K 𝒳 hη.choose M := by
  refine with_topSpecialFiberComponent 𝒳 hη fun V _ _ ι _ hVp _ hVdim hdeg ↦ ?_
  let κ := IsLocalRing.ResidueField (NormedField.valuationSubring K)
  have hkrull : topologicalKrullDim V = 1 := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hVdim]; rfl
  have _ : RelativeDimensionLE 1 (V ↘ Spec (.of κ)) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (V ↘ Spec (.of κ))).mpr hkrull.le
  have _ : FiniteDimensional κ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial V).obj 0) :=
    Scheme.Modules.finiteDimensional_cohomology_invertibleSheaf_of_isProper
      (InvertibleSheaf.trivial V) 0
  have _ : FiniteDimensional κ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial V).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_invertibleSheaf_of_isProper
      (InvertibleSheaf.trivial V) 1
  let MV := (InvertibleSheaf.pullback ι).obj M
  have hMV : MV.IsGloballyGenerated := isGloballyGenerated_pullback' ι hM
  obtain ⟨s, hs_mem⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hMV (genericPoint V)
  have hs0 : s ≠ 0 := fun h ↦ by
    rw [h, Scheme.Modules.nonvanishingLocus_zero] at hs_mem
    exact hs_mem
  rw [hdeg M]
  exact MV.eulerDegree_nonneg_of_ne_zero κ s hs0

theorem specialFiberComponentDeg_pos_of_isAmple {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳) {A : InvertibleSheaf 𝒳}
    (hA : (LineBundleClass.mk A).IsAmple) :
    0 < specialFiberComponentDeg K 𝒳 hη.choose A := by
  refine with_topSpecialFiberComponent 𝒳 hη fun V _ _ ι _ hVp _ hVdim hdeg ↦ ?_
  let κ := IsLocalRing.ResidueField (NormedField.valuationSubring K)
  let AV := (InvertibleSheaf.pullback ι).obj A
  have hAV : (LineBundleClass.mk AV).IsAmple := by
    rw [← LineBundleClass.pullback_mk]
    exact hA.pullback_of_isClosedImmersion ι
  have hkrull : topologicalKrullDim V = 1 := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hVdim]; rfl
  have _ : RelativeDimensionLE 1 (V ↘ Spec (.of κ)) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (V ↘ Spec (.of κ))).mpr hkrull.le
  have _ : FiniteDimensional κ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial V).obj 0) :=
    Scheme.Modules.finiteDimensional_cohomology_invertibleSheaf_of_isProper
      (InvertibleSheaf.trivial V) 0
  have _ : FiniteDimensional κ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial V).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_invertibleSheaf_of_isProper
      (InvertibleSheaf.trivial V) 1
  have _ : Fact (∀ y : V, Order.coheight y ≤ 1) :=
    ⟨TauCeti.AlgebraicGeometry.coheight_le_of_relativeDimensionLE_of_field (d := 1)
      (V ↘ Spec (.of κ))⟩
  obtain ⟨n, hn, L, hL, s, hxs, -⟩ := hAV.exists_isAffineOpen_nonvanishingLocus (genericPoint V)
  have hs : s ≠ 0 := fun h ↦ by rw [h, Scheme.Modules.nonvanishingLocus_zero] at hxs; exact hxs
  have hne0 : L.eulerDegree κ ≠ 0 := fun hdeg0 ↦ by
    have hL1 : LineBundleClass.mk L = 1 := (L.eulerDegree_eq_zero_iff_of_ne_zero κ s hs).mp hdeg0
    have ha1 : (1 : LineBundleClass V).IsAmple := hL1 ▸ hL ▸ hAV.pow hn
    exact Scheme.not_isQuasiAffine_of_isProper_of_one_le_varietyDim (K := κ)
      (by rw [hVdim]) inferInstance (LineBundleClass.isAmple_one_iff.mp ha1)
  have hposL : 0 < L.eulerDegree κ :=
    lt_of_le_of_ne (L.eulerDegree_nonneg_of_ne_zero κ s hs) hne0.symm
  have hLdeg : L.eulerDegree κ = (n : ℤ) * AV.eulerDegree κ := by
    have hpow : ∀ m : ℕ, LineBundleClass.eulerDegree κ ((LineBundleClass.mk AV) ^ m) =
        (m : ℤ) * AV.eulerDegree κ := fun m ↦ by
      induction m with
      | zero => simp [LineBundleClass.eulerDegree_one]
      | succ m ih =>
        rw [pow_succ, eulerDegree_mul_of_isIntegral_curve κ hVdim, ih,
          LineBundleClass.eulerDegree_mk]
        push_cast; ring
    rw [← LineBundleClass.eulerDegree_mk, hL, hpow n]
  rw [hLdeg] at hposL
  rw [hdeg A]
  exact pos_of_mul_pos_right hposL (Int.natCast_nonneg n)

theorem specialFiberComponentDeg_eq_zero_of_nonvanishing_closure {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳) (ℒ : InvertibleSheaf 𝒳)
    (s : Γ(ℒ.obj, ⊤))
    (hs : ∀ z : 𝒳, z ∈ closure ({η} : Set 𝒳) → z ∈ ℒ.obj.nonvanishingLocus s) :
    specialFiberComponentDeg K 𝒳 hη.choose ℒ = 0 := by
  refine with_topSpecialFiberComponent 𝒳 hη fun V _ _ ι _ _ hgen _ hdeg ↦ ?_
  let LV := (InvertibleSheaf.pullback ι).obj ℒ
  let t : Γ(LV.obj, ⊤) := ι.pullbackSections ℒ.obj ⊤ s
  have ht_nv : LV.obj.nonvanishingLocus t = ⊤ := by
    apply Opens.ext
    ext v
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    change v ∈ ((Scheme.Modules.pullback ι).obj ℒ.obj).nonvanishingLocus
      (ι.pullbackSections ℒ.obj ⊤ s)
    rw [Scheme.Modules.nonvanishingLocus_pullbackSections]
    change ι v ∈ ℒ.obj.nonvanishingLocus s
    apply hs
    have hsp : η ⤳ ι v := hgen ▸ (genericPoint_specializes v).map ι.continuous
    exact specializes_iff_mem_closure.mp hsp
  have hmk1 : LineBundleClass.mk LV = 1 :=
    LineBundleClass.mk_eq_one_iff_exists_nonvanishingLocus_eq_top.mpr ⟨t, ht_nv⟩
  rw [hdeg ℒ, ← LineBundleClass.eulerDegree_mk, hmk1, LineBundleClass.eulerDegree_one]

theorem specialFiberComponentDeg_pullback_bound {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] {X 𝒴 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {jY : X ⟶ 𝒴} {j : X ⟶ 𝒳}
    (_h𝒴 : IsProperFlatModelOver K X 𝒴 jY) (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (hdim : X.varietyDim K = 1) (π : 𝒳 ⟶ 𝒴) (hjπ : j ≫ π = jY)
    (A_Y ℒ_Y : InvertibleSheaf 𝒴) (A : InvertibleSheaf 𝒳)
    (hA : (LineBundleClass.mk A).IsAmple)
    (n_bd : ℕ)
    (hgen₁ : ((A_Y.npow n_bd).tensorProduct ℒ_Y).IsGloballyGenerated)
    (hgen₂ : ((A_Y.npow n_bd).tensorProduct ℒ_Y.dual).IsGloballyGenerated)
    [Fintype (topSpecialFiberPoints K 𝒳)] :
    (∑ η : topSpecialFiberPoints K 𝒳,
      ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
        |@specialFiberComponentDeg K _ _ 𝒳 _ h𝒳.isProper_model η.1 η.2.choose
          ((InvertibleSheaf.pullback π).obj ℒ_Y)|) ≤
      (n_bd : ℤ) * InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback jY).obj A_Y) := by
  let R := NormedField.valuationSubring K
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  let A' := (InvertibleSheaf.pullback π).obj A_Y
  let ℒ' := (InvertibleSheaf.pullback π).obj ℒ_Y
  let G₁ := ((InvertibleSheaf.pullback π).obj ((A_Y.npow n_bd).tensorProduct ℒ_Y))
  let G₂ := ((InvertibleSheaf.pullback π).obj ((A_Y.npow n_bd).tensorProduct ℒ_Y.dual))
  have hG₁ : G₁.IsGloballyGenerated := isGloballyGenerated_pullback' π hgen₁
  have hG₂ : G₂.IsGloballyGenerated := isGloballyGenerated_pullback' π hgen₂
  have hmk₁ : LineBundleClass.mk G₁ = LineBundleClass.mk ((A'.npow n_bd).tensorProduct ℒ') := by
    dsimp only [G₁, A', ℒ']
    rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow,
      ← LineBundleClass.pullbackHom_apply, map_mul, map_pow, LineBundleClass.pullbackHom_apply,
      LineBundleClass.pullback_mk, LineBundleClass.pullbackHom_apply,
      LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow]
  have hmk₂ : LineBundleClass.mk G₂ =
      LineBundleClass.mk ((A'.npow n_bd).tensorProduct ℒ'.dual) := by
    dsimp only [G₂, A', ℒ']
    have hdual_Y : LineBundleClass.mk ℒ_Y.dual = (LineBundleClass.mk ℒ_Y)⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [← LineBundleClass.mk_tensorProduct]
      exact LineBundleClass.mk_eq_mk_iff.mpr
        ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒴).ι.mapIso
          (InvertibleSheaf.tensorDualIso ℒ_Y)⟩
    have hdual_X : LineBundleClass.mk ℒ'.dual = (LineBundleClass.mk ℒ')⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [← LineBundleClass.mk_tensorProduct]
      exact LineBundleClass.mk_eq_mk_iff.mpr
        ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒳).ι.mapIso
          (InvertibleSheaf.tensorDualIso ℒ')⟩
    rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow,
      hdual_Y, ← LineBundleClass.pullbackHom_apply, map_mul, map_pow, map_inv,
      LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk,
      LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk,
      LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow, hdual_X]
  have hterm : ∀ η : topSpecialFiberPoints K 𝒳,
      ((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℤ) *
        |specialFiberComponentDeg K 𝒳 η.2.choose ℒ'| ≤
      (n_bd : ℤ) * (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℤ) *
        specialFiberComponentDeg K 𝒳 η.2.choose A') := fun η ↦ by
    have hd₁ : 0 ≤ specialFiberComponentDeg K 𝒳 η.2.choose G₁ :=
      specialFiberComponentDeg_nonneg_of_isGloballyGenerated 𝒳 η.2 hG₁
    have hd₂ : 0 ≤ specialFiberComponentDeg K 𝒳 η.2.choose G₂ :=
      specialFiberComponentDeg_nonneg_of_isGloballyGenerated 𝒳 η.2 hG₂
    rw [specialFiberComponentDeg_congr_mk 𝒳 η.2.choose hmk₁,
      specialFiberComponentDeg_tensorProduct 𝒳 η.2,
      specialFiberComponentDeg_npow 𝒳 η.2] at hd₁
    rw [specialFiberComponentDeg_congr_mk 𝒳 η.2.choose hmk₂,
      specialFiberComponentDeg_tensorProduct 𝒳 η.2,
      specialFiberComponentDeg_npow 𝒳 η.2,
      specialFiberComponentDeg_dual 𝒳 η.2] at hd₂
    have habs : |specialFiberComponentDeg K 𝒳 η.2.choose ℒ'| ≤
        (n_bd : ℤ) * specialFiberComponentDeg K 𝒳 η.2.choose A' := by
      rw [abs_le]
      constructor <;> linarith
    have hm_nonneg : (0 : ℤ) ≤ ((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℤ) :=
      Int.natCast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left habs hm_nonneg
    linarith [hmul]
  calc (∑ η : topSpecialFiberPoints K 𝒳,
        ((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℤ) *
          |specialFiberComponentDeg K 𝒳 η.2.choose ℒ'|)
      ≤ ∑ η : topSpecialFiberPoints K 𝒳,
          (n_bd : ℤ) * (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℤ) *
            specialFiberComponentDeg K 𝒳 η.2.choose A') :=
        Finset.sum_le_sum fun η _ ↦ hterm η
    _ = (n_bd : ℤ) * ∑ η : topSpecialFiberPoints K 𝒳,
          ((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℤ) *
            specialFiberComponentDeg K 𝒳 η.2.choose A' := by
        rw [← Finset.mul_sum]
    _ = (n_bd : ℤ) * InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback j).obj A') := by
        rw [eulerDegree_eq_sum_fiberMultiplicity h𝒳 hdim A A' hA]
    _ = (n_bd : ℤ) * InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback jY).obj A_Y) := by
        have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback j).obj A') =
            LineBundleClass.mk ((InvertibleSheaf.pullback jY).obj A_Y) := by
          dsimp only [A']
          rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
            LineBundleClass.pullback_comp, hjπ, LineBundleClass.pullback_mk]
        rw [← LineBundleClass.eulerDegree_mk, hmk, LineBundleClass.eulerDegree_mk]

private lemma eq_gaussPoint_of_isFinite_pair' {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (_h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hfin : IsFinite (CurveWeilCurve.pairToProjectiveLine
      (NormedField.valuationSubring K) M s₀ s₁ hcov))
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳) :
    CurveWeilCurve.pairToProjectiveLine
        (NormedField.valuationSubring K) M s₀ s₁ hcov η =
      baseChangeProjMap (NormedField.valuationSubring K)
        (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (genericPoint (TauCeti.AlgebraicGeometry.projectiveLine
          (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let PR := TauCeti.AlgebraicGeometry.projectiveLine R
  let Pκ := TauCeti.AlgebraicGeometry.projectiveLine κ
  let ψ := CurveWeilCurve.pairToProjectiveLine R M s₀ s₁ hcov
  let bκ : Pκ ⟶ PR := baseChangeProjMap R κ
  have hψ_over : ψ ≫ (PR ↘ Spec (.of R)) = 𝒳 ↘ Spec (.of R) :=
    CurveWeilCurve.pairToProjectiveLine_over R M s₀ s₁ hcov
  have hψη_s : (PR ↘ Spec (.of R)) (ψ η) = IsLocalRing.closedPoint R := by
    have h1 : (PR ↘ Spec (.of R)) (ψ η) = (𝒳 ↘ Spec (.of R)) η := by
      rw [← hψ_over]; rfl
    rw [h1]
    exact hη.1
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R κ))
  have hpbκ := isPullback_baseChangeProjMap R κ
  have hrange_b : Set.range bκ = {y : PR | (PR ↘ Spec (.of R)) y = IsLocalRing.closedPoint R} := by
    let isoPb := hpbκ.isoPullback
    have hfst : isoPb.hom ≫ pullback.fst (PR ↘ Spec (.of R)) iκ = bκ := by
      convert hpbκ.isoPullback_hom_fst
    have h1 : Set.range bκ = Set.range (pullback.fst (PR ↘ Spec (.of R)) iκ) := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨isoPb.hom z, by rw [← Scheme.Hom.comp_apply, hfst]⟩
      · rintro ⟨z, rfl⟩
        refine ⟨isoPb.inv z, ?_⟩
        rw [← hfst, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
    rw [h1, Scheme.Pullback.range_fst]
    have hrange_iκ : Set.range iκ = {(IsLocalRing.closedPoint R : Spec (.of R))} := by
      ext x
      have hbot : ∀ q : Spec (.of κ), q.asIdeal = ⊥ := fun q ↦
        Ideal.ext fun a ↦ ⟨fun ha ↦ by_contra fun ha0 ↦
          q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
            (by simpa [inv_mul_cancel₀ (show (a : κ) ≠ 0 from ha0)] using
              q.asIdeal.mul_mem_left (a : κ)⁻¹ ha)),
          fun ha ↦ by rw [Ideal.mem_bot.mp ha]; exact q.asIdeal.zero_mem⟩
      constructor
      · rintro ⟨q, rfl⟩
        apply PrimeSpectrum.ext
        change Ideal.comap (IsLocalRing.residue R) q.asIdeal = IsLocalRing.maximalIdeal R
        rw [hbot q, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
      · intro hx
        change x = (IsLocalRing.closedPoint R : Spec (.of R)) at hx
        refine ⟨genericPoint (Spec (.of κ)), ?_⟩
        rw [hx]; apply PrimeSpectrum.ext
        change Ideal.comap (IsLocalRing.residue R) _ = IsLocalRing.maximalIdeal R
        rw [hbot _, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
    rw [hrange_iκ]
    rfl
  obtain ⟨y, hy⟩ : ψ η ∈ Set.range bκ := hrange_b.symm ▸ hψη_s
  rw [← hy]
  congr 1
  by_contra hy_ne
  have hPκ_dim : Pκ.varietyDim κ = 1 := by
    have hkrull : topologicalKrullDim Pκ = 1 :=
      (TauCeti.AlgebraicGeometry.projectiveLine.isCurveOver κ).topologicalKrullDim_eq_one
    have hvd := Scheme.topologicalKrullDim_eq_varietyDim κ (X := Pκ)
    rw [hkrull] at hvd
    exact Nat.cast_injective (R := ENat) (WithBot.coe_injective hvd.symm)
  have hy_cl : IsClosed ({y} : Set Pκ) := closed_singleton_of_ne_genericPoint_curve hPκ_dim hy_ne
  have _ : LocallyOfFiniteType (Pκ ↘ Spec (.of κ)) := inferInstance
  let _ : Algebra κ (Pκ.residueField y) := Pκ.residueFieldBaseAlgebra κ y
  have _ : FiniteDimensional κ (Pκ.residueField y) :=
    Scheme.finiteDimensional_residueField_of_isClosed κ hy_cl
  let _ : IsClosedImmersion bκ := isClosedImmersion_baseChangeProjMap_residue R
  have _ : IsIso (bκ.residueFieldMap y) := inferInstance
  have hy_s : (PR ↘ Spec (.of R)) (bκ y) = IsLocalRing.closedPoint R := by
    rw [hy]; exact hψη_s
  let _ : Algebra κ (PR.residueField (bκ y)) :=
    (specialFiberResidueFieldHom K PR hy_s).toAlgebra
  let e_b : PR.residueField (bκ y) ≃+* Pκ.residueField y :=
    (asIso (bκ.residueFieldMap y)).commRingCatIsoToRingEquiv
  have hcomm_b : ∀ a : κ, e_b (algebraMap κ (PR.residueField (bκ y)) a) =
      algebraMap κ (Pκ.residueField y) a := fun a ↦ by
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective a
    have hres_PR : algebraMap κ (PR.residueField (bκ y)) (IsLocalRing.residue R c) =
        algebraMap R (PR.residueField (bκ y)) c :=
      specialFiberResidueFieldHom_residue K PR hy_s c
    rw [hres_PR]
    have hspec : Spec.map (CommRingCat.ofHom (algebraMap R (PR.residueField (bκ y))) ≫
        bκ.residueFieldMap y) =
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R) ≫
          CommRingCat.ofHom (algebraMap κ (Pκ.residueField y))) := by
      rw [Spec.map_comp, Spec.map_comp,
        ← Scheme.fromSpecResidueField_comp_over R PR (bκ y),
        Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc,
        hpbκ.w, ← Category.assoc, ← Scheme.fromSpecResidueField_comp_over κ Pκ y]
      rfl
    have hhom := Spec.map_injective hspec
    exact congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of (Pκ.residueField y) ↦ f.hom c) hhom
  let _ : Algebra κ (𝒳.residueField η) := (specialFiberResidueFieldHom K 𝒳 hη.1).toAlgebra
  have _ : ψ.IsOver (Spec (.of R)) :=
    (Scheme.Hom.isOver_iff (f := ψ) (S := Spec (.of R))).mpr hψ_over
  have hcongr_R : ∀ (u v : PR) (huv : u = v) (c : R),
      (PR.residueFieldCongr huv).hom.hom (algebraMap R (PR.residueField u) c) =
        algebraMap R (PR.residueField v) c := by
    rintro u _ rfl c
    simp
  have hcomm_ψ : ∀ a : κ,
      (ψ.residueFieldMap η).hom ((PR.residueFieldCongr hy).hom.hom
        (e_b.symm (algebraMap κ (Pκ.residueField y) a))) =
      algebraMap κ (𝒳.residueField η) a := fun a ↦ by
    rw [← hcomm_b a, e_b.symm_apply_apply]
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective a
    have hres1 : algebraMap κ (PR.residueField (bκ y)) (IsLocalRing.residue R c) =
        algebraMap R (PR.residueField (bκ y)) c :=
      specialFiberResidueFieldHom_residue K PR hy_s c
    have hres2 : algebraMap κ (𝒳.residueField η) (IsLocalRing.residue R c) =
        algebraMap R (𝒳.residueField η) c :=
      specialFiberResidueFieldHom_residue K 𝒳 hη.1 c
    rw [hres1, hres2, hcongr_R (bκ y) (ψ η) hy c]
    exact Scheme.Hom.residueFieldMap_algebraMap R ψ η c
  let f_res : Pκ.residueField y →+* 𝒳.residueField η :=
    ((ψ.residueFieldMap η).hom.comp (PR.residueFieldCongr hy).hom.hom).comp e_b.symm.toRingHom
  let _ : Algebra (Pκ.residueField y) (𝒳.residueField η) := f_res.toAlgebra
  have _ : IsScalarTower κ (Pκ.residueField y) (𝒳.residueField η) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (hcomm_ψ a).symm
  have _ : IsFinite ψ := hfin
  have _ : LocallyQuasiFinite ψ := inferInstance
  have hfin_map : (ψ.residueFieldMap η).hom.Finite := Scheme.Hom.finite_residueField ψ η
  have hfin_congr : (PR.residueFieldCongr hy).hom.hom.Finite :=
    RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
      (PR.residueFieldCongr hy).hom).2
  have hfin_eb : e_b.symm.toRingHom.Finite :=
    RingHom.Finite.of_surjective _ e_b.symm.surjective
  have hfin_f : f_res.Finite := (hfin_map.comp hfin_congr).comp hfin_eb
  have _ : Module.Finite (Pκ.residueField y) (𝒳.residueField η) := hfin_f
  have _ : FiniteDimensional κ (𝒳.residueField η) :=
    Module.Finite.trans (Pκ.residueField y) (𝒳.residueField η)
  have _ : Algebra.IsAlgebraic κ (𝒳.residueField η) := Algebra.IsAlgebraic.of_finite κ _
  have htr0 : Algebra.trdeg κ (𝒳.residueField η) = 0 := _root_.trdeg_eq_zero
  exact one_ne_zero (hη.2.symm.trans htr0)

theorem fiberMultiplicity_pos_of_mem_topSpecialFiberPoints {K : Type u}
    [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (A : InvertibleSheaf 𝒳) (hA : (LineBundleClass.mk A).IsAmple)
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳) :
    0 < (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η := by
  classical
  let R := NormedField.valuationSubring K
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  obtain ⟨F_int, hF_cl, hF_inter⟩ := exists_finite_closed_intersection_specialFiber h𝒳 hdim
  obtain ⟨m, p, hm, hp, hM_ample, s₀, s₁, hs₀_ms, hs₀_F, hcov⟩ :=
    exists_separated_basepointFree_pair_avoiding h𝒳 hdim A (InvertibleSheaf.trivial 𝒳) hA
      F_int hF_cl
  let M := InvertibleSheaf.npow (InvertibleSheaf.tensorPowLeft A (InvertibleSheaf.trivial 𝒳) m) p
  have hfin : IsFinite (CurveWeilCurve.pairToProjectiveLine
      R M s₀ s₁ hcov) :=
    isFinite_pairToProjectiveLine_model h𝒳 hdim M hM_ample s₀ s₁ hcov
  have hs₀_avoid : ∀ ξ₁ ξ₂ : 𝒳,
      (𝒳 ↘ Spec (.of R)) ξ₁ = IsLocalRing.closedPoint R →
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ₁ →
      (𝒳 ↘ Spec (.of R)) ξ₂ = IsLocalRing.closedPoint R →
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ₂ →
      ξ₁ ≠ ξ₂ →
      closure ({ξ₁} : Set 𝒳) ∩ closure ({ξ₂} : Set 𝒳) ⊆ (M.obj.nonvanishingLocus s₀ : Set 𝒳) :=
    fun ξ₁ ξ₂ h₁s h₁m h₂s h₂m hne z hz ↦
      hs₀_F z (Finset.mem_coe.mp (hF_inter ξ₁ ξ₂ h₁s h₁m h₂s h₂m hne hz))
  obtain ⟨hU₁_aff, _, _, _, _, _, _, _, _, _, _⟩ :=
    chart1_connectedComponent_reductionCenter h𝒳 hdim M s₀ s₁ hcov hfin hs₀_avoid
  have hη_gauss := eq_gaussPoint_of_isFinite_pair' h𝒳 M s₀ s₁ hcov hfin hη
  obtain ⟨hη_U₁, hp_comap⟩ := mem_chart1_and_comap_of_eq_gaussPoint M s₀ s₁ hcov hU₁_aff hη_gauss
  let C := Localization.Away (1 : Polynomial R)
  let D := Γ(𝒳, M.obj.nonvanishingLocus s₁)
  let φ := modelChart1PolyHom (R := R) M s₀ s₁ hcov
  let _ : Algebra C D := (φ.comp (awayOnePolyEquiv R).toRingHom).toAlgebra
  have hC_D : ∀ P : Polynomial R, algebraMap C D (algebraMap (Polynomial R) C P) = φ P := fun P ↦
    congrArg φ (awayOnePolyEquiv_algebraMap (R := R) P)
  have _ : Module.Finite C D := modelChart1_module_finite_C_D M s₀ s₁ hcov hfin
  let Vm := Localization.AtPrime (PaperLib.RingTheory.polyGaussPrime R)
  let κVm := IsLocalRing.ResidueField Vm
  let _ : Algebra C κVm :=
    ((IsLocalRing.residue Vm).comp (awayToPolyGauss (K := K) (f := 1) (by simp))).toAlgebra
  have _ : Module.Finite κVm (κVm ⊗[C] D) := Module.Finite.base_change C κVm D
  have hArt : IsArtinianRing (κVm ⊗[C] D) := IsArtinianRing.of_finite κVm (κVm ⊗[C] D)
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (κVm ⊗[C] D)
  let n₂ : ℕ := n + 1
  have hn₂_pos : 1 ≤ n₂ := Nat.succ_pos n
  have hn₂ : nilradical (κVm ⊗[C] D) ^ n₂ = ⊥ := by
    rw [pow_succ, hn, zero_mul, Ideal.zero_eq_bot]
  obtain ⟨⟨𝔮₀, h𝔮₀_comap, _⟩, h𝔮₀_deg⟩ :=
    kv_tensor_unique_max_and_finrank h𝒳 hdim M s₀ s₁ hcov hU₁_aff hη hη_U₁ hp_comap
      hC_D hn₂_pos hn₂
  have hnt : Nontrivial ((κVm ⊗[C] D) ⧸ 𝔮₀.asIdeal ^ n₂) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
      𝔮₀.isMaximal.ne_top (eq_top_iff.mpr (htop ▸ Ideal.pow_le_self (Nat.ne_of_gt hn₂_pos)))
  have hfin_pos : 0 < Module.finrank κVm ((κVm ⊗[C] D) ⧸ 𝔮₀.asIdeal ^ n₂) :=
    Module.finrank_pos
  have hmul_pos : (0 : ℤ) <
      ((𝒳 ↘ Spec (.of R)).fiberMultiplicity η : ℤ) *
        specialFiberComponentDeg K 𝒳 hη.choose M := by
    rw [← h𝔮₀_deg 𝔮₀ h𝔮₀_comap]
    exact Int.natCast_pos.mpr hfin_pos
  have hdeg_pos : 0 < specialFiberComponentDeg K 𝒳 hη.choose M := by
    have hM_mk : LineBundleClass.mk M = LineBundleClass.mk (A.npow (m * p)) := by
      dsimp only [M]
      rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_tensorPowLeft, LineBundleClass.mk_trivial,
        mul_one, ← pow_mul, InvertibleSheaf.mk_npow]
    rw [specialFiberComponentDeg_congr_mk 𝒳 hη.choose hM_mk,
      specialFiberComponentDeg_npow 𝒳 hη A (m * p)]
    exact mul_pos (Int.natCast_pos.mpr (Nat.mul_pos hm hp))
      (specialFiberComponentDeg_pos_of_isAmple 𝒳 hη hA)
  have hmult_nonneg : (0 : ℤ) ≤ ((𝒳 ↘ Spec (.of R)).fiberMultiplicity η : ℤ) :=
    Int.natCast_nonneg _
  have hmult_int_pos : (0 : ℤ) < ((𝒳 ↘ Spec (.of R)).fiberMultiplicity η : ℤ) :=
    pos_of_mul_pos_left hmul_pos hdeg_pos.le
  exact Int.natCast_pos.mp hmult_int_pos

end ComponentDegAlgebra

section MetricDualTwist

open ModelMetric

private lemma trivialMetric_tensor_twist_ofIso' {K : Type u} [NormedField K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (φ ψ : C(X.BerkovichAnalytification K, ℝ)) :
    (((ContinuousMetric.trivialMetric K X).twist φ).tensorProduct
        ((ContinuousMetric.trivialMetric K X).twist ψ)).ofIso
      (tensorTrivialLeft (InvertibleSheaf.trivial X)) =
      (ContinuousMetric.trivialMetric K X).twist (φ + ψ) := by
  have htriv : ((ContinuousMetric.trivialMetric K X).tensorProduct
      (ContinuousMetric.trivialMetric K X)).ofIso
        (tensorTrivialLeft (InvertibleSheaf.trivial X)) =
      ContinuousMetric.trivialMetric K X := by
    rw [tensorProduct_trivialLeft, ContinuousMetric.ofIso_ofIso, Iso.symm_self_id,
      ContinuousMetric.ofIso_refl]
  have hrel := ContinuousMetric.relPotential_tensorProduct
    (ContinuousMetric.trivialMetric K X) ((ContinuousMetric.trivialMetric K X).twist φ)
    (ContinuousMetric.trivialMetric K X) ((ContinuousMetric.trivialMetric K X).twist ψ)
  rw [ContinuousMetric.relPotential_twist, ContinuousMetric.relPotential_twist] at hrel
  have htw : ((ContinuousMetric.trivialMetric K X).twist φ).tensorProduct
      ((ContinuousMetric.trivialMetric K X).twist ψ) =
      ((ContinuousMetric.trivialMetric K X).tensorProduct
        (ContinuousMetric.trivialMetric K X)).twist (φ + ψ) := by
    rw [← hrel, ContinuousMetric.twist_relPotential]
  rw [htw, ContinuousMetric.ofIso_twist, htriv]

private lemma isInducedByModel_trivialMetric_explicit' {K : Type u} [NormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) :
    IsInducedByModel h𝒳 (InvertibleSheaf.trivial 𝒳) (pullbackTrivialIso j)
      (ContinuousMetric.trivialMetric K X) := by
  refine isInducedByModel_of_exists h𝒳 _ _ _ fun p ↦ ?_
  refine ⟨⊤, trivialOneSection ⊤, trivialOneSection_nonvanishing ⊤ trivial, ?_⟩
  rw [pullbackTrivialIso_hom_pullbackSections_trivialOneSection]
  exact trivialMetric_norm_trivialOneSection (j ⁻¹ᵁ ⊤) trivial

private lemma isInducedByModel_tensorProduct_explicit' {K : Type u} [NormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    {h𝒳 : IsProperFlatModelOver K X 𝒳 j} {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    {L₁ L₂ : InvertibleSheaf X}
    {e₁ : (InvertibleSheaf.pullback j).obj ℒ₁ ≅ L₁}
    {e₂ : (InvertibleSheaf.pullback j).obj ℒ₂ ≅ L₂}
    {m₁ : ContinuousMetric K L₁} {m₂ : ContinuousMetric K L₂}
    (hm₁ : IsInducedByModel h𝒳 ℒ₁ e₁ m₁) (hm₂ : IsInducedByModel h𝒳 ℒ₂ e₂ m₂) :
    IsInducedByModel h𝒳 (ℒ₁.tensorProduct ℒ₂)
      (pullbackTensorIso j ℒ₁ ℒ₂ ≪≫ tensorCongrLeft e₁ ≪≫ tensorCongrRight e₂)
      (m₁.tensorProduct m₂) := by
  let e := pullbackTensorIso j ℒ₁ ℒ₂ ≪≫ tensorCongrLeft e₁ ≪≫ tensorCongrRight e₂
  refine isInducedByModel_of_exists h𝒳 _ e _ fun p ↦ ?_
  obtain ⟨𝒰, s₁, s₂, hs₁, hs₂⟩ := exists_localFramePair ℒ₁ ℒ₂ (reductionCenter h𝒳 p)
  refine ⟨𝒰, ContinuousMetric.tensorSection 𝒰 s₁ s₂,
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem hs₁ hs₂, ?_⟩
  let u₁ : Γ(((InvertibleSheaf.pullback j).obj ℒ₁).obj, j ⁻¹ᵁ 𝒰) :=
    j.pullbackSections ℒ₁.obj 𝒰 s₁
  let u₂ : Γ(((InvertibleSheaf.pullback j).obj ℒ₂).obj, j ⁻¹ᵁ 𝒰) :=
    j.pullbackSections ℒ₂.obj 𝒰 s₂
  have hsec : e.hom.hom.app (j ⁻¹ᵁ 𝒰)
      (j.pullbackSections (ℒ₁.tensorProduct ℒ₂).obj 𝒰 (ContinuousMetric.tensorSection 𝒰 s₁ s₂)) =
      ContinuousMetric.tensorSection (j ⁻¹ᵁ 𝒰)
        (e₁.hom.hom.app (j ⁻¹ᵁ 𝒰) u₁) (e₂.hom.hom.app (j ⁻¹ᵁ 𝒰) u₂) := by
    change (tensorCongrRight e₂).hom.hom.app (j ⁻¹ᵁ 𝒰)
      ((tensorCongrLeft e₁).hom.hom.app (j ⁻¹ᵁ 𝒰)
        ((pullbackTensorIso j ℒ₁ ℒ₂).hom.hom.app (j ⁻¹ᵁ 𝒰)
          (j.pullbackSections (ℒ₁.tensorProduct ℒ₂).obj 𝒰
            (ContinuousMetric.tensorSection 𝒰 s₁ s₂)))) = _
    rw [pullbackTensorIso_hom_pullbackSections_tensorSection,
      tensorCongrLeft_hom_tensorSection, tensorCongrRight_hom_tensorSection]
  rw [hsec, ContinuousMetric.tensorProduct_norm_tensorSection,
    (isInducedByModel_iff h𝒳 ℒ₁ e₁ m₁).mp hm₁ p 𝒰 s₁ hs₁,
    (isInducedByModel_iff h𝒳 ℒ₂ e₂ m₂).mp hm₂ p 𝒰 s₂ hs₂, one_mul]

private lemma isInducedByModel_ofModelIso' {K : Type u} [NormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    {h𝒳 : IsProperFlatModelOver K X 𝒳 j} {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    {L : InvertibleSheaf X} {e : (InvertibleSheaf.pullback j).obj ℒ₂ ≅ L}
    {m : ContinuousMetric K L} (hm : IsInducedByModel h𝒳 ℒ₂ e m) (α : ℒ₁ ≅ ℒ₂) :
    IsInducedByModel h𝒳 ℒ₁ ((InvertibleSheaf.pullback j).mapIso α ≪≫ e) m := by
  rw [isInducedByModel_iff]
  intro p 𝒰 s hs
  have hs' : reductionCenter h𝒳 p ∈ ℒ₂.obj.nonvanishingLocus (α.hom.hom.app 𝒰 s) := by
    let eMod : ℒ₁.obj ≅ ℒ₂.obj :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒳).ι.mapIso α
    have heq := Scheme.Modules.nonvanishingLocus_hom_app eMod s
    exact heq ▸ hs
  have h1 : (((InvertibleSheaf.pullback j).mapIso α ≪≫ e).hom.hom.app (j ⁻¹ᵁ 𝒰))
      (j.pullbackSections ℒ₁.obj 𝒰 s) =
      e.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ₂.obj 𝒰 (α.hom.hom.app 𝒰 s)) := by
    change e.hom.hom.app (j ⁻¹ᵁ 𝒰)
      (((Scheme.Modules.pullback j).map α.hom.hom).app (j ⁻¹ᵁ 𝒰)
        (j.pullbackSections ℒ₁.obj 𝒰 s)) = _
    rw [Scheme.Hom.pullbackSections_naturality]
  rw [h1]
  exact (isInducedByModel_iff h𝒳 ℒ₂ e m).mp hm p 𝒰 (α.hom.hom.app 𝒰 s) hs'

/-- Given two model-induced metrics `m₁` (by `(𝒳, ℒ₁, e₁)`) and `m₂` (by `(𝒳, ℒ₂, e₂)`) on
the same invertible sheaf `L` over `X`, `ℒ₂ ⊗ ℒ₁.dual` together with an explicit trivialization
`e_E : j^* (ℒ₂ ⊗ ℒ₁.dual) ≅ 𝒪_X` induces `(trivialMetric K X).twist (m₁.relPotential m₂)`. -/
theorem exists_iso_tensorDual_isInducedByModel {K : Type u} [NormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) {L : InvertibleSheaf X}
    {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    {e₁ : (InvertibleSheaf.pullback j).obj ℒ₁ ≅ L}
    {e₂ : (InvertibleSheaf.pullback j).obj ℒ₂ ≅ L}
    {m₁ m₂ : ContinuousMetric K L}
    (hm₁ : IsInducedByModel h𝒳 ℒ₁ e₁ m₁) (hm₂ : IsInducedByModel h𝒳 ℒ₂ e₂ m₂) :
    ∃ e_E : (InvertibleSheaf.pullback j).obj (ℒ₂.tensorProduct ℒ₁.dual) ≅
        InvertibleSheaf.trivial X,
      IsInducedByModel h𝒳 (ℒ₂.tensorProduct ℒ₁.dual) e_E
        ((ContinuousMetric.trivialMetric K X).twist (m₁.relPotential m₂)) := by
  let ℒ' : InvertibleSheaf 𝒳 := InvertibleSheaf.dual ℒ₁
  let δ := pullbackTensorIso j ℒ₁ ℒ'
  let α : (InvertibleSheaf.pullback j).obj (ℒ₁.tensorProduct ℒ') ≅ InvertibleSheaf.trivial X :=
    (InvertibleSheaf.pullback j).mapIso (InvertibleSheaf.tensorDualIso ℒ₁) ≪≫
      pullbackTrivialIso j
  let γ : L.tensorProduct ((InvertibleSheaf.pullback j).obj ℒ') ≅ InvertibleSheaf.trivial X :=
    tensorCongrLeft e₁.symm ≪≫ δ.symm ≪≫ α
  obtain ⟨m_dual, hm_dual⟩ :=
    exists_continuousMetric_isInducedByModel h𝒳 ℒ' (Iso.refl ((InvertibleSheaf.pullback j).obj ℒ'))
  have hm₁_prod : IsInducedByModel h𝒳 (ℒ₁.tensorProduct ℒ')
      (δ ≪≫ tensorCongrLeft e₁ ≪≫ tensorCongrRight (Iso.refl _))
      (m₁.tensorProduct m_dual) :=
    isInducedByModel_tensorProduct_explicit' hm₁ hm_dual
  have htriv_prod : IsInducedByModel h𝒳 (ℒ₁.tensorProduct ℒ') α
      (ContinuousMetric.trivialMetric K X) :=
    isInducedByModel_ofModelIso' (isInducedByModel_trivialMetric_explicit' h𝒳)
      (InvertibleSheaf.tensorDualIso ℒ₁)
  have hiso_cancel : (δ ≪≫ tensorCongrLeft e₁ ≪≫ tensorCongrRight (Iso.refl _)) ≪≫ γ = α := by
    have hr : tensorCongrRight (L₁ := L) (Iso.refl ((InvertibleSheaf.pullback j).obj ℒ')) =
        Iso.refl _ := by
      ext : 2
      change (ContinuousMetric.tensorObjIso _ _).hom ≫ (𝟙 L.obj ⊗ₘ 𝟙 _) ≫
        (ContinuousMetric.tensorObjIso _ _).inv = 𝟙 _
      rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
        Iso.hom_inv_id]
    have hc : tensorCongrLeft (L₂ := (InvertibleSheaf.pullback j).obj ℒ') e₁ ≪≫
        tensorCongrLeft (L₂ := (InvertibleSheaf.pullback j).obj ℒ') e₁.symm = Iso.refl _ := by
      ext : 2
      change (ContinuousMetric.tensorObjIso _ _).hom ≫ (e₁.hom.hom ⊗ₘ 𝟙 _) ≫
        (ContinuousMetric.tensorObjIso _ _).inv ≫ (ContinuousMetric.tensorObjIso _ _).hom ≫
        (e₁.inv.hom ⊗ₘ 𝟙 _) ≫ (ContinuousMetric.tensorObjIso _ _).inv = 𝟙 _
      rw [Iso.inv_hom_id_assoc, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id,
        ← MonoidalCategory.comp_whiskerRight_assoc]
      have hhe : e₁.hom.hom ≫ e₁.inv.hom = 𝟙 _ := congrArg InducedCategory.Hom.hom e₁.hom_inv_id
      rw [hhe, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.hom_inv_id]
    rw [hr, Iso.trans_refl]
    dsimp only [γ]
    rw [Iso.trans_assoc δ, ← Iso.trans_assoc (tensorCongrLeft e₁), hc, Iso.refl_trans,
      ← Iso.trans_assoc δ, Iso.self_symm_id, Iso.refl_trans]
  have hm_triv_eq : (m₁.tensorProduct m_dual).ofIso γ = ContinuousMetric.trivialMetric K X := by
    apply eq_of_isInducedByModel _ htriv_prod
    have h1 := hm₁_prod.ofIso γ
    rwa [hiso_cancel] at h1
  let e_E : (InvertibleSheaf.pullback j).obj (ℒ₂.tensorProduct ℒ') ≅ InvertibleSheaf.trivial X :=
    pullbackTensorIso j ℒ₂ ℒ' ≪≫ tensorCongrLeft e₂ ≪≫ tensorCongrRight (Iso.refl _) ≪≫ γ
  have hm₂_prod : IsInducedByModel h𝒳 (ℒ₂.tensorProduct ℒ') e_E
      ((m₂.tensorProduct m_dual).ofIso γ) := by
    have h1 := (isInducedByModel_tensorProduct_explicit' hm₂ hm_dual).ofIso γ
    simpa only [Iso.trans_assoc] using h1
  have htw_prod : ((m₂.tensorProduct m_dual).ofIso γ) =
      (ContinuousMetric.trivialMetric K X).twist (m₁.relPotential m₂) := by
    have hrel := ContinuousMetric.relPotential_tensorProduct m₁ m₂ m_dual m_dual
    rw [ContinuousMetric.relPotential_self, add_zero] at hrel
    have htw : m₂.tensorProduct m_dual =
        (m₁.tensorProduct m_dual).twist (m₁.relPotential m₂) := by
      rw [← hrel, ContinuousMetric.twist_relPotential]
    rw [htw, ContinuousMetric.ofIso_twist, hm_triv_eq]
  exact ⟨e_E, htw_prod ▸ hm₂_prod⟩

end MetricDualTwist

end AlgebraicGeometry.CurveLelongProof
