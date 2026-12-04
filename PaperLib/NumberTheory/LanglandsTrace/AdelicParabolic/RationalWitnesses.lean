/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.Whittaker
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.Global.RayClass.Rat
import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Rational Central Hecke Characters, Compact Quotients, and Adelic $\mathrm{GL}_1$ Obstructions

Concrete unconditional constructions over $(\mathcal{O}_{\mathbb{Q}}, \mathbb{Q})$ under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Continuity of scalar embeddings $A^\times \to \mathrm{GL}_n(A)$ and the rank-$1$ determinant
   $\mathrm{GL}_1(A) \to A^\times$, together with the real-idele norm formula on
   $\mathbb{A}_{\mathbb{Q}}^\times$.
2. Compactness of right-coset quotients $H \backslash \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$ and
   canonical right-invariant Borel Haar probability measures on compact normal right-coset
   quotients `(RightCosetQuotient H, borel (RightCosetQuotient H))`.
3. Lifting arbitrary rational Dirichlet characters $\chi \colon (\mathbb{Z}/N\mathbb{Z})^\times
   \to \mathbb{S}^1$ ($N \ne 0$) to central Hecke characters on $\mathbb{A}_{\mathbb{Q}}^\times$,
   including the conductor-$3$ quadratic character $\omega_{-3}$ and the non-central archimedean
   sign character.
4. Parabolic Eisenstein central-character obstructions on $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$
   and genuine Borel $L^2$ automorphic forms `detIdeleCharFun ω` for central Hecke characters.

## Main definitions

- `ratDirichletHeckeChar`, `zmodThreeSignHom`, `ratModThreeHeckeChar`, `ratArchSignIdeleChar`.
- `rightCosetQuotientHomeomorphQuotient`, `rightCosetBorelHaar`, `glOneAutomorphicHaarMeasure`.
- `ratArchRealCoordSection`, `detIdeleCharFun`.

## Main results

- `continuous_glScalar`, `continuous_glDet_finOne`, `ideleNorm_realUnitsToIdele_rat`.
- `compactSpace_rightCosetQuotient_glOne`,
  `compactSpace_rightCosetQuotient_centralAutomorphic_glOne`,
  `isProbabilityMeasure_rightCosetBorelHaar`, `isRightInvariantCosetMeasure_rightCosetBorelHaar`,
  `rightCosetBorelHaar_pos_of_isOpen_nonempty`,
  `isProbabilityMeasure_glOneAutomorphicHaarMeasure`,
  `isRightInvariantCosetMeasure_glOneAutomorphicHaarMeasure`.
- `isCentralHeckeChar_ratDirichletHeckeChar`, `ratDirichletHeckeChar_eq_one_iff`,
  `ratModThreeHeckeChar_ne_one`, `isCentralHeckeChar_ratModThreeHeckeChar`,
  `not_isCentralHeckeChar_ratArchSignIdeleChar`.
- `isFullCenterEisensteinSection_const_one_glOne`,
  `not_isAutomorphicEquivariant_pseudoEisenstein_const_one_glOne`,
  `not_isFullCenterEisensteinSection_const_one_glOne`,
  `not_isAutomorphicEquivariant_pseudoEisenstein_ratModThree`,
  `not_isFullCenterEisensteinSection_const_one_ratModThree`,
  `isSquareIntegrableAutomorphic_detIdeleCharFun`, `automorphicL2Inner_detIdeleCharFun_self`,
  `isSquareIntegrableAutomorphic_ratModThree`.

## References

- D. Bump, *Automorphic Forms and Representations*, Cambridge Univ. Press (1997),
  doi:10.1017/cbo9780511609572.
- S. S. Gelbart, *Automorphic Forms on Adele Groups*, Princeton Univ. Press (1975),
  doi:10.1515/9781400881611.
- D. Goldfeld and J. Hundley, *Automorphic Representations and L-Functions for the General Linear
  Group*, Cambridge Univ. Press (2011), doi:10.1017/cbo9780511910531.
- H. Jacquet and R. P. Langlands, *Automorphic Forms on $\mathrm{GL}(2)$, Part II*,
  Springer (1972), doi:10.1007/bfb0058503.
-/

public section

namespace PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic

open AutomorphicForm NumberField MeasureTheory TauCeti.GlobalNumberFields

section ContinuityAndCompactQuotients

/-- The scalar matrix inclusion $A^\times \to \mathrm{GL}_n(A)$ is continuous for any topological
commutative ring $A$. -/
theorem continuous_glScalar (A : Type*) [CommRing A] [TopologicalSpace A] (n : ℕ) :
    Continuous (Matrix.GeneralLinearGroup.scalar (Fin n) : Aˣ →* GL (Fin n) A) := by
  refine Units.continuous_iff.mpr ⟨continuous_matrix fun i j ↦ ?_, continuous_matrix fun i j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      simpa [Matrix.GeneralLinearGroup.scalar] using
        (Units.continuous_val : Continuous fun a : Aˣ ↦ (a : A))
    · simpa [Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_apply_ne _ hij] using
        (continuous_const : Continuous fun _ : Aˣ ↦ (0 : A))
  · by_cases hij : i = j
    · subst hij
      exact (funext fun x : Aˣ ↦ by simp [← map_inv, Matrix.GeneralLinearGroup.scalar] :
        (fun x : Aˣ ↦ ((Matrix.GeneralLinearGroup.scalar (Fin n) x)⁻¹.val i i)) =
          fun x : Aˣ ↦ ((x⁻¹ : Aˣ) : A)) ▸ Units.continuous_coe_inv
    · exact (funext fun x : Aˣ ↦ by
          simp [← map_inv, Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_apply_ne _ hij] :
        (fun x : Aˣ ↦ ((Matrix.GeneralLinearGroup.scalar (Fin n) x)⁻¹.val i j)) =
          fun _ : Aˣ ↦ (0 : A)) ▸ continuous_const

/-- The determinant homomorphism $\mathrm{GL}_1(A) \to A^\times$ is continuous for any
topological commutative ring $A$. -/
theorem continuous_glDet_finOne (A : Type*) [CommRing A] [TopologicalSpace A] :
    Continuous (Matrix.GeneralLinearGroup.det : GL (Fin 1) A →* Aˣ) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · have heq : (Units.val ∘ ⇑(Matrix.GeneralLinearGroup.det : GL (Fin 1) A →* Aˣ)) =
        fun g : GL (Fin 1) A ↦ g.val 0 0 :=
      funext fun g ↦ Matrix.det_fin_one g.val
    rw [heq]
    exact ((continuous_apply 0).comp (continuous_apply 0)).comp
      (Units.continuous_val : Continuous fun g : GL (Fin 1) A ↦ (g : Matrix (Fin 1) (Fin 1) A))
  · have heq : (fun g : GL (Fin 1) A ↦ ((g.det⁻¹ : Aˣ) : A)) =
        fun g : GL (Fin 1) A ↦ (g⁻¹ : GL (Fin 1) A).val 0 0 := funext fun g ↦ by
      rw [← map_inv]
      exact Matrix.det_fin_one (g⁻¹ : GL (Fin 1) A).val
    rw [heq]
    exact ((continuous_apply 0).comp (continuous_apply 0)).comp
      (Units.continuous_coe_inv :
        Continuous fun g : GL (Fin 1) A ↦ ((g⁻¹ : GL (Fin 1) A) : Matrix (Fin 1) (Fin 1) A))

/-- For $a \in \mathbb{R}^\times$ with $a > 0$, the idele norm of
`AutomorphicForm.realUnitsToIdele (𝓞 ℚ) ℚ a` equals `a`. -/
theorem ideleNorm_realUnitsToIdele_rat (a : ℝˣ) (ha : 0 < (a : ℝ)) :
    ((ideleNorm (realUnitsToIdele (𝓞 ℚ) ℚ a) : NNReal) : ℝ) = (a : ℝ) := by
  have h1 : IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ (realUnitsToIdele (𝓞 ℚ) ℚ a) = 1 := by
    apply Units.ext
    rw [IdeleGroup.coe_toFiniteIdele, Units.val_one]
    exact realUnitsToIdele_val_snd (𝓞 ℚ) ℚ a
  rw [← mixedEmbedding_norm_eq_ideleNorm (K := ℚ) (h1 ▸ Subgroup.one_mem _)]
  change mixedEmbedding.norm ((InfiniteAdeleRing.ringEquiv_mixedSpace ℚ)
    ((InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).symm (algebraMap ℝ _ (a : ℝ)))) = (a : ℝ)
  have huniv : (Finset.univ : Finset (InfinitePlace ℚ)) = {Rat.infinitePlace} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim w Rat.infinitePlace
  rw [RingEquiv.apply_symm_apply, mixedEmbedding.norm_apply, huniv, Finset.prod_singleton,
    mixedEmbedding.normAtPlace_apply_of_isReal Rat.isReal_infinitePlace,
    InfinitePlace.mult_isReal ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩, pow_one]
  exact abs_of_pos ha

/-- Every subgroup $H \le \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$ containing
$\mathrm{GL}_1(\mathbb{Q})$ and $A_{\mathrm{GL}_1}$ has compact right-coset quotient
$H \backslash \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$. -/
theorem compactSpace_rightCosetQuotient_glOne
    (H : Subgroup (GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ)))
    (h_rat : ∀ q : ℚˣ,
      Matrix.GeneralLinearGroup.scalar (Fin 1) (IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ q) ∈ H)
    (h_arch : archDiagSubgroup (𝓞 ℚ) ℚ 1 ≤ H) : CompactSpace (RightCosetQuotient H) := by
  let φ : IdeleClassGroup (𝓞 ℚ) ℚ → RightCosetQuotient H :=
    Quotient.lift (fun z ↦ Quotient.mk (QuotientGroup.rightRel H)
      (Matrix.GeneralLinearGroup.scalar (Fin 1) z)) fun x y hxy ↦ Quotient.sound <| by
      change QuotientGroup.rightRel H _ _
      rw [QuotientGroup.rightRel_apply]
      obtain ⟨q, hq⟩ : x⁻¹ * y ∈ IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ :=
        QuotientGroup.leftRel_apply.mp hxy
      rw [← map_inv, ← map_mul, mul_comm y x⁻¹, ← hq]
      exact h_rat q
  have hcont : Continuous φ :=
    (continuous_quot_mk.comp (continuous_glScalar _ 1)).quotient_lift _
  have hsurj : φ '' (IdeleClassGroup.normOne ℚ : Set (IdeleClassGroup (𝓞 ℚ) ℚ)) = Set.univ := by
    refine Set.eq_univ_of_forall fun q ↦ ?_
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    let z : IdeleGroup (𝓞 ℚ) ℚ := ⟨g.val 0 0, g.inv 0 0,
      by simpa [Matrix.mul_apply] using congrArg (fun M ↦ M 0 0) g.val_inv,
      by simpa [Matrix.mul_apply] using congrArg (fun M ↦ M 0 0) g.inv_val⟩
    have hgz : Matrix.GeneralLinearGroup.scalar (Fin 1) z = g := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.GeneralLinearGroup.scalar, z]
    have hzpos : 0 < ((ideleNorm z : NNReal) : ℝ) :=
      NNReal.coe_pos.mpr (ideleNorm z).ne_zero.bot_lt
    let a : Units.posSubgroup ℝ :=
      ⟨Units.mk0 (((ideleNorm z : NNReal) : ℝ))⁻¹ (inv_ne_zero hzpos.ne'), inv_pos.mpr hzpos⟩
    let z₁ := realUnitsToIdele (𝓞 ℚ) ℚ a.1 * z
    have hz₁ : ideleNorm z₁ = 1 := Units.ext <| NNReal.eq <| by
      simp only [z₁, map_mul, Units.val_mul, NNReal.coe_mul, Units.val_one, NNReal.coe_one,
        ideleNorm_realUnitsToIdele_rat a.1 a.2]
      exact inv_mul_cancel₀ hzpos.ne'
    refine ⟨(z₁ : IdeleClassGroup (𝓞 ℚ) ℚ), IdeleClassGroup.mk_mem_normOne_iff.mpr hz₁, ?_⟩
    rw [← hgz]; apply Quotient.sound; change QuotientGroup.rightRel H _ _
    rw [QuotientGroup.rightRel_apply, ← map_inv, ← map_mul,
      show z * z₁⁻¹ = (realUnitsToIdele (𝓞 ℚ) ℚ a.1)⁻¹ by simp only [z₁]; group, map_inv]
    exact H.inv_mem (h_arch ⟨a, rfl⟩)
  exact ⟨hsurj ▸ (IdeleClassGroup.isCompact_normOne ℚ).image hcont⟩

/-- Compactness of $\Gamma_Z \backslash \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$. -/
theorem compactSpace_rightCosetQuotient_centralAutomorphic_glOne :
    CompactSpace (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1)) := by
  refine compactSpace_rightCosetQuotient_glOne _ (fun q ↦ ?_) le_sup_left
  refine Subgroup.mem_sup_right ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) q, ?_⟩
  ext i j; fin_cases i; fin_cases j; rfl

private lemma leftRel_iff_rightRel_of_normal {G : Type*} [Group G] (H : Subgroup G)
    (hN : H.Normal) {x y : G} :
    QuotientGroup.leftRel H x y ↔ QuotientGroup.rightRel H x y := by
  rw [QuotientGroup.leftRel_apply, QuotientGroup.rightRel_apply]
  constructor
  · intro h
    have hc := hN.conj_mem (x⁻¹ * y) h x
    simpa [mul_assoc] using hc
  · intro h
    have hc := hN.conj_mem (y * x⁻¹) h x⁻¹
    simpa [mul_assoc] using hc

/-- Canonical homeomorphism $H \backslash G \simeq_t G / H$ induced by the identity on group
representatives when $H \trianglelefteq G$ is normal. -/
def rightCosetQuotientHomeomorphQuotient {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) (hN : H.Normal) : RightCosetQuotient H ≃ₜ G ⧸ H where
  toFun := Quotient.lift (QuotientGroup.mk : G → G ⧸ H) fun _ _ h ↦
    Quotient.sound ((leftRel_iff_rightRel_of_normal H hN).mpr h)
  invFun := Quotient.lift (Quotient.mk (QuotientGroup.rightRel H)) fun _ _ h ↦
    Quotient.sound ((leftRel_iff_rightRel_of_normal H hN).mp h)
  left_inv z := Quotient.inductionOn z fun _ ↦ rfl
  right_inv z := Quotient.inductionOn' z fun _ ↦ rfl
  continuous_toFun := QuotientGroup.continuous_mk.quotient_lift _
  continuous_invFun := continuous_quot_mk.quotient_lift _

/-- Forward evaluation of `rightCosetQuotientHomeomorphQuotient` on a coset representative. -/
@[simp, grind =] theorem rightCosetQuotientHomeomorphQuotient_mk {G : Type*} [Group G]
    [TopologicalSpace G] (H : Subgroup G) (hN : H.Normal) (x : G) :
    rightCosetQuotientHomeomorphQuotient H hN (Quotient.mk _ x) = (x : G ⧸ H) := by
  rw [rightCosetQuotientHomeomorphQuotient]; rfl

/-- Inverse evaluation of `rightCosetQuotientHomeomorphQuotient` on a coset representative. -/
@[simp, grind =] theorem rightCosetQuotientHomeomorphQuotient_symm_mk {G : Type*} [Group G]
    [TopologicalSpace G] (H : Subgroup G) (hN : H.Normal) (x : G) :
    (rightCosetQuotientHomeomorphQuotient H hN).symm (x : G ⧸ H) = Quotient.mk _ x := by
  rw [rightCosetQuotientHomeomorphQuotient]; rfl

/-- `rightCosetQuotientHomeomorphQuotient` intertwines `AutomorphicForm.rightMulCoset` with right
multiplication in $G / H$. -/
theorem rightCosetQuotientHomeomorphQuotient_rightMulCoset {G : Type*} [Group G]
    [TopologicalSpace G] (H : Subgroup G) (hN : H.Normal) (g₀ : G)
    (z : RightCosetQuotient H) :
    rightCosetQuotientHomeomorphQuotient H hN (rightMulCoset H g₀ z) =
      rightCosetQuotientHomeomorphQuotient H hN z * (g₀ : G ⧸ H) :=
  Quotient.inductionOn z fun x ↦ by
    rw [rightMulCoset_mk, rightCosetQuotientHomeomorphQuotient_mk,
      rightCosetQuotientHomeomorphQuotient_mk]
    rfl

private lemma symm_comp_mul_right_eq {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) (hN : H.Normal) (g₀ : G) :
    (rightCosetQuotientHomeomorphQuotient H hN).symm ∘ (· * (g₀ : G ⧸ H)) =
      rightMulCoset H g₀ ∘ (rightCosetQuotientHomeomorphQuotient H hN).symm := by
  ext q
  refine Quotient.inductionOn' q fun x ↦ ?_
  change (rightCosetQuotientHomeomorphQuotient H hN).symm ((x * g₀ : G) : G ⧸ H) =
    rightMulCoset H g₀ ((rightCosetQuotientHomeomorphQuotient H hN).symm (x : G ⧸ H))
  rw [rightCosetQuotientHomeomorphQuotient_symm_mk, rightCosetQuotientHomeomorphQuotient_symm_mk,
    rightMulCoset_mk]

private noncomputable def quotientHaarProb {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (hN : H.Normal)
    [CompactSpace (RightCosetQuotient H)] :
    @Measure (G ⧸ H) (borel (G ⧸ H)) :=
  let _ : CompactSpace (G ⧸ H) := (rightCosetQuotientHomeomorphQuotient H hN).compactSpace
  let _ : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  let _ : BorelSpace (G ⧸ H) := ⟨rfl⟩
  @TauCeti.haarProb (G ⧸ H) _ _ _ _ (borel (G ⧸ H)) ⟨rfl⟩

private lemma measurable_symm_rightCosetHomeomorph {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) (hN : H.Normal) :
    @Measurable (G ⧸ H) (RightCosetQuotient H) (borel (G ⧸ H)) (borel (RightCosetQuotient H))
      (rightCosetQuotientHomeomorphQuotient H hN).symm :=
  let _ : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  let _ : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let _ : MeasurableSpace (RightCosetQuotient H) := borel (RightCosetQuotient H)
  let _ : BorelSpace (RightCosetQuotient H) := ⟨rfl⟩
  (rightCosetQuotientHomeomorphQuotient H hN).symm.continuous.measurable

/-- Canonical right $G$-invariant Borel Haar probability measure on `RightCosetQuotient H` for a
normal subgroup $H \trianglelefteq G$ with compact right-coset quotient. -/
noncomputable def rightCosetBorelHaar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (hN : H.Normal)
    [CompactSpace (RightCosetQuotient H)] :
    @Measure (RightCosetQuotient H) (borel (RightCosetQuotient H)) :=
  let _ : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  let _ : MeasurableSpace (RightCosetQuotient H) := borel (RightCosetQuotient H)
  Measure.map (rightCosetQuotientHomeomorphQuotient H hN).symm (quotientHaarProb H hN)

/-- `rightCosetBorelHaar` is a Borel probability measure on `RightCosetQuotient H`. -/
theorem isProbabilityMeasure_rightCosetBorelHaar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (hN : H.Normal)
    [CompactSpace (RightCosetQuotient H)] :
    @IsProbabilityMeasure (RightCosetQuotient H) (borel (RightCosetQuotient H))
      (rightCosetBorelHaar H hN) := by
  let _ : CompactSpace (G ⧸ H) := (rightCosetQuotientHomeomorphQuotient H hN).compactSpace
  let _ : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  let _ : MeasurableSpace (RightCosetQuotient H) := borel (RightCosetQuotient H)
  have hprob : IsProbabilityMeasure (quotientHaarProb H hN) :=
    @TauCeti.isProbabilityMeasure_haarProb (G ⧸ H) _ _ _ _ (borel (G ⧸ H)) ⟨rfl⟩
  refine @IsProbabilityMeasure.mk (RightCosetQuotient H) (borel (RightCosetQuotient H))
    (rightCosetBorelHaar H hN) ?_
  rw [rightCosetBorelHaar,
    Measure.map_apply (measurable_symm_rightCosetHomeomorph H hN) MeasurableSet.univ,
    Set.preimage_univ]
  exact @measure_univ _ _ _ hprob

/-- `rightCosetBorelHaar` is right $G$-invariant
(`AutomorphicForm.IsRightInvariantCosetMeasure`). -/
theorem isRightInvariantCosetMeasure_rightCosetBorelHaar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (hN : H.Normal)
    [CompactSpace (RightCosetQuotient H)] :
    @IsRightInvariantCosetMeasure G _ H (borel (RightCosetQuotient H))
      (rightCosetBorelHaar H hN) := by
  let _ : CompactSpace (G ⧸ H) := (rightCosetQuotientHomeomorphQuotient H hN).compactSpace
  let _ : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  let _ : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let _ : MeasurableSpace (RightCosetQuotient H) := borel (RightCosetQuotient H)
  let _ : BorelSpace (RightCosetQuotient H) := ⟨rfl⟩
  have hmul : (quotientHaarProb H hN).IsMulRightInvariant :=
    @TauCeti.isMulRightInvariant_haarProb (G ⧸ H) _ _ _ _ (borel (G ⧸ H)) ⟨rfl⟩
  intro g₀
  have hcont_r : Continuous (rightMulCoset H g₀) := by
    have heq : rightMulCoset H g₀ =
        fun z ↦ (rightCosetQuotientHomeomorphQuotient H hN).symm
          (rightCosetQuotientHomeomorphQuotient H hN z * (g₀ : G ⧸ H)) := by
      ext z
      rw [← rightCosetQuotientHomeomorphQuotient_rightMulCoset, Homeomorph.symm_apply_apply]
    rw [heq]
    exact (rightCosetQuotientHomeomorphQuotient H hN).symm.continuous.comp
      ((continuous_mul_const _).comp (rightCosetQuotientHomeomorphQuotient H hN).continuous)
  have he_meas := measurable_symm_rightCosetHomeomorph H hN
  change Measure.map (rightMulCoset H g₀)
    (Measure.map (rightCosetQuotientHomeomorphQuotient H hN).symm (quotientHaarProb H hN)) =
    Measure.map (rightCosetQuotientHomeomorphQuotient H hN).symm (quotientHaarProb H hN)
  rw [Measure.map_map hcont_r.measurable he_meas, ← symm_comp_mul_right_eq H hN g₀,
    ← Measure.map_map he_meas (continuous_mul_const (g₀ : G ⧸ H)).measurable,
    @Measure.IsMulRightInvariant.map_mul_right_eq_self _ _ _ (quotientHaarProb H hN) hmul
      (g₀ : G ⧸ H)]

/-- `rightCosetBorelHaar` assigns strictly positive measure to every nonempty open subset of
`RightCosetQuotient H`. -/
theorem rightCosetBorelHaar_pos_of_isOpen_nonempty {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (hN : H.Normal)
    [CompactSpace (RightCosetQuotient H)] {U : Set (RightCosetQuotient H)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    0 < rightCosetBorelHaar H hN U := by
  let _ : CompactSpace (G ⧸ H) := (rightCosetQuotientHomeomorphQuotient H hN).compactSpace
  let _ : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  let _ : MeasurableSpace (RightCosetQuotient H) := borel (RightCosetQuotient H)
  let _ : BorelSpace (RightCosetQuotient H) := ⟨rfl⟩
  have hhaar : (quotientHaarProb H hN).IsHaarMeasure :=
    @TauCeti.isHaarMeasure_haarProb (G ⧸ H) _ _ _ _ (borel (G ⧸ H)) ⟨rfl⟩
  change 0 < Measure.map (rightCosetQuotientHomeomorphQuotient H hN).symm
    (quotientHaarProb H hN) U
  rw [Measure.map_apply (measurable_symm_rightCosetHomeomorph H hN) hU.measurableSet]
  have hpre_open : IsOpen ((rightCosetQuotientHomeomorphQuotient H hN).symm ⁻¹' U) :=
    hU.preimage (rightCosetQuotientHomeomorphQuotient H hN).symm.continuous
  obtain ⟨z, hz⟩ := hne
  have hpre_ne : ((rightCosetQuotientHomeomorphQuotient H hN).symm ⁻¹' U).Nonempty :=
    ⟨rightCosetQuotientHomeomorphQuotient H hN z, by simpa using hz⟩
  exact hpre_open.measure_pos (quotientHaarProb H hN) hpre_ne

/-- Every subgroup of $\mathrm{GL}_1(A)$ over a commutative ring $A$ is normal. -/
theorem subgroup_normal_glOne (A : Type*) [CommRing A] (H : Subgroup (GL (Fin 1) A)) :
    H.Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  have hcomm : g * n * g⁻¹ = n := by
    ext i j; fin_cases i; fin_cases j
    simp only [Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton]
    have hinv : g.val 0 0 * g.inv 0 0 = 1 := by
      simpa [Matrix.mul_apply] using congrArg (fun M ↦ M 0 0) g.val_inv
    calc g.val 0 0 * n.val 0 0 * g.inv 0 0
        = (g.val 0 0 * g.inv 0 0) * n.val 0 0 := by ring
      _ = n.val 0 0 := by rw [hinv, one_mul]
  rwa [hcomm]

/-- Canonical right $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$-invariant Borel Haar probability
measure on $\Gamma_Z \backslash \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$. -/
@[expose] noncomputable def glOneAutomorphicHaarMeasure :
    @Measure (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1))
      (borel (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1))) :=
  let _ : CompactSpace (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1)) :=
    compactSpace_rightCosetQuotient_centralAutomorphic_glOne
  rightCosetBorelHaar (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1) (subgroup_normal_glOne _ _)

/-- `glOneAutomorphicHaarMeasure` is a Borel probability measure. -/
theorem isProbabilityMeasure_glOneAutomorphicHaarMeasure :
    @IsProbabilityMeasure
      (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1))
      (borel (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1)))
      glOneAutomorphicHaarMeasure := by
  let _ : CompactSpace (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1)) :=
    compactSpace_rightCosetQuotient_centralAutomorphic_glOne
  exact isProbabilityMeasure_rightCosetBorelHaar
    (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1) (subgroup_normal_glOne _ _)

/-- `glOneAutomorphicHaarMeasure` is right-invariant under $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$.
-/
theorem isRightInvariantCosetMeasure_glOneAutomorphicHaarMeasure :
    @IsRightInvariantCosetMeasure (GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ)) _
      (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1)
      (borel (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1)))
      glOneAutomorphicHaarMeasure := by
  let _ : CompactSpace (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1)) :=
    compactSpace_rightCosetQuotient_centralAutomorphic_glOne
  exact isRightInvariantCosetMeasure_rightCosetBorelHaar
    (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1) (subgroup_normal_glOne _ _)

/-- `glOneAutomorphicHaarMeasure` assigns positive measure to every nonempty open set. -/
theorem glOneAutomorphicHaarMeasure_pos_of_isOpen_nonempty
    {U : Set (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1))}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < glOneAutomorphicHaarMeasure U := by
  let _ : CompactSpace (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1)) :=
    compactSpace_rightCosetQuotient_centralAutomorphic_glOne
  exact rightCosetBorelHaar_pos_of_isOpen_nonempty
    (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1) (subgroup_normal_glOne _ _) hU hne

end ContinuityAndCompactQuotients

section DirichletHeckeCharacters

/-- Lift of a Dirichlet character $\chi \colon (\mathbb{Z}/N\mathbb{Z})^\times \to \mathbb{S}^1$
($N \ne 0$) to an idele class character $\mathbb{A}_{\mathbb{Q}}^\times \to \mathbb{S}^1$ via the
rational ray class quotient of conductor $N \cdot \infty$. -/
noncomputable def ratDirichletHeckeChar (N : ℕ) (hN : N ≠ 0) (χ : (ZMod N)ˣ →* Circle) :
    IdeleGroup (𝓞 ℚ) ℚ →* Circle :=
  χ.comp ((ratModulusEquivZMod N hN).toMonoidHom.comp
    ((rayClassQuotient (ratModulus N hN)).comp
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ))))

/-- `ratDirichletHeckeChar` vanishes on principal rational ideles $\mathbb{Q}^\times$. -/
theorem ratDirichletHeckeChar_unitEmbedding (N : ℕ) (hN : N ≠ 0) (χ : (ZMod N)ˣ →* Circle)
    (x : ℚˣ) :
    ratDirichletHeckeChar N hN χ (IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ x) = 1 := by
  have hmk : QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ)
      (IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ x) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩
  simp only [ratDirichletHeckeChar, MonoidHom.comp_apply, hmk, map_one]

/-- `ratDirichletHeckeChar` vanishes on positive real archimedean ideles $\iota_\infty(a)$
($a > 0$). -/
theorem ratDirichletHeckeChar_realUnitsToIdele (N : ℕ) (hN : N ≠ 0) (χ : (ZMod N)ˣ →* Circle)
    {a : ℝˣ} (ha : 0 < (a : ℝ)) :
    ratDirichletHeckeChar N hN χ (realUnitsToIdele (𝓞 ℚ) ℚ a) = 1 := by
  have hmem : realUnitsToIdele (𝓞 ℚ) ℚ a ∈ ideleCongruenceSubgroup (ratModulus N hN) := by
    refine mem_ideleCongruenceSubgroup_iff.mpr ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun w _ ↦ ?_⟩
    · simp [IsDedekindDomain.HeightOneSpectrum.coe_ideleFiniteCoord]
    · simp [IsDedekindDomain.HeightOneSpectrum.coe_ideleFiniteCoord]
    · rw [InfinitePlace.coe_ideleInfiniteCoord, realUnitsToIdele_val_fst]
      let φ : ℝ →+* ℝ := (InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2).comp
        ((Pi.evalRingHom (fun v : InfinitePlace ℚ ↦ v.Completion) w.1).comp
          (realToInfiniteAdele ℚ))
      change 0 < φ (a : ℝ)
      rw [← Real.mul_self_sqrt ha.le, map_mul]
      exact mul_self_pos.mpr ((map_ne_zero φ).mpr (Real.sqrt_pos.mpr ha).ne')
  have hq : rayClassQuotient (ratModulus N hN)
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ)
        (realUnitsToIdele (𝓞 ℚ) ℚ a)) = 1 :=
    MonoidHom.mem_ker.mp
      (ker_rayClassQuotient (𝔪 := ratModulus N hN) ▸ mem_raySubgroup_iff.mpr ⟨_, hmem, rfl⟩)
  simp only [ratDirichletHeckeChar, MonoidHom.comp_apply, hq, map_one]

/-- Every lifted rational Dirichlet character satisfies `AutomorphicForm.IsCentralHeckeChar`. -/
theorem isCentralHeckeChar_ratDirichletHeckeChar (N : ℕ) (hN : N ≠ 0) (χ : (ZMod N)ˣ →* Circle) :
    IsCentralHeckeChar (𝓞 ℚ) ℚ (ratDirichletHeckeChar N hN χ) := by
  refine ⟨MonoidHom.continuous_of_isOpen_ker _ ?_,
    fun x ↦ ratDirichletHeckeChar_unitEmbedding N hN χ x, ?_⟩
  · have hle : (raySubgroup (ratModulus N hN)).comap
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ)) ≤
        (ratDirichletHeckeChar N hN χ).ker := fun z hz ↦ by
      have hq : rayClassQuotient (ratModulus N hN)
          (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ) z) = 1 :=
        MonoidHom.mem_ker.mp (ker_rayClassQuotient (𝔪 := ratModulus N hN) ▸ hz)
      rw [MonoidHom.mem_ker]
      simp only [ratDirichletHeckeChar, MonoidHom.comp_apply, hq, map_one]
    exact Subgroup.isOpen_mono hle
      ((isOpen_raySubgroup (ratModulus N hN)).preimage QuotientGroup.continuous_mk)
  · rintro _ ⟨a, ha, rfl⟩
    exact ratDirichletHeckeChar_realUnitsToIdele N hN χ ha

/-- Every element of $(\mathbb{Z}/N\mathbb{Z})^\times$ lifts to an idele realizing $\chi(u)$ under
`ratDirichletHeckeChar`. -/
theorem exists_ratDirichletHeckeChar_eq (N : ℕ) (hN : N ≠ 0) (χ : (ZMod N)ˣ →* Circle)
    (u : (ZMod N)ˣ) :
    ∃ z : IdeleGroup (𝓞 ℚ) ℚ, ratDirichletHeckeChar N hN χ z = χ u := by
  obtain ⟨c, hc⟩ :=
    rayClassQuotient_surjective (ratModulus N hN) ((ratModulusEquivZMod N hN).symm u)
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective _ c
  refine ⟨z, ?_⟩
  simp only [ratDirichletHeckeChar, MonoidHom.comp_apply, hc, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]

/-- `ratDirichletHeckeChar N hN χ` is trivial if and only if `χ` is trivial. -/
theorem ratDirichletHeckeChar_eq_one_iff (N : ℕ) (hN : N ≠ 0) (χ : (ZMod N)ˣ →* Circle) :
    ratDirichletHeckeChar N hN χ = 1 ↔ χ = 1 := by
  constructor
  · intro h
    ext1 u
    obtain ⟨z, hz⟩ := exists_ratDirichletHeckeChar_eq N hN χ u
    simp [← hz, DFunLike.congr_fun h z]
  · rintro rfl
    ext z
    simp [ratDirichletHeckeChar]

/-- Quadratic sign character $(\mathbb{Z}/3\mathbb{Z})^\times \to \mathbb{S}^1$ sending
$2 \mapsto -1$. -/
noncomputable def zmodThreeSignHom : (ZMod 3)ˣ →* Circle where
  toFun u := if u.val = 2 then -1 else 1
  map_one' := by simp [(by decide : (1 : ZMod 3) ≠ 2)]
  map_mul' u v := by
    have hd (w : (ZMod 3)ˣ) : w.val = 1 ∨ w.val = 2 := by
      have h0 := w.ne_zero; generalize w.val = a at h0
      fin_cases a <;> [exact absurd rfl h0; exact Or.inl rfl; exact Or.inr rfl]
    ext; rcases hd u with hu | hu <;> rcases hd v with hv | hv <;>
      simp [Units.val_mul, hu, hv, (by decide : (1 : ZMod 3) ≠ 2),
        (by decide : (2 * 2 : ZMod 3) ≠ 2)]

/-- Evaluation formula for `zmodThreeSignHom`. -/
@[grind =] lemma zmodThreeSignHom_apply (u : (ZMod 3)ˣ) :
    zmodThreeSignHom u = if u.val = 2 then -1 else 1 := by
  unfold zmodThreeSignHom
  rfl

/-- The quadratic character `zmodThreeSignHom` is nontrivial. -/
theorem zmodThreeSignHom_ne_one : zmodThreeSignHom ≠ 1 := by
  intro h
  have h2 : zmodThreeSignHom ⟨2, 2, by decide, by decide⟩ = 1 := DFunLike.congr_fun h _
  simp only [zmodThreeSignHom_apply] at h2
  have hc : (-1 : ℂ) = 1 := congrArg Subtype.val h2
  norm_num at hc

/-- Conductor-$3$ quadratic central Hecke character $\chi_{-3} \colon \mathbb{A}_{\mathbb{Q}}^\times
\to \mathbb{S}^1$. -/
@[expose] noncomputable def ratModThreeHeckeChar : IdeleGroup (𝓞 ℚ) ℚ →* Circle :=
  ratDirichletHeckeChar 3 three_ne_zero zmodThreeSignHom

/-- The quadratic character `ratModThreeHeckeChar` is nontrivial. -/
theorem ratModThreeHeckeChar_ne_one : ratModThreeHeckeChar ≠ 1 := by
  rw [ratModThreeHeckeChar, ne_eq, ratDirichletHeckeChar_eq_one_iff]
  exact zmodThreeSignHom_ne_one

/-- `ratModThreeHeckeChar` satisfies `AutomorphicForm.IsCentralHeckeChar`. -/
theorem isCentralHeckeChar_ratModThreeHeckeChar :
    IsCentralHeckeChar (𝓞 ℚ) ℚ ratModThreeHeckeChar :=
  isCentralHeckeChar_ratDirichletHeckeChar 3 three_ne_zero zmodThreeSignHom

/-- Archimedean sign character on $\mathbb{A}_{\mathbb{Q}}^\times$. -/
noncomputable def ratArchSignIdeleChar : IdeleGroup (𝓞 ℚ) ℚ →* Circle where
  toFun z := if 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
      (z.val.1 Rat.infinitePlace) then 1 else -1
  map_one' := by
    change (if 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
      (1 : Rat.infinitePlace.Completion) then (1 : Circle) else -1) = 1
    rw [map_one]; norm_num
  map_mul' u v := by
    let φ : AdeleRing (𝓞 ℚ) ℚ →+* ℝ :=
      (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace).comp
        ((Pi.evalRingHom (fun w : InfinitePlace ℚ ↦ w.Completion) Rat.infinitePlace).comp
          (RingHom.fst (InfiniteAdeleRing ℚ) (IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)))
    change (if 0 < φ (u * v).val then (1 : Circle) else -1) =
      (if 0 < φ u.val then 1 else -1) * (if 0 < φ v.val then 1 else -1)
    have hu : φ u.val ≠ 0 := (Units.map φ.toMonoidHom u).ne_zero
    have hv : φ v.val ≠ 0 := (Units.map φ.toMonoidHom v).ne_zero
    rw [Units.val_mul, map_mul]
    rcases lt_or_gt_of_ne hu with hun | hup <;> rcases lt_or_gt_of_ne hv with hvn | hvp
    · simp [not_lt.mpr hun.le, not_lt.mpr hvn.le, mul_pos_of_neg_of_neg hun hvn]
    · simp [not_lt.mpr hun.le, hvp, not_lt.mpr (mul_neg_of_neg_of_pos hun hvp).le]
    · simp [hup, not_lt.mpr hvn.le, not_lt.mpr (mul_neg_of_pos_of_neg hup hvn).le]
    · simp [hup, hvp, mul_pos hup hvp]

/-- Evaluation formula for `ratArchSignIdeleChar`. -/
@[grind =] lemma ratArchSignIdeleChar_apply (z : IdeleGroup (𝓞 ℚ) ℚ) :
    ratArchSignIdeleChar z =
      if 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
        (z.val.1 Rat.infinitePlace) then 1 else -1 := by
  unfold ratArchSignIdeleChar
  rfl

/-- `ratArchSignIdeleChar` fails rational invariance at $-1 \in \mathbb{Q}^\times$ and is not a
central Hecke character. -/
theorem not_isCentralHeckeChar_ratArchSignIdeleChar :
    ¬ IsCentralHeckeChar (𝓞 ℚ) ℚ ratArchSignIdeleChar := by
  intro ⟨_, hunit, _⟩
  have h1 := hunit (-1 : ℚˣ)
  have hev : ((IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ (-1 : ℚˣ)).val).1 Rat.infinitePlace = -1 := by
    change (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ) (-1 : ℚ)).1 Rat.infinitePlace = -1
    rw [map_neg, map_one]; rfl
  simp only [ratArchSignIdeleChar_apply, hev, map_neg, map_one] at h1
  rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp (by norm_num)] at h1
  have hc : (-1 : ℂ) = 1 := congrArg Subtype.val h1
  norm_num at hc

end DirichletHeckeCharacters

section EisensteinAndL2Forms

/-- On $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$, the constant function $1$ is a full-center
parabolic Eisenstein section for $1$ along $(1, \mathrm{id})$. -/
theorem isFullCenterEisensteinSection_const_one_glOne :
    IsFullCenterEisensteinSection (𝓞 ℚ) ℚ ⟨1, id⟩ 1 (fun _ ↦ (1 : ℂ)) := by
  have hcomp : CompactSpace (RightCosetQuotient
      (parabolicEisensteinSubgroup (𝓞 ℚ) ℚ (⟨1, id⟩ : ParabolicBlockPartition 1))) := by
    refine compactSpace_rightCosetQuotient_glOne _ (fun q ↦ ?_) le_sup_right
    refine Subgroup.mem_sup_left
      (Subgroup.mem_sup_right ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) q,
      ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
       fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩, ?_⟩)
    ext i j; fin_cases i; fin_cases j; rfl
  exact ⟨continuous_const, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun _ _ ↦ by simp, HasCompactSupport.of_compactSpace _⟩

/-- For every central Hecke character $\omega$ of $\mathbb{Q}$, the constant function $1$ on
$\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$ is an archimedean-center Eisenstein section for
$\omega$. -/
theorem isArchCenterEisensteinSection_const_one_glOne {ω : IdeleGroup (𝓞 ℚ) ℚ →* Circle}
    (hω : IsCentralHeckeChar (𝓞 ℚ) ℚ ω) :
    IsArchCenterEisensteinSection (𝓞 ℚ) ℚ ⟨1, id⟩ ω (fun _ ↦ (1 : ℂ)) :=
  (isArchCenterEisensteinSection_iff_one hω _).mpr
    isFullCenterEisensteinSection_const_one_glOne.toArchCenter

/-- For every nontrivial idele character $\omega \ne 1$, the pseudo-Eisenstein series of the
constant section $1$ on $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$ fails $\omega$-automorphic
equivariance. -/
theorem not_isAutomorphicEquivariant_pseudoEisenstein_const_one_glOne
    {ω : IdeleGroup (𝓞 ℚ) ℚ →* Circle} (hω_ne : ω ≠ 1) :
    ¬ IsAutomorphicEquivariant (𝓞 ℚ) ℚ 1 ω
        (pseudoEisensteinSeries (𝓞 ℚ) ℚ ⟨1, id⟩ (fun _ ↦ (1 : ℂ))) := by
  have hfull := isFullCenterEisensteinSection_const_one_glOne
  refine not_isAutomorphicEquivariant_pseudoEisenstein_of_ne_zero hω_ne hfull ⟨1, ?_⟩
  have htop : blockParabolicSubgroup (⟨1, id⟩ : ParabolicBlockPartition 1) ℚ = ⊤ := by
    ext γ
    simp [Subgroup.mem_top, mem_blockParabolicSubgroup_iff,
      fun i j : Fin 1 ↦ show ¬ i < j by rw [Subsingleton.elim i j]; exact lt_irrefl _]
  have hsub : Subsingleton (RightCosetQuotient
      (blockParabolicSubgroup (⟨1, id⟩ : ParabolicBlockPartition 1) ℚ)) :=
    ⟨fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ Quotient.sound <| by
      change QuotientGroup.rightRel _ a b; rw [QuotientGroup.rightRel_apply, htop]; trivial⟩
  rw [pseudoEisensteinSeries_def, finsum_eq_single _ (Quotient.mk _ 1)
    (fun c hc ↦ absurd (Subsingleton.elim c _) hc),
    pseudoEisensteinSummand_mk ⟨continuous_const, fun _ ↦ rfl, fun _ _ ↦ rfl⟩ hfull.toArchCenter]
  exact one_ne_zero

/-- For any nontrivial central Hecke character $\omega \ne 1$ of $\mathbb{Q}$, the constant section
$1$ on $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$ is an archimedean-center Eisenstein section for
$\omega$ yet fails `AutomorphicForm.IsFullCenterEisensteinSection` for $\omega$. -/
theorem not_isFullCenterEisensteinSection_const_one_glOne
    {ω : IdeleGroup (𝓞 ℚ) ℚ →* Circle} (hω : IsCentralHeckeChar (𝓞 ℚ) ℚ ω)
    (hω_ne : ω ≠ 1) :
    IsArchCenterEisensteinSection (𝓞 ℚ) ℚ ⟨1, id⟩ ω (fun _ ↦ (1 : ℂ)) ∧
      ¬ IsFullCenterEisensteinSection (𝓞 ℚ) ℚ ⟨1, id⟩ ω (fun _ ↦ (1 : ℂ)) :=
  ⟨isArchCenterEisensteinSection_const_one_glOne hω, fun hfull ↦
    not_isAutomorphicEquivariant_pseudoEisenstein_const_one_glOne hω_ne
      (isAutomorphicEquivariant_pseudoEisensteinSeries hω hfull)⟩

/-- Unconditional concrete central-character obstruction over $(\mathcal{O}_{\mathbb{Q}},
\mathbb{Q})$ for `ratModThreeHeckeChar`: the constant section $1$ on
$\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$ is an archimedean-center section for
`ratModThreeHeckeChar`, yet its pseudo-Eisenstein series fails `IsAutomorphicEquivariant`. -/
theorem not_isAutomorphicEquivariant_pseudoEisenstein_ratModThree :
    IsArchCenterEisensteinSection (𝓞 ℚ) ℚ ⟨1, id⟩ ratModThreeHeckeChar (fun _ ↦ (1 : ℂ)) ∧
      ¬ IsAutomorphicEquivariant (𝓞 ℚ) ℚ 1 ratModThreeHeckeChar
          (pseudoEisensteinSeries (𝓞 ℚ) ℚ ⟨1, id⟩ (fun _ ↦ (1 : ℂ))) :=
  ⟨isArchCenterEisensteinSection_const_one_glOne isCentralHeckeChar_ratModThreeHeckeChar,
    not_isAutomorphicEquivariant_pseudoEisenstein_const_one_glOne ratModThreeHeckeChar_ne_one⟩

/-- Separation on $\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$: the constant section $1$ is an
archimedean-center Eisenstein section for `ratModThreeHeckeChar` yet fails
`AutomorphicForm.IsFullCenterEisensteinSection` for `ratModThreeHeckeChar`. -/
theorem not_isFullCenterEisensteinSection_const_one_ratModThree :
    IsArchCenterEisensteinSection (𝓞 ℚ) ℚ ⟨1, id⟩ ratModThreeHeckeChar (fun _ ↦ (1 : ℂ)) ∧
      ¬ IsFullCenterEisensteinSection (𝓞 ℚ) ℚ ⟨1, id⟩ ratModThreeHeckeChar (fun _ ↦ (1 : ℂ)) :=
  not_isFullCenterEisensteinSection_const_one_glOne
    isCentralHeckeChar_ratModThreeHeckeChar ratModThreeHeckeChar_ne_one

/-- Archimedean real-coordinate section $g \mapsto g_{0,0,\infty} \in \mathbb{C}$ on
$\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$. -/
noncomputable def ratArchRealCoordSection (g : GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ)) : ℂ :=
  (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
    ((g.val 0 0).1 Rat.infinitePlace) : ℂ)

/-- Evaluation formula for `ratArchRealCoordSection`. -/
@[grind =] lemma ratArchRealCoordSection_apply (g : GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ)) :
    ratArchRealCoordSection g =
      (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
        ((g.val 0 0).1 Rat.infinitePlace) : ℂ) := by
  unfold ratArchRealCoordSection
  rfl

/-- `ratArchRealCoordSection` fails archimedean-center equivariance for the trivial
character $1$. -/
theorem not_isArchCenterEisensteinSection_ratArchRealCoordSection :
    ¬ IsArchCenterEisensteinSection (𝓞 ℚ) ℚ ⟨1, id⟩ 1 ratArchRealCoordSection := by
  rintro ⟨-, -, -, harch, -⟩
  let u2 : Units.posSubgroup ℝ := ⟨Units.mk0 2 two_ne_zero, by simp⟩
  have h2 := harch u2 1
  rw [mul_one, MonoidHom.one_apply, Circle.coe_one, one_mul] at h2
  let ψ : ℝ →+* ℝ :=
    (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace).comp
      ((Pi.evalRingHom (fun v : InfinitePlace ℚ ↦ v.Completion) Rat.infinitePlace).comp
        (realToInfiniteAdele ℚ))
  have hu2 : ratArchRealCoordSection (archDiagHom (𝓞 ℚ) ℚ 1 u2) = 2 := by
    have hfst : ((archDiagHom (𝓞 ℚ) ℚ 1 u2).val 0 0).1 = realToInfiniteAdele ℚ 2 := by
      change realToInfiniteAdele ℚ ((u2.1 : ℝˣ) : ℝ) = _
      rw [Units.val_mk0 two_ne_zero]
    rw [ratArchRealCoordSection_apply, hfst]
    exact congrArg Complex.ofReal (map_ofNat ψ 2)
  have h1 : ratArchRealCoordSection 1 = 1 := by
    change (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace 1 : ℂ) = 1
    simp
  rw [hu2, h1] at h2
  norm_num at h2

/-- `ratArchRealCoordSection` fails full-center Eisenstein equivariance for $1$. -/
theorem not_isFullCenterEisensteinSection_ratArchRealCoordSection :
    ¬ IsFullCenterEisensteinSection (𝓞 ℚ) ℚ ⟨1, id⟩ 1 ratArchRealCoordSection :=
  fun hf ↦ not_isArchCenterEisensteinSection_ratArchRealCoordSection hf.toArchCenter

/-- Automorphic determinant character function $g \mapsto \omega(\det g) \in \mathbb{C}$ on
$\mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$. -/
noncomputable def detIdeleCharFun (ω : IdeleGroup (𝓞 ℚ) ℚ →* Circle)
    (g : GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ)) : ℂ :=
  (ω g.det : ℂ)

/-- Evaluation formula for `detIdeleCharFun`. -/
@[grind =] lemma detIdeleCharFun_apply (ω : IdeleGroup (𝓞 ℚ) ℚ →* Circle)
    (g : GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ)) :
    detIdeleCharFun ω g = (ω g.det : ℂ) := by
  unfold detIdeleCharFun
  rfl

/-- `detIdeleCharFun ω` is continuous whenever `ω` is continuous. -/
theorem continuous_detIdeleCharFun {ω : IdeleGroup (𝓞 ℚ) ℚ →* Circle} (hω : Continuous ω) :
    Continuous (detIdeleCharFun ω) :=
  continuous_subtype_val.comp (hω.comp (continuous_glDet_finOne _))

/-- For any central Hecke character $\omega$ of $\mathbb{Q}$, `detIdeleCharFun ω` is
$(\mathrm{GL}_1(\mathbb{Q}), \omega)$-automorphic equivariant. -/
theorem isAutomorphicEquivariant_detIdeleCharFun {ω : IdeleGroup (𝓞 ℚ) ℚ →* Circle}
    (hω : IsCentralHeckeChar (𝓞 ℚ) ℚ ω) :
    IsAutomorphicEquivariant (𝓞 ℚ) ℚ 1 ω (detIdeleCharFun ω) := by
  refine ⟨fun γ g ↦ ?_, fun z g ↦ ?_⟩
  · have hd : Matrix.GeneralLinearGroup.det (rationalGLHom (𝓞 ℚ) ℚ 1 γ) =
        IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ (Matrix.GeneralLinearGroup.det γ) :=
      Units.ext (RingHom.map_det (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ)) γ.val).symm
    simp [detIdeleCharFun_apply, hd, hω.2.1]
  · have hdet : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 1) z) = z :=
      by simp
    simp [detIdeleCharFun_apply, hdet]

/-- If $\omega_1 \ne \omega_2$, then `detIdeleCharFun ω₁` is not
$(\mathrm{GL}_1(\mathbb{Q}), \omega_2)$-automorphic equivariant. -/
theorem not_isAutomorphicEquivariant_detIdeleCharFun_of_ne
    {ω₁ ω₂ : IdeleGroup (𝓞 ℚ) ℚ →* Circle} (hne : ω₁ ≠ ω₂) :
    ¬ IsAutomorphicEquivariant (𝓞 ℚ) ℚ 1 ω₂ (detIdeleCharFun ω₁) := by
  intro ⟨_, he⟩
  have ⟨z₀, hz₀⟩ : ∃ z₀ : IdeleGroup (𝓞 ℚ) ℚ, ω₁ z₀ ≠ ω₂ z₀ := by
    by_contra! h; exact hne (MonoidHom.ext h)
  have h1 := he z₀ 1
  simp only [mul_one, detIdeleCharFun_apply, Matrix.GeneralLinearGroup.det_scalar,
    Fintype.card_fin, pow_one, map_one, Circle.coe_one] at h1
  exact hz₀ (Subtype.ext h1)

/-- If $\omega \ne 1$, then `detIdeleCharFun ω` takes at least two distinct values. -/
theorem nontrivial_detIdeleCharFun_of_ne_one {ω : IdeleGroup (𝓞 ℚ) ℚ →* Circle}
    (hω : ω ≠ 1) :
    ∃ g₁ g₂ : GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ),
      detIdeleCharFun ω g₁ ≠ detIdeleCharFun ω g₂ := by
  have ⟨z₀, hz₀⟩ : ∃ z₀ : IdeleGroup (𝓞 ℚ) ℚ, ω z₀ ≠ 1 := by
    by_contra! h; exact hω (MonoidHom.ext h)
  refine ⟨1, Matrix.GeneralLinearGroup.scalar (Fin 1) z₀, fun h ↦ hz₀ ?_⟩
  simp only [detIdeleCharFun_apply, map_one, Circle.coe_one,
    Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one] at h
  exact Subtype.ext h.symm

/-- The right-coset quotient $\Gamma_Z \backslash \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$ is
nontrivial. -/
theorem nontrivial_rightCosetQuotient_centralAutomorphic_glOne :
    Nontrivial (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1)) := by
  let H := centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : IdeleGroup (𝓞 ℚ) ℚ, ratModThreeHeckeChar z₀ ≠ 1 := by
    by_contra! h; exact ratModThreeHeckeChar_ne_one (MonoidHom.ext h)
  have hf_eqv := isAutomorphicEquivariant_detIdeleCharFun isCentralHeckeChar_ratModThreeHeckeChar
  have hf_inv := isLeftSubgroupInvariant_centralAutomorphic_of_equivariant
    isCentralHeckeChar_ratModThreeHeckeChar hf_eqv
  have hf_ne : detIdeleCharFun ratModThreeHeckeChar 1 ≠
      detIdeleCharFun ratModThreeHeckeChar (Matrix.GeneralLinearGroup.scalar (Fin 1) z₀) := by
    simp only [detIdeleCharFun_apply, map_one, Circle.coe_one,
      Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one]
    exact fun h ↦ hz₀ (Subtype.ext h.symm)
  refine ⟨Quotient.mk _ 1, Quotient.mk _ (Matrix.GeneralLinearGroup.scalar (Fin 1) z₀), fun h ↦ ?_⟩
  have h1 := hf_inv _ (QuotientGroup.rightRel_apply.mp (Quotient.exact h)) 1
  exact hf_ne (by simpa using h1.symm)

/-- Every central Hecke character $\omega$ of $\mathbb{Q}$ induces a genuine square-integrable
automorphic form `detIdeleCharFun ω` with respect to the canonical Borel right-invariant Haar
probability measure `glOneAutomorphicHaarMeasure`. -/
theorem isSquareIntegrableAutomorphic_detIdeleCharFun {ω : IdeleGroup (𝓞 ℚ) ℚ →* Circle}
    (hω : IsCentralHeckeChar (𝓞 ℚ) ℚ ω) :
    @IsSquareIntegrableAutomorphic (𝓞 ℚ) ℚ _ _ _ _ _ 1
      (borel (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1)))
      glOneAutomorphicHaarMeasure ω (detIdeleCharFun ω) := by
  let H := centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1
  let _ : MeasurableSpace (RightCosetQuotient H) := borel (RightCosetQuotient H)
  let _ : BorelSpace (RightCosetQuotient H) := ⟨rfl⟩
  have : IsProbabilityMeasure glOneAutomorphicHaarMeasure :=
    isProbabilityMeasure_glOneAutomorphicHaarMeasure
  have hf_eqv := isAutomorphicEquivariant_detIdeleCharFun hω
  have hf_inv := isLeftSubgroupInvariant_centralAutomorphic_of_equivariant hω hf_eqv
  have heval : leftCosetEval H (detIdeleCharFun ω) =
      Quotient.lift (detIdeleCharFun ω) fun a b hab ↦ by
        have h1 := hf_inv (b * a⁻¹) (QuotientGroup.rightRel_apply.mp hab) a
        rw [inv_mul_cancel_right] at h1
        exact h1.symm :=
    funext fun z ↦ Quotient.inductionOn z fun g ↦ leftCosetEval_mk hf_inv g
  have hcont_lift : Continuous (leftCosetEval H (detIdeleCharFun ω)) :=
    heval ▸ (continuous_detIdeleCharFun hω.1).quotient_lift _
  have hbound : ∀ z : RightCosetQuotient H,
      ‖leftCosetEval H (detIdeleCharFun ω) z‖ ≤ (1 : ℝ) := fun z ↦
    Quotient.inductionOn z fun g ↦ by
      rw [leftCosetEval_mk hf_inv g, detIdeleCharFun_apply]
      exact (Circle.norm_coe (ω g.det)).le
  exact ⟨isRightInvariantCosetMeasure_glOneAutomorphicHaarMeasure, hf_eqv,
    MemLp.of_bound hcont_lift.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbound)⟩

/-- `detIdeleCharFun ω` has unit $L^2$-norm against `glOneAutomorphicHaarMeasure`. -/
theorem automorphicL2Inner_detIdeleCharFun_self {ω : IdeleGroup (𝓞 ℚ) ℚ →* Circle}
    (hω : IsCentralHeckeChar (𝓞 ℚ) ℚ ω) :
    @automorphicL2Inner (𝓞 ℚ) ℚ _ _ _ _ _ 1
      (borel (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1)))
      glOneAutomorphicHaarMeasure (detIdeleCharFun ω) (detIdeleCharFun ω) = 1 := by
  let H := centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1
  have hf_inv := isLeftSubgroupInvariant_centralAutomorphic_of_equivariant hω
    (isAutomorphicEquivariant_detIdeleCharFun hω)
  have hint : (fun z : RightCosetQuotient H ↦
      leftCosetEval H (detIdeleCharFun ω) z *
        starRingEnd ℂ (leftCosetEval H (detIdeleCharFun ω) z)) = fun _ ↦ (1 : ℂ) := by
    ext z
    refine Quotient.inductionOn z fun g ↦ ?_
    rw [leftCosetEval_mk hf_inv g, detIdeleCharFun_apply]
    simp [Complex.mul_conj]
  rw [automorphicL2Inner_def, hint, MeasureTheory.integral_const, Measure.real_def,
    isProbabilityMeasure_glOneAutomorphicHaarMeasure.measure_univ]
  simp

/-- If $\omega_1 \ne \omega_2$, then `detIdeleCharFun ω₁` is not square-integrable automorphic
for character $\omega_2$. -/
theorem not_isSquareIntegrableAutomorphic_detIdeleCharFun_of_ne
    {ω₁ ω₂ : IdeleGroup (𝓞 ℚ) ℚ →* Circle} (hne : ω₁ ≠ ω₂) :
    ¬ @IsSquareIntegrableAutomorphic (𝓞 ℚ) ℚ _ _ _ _ _ 1
        (borel (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1)))
        glOneAutomorphicHaarMeasure ω₂ (detIdeleCharFun ω₁) :=
  fun ⟨_, he, _⟩ ↦ not_isAutomorphicEquivariant_detIdeleCharFun_of_ne hne he

/-- Concrete nontrivial Borel $L^2$ automorphic witness for `ratModThreeHeckeChar` on
$\Gamma_Z \backslash \mathrm{GL}_1(\mathbb{A}_{\mathbb{Q}})$ equipped with
`glOneAutomorphicHaarMeasure`. -/
theorem isSquareIntegrableAutomorphic_ratModThree :
    (∃ g₁ g₂ : GL (Fin 1) (AdeleRing (𝓞 ℚ) ℚ),
        detIdeleCharFun ratModThreeHeckeChar g₁ ≠
          detIdeleCharFun ratModThreeHeckeChar g₂) ∧
      @IsSquareIntegrableAutomorphic (𝓞 ℚ) ℚ _ _ _ _ _ 1
        (borel (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1)))
        glOneAutomorphicHaarMeasure ratModThreeHeckeChar
        (detIdeleCharFun ratModThreeHeckeChar) ∧
      ¬ @IsSquareIntegrableAutomorphic (𝓞 ℚ) ℚ _ _ _ _ _ 1
          (borel (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1)))
          glOneAutomorphicHaarMeasure 1 (detIdeleCharFun ratModThreeHeckeChar) :=
  ⟨nontrivial_detIdeleCharFun_of_ne_one ratModThreeHeckeChar_ne_one,
    isSquareIntegrableAutomorphic_detIdeleCharFun isCentralHeckeChar_ratModThreeHeckeChar,
    not_isSquareIntegrableAutomorphic_detIdeleCharFun_of_ne ratModThreeHeckeChar_ne_one⟩

/-- For any nontrivial $\omega \ne 1$, the constant function $1$ is square-integrable automorphic
for $1$ yet fails to be square-integrable automorphic for $\omega$ on `glOneAutomorphicHaarMeasure`.
-/
theorem not_isSquareIntegrableAutomorphic_const_one_of_ne_one
    {ω : IdeleGroup (𝓞 ℚ) ℚ →* Circle} (hω_ne : ω ≠ 1) :
    @IsSquareIntegrableAutomorphic (𝓞 ℚ) ℚ _ _ _ _ _ 1
        (borel (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1)))
        glOneAutomorphicHaarMeasure 1 (fun _ ↦ (1 : ℂ)) ∧
      ¬ @IsSquareIntegrableAutomorphic (𝓞 ℚ) ℚ _ _ _ _ _ 1
        (borel (RightCosetQuotient (centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1)))
        glOneAutomorphicHaarMeasure ω (fun _ ↦ (1 : ℂ)) := by
  let H := centralAutomorphicSubgroup (𝓞 ℚ) ℚ 1
  let _ : MeasurableSpace (RightCosetQuotient H) := borel (RightCosetQuotient H)
  have : IsProbabilityMeasure glOneAutomorphicHaarMeasure :=
    isProbabilityMeasure_glOneAutomorphicHaarMeasure
  have hf_lp : MemLp (leftCosetEval H (fun _ ↦ (1 : ℂ))) 2 glOneAutomorphicHaarMeasure :=
    (funext fun x ↦ Quotient.inductionOn x fun g ↦ leftCosetEval_mk (fun _ _ _ ↦ rfl) g :
      leftCosetEval H (fun _ ↦ (1 : ℂ)) = fun _ ↦ 1) ▸ memLp_const (1 : ℂ)
  refine ⟨⟨isRightInvariantCosetMeasure_glOneAutomorphicHaarMeasure,
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩, hf_lp⟩, fun ⟨_, he, _⟩ ↦ ?_⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : IdeleGroup (𝓞 ℚ) ℚ, ω z₀ ≠ 1 := by
    by_contra! h; exact hω_ne (MonoidHom.ext h)
  have h1 : (1 : ℂ) = (ω z₀ : ℂ) * 1 := he.2 z₀ 1
  rw [mul_one] at h1
  exact hz₀ (Subtype.ext h1.symm)

end EisensteinAndL2Forms

end PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic
