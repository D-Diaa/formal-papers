/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticLocal
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticProjective
public import PaperLib.MeasureTheory.Constructions.OpenSection
public import PaperLib.MeasureTheory.Group.BorelFundamentalDomain
public import PaperLib.NumberTheory.Automorphic.AdelicSatake
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.Whittaker
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact

import PaperLib.NumberTheory.AdelicAnalysis.SecA_1_3
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete

/-!
# Adelic General Linear Topology, Projective Quotient Haar Uniqueness, and Unitary Satake Bounds

Polish locally compact group structure of $\mathrm{GL}_n(\mathbb{A}_F)$, continuity and away-place
commutativity of local embeddings, discreteness of $\mathrm{PGL}_n(F) \subset
\mathrm{PGL}_n(\mathbb{A}_F)$, uniqueness up to positive scalar of right-invariant quotient Borel
measures, global right-coset unfolding integration, and polynomial unitary Satake bounds.

## Main declarations

- `isTopologicalGroup_adelicGL`, `t2Space_adelicGL`, `locallyCompactSpace_adelicGL`,
  `secondCountableTopology_adelicGL`, `polishSpace_adelicGL`, `continuous_glOfAdicCompletion`,
  `continuous_glOfCompletion`, `glOfAdicCompletion_comm_of_ne`,
  `glOfAdicCompletion_comm_glOfCompletion`, `glOfCompletion_comm_of_ne`.
- `center_gl_eq_range_scalar`, `projectiveQuotientSubgroup`, `rationalPGLSubgroup`,
  `projectiveQuotientHomeomorph`, `projectiveQuotientMeasurableEquiv`,
  `discreteTopology_rationalPGLSubgroup`, `exists_open_nhds_isOpenEmbedding_rationalPGL`.
- `unfoldCosetMeasure`, `quotientSubgroupSum`, `lintegral_quotientSubgroupSum`,
  `integral_quotientSubgroupSum_complex`, `exists_pos_smul_eq_of_discrete`,
  `exists_pos_smul_eq_projectiveQuotient`, `card_quotient_sphericalDoubleCosetStab_le`,
  `top_coweight_eigenvalue`, `norm_prod_satake_eq_one_of_unitary`,
  `norm_satake_le_absNorm_pow_of_unitary`.

## Source clarifications
None.
-/

public noncomputable section
open Complex Filter Function IsDedekindDomain Matrix NumberField Polynomial Set
open MeasureTheory hiding RightCosetQuotient
open TopologicalSpace Topology ValuativeRel TauCeti
open scoped BigOperators ENNReal InnerProductSpace MatrixGroups NNReal NumberField Pointwise
open scoped RestrictedProduct WithZero
open AutomorphicForm
open PaperLib.AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.QuotientHaar
/-! ### 1. Adelic $\mathrm{GL}_n(\mathbb{A}_F)$ Topology and Local Place Embeddings -/
section AdelicTopology
private lemma finite_quotient_heightOne {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : Finite (𝓞 F ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

private lemma locallyCompactSpace_adeleRing (F : Type*) [Field F] [NumberField F] :
    LocallyCompactSpace (AdeleRing (𝓞 F) F) := by
  have : ∀ v : HeightOneSpectrum (𝓞 F), Finite (𝓞 F ⧸ v.asIdeal) := finite_quotient_heightOne
  exact inferInstance
variable (F : Type*) [Field F] [NumberField F]
/-- Topological group structure on $\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem isTopologicalGroup_adelicGL (n : ℕ) :
    IsTopologicalGroup (GL (Fin n) (AdeleRing (𝓞 F) F)) := inferInstance

/-- Hausdorff separation on $\mathrm{GL}_n(\mathbb{A}_F)$ via its product embedding. -/
theorem t2Space_adelicGL (n : ℕ) : T2Space (GL (Fin n) (AdeleRing (𝓞 F) F)) := by
  have : T2Space (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :=
    inferInstanceAs (T2Space (Fin n → Fin n → AdeleRing (𝓞 F) F))
  have : T2Space (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.t2Space
  exact Units.isEmbedding_embedProduct.t2Space

/-- Local compactness of $\mathrm{GL}_n(\mathbb{A}_F)$ via $g \mapsto (g, g^{-1})$. -/
theorem locallyCompactSpace_adelicGL (n : ℕ) :
    LocallyCompactSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := by
  have : LocallyCompactSpace (AdeleRing (𝓞 F) F) := locallyCompactSpace_adeleRing F
  have : T1Space (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :=
    inferInstanceAs (T1Space (Fin n → Fin n → AdeleRing (𝓞 F) F))
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → AdeleRing (𝓞 F) F))
  exact Units.isClosedEmbedding_embedProduct.locallyCompactSpace

/-- Second-countability of $\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem secondCountableTopology_adelicGL (n : ℕ) :
    SecondCountableTopology (GL (Fin n) (AdeleRing (𝓞 F) F)) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → AdeleRing (𝓞 F) F))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

/-- Polish space structure on $\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem polishSpace_adelicGL (n : ℕ) : PolishSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := by
  have : T2Space (GL (Fin n) (AdeleRing (𝓞 F) F)) := t2Space_adelicGL F n
  have : LocallyCompactSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := locallyCompactSpace_adelicGL F n
  have : SecondCountableTopology (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    secondCountableTopology_adelicGL F n
  exact TopologicalSpace.polishSpace_of_locallyCompact_secondCountable _
end AdelicTopology
section LocalPlaceEmbeddings
variable {F : Type*} [Field F] [NumberField F]
private lemma continuous_gl_of_entry_hom {K R : Type*} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ}
    (φ : GL (Fin n) K →* GL (Fin n) R) (e : K → R) (he : Continuous e)
    (hval : ∀ g i j, (φ g).val i j = (1 : Matrix (Fin n) (Fin n) R) i j + e ((g.val - 1) i j)) :
    Continuous φ := by
  have hmat : Continuous (fun M : Matrix (Fin n) (Fin n) K ↦ Matrix.of fun i j : Fin n ↦
      (1 : Matrix (Fin n) (Fin n) R) i j + e (M i j - (1 : Matrix (Fin n) (Fin n) K) i j)) :=
    continuous_matrix fun i j ↦ continuous_const.add (he.comp
      ((((continuous_apply j).comp (continuous_apply (A := fun _ : Fin n ↦ Fin n → K) i))).sub
        continuous_const))
  rw [Units.continuous_iff]
  have hf1 : (Units.val ∘ φ) = fun g ↦ Matrix.of fun i j ↦
      (1 : Matrix (Fin n) (Fin n) R) i j + e (g.val i j - (1 : Matrix (Fin n) (Fin n) K) i j) :=
    funext fun g ↦ Matrix.ext fun i j ↦ hval g i j
  have hf2 : (fun g ↦ ((φ g)⁻¹ : GL (Fin n) R).val) = fun g ↦ Matrix.of fun i j ↦
      (1 : Matrix (Fin n) (Fin n) R) i j +
        e ((g⁻¹ : GL (Fin n) K).val i j - (1 : Matrix (Fin n) (Fin n) K) i j) :=
    funext fun g ↦
      (congrArg Units.val (map_inv φ g).symm).trans (Matrix.ext fun i j ↦ hval g⁻¹ i j)
  rw [hf1, hf2]
  exact ⟨hmat.comp Units.continuous_val, hmat.comp (Units.continuous_val.comp continuous_inv)⟩

/-- Continuity of the single-place finite adelic embedding `AutomorphicForm.glOfAdicCompletion`. -/
theorem continuous_glOfAdicCompletion (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (glOfAdicCompletion F n v) :=
  continuous_gl_of_entry_hom (glOfAdicCompletion F n v)
    (fun x ↦ AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1)
    (((AdeleRing.continuous_ofAdicCompletion (𝓞 F) F v).comp
      (continuous_id.add continuous_const)).sub continuous_const)
    (glOfAdicCompletion_val_apply F n v)

/-- Continuity of the archimedean adelic embedding `AutomorphicForm.glOfCompletion`. -/
theorem continuous_glOfCompletion (n : ℕ) (w : InfinitePlace F) :
    Continuous (glOfCompletion F n w) :=
  continuous_gl_of_entry_hom (glOfCompletion F n w)
    (fun x ↦ AdeleRing.ofCompletion (𝓞 F) F w (x + 1) - 1)
    (((AdeleRing.continuous_ofCompletion (𝓞 F) F w).comp
      (continuous_id.add continuous_const)).sub continuous_const)
    (glOfCompletion_val_apply F n w)

/-- Finite-place embeddings `glOfAdicCompletion` at distinct primes $v_1 \neq v_2$ commute. -/
theorem glOfAdicCompletion_comm_of_ne {n : ℕ} {v₁ v₂ : HeightOneSpectrum (𝓞 F)} (hne : v₁ ≠ v₂)
    (g₁ : GL (Fin n) (v₁.adicCompletion F)) (g₂ : GL (Fin n) (v₂.adicCompletion F)) :
    glOfAdicCompletion F n v₁ g₁ * glOfAdicCompletion F n v₂ g₂ =
      glOfAdicCompletion F n v₂ g₂ * glOfAdicCompletion F n v₁ g₁ := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ Prod.ext ?_ (FiniteAdeleRing.ext F fun u ↦ ?_)
  · let p1 : AdeleRing (𝓞 F) F →+* InfiniteAdeleRing F := RingHom.fst _ _
    have h1 : (glOfAdicCompletion F n v₁ g₁).val.map p1 = 1 :=
      (glOfAdicCompletion_def F n v₁ g₁).1
    have h2 : (glOfAdicCompletion F n v₂ g₂).val.map p1 = 1 :=
      (glOfAdicCompletion_def F n v₂ g₂).1
    have hm1 : (glOfAdicCompletion F n v₁ g₁ * glOfAdicCompletion F n v₂ g₂).val.map p1 = 1 := by
      rw [Units.val_mul, Matrix.map_mul, h1, h2, mul_one]
    have hm2 : (glOfAdicCompletion F n v₂ g₂ * glOfAdicCompletion F n v₁ g₁).val.map p1 = 1 := by
      rw [Units.val_mul, Matrix.map_mul, h2, h1, mul_one]
    exact (congrFun (congrFun hm1 i) j).trans (congrFun (congrFun hm2 i) j).symm
  · let pu : AdeleRing (𝓞 F) F →+* u.adicCompletion F :=
      (RestrictedProduct.evalRingHom _ u).comp (RingHom.snd _ _)
    change ((glOfAdicCompletion F n v₁ g₁ * glOfAdicCompletion F n v₂ g₂).val.map pu) i j =
      ((glOfAdicCompletion F n v₂ g₂ * glOfAdicCompletion F n v₁ g₁).val.map pu) i j
    rw [Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul]
    by_cases hu1 : u = v₁
    · subst hu1
      have h2 : (glOfAdicCompletion F n v₂ g₂).val.map pu = 1 :=
        glOfAdicCompletion_val_snd_of_ne F n hne g₂
      rw [h2, Matrix.mul_one, Matrix.one_mul]
    · have h1 : (glOfAdicCompletion F n v₁ g₁).val.map pu = 1 :=
        glOfAdicCompletion_val_snd_of_ne F n hu1 g₁
      rw [h1, Matrix.one_mul, Matrix.mul_one]

/-- Every finite-place embedding `glOfAdicCompletion` commutes with every `glOfCompletion`. -/
theorem glOfAdicCompletion_comm_glOfCompletion {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
    (w : InfinitePlace F) (g₁ : GL (Fin n) (v.adicCompletion F)) (g₂ : GL (Fin n) w.Completion) :
    glOfAdicCompletion F n v g₁ * glOfCompletion F n w g₂ =
      glOfCompletion F n w g₂ * glOfAdicCompletion F n v g₁ := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_
  · let p1 : AdeleRing (𝓞 F) F →+* InfiniteAdeleRing F := RingHom.fst _ _
    change ((glOfAdicCompletion F n v g₁ * glOfCompletion F n w g₂).val.map p1) i j =
      ((glOfCompletion F n w g₂ * glOfAdicCompletion F n v g₁).val.map p1) i j
    rw [Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul]
    have h1 : (glOfAdicCompletion F n v g₁).val.map p1 = 1 := (glOfAdicCompletion_def F n v g₁).1
    rw [h1, Matrix.one_mul, Matrix.mul_one]
  · let p2 : AdeleRing (𝓞 F) F →+* FiniteAdeleRing (𝓞 F) F := RingHom.snd _ _
    change ((glOfAdicCompletion F n v g₁ * glOfCompletion F n w g₂).val.map p2) i j =
      ((glOfCompletion F n w g₂ * glOfAdicCompletion F n v g₁).val.map p2) i j
    rw [Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul]
    have h2 : (glOfCompletion F n w g₂).val.map p2 = 1 := (glOfCompletion_def F n w g₂).2
    rw [h2, Matrix.mul_one, Matrix.one_mul]

/-- Infinite-place embeddings `glOfCompletion` at distinct places $w_1 \neq w_2$ commute. -/
theorem glOfCompletion_comm_of_ne {n : ℕ} {w₁ w₂ : InfinitePlace F} (hne : w₁ ≠ w₂)
    (g₁ : GL (Fin n) w₁.Completion) (g₂ : GL (Fin n) w₂.Completion) :
    glOfCompletion F n w₁ g₁ * glOfCompletion F n w₂ g₂ =
      glOfCompletion F n w₂ g₂ * glOfCompletion F n w₁ g₁ := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ Prod.ext (funext fun u ↦ ?_) ?_
  · let pu : AdeleRing (𝓞 F) F →+* u.Completion :=
      (Pi.evalRingHom (fun w : InfinitePlace F ↦ w.Completion) u).comp (RingHom.fst _ _)
    change ((glOfCompletion F n w₁ g₁ * glOfCompletion F n w₂ g₂).val.map pu) i j =
      ((glOfCompletion F n w₂ g₂ * glOfCompletion F n w₁ g₁).val.map pu) i j
    rw [Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul]
    by_cases hu1 : u = w₁
    · subst hu1
      have h2 : (glOfCompletion F n w₂ g₂).val.map pu = 1 :=
        glOfCompletion_val_fst_of_ne F n hne g₂
      rw [h2, Matrix.mul_one, Matrix.one_mul]
    · have h1 : (glOfCompletion F n w₁ g₁).val.map pu = 1 :=
        glOfCompletion_val_fst_of_ne F n hu1 g₁
      rw [h1, Matrix.one_mul, Matrix.mul_one]
  · let p2 : AdeleRing (𝓞 F) F →+* FiniteAdeleRing (𝓞 F) F := RingHom.snd _ _
    have h1 : (glOfCompletion F n w₁ g₁).val.map p2 = 1 := (glOfCompletion_def F n w₁ g₁).2
    have h2 : (glOfCompletion F n w₂ g₂).val.map p2 = 1 := (glOfCompletion_def F n w₂ g₂).2
    have hm1 : (glOfCompletion F n w₁ g₁ * glOfCompletion F n w₂ g₂).val.map p2 = 1 := by
      rw [Units.val_mul, Matrix.map_mul, h1, h2, mul_one]
    have hm2 : (glOfCompletion F n w₂ g₂ * glOfCompletion F n w₁ g₁).val.map p2 = 1 := by
      rw [Units.val_mul, Matrix.map_mul, h2, h1, mul_one]
    exact (congrFun (congrFun hm1 i) j).trans (congrFun (congrFun hm2 i) j).symm
end LocalPlaceEmbeddings

/-! ### 2. Scalar Center, Discreteness of $\mathrm{PGL}_n(F)$, and Local Homeomorphism Charts -/

section ProjectiveQuotientTopology
/-- For any commutative ring $R$ and $n \ge 1$, the center of $\mathrm{GL}_n(R)$ is scalar. -/
theorem center_gl_eq_range_scalar (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    Subgroup.center (GL (Fin n) R) = (Matrix.GeneralLinearGroup.scalar (Fin n)).range := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact Matrix.GeneralLinearGroup.center_eq_range_scalar

private def rightCosetComapHomeomorph {G Q : Type*} [Group G] [TopologicalSpace G]
    [Group Q] [TopologicalSpace Q] {q : G →* Q} (hq : IsOpenQuotientMap q) (Γ : Subgroup Q) :
    RightCosetQuotient (Γ.comap q) ≃ₜ RightCosetQuotient Γ := by
  let f : RightCosetQuotient (Γ.comap q) → RightCosetQuotient Γ := Quotient.map' q fun a b hab ↦ by
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    rw [← map_inv, ← map_mul]
    exact hab
  have hf_inj : Function.Injective f := fun z₁ z₂ hz ↦ by
    obtain ⟨x₁, rfl⟩ := Quotient.exists_rep z₁
    obtain ⟨x₂, rfl⟩ := Quotient.exists_rep z₂
    have hrel : (QuotientGroup.rightRel Γ) (q x₁) (q x₂) := Quotient.exact hz
    rw [QuotientGroup.rightRel_apply, ← map_inv, ← map_mul] at hrel
    exact Quotient.sound (QuotientGroup.rightRel_apply.mpr hrel)
  have hf_surj : Function.Surjective f := fun w ↦ by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep w
    obtain ⟨x, rfl⟩ := hq.surjective y
    exact ⟨Quotient.mk _ x, rfl⟩
  have hcomp : IsQuotientMap (f ∘ Quotient.mk (QuotientGroup.rightRel (Γ.comap q))) :=
    isQuotientMap_quotient_mk'.comp hq.isQuotientMap
  have hf_open : IsOpenMap f := fun U hU ↦ by
    rw [← hcomp.isOpen_preimage]
    have hpull : (f ∘ Quotient.mk (QuotientGroup.rightRel (Γ.comap q))) ⁻¹' (f '' U) =
        Quotient.mk (QuotientGroup.rightRel (Γ.comap q)) ⁻¹' U :=
      Set.ext fun x ↦ by simp [Function.comp_apply, hf_inj.mem_set_image]
    exact hpull ▸ hU.preimage continuous_quot_mk
  exact (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hq.continuous.quotient_map' _) hf_inj hf_open).toHomeomorphOfSurjective hf_surj

private lemma rightCosetComapHomeomorph_mk {G Q : Type*} [Group G] [TopologicalSpace G]
    [Group Q] [TopologicalSpace Q] {q : G →* Q} (hq : IsOpenQuotientMap q) (Γ : Subgroup Q)
    (x : G) : rightCosetComapHomeomorph hq Γ (Quotient.mk _ x) = Quotient.mk _ (q x) := rfl

private def commRingPGLAdjointCoord (R : Type*) [CommRing R] (n : ℕ) :
    PGL(n, R) → (Fin n → Fin n → Fin n → Fin n → R) := fun x ↦
  Quotient.liftOn' x (fun g : GL (Fin n) R ↦ fun i j k l ↦ g.val i j * (g⁻¹ : GL (Fin n) R).val k l)
    fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ Subgroup.center (GL (Fin n) R) := QuotientGroup.leftRel_apply.mp hab
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hb : b = a * Matrix.GeneralLinearGroup.scalar (Fin n) c := by
        rw [hc, mul_inv_cancel_left]
      have hbinv : b⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin n) c⁻¹ * a⁻¹ := by
        rw [hb, _root_.mul_inv_rev, map_inv]
      funext i j k l
      have h1 : (a * Matrix.GeneralLinearGroup.scalar (Fin n) c).val i j = a.val i j * (c : R) := by
        rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
          Matrix.mul_diagonal]
      have h2 : (Matrix.GeneralLinearGroup.scalar (Fin n) c⁻¹ * a⁻¹).val k l =
          ((c⁻¹ : Rˣ) : R) * (a⁻¹ : GL (Fin n) R).val k l := by
        rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
          Matrix.diagonal_mul]
      rw [hbinv, hb, h1, h2]
      linear_combination -(a.val i j * (a⁻¹ : GL (Fin n) R).val k l) * Units.mul_inv c

private lemma continuous_commRingPGLAdjointCoord (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (n : ℕ) : Continuous (commRingPGLAdjointCoord R n) :=
  (QuotientGroup.isOpenQuotientMap_mk
    (N := Subgroup.center (GL (Fin n) R))).isQuotientMap.continuous_iff.mpr
    (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_pi fun k ↦ continuous_pi fun l ↦
      (Units.continuous_val.matrix_elem i j).mul
        ((Units.continuous_val.comp (continuous_inv (G := GL (Fin n) R))).matrix_elem k l))
section NumberFieldProjective
variable (F : Type*) [Field F] [NumberField F]
/-- Projective automorphic quotient subgroup $Z(\mathbb{A}_F)\mathrm{GL}_n(F)$. -/
@[expose] def projectiveQuotientSubgroup (n : ℕ) : Subgroup (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
  (Matrix.GeneralLinearGroup.scalar (Fin n)).range ⊔ rationalGLSubgroup (𝓞 F) F n

/-- Defining equality for `projectiveQuotientSubgroup`. -/
theorem projectiveQuotientSubgroup_def (n : ℕ) : projectiveQuotientSubgroup F n =
    (Matrix.GeneralLinearGroup.scalar (Fin n)).range ⊔ rationalGLSubgroup (𝓞 F) F n := by rfl

/-- `projectiveQuotientSubgroup F n` equals `Subgroup.center ⊔ rationalGLSubgroup` for $n \ge 1$. -/
theorem projectiveQuotientSubgroup_eq_center_sup {n : ℕ} (hn : 1 ≤ n) :
    projectiveQuotientSubgroup F n =
      Subgroup.center (GL (Fin n) (AdeleRing (𝓞 F) F)) ⊔ rationalGLSubgroup (𝓞 F) F n := by
  rw [projectiveQuotientSubgroup_def, center_gl_eq_range_scalar _ hn]

/-- At rank $n = 1$, `projectiveQuotientSubgroup F 1 = ⊤`. -/
@[simp, grind =]
theorem projectiveQuotientSubgroup_one_eq_top : projectiveQuotientSubgroup F 1 = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦ Subgroup.mem_sup_left
    ⟨Matrix.GeneralLinearGroup.det g, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  fin_cases i
  fin_cases j
  change (Matrix.diagonal fun _ : Fin 1 ↦ (Matrix.GeneralLinearGroup.det g : AdeleRing (𝓞 F) F))
    0 0 = g.val 0 0
  exact (Matrix.diagonal_apply_eq _ _).trans (Matrix.det_fin_one g.val)

/-- Principal rational subgroup $\Gamma_{\mathrm{PGL}} \le \mathrm{PGL}_n(\mathbb{A}_F)$. -/
@[expose] def rationalPGLSubgroup (n : ℕ) : Subgroup PGL(n, AdeleRing (𝓞 F) F) :=
  (rationalGLSubgroup (𝓞 F) F n).map Matrix.ProjGenLinGroup.mk

/-- Defining equality for `rationalPGLSubgroup`. -/
theorem rationalPGLSubgroup_def (n : ℕ) :
    rationalPGLSubgroup F n = (rationalGLSubgroup (𝓞 F) F n).map Matrix.ProjGenLinGroup.mk := by rfl

variable {F} in
/-- Membership characterization for `rationalPGLSubgroup F n`. -/
@[grind =]
theorem mem_rationalPGLSubgroup_iff {n : ℕ} {x : PGL(n, AdeleRing (𝓞 F) F)} :
    x ∈ rationalPGLSubgroup F n ↔
      ∃ γ : GL (Fin n) F, Matrix.ProjGenLinGroup.mk (rationalGLHom (𝓞 F) F n γ) = x :=
  Subgroup.mem_map.trans ⟨fun ⟨_, ⟨γ, hγ⟩, hx⟩ ↦ ⟨γ, hγ ▸ hx⟩, fun ⟨γ, hx⟩ ↦ ⟨_, ⟨γ, rfl⟩, hx⟩⟩

/-- Preimage of `rationalPGLSubgroup F n` under `ProjGenLinGroup.mk` for $n \ge 1$. -/
theorem comap_mk_rationalPGLSubgroup {n : ℕ} (hn : 1 ≤ n) :
    (rationalPGLSubgroup F n).comap Matrix.ProjGenLinGroup.mk = projectiveQuotientSubgroup F n := by
  rw [rationalPGLSubgroup_def, projectiveQuotientSubgroup_eq_center_sup F hn]
  refine le_antisymm (fun g hg ↦ ?_) (sup_le (fun z hz ↦ ?_) (fun x hx ↦ ⟨x, hx, rfl⟩))
  · obtain ⟨h, hh, hmk⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp hg)
    obtain ⟨z, hz, hzh⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff'.mp hmk
    exact hzh ▸ mul_mem (Subgroup.mem_sup_right hh) (Subgroup.mem_sup_left hz)
  · exact Subgroup.mem_comap.mpr ⟨1, one_mem _, by simp [Matrix.ProjGenLinGroup.mk_eq_one.mpr hz]⟩

/-- Homeomorphism from the projective $\mathrm{GL}_n(\mathbb{A}_F)$ quotient to $\mathrm{PGL}_n$. -/
def projectiveQuotientHomeomorph {n : ℕ} (hn : 1 ≤ n) :
    RightCosetQuotient (projectiveQuotientSubgroup F n) ≃ₜ
      RightCosetQuotient (rationalPGLSubgroup F n) :=
  comap_mk_rationalPGLSubgroup F hn ▸ rightCosetComapHomeomorph
    (QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center (GL (Fin n) (AdeleRing (𝓞 F) F))))
    (rationalPGLSubgroup F n)

/-- Evaluation of `projectiveQuotientHomeomorph` on a coset representative $g$. -/
@[simp, grind =]
theorem projectiveQuotientHomeomorph_mk {n : ℕ} (hn : 1 ≤ n)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    projectiveQuotientHomeomorph F hn (Quotient.mk _ g) =
      Quotient.mk _ (Matrix.ProjGenLinGroup.mk g) := by
  unfold projectiveQuotientHomeomorph
  have hcast {H : Subgroup (GL (Fin n) (AdeleRing (𝓞 F) F))}
      (hH : (rationalPGLSubgroup F n).comap Matrix.ProjGenLinGroup.mk = H)
      (e : RightCosetQuotient ((rationalPGLSubgroup F n).comap Matrix.ProjGenLinGroup.mk) ≃ₜ
        RightCosetQuotient (rationalPGLSubgroup F n))
      (he : ∀ x, e (Quotient.mk _ x) = Quotient.mk _ (Matrix.ProjGenLinGroup.mk x)) :
      (hH ▸ e : RightCosetQuotient H ≃ₜ RightCosetQuotient (rationalPGLSubgroup F n))
        (Quotient.mk _ g) = Quotient.mk _ (Matrix.ProjGenLinGroup.mk g) := by
    subst hH
    exact he g
  exact hcast (comap_mk_rationalPGLSubgroup F hn) _
    (rightCosetComapHomeomorph_mk _ (rationalPGLSubgroup F n))

/-- `projectiveQuotientHomeomorph` intertwines right $\mathrm{GL}_n(\mathbb{A}_F)$-translation. -/
theorem projectiveQuotientHomeomorph_rightMulCoset {n : ℕ} (hn : 1 ≤ n)
    (g₀ : GL (Fin n) (AdeleRing (𝓞 F) F))
    (z : RightCosetQuotient (projectiveQuotientSubgroup F n)) :
    projectiveQuotientHomeomorph F hn (rightMulCoset (projectiveQuotientSubgroup F n) g₀ z) =
      rightMulCoset (rationalPGLSubgroup F n) (Matrix.ProjGenLinGroup.mk g₀)
        (projectiveQuotientHomeomorph F hn z) :=
  Quotient.inductionOn z fun x ↦ by
    rw [rightMulCoset_mk, projectiveQuotientHomeomorph_mk, projectiveQuotientHomeomorph_mk,
      rightMulCoset_mk, map_mul]

/-- Borel measurable equivalence induced by `projectiveQuotientHomeomorph` for $n \ge 1$. -/
def projectiveQuotientMeasurableEquiv {n : ℕ} (hn : 1 ≤ n) :
    @MeasurableEquiv (RightCosetQuotient (projectiveQuotientSubgroup F n))
      (RightCosetQuotient (rationalPGLSubgroup F n))
      (borel (RightCosetQuotient (projectiveQuotientSubgroup F n)))
      (borel (RightCosetQuotient (rationalPGLSubgroup F n))) :=
  let _ : MeasurableSpace (RightCosetQuotient (projectiveQuotientSubgroup F n)) := borel _
  let _ : MeasurableSpace (RightCosetQuotient (rationalPGLSubgroup F n)) := borel _
  have : BorelSpace (RightCosetQuotient (projectiveQuotientSubgroup F n)) := ⟨rfl⟩
  have : BorelSpace (RightCosetQuotient (rationalPGLSubgroup F n)) := ⟨rfl⟩
  (projectiveQuotientHomeomorph F hn).toMeasurableEquiv

/-- **Discreteness of $\mathrm{PGL}_n(F)$ in $\mathrm{PGL}_n(\mathbb{A}_F)$**. -/
theorem discreteTopology_rationalPGLSubgroup (n : ℕ) :
    DiscreteTopology (rationalPGLSubgroup F n) := by
  have : DiscreteTopology (AdeleRing.principalSubgroup (𝓞 F) F) :=
    TauCeti.GlobalNumberFields.discreteTopology_principalSubgroup F
  obtain ⟨U₀, hU₀_open, hU₀_zero⟩ := isOpen_induced_iff.mp
    (isOpen_discrete ({(0 : AdeleRing.principalSubgroup (𝓞 F) F)} : Set _))
  have h0U₀ : (0 : AdeleRing (𝓞 F) F) ∈ U₀ := by
    change (0 : AdeleRing.principalSubgroup (𝓞 F) F) ∈ Subtype.val ⁻¹' U₀
    simp [hU₀_zero]
  have halg_mem_U₀ (x : F) (hx : algebraMap F (AdeleRing (𝓞 F) F) x ∈ U₀) : x = 0 := by
    have hpx : (⟨algebraMap F _ x, ⟨x, rfl⟩⟩ : AdeleRing.principalSubgroup (𝓞 F) F) ∈
        Subtype.val ⁻¹' U₀ := hx
    rw [hU₀_zero, Set.mem_singleton_iff, Subtype.ext_iff] at hpx
    exact (AdeleRing.algebraMap_injective (𝓞 F) F) (by simpa using hpx)
  let δ (i j k l : Fin n) : ℤ := (if i = j then 1 else 0) * (if k = l then 1 else 0)
  let W : Set PGL(n, AdeleRing (𝓞 F) F) := ⋂ i : Fin n, ⋂ j : Fin n, ⋂ k : Fin n, ⋂ l : Fin n,
    { x | commRingPGLAdjointCoord (AdeleRing (𝓞 F) F) n x i j k l -
      (δ i j k l : AdeleRing (𝓞 F) F) ∈ U₀ }
  have hW_open : IsOpen W := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun l ↦ hU₀_open.preimage
      (((((continuous_apply l).comp ((continuous_apply k).comp ((continuous_apply j).comp
        ((continuous_apply i).comp
          (continuous_commRingPGLAdjointCoord (AdeleRing (𝓞 F) F) n)))))).sub continuous_const))
  rw [discreteTopology_iff_isOpen_singleton_one]
  convert hW_open.preimage continuous_subtype_val
  ext ⟨x, hx⟩
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Subtype.ext_iff, OneMemClass.coe_one]
  constructor
  · rintro rfl
    simp only [W, Set.mem_iInter, Set.mem_ofPred_eq]
    intro i j k l
    have hone : commRingPGLAdjointCoord (AdeleRing (𝓞 F) F) n 1 i j k l =
        (δ i j k l : AdeleRing (𝓞 F) F) := by
      change (1 : Matrix (Fin n) (Fin n) _) i j * (((1 : GL (Fin n) _)⁻¹).val k l) = _
      simp [δ, Matrix.one_apply]
    rwa [hone, sub_self]
  · intro hxW
    obtain ⟨γ, rfl⟩ := mem_rationalPGLSubgroup_iff.mp hx
    simp only [W, Set.mem_iInter, Set.mem_ofPred_eq] at hxW
    have hγ_coord (i j k l : Fin n) : γ.val i j * (γ⁻¹ : GL (Fin n) F).val k l =
        (if i = j then 1 else 0) * (if k = l then 1 else 0) := by
      have hmem := hxW i j k l
      have hmap : commRingPGLAdjointCoord (AdeleRing (𝓞 F) F) n
          (Matrix.ProjGenLinGroup.mk (rationalGLHom (𝓞 F) F n γ)) i j k l -
            (δ i j k l : AdeleRing (𝓞 F) F) = algebraMap F (AdeleRing (𝓞 F) F)
              (γ.val i j * (γ⁻¹ : GL (Fin n) F).val k l - (δ i j k l : F)) := by
        change (rationalGLHom (𝓞 F) F n γ).val i j * ((rationalGLHom (𝓞 F) F n γ)⁻¹).val k l -
          (δ i j k l : AdeleRing (𝓞 F) F) = _
        rw [← map_inv, rationalGLHom_val_apply, rationalGLHom_val_apply, map_sub, map_mul,
          map_intCast]
      rw [hmap] at hmem
      simpa [δ] using sub_eq_zero.mp (halg_mem_U₀ _ hmem)
    rw [rationalGLHom_def, ← Matrix.ProjGenLinGroup.map_mk (algebraMap F (AdeleRing (𝓞 F) F)) γ,
      Dynamics.pglAdjointCoord_eq_one_iff γ hγ_coord, map_one]
end NumberFieldProjective
/-- The right-coset projection $G \to H \backslash G$ is an open map for any subgroup $H \le G$. -/
theorem isOpenMap_rightCosetMk {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) : IsOpenMap (Quotient.mk (QuotientGroup.rightRel H)) := fun U hU ↦ by
  rw [isOpen_coinduced]
  have hpre : Quotient.mk (QuotientGroup.rightRel H) ⁻¹'
      (Quotient.mk (QuotientGroup.rightRel H) '' U) = ⋃ h : H, ((h : G) * ·) '' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    refine ⟨fun ⟨u, hu, heq⟩ ↦ ⟨⟨x * u⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact heq)⟩,
      u, hu, inv_mul_cancel_right x u⟩, fun ⟨h, u, hu, hxu⟩ ↦ ⟨u, hu, ?_⟩⟩
    subst hxu
    exact Quotient.sound
      (QuotientGroup.rightRel_apply.mpr ((mul_inv_cancel_right (h : G) u).symm ▸ h.2))
  change IsOpen (Quotient.mk (QuotientGroup.rightRel H) ⁻¹' _)
  exact hpre ▸ isOpen_iUnion fun h ↦ (Homeomorph.mulLeft (h : G)).isOpenMap U hU

/-- Hausdorff separation on $H \backslash G$ for any discrete subgroup $H$ of a Hausdorff group. -/
theorem t2Space_rightCosetQuotient {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (H : Subgroup G) [DiscreteTopology H] : T2Space (RightCosetQuotient H) := by
  have : IsClosed (H : Set G) := Subgroup.isClosed_of_discreteTopology
  have : T2Space (G ⧸ H) := QuotientGroup.instT2Space
  exact (Dynamics.rightCosetHomeomorphQuotient H).symm.t2Space

/-- Local compactness of $H \backslash G$ for any subgroup $H$ of a locally compact group $G$. -/
theorem locallyCompactSpace_rightCosetQuotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (H : Subgroup G) :
    LocallyCompactSpace (RightCosetQuotient H) :=
  (IsOpenQuotientMap.of_isOpenMap_isQuotientMap (isOpenMap_rightCosetMk H)
    isQuotientMap_quotient_mk').locallyCompactSpace

/-- Second-countability of $H \backslash G$ for any subgroup $H$ of a second-countable group $G$. -/
theorem secondCountableTopology_rightCosetQuotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] (H : Subgroup G) :
    SecondCountableTopology (RightCosetQuotient H) :=
  Quotient.secondCountableTopology (isOpenMap_rightCosetMk H)

/-- On a second-countable LCH Borel group $G$, the quotient $\sigma$-algebra on $H \backslash G$ is
`borel`. -/
theorem quotientMeasurableSpace_eq_borel {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) [DiscreteTopology H] :
    (Quotient.instMeasurableSpace : MeasurableSpace (RightCosetQuotient H)) =
      borel (RightCosetQuotient H) := by
  have : PolishSpace G := TopologicalSpace.polishSpace_of_locallyCompact_secondCountable G
  have : T2Space (RightCosetQuotient H) := t2Space_rightCosetQuotient H
  let mB : MeasurableSpace (RightCosetQuotient H) := borel (RightCosetQuotient H)
  have hmB : @BorelSpace (RightCosetQuotient H) _ mB := ⟨rfl⟩
  obtain ⟨c, hc⟩ := @MeasureTheory.exists_isBorelRightInverse_of_isOpenMap G (RightCosetQuotient H)
    _ _ _ _ _ _ mB (@BorelSpace.opensMeasurable _ _ mB hmB) (Quotient.mk (QuotientGroup.rightRel H))
    continuous_quot_mk (isOpenMap_rightCosetMk H) Quotient.mk_surjective
  refine le_antisymm (fun S hS ↦ ?_) (MeasurableSpace.generateFrom_le fun U hU ↦
    measurableSet_quotient.mpr (hU.preimage continuous_quot_mk).measurableSet)
  have heq : c ⁻¹' (Quotient.mk (QuotientGroup.rightRel H) ⁻¹' S) = S :=
    Set.ext fun y ↦ by simp only [Set.mem_preimage, hc.apply_eq y]
  exact heq ▸ hc.measurable (measurableSet_quotient.mp hS)

/-- **Local Homeomorphism Theorem for Discrete Right-Coset Quotients**. -/
theorem exists_open_nhds_isOpenEmbedding_rightCosetMk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [DiscreteTopology H] (g : G) :
    ∃ U : Set G, IsOpen U ∧ g ∈ U ∧ Set.InjOn (Quotient.mk (QuotientGroup.rightRel H)) U ∧
      Topology.IsOpenEmbedding (U.domRestrict (Quotient.mk (QuotientGroup.rightRel H))) := by
  obtain ⟨W, hW_open, hW_one⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : H)} : Set H))
  have h1W : (1 : G) ∈ W := by
    change (1 : H) ∈ Subtype.val ⁻¹' W
    simp [hW_one]
  obtain ⟨V₁, V₂, hV₁, hV₂, h1V₁, h1V₂, hsub⟩ := isOpen_prod_iff.mp
    (hW_open.preimage (continuous_fst.mul continuous_snd.inv)) 1 1 (by simpa using h1W)
  let U : Set G := (· * g) '' (V₁ ∩ V₂)
  have hU_open : IsOpen U := (Homeomorph.mulRight g).isOpenMap _ (hV₁.inter hV₂)
  have hinj : Set.InjOn (Quotient.mk (QuotientGroup.rightRel H)) U := by
    rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ heq
    have hmemH : (v₂ * g) * (v₁ * g)⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp (Quotient.exact heq)
    rw [show (v₂ * g) * (v₁ * g)⁻¹ = v₂ * v₁⁻¹ by group] at hmemH
    have hmemW : (⟨v₂ * v₁⁻¹, hmemH⟩ : H) ∈ Subtype.val ⁻¹' W := @hsub (v₂, v₁) ⟨hv₂.1, hv₁.2⟩
    rw [hW_one, Set.mem_singleton_iff, Subtype.ext_iff] at hmemW
    rw [mul_inv_eq_one.mp hmemW]
  refine ⟨U, hU_open, ⟨1, ⟨h1V₁, h1V₂⟩, one_mul g⟩, hinj,
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_quot_mk.comp continuous_subtype_val)
      (U.injOn_iff_injective.mp hinj) fun O hO ↦ ?_⟩
  have himg : U.domRestrict (Quotient.mk (QuotientGroup.rightRel H)) '' O =
      Quotient.mk (QuotientGroup.rightRel H) '' (Subtype.val '' O) := Set.ext fun z ↦
    ⟨fun ⟨x, hx, hzx⟩ ↦ ⟨x.1, ⟨x, hx, rfl⟩, hzx⟩, fun ⟨_, ⟨x, hx, rfl⟩, hzx⟩ ↦ ⟨x, hx, hzx⟩⟩
  exact himg ▸ isOpenMap_rightCosetMk H _ (hU_open.isOpenMap_subtype_val O hO)

/-- **Local Homeomorphism Theorem for $\pi_{\mathrm{PGL}}$**. -/
theorem exists_open_nhds_isOpenEmbedding_rationalPGL (F : Type*) [Field F] [NumberField F]
    (n : ℕ) (g : PGL(n, AdeleRing (𝓞 F) F)) :
    ∃ U : Set PGL(n, AdeleRing (𝓞 F) F), IsOpen U ∧ g ∈ U ∧
      Set.InjOn (Quotient.mk (QuotientGroup.rightRel (rationalPGLSubgroup F n))) U ∧
      Topology.IsOpenEmbedding
        (U.domRestrict (Quotient.mk (QuotientGroup.rightRel (rationalPGLSubgroup F n)))) := by
  have : DiscreteTopology (rationalPGLSubgroup F n) := discreteTopology_rationalPGLSubgroup F n
  exact exists_open_nhds_isOpenEmbedding_rightCosetMk (rationalPGLSubgroup F n) g
end ProjectiveQuotientTopology

/-! ### 3. Quotient Haar Measure Uniqueness and Global Quotient Unfolding -/

section QuotientHaarAndUnfolding
private lemma countable_discrete_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (H : Subgroup G) [DiscreteTopology H] : Countable H :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

private lemma discreteMeasurableSpace_of_discrete {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) [DiscreteTopology H] :
    DiscreteMeasurableSpace H := ⟨fun s ↦ (isOpen_discrete s).measurableSet⟩

private local instance instCountableRelQuotient {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (H₀ H : Subgroup G) [DiscreteTopology H] :
    Countable (RightCosetQuotient (H₀.subgroupOf H)) :=
  have : Countable H := countable_discrete_subgroup H
  Quotient.mk_surjective.countable

private local instance instDiscreteMeasurableRelQuotient {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H₀ H : Subgroup G) [DiscreteTopology H] :
    DiscreteMeasurableSpace (RightCosetQuotient (H₀.subgroupOf H)) :=
  have : DiscreteMeasurableSpace H := discreteMeasurableSpace_of_discrete H
  ⟨fun _ ↦ measurableSet_quotient.mpr MeasurableSet.of_discrete⟩

private lemma discreteTopology_of_le {G : Type*} [Group G] [TopologicalSpace G]
    {H₀ H : Subgroup G} (hle : H₀ ≤ H) [DiscreteTopology H] : DiscreteTopology H₀ :=
  discreteTopology_iff_forall_isOpen.mpr fun S ↦
    (Subgroup.inclusion_injective hle).preimage_image S ▸
      (isOpen_discrete (Subgroup.inclusion hle '' S)).preimage
        (continuous_subtype_val.subtype_mk _)

private lemma continuous_rightMulCoset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (g₀ : G) : Continuous (rightMulCoset H g₀) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_quot_mk.comp (continuous_mul_const g₀))

private lemma measurable_rightCosetMk {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (H : Subgroup G)
    {mQ : MeasurableSpace (RightCosetQuotient H)} [@BorelSpace (RightCosetQuotient H) _ mQ] :
    @Measurable G (RightCosetQuotient H) _ mQ (Quotient.mk (QuotientGroup.rightRel H)) := by
  have hm : mQ = borel (RightCosetQuotient H) := @BorelSpace.measurable_eq _ _ mQ ‹_›
  subst hm
  exact measurable_generateFrom fun U hU ↦ (hU.preimage continuous_quot_mk).measurableSet

private lemma measurable_rightMulCoset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G)
    {mQ : MeasurableSpace (RightCosetQuotient H)} [@BorelSpace (RightCosetQuotient H) _ mQ]
    (g₀ : G) :
    @Measurable (RightCosetQuotient H) (RightCosetQuotient H) mQ mQ (rightMulCoset H g₀) := by
  have hm : mQ = borel (RightCosetQuotient H) := @BorelSpace.measurable_eq _ _ mQ ‹_›
  subst hm
  exact (continuous_rightMulCoset H g₀).borel_measurable
section SectionHelpers
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G]
private def rightCosetBorelSection (H : Subgroup G) [DiscreteTopology H] :
    RightCosetQuotient H → G :=
  Quotient.lift (fun x : G ↦ ((borelRightCosetCoord H x)⁻¹ : G) * x) fun x y hxy ↦ by
    have hy : y = ((⟨y * x⁻¹, QuotientGroup.rightRel_apply.mp hxy⟩ : H) : G) * x :=
      (inv_mul_cancel_right y x).symm
    rw [hy, borelRightCosetCoord_mul_left]
    simp [mul_assoc]

private lemma rightCosetBorelSection_mk (H : Subgroup G) [DiscreteTopology H] (x : G) :
    rightCosetBorelSection H (Quotient.mk _ x) = ((borelRightCosetCoord H x)⁻¹ : G) * x := rfl

private lemma mk_rightCosetBorelSection (H : Subgroup G) [DiscreteTopology H]
    (z : RightCosetQuotient H) :
    Quotient.mk (QuotientGroup.rightRel H) (rightCosetBorelSection H z) = z :=
  Quotient.inductionOn z fun x ↦ Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
    rw [rightCosetBorelSection_mk,
      show x * (((borelRightCosetCoord H x)⁻¹ : G) * x)⁻¹ = (borelRightCosetCoord H x : G) by group]
    exact (borelRightCosetCoord H x).2))

private lemma mk_mul_rightCosetBorelSection (H : Subgroup G) [DiscreteTopology H]
    (h : H) (z : RightCosetQuotient H) :
    Quotient.mk (QuotientGroup.rightRel H) ((h : G) * rightCosetBorelSection H z) = z :=
  (Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
    have h1 : rightCosetBorelSection H z * ((h : G) * rightCosetBorelSection H z)⁻¹ =
        ((h⁻¹ : H) : G) := by
      rw [Subgroup.coe_inv]
      group
    exact h1 ▸ (h⁻¹ : H).2))).trans (mk_rightCosetBorelSection H z)

private lemma coord_mul_rightCosetBorelSection (H : Subgroup G) [DiscreteTopology H] (x : G) :
    (borelRightCosetCoord H x : G) * rightCosetBorelSection H (Quotient.mk _ x) = x := by
  rw [rightCosetBorelSection_mk, ← mul_assoc, ← Subgroup.coe_inv, ← Subgroup.coe_mul,
    mul_inv_cancel, Subgroup.coe_one, one_mul]

private lemma borelRightCosetCoord_mul_rightCosetBorelSection (H : Subgroup G)
    [DiscreteTopology H] (h : H) (z : RightCosetQuotient H) :
    borelRightCosetCoord H ((h : G) * rightCosetBorelSection H z) = h :=
  Quotient.inductionOn z fun x ↦ by
    rw [rightCosetBorelSection_mk, borelRightCosetCoord_mul_left,
      (borelRightCosetCoord_eq_one_iff H).mpr (inv_borelRightCosetCoord_mul_mem H x), mul_one]

private def unfoldToFun {H₀ H : Subgroup G} [DiscreteTopology H]
    (p : RightCosetQuotient H × RightCosetQuotient (H₀.subgroupOf H)) : RightCosetQuotient H₀ :=
  Quotient.liftOn p.2
    (fun h : H ↦ Quotient.mk (QuotientGroup.rightRel H₀) ((h : G) * rightCosetBorelSection H p.1))
    fun h₁ h₂ hh ↦ Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
      have hprod : ((h₂ : G) * rightCosetBorelSection H p.1) *
          ((h₁ : G) * rightCosetBorelSection H p.1)⁻¹ = ((h₂ * h₁⁻¹ : H) : G) := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv]
        group
      exact hprod ▸ Subgroup.mem_subgroupOf.mp (QuotientGroup.rightRel_apply.mp hh)))

private def unfoldInvFun {H₀ H : Subgroup G} (hle : H₀ ≤ H) [DiscreteTopology H] :
    RightCosetQuotient H₀ → RightCosetQuotient H × RightCosetQuotient (H₀.subgroupOf H) :=
  Quotient.lift (fun g : G ↦ (Quotient.mk (QuotientGroup.rightRel H) g,
      Quotient.mk (QuotientGroup.rightRel (H₀.subgroupOf H)) (borelRightCosetCoord H g)))
    fun g₁ g₂ hgg ↦ by
      have hmem₀ : g₂ * g₁⁻¹ ∈ H₀ := QuotientGroup.rightRel_apply.mp hgg
      have hmemH : g₂ * g₁⁻¹ ∈ H := hle hmem₀
      refine Prod.ext (Quotient.sound (QuotientGroup.rightRel_apply.mpr hmemH)) ?_
      have hg₂ : g₂ = ((⟨g₂ * g₁⁻¹, hmemH⟩ : H) : G) * g₁ := (inv_mul_cancel_right g₂ g₁).symm
      rw [hg₂, borelRightCosetCoord_mul_left]
      refine (Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)).symm
      rw [show borelRightCosetCoord H g₁ *
        (⟨g₂ * g₁⁻¹, hmemH⟩ * borelRightCosetCoord H g₁)⁻¹ = ⟨g₂ * g₁⁻¹, hmemH⟩⁻¹ by group]
      exact inv_mem (Subgroup.mem_subgroupOf.mpr hmem₀)
end SectionHelpers
private lemma map_prod_count_skew {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [DiscreteMeasurableSpace Y] (μ : Measure X)
    {g : X → X} (hg : Measurable g) (hμ : μ.map g = μ) (β : X → (Y ≃ Y))
    (hT : Measurable (fun p : X × Y ↦ (g p.1, β p.1 p.2))) :
    (μ.prod Measure.count).map (fun p : X × Y ↦ (g p.1, β p.1 p.2)) = μ.prod Measure.count := by
  ext S hS
  rw [Measure.map_apply hT hS, Measure.prod_apply (hT hS)]
  have hslice (x : X) :
      Measure.count (Prod.mk x ⁻¹' ((fun p : X × Y ↦ (g p.1, β p.1 p.2)) ⁻¹' S)) =
        Measure.count (Prod.mk (g x) ⁻¹' S) := by
    let e : Y ≃ᵐ Y := ⟨β x, fun _ _ ↦ MeasurableSet.of_discrete,
      fun _ _ ↦ MeasurableSet.of_discrete⟩
    have hcnt : (Measure.count : Measure Y).map e = Measure.count := by
      refine le_antisymm (e.injective.map_count_le e.measurable) ?_
      have hid : (Measure.count : Measure Y) = (Measure.count.map e.symm).map e := by
        rw [Measure.map_map e.measurable e.symm.measurable]
        simp
      nth_rw 1 [hid]
      exact Measure.map_mono (e.symm.injective.map_count_le e.symm.measurable) e.measurable
    change Measure.count (e ⁻¹' (Prod.mk (g x) ⁻¹' S)) = _
    rw [← Measure.map_apply e.measurable MeasurableSet.of_discrete, hcnt]
  simp_rw [hslice]
  rw [← lintegral_map (measurable_measure_prodMk_left hS) hg, hμ, ← Measure.prod_apply hS]

private def botRightCosetHomeomorph (G : Type*) [Group G] [TopologicalSpace G] :
    G ≃ₜ RightCosetQuotient (⊥ : Subgroup G) where
  toFun := Quotient.mk (QuotientGroup.rightRel (⊥ : Subgroup G))
  invFun := Quotient.lift id fun _ _ hab ↦
    (mul_inv_eq_one.mp (Subgroup.mem_bot.mp (QuotientGroup.rightRel_apply.mp hab))).symm
  left_inv _ := rfl
  right_inv z := Quotient.inductionOn z fun _ ↦ rfl
  continuous_toFun := continuous_quot_mk
  continuous_invFun := isQuotientMap_quotient_mk'.continuous_iff.mpr continuous_id

/-- Coset series $\sum_{\gamma \in H_0 \backslash H} f(\gamma g)$ of $f : G \to M$. -/
@[expose] def quotientSubgroupSum {G M : Type*} [Group G] [TopologicalSpace M] [AddCommMonoid M]
    (H₀ H : Subgroup G) (f : G → M) (g : G) : M :=
  ∑' q : RightCosetQuotient (H₀.subgroupOf H),
    leftCosetEval (H₀.subgroupOf H) (fun h : H ↦ f ((h : G) * g)) q

/-- For any left-$H_0$-invariant $f$, `quotientSubgroupSum H₀ H f` is left-$H$-invariant. -/
theorem isLeftSubgroupInvariant_quotientSubgroupSum {G M : Type*} [Group G] [TopologicalSpace M]
    [AddCommMonoid M] {H₀ H : Subgroup G} {f : G → M} (hf : IsLeftSubgroupInvariant H₀ f) :
    IsLeftSubgroupInvariant H (quotientSubgroupSum H₀ H f) := fun h₁ hh₁ g ↦ by
  have hinv_slice (x : G) : IsLeftSubgroupInvariant (H₀.subgroupOf H)
      (fun h : H ↦ f ((h : G) * x)) := fun k hk h ↦ by
    change f (((k * h : H) : G) * x) = f ((h : G) * x)
    rw [Subgroup.coe_mul, mul_assoc]
    exact hf (k : G) (Subgroup.mem_subgroupOf.mp hk) ((h : G) * x)
  have hterm (q : RightCosetQuotient (H₀.subgroupOf H)) :
      leftCosetEval (H₀.subgroupOf H) (fun h : H ↦ f ((h : G) * (h₁ * g))) q =
        leftCosetEval (H₀.subgroupOf H) (fun h : H ↦ f ((h : G) * g))
          (rightMulCoset (H₀.subgroupOf H) ⟨h₁, hh₁⟩ q) :=
    Quotient.inductionOn q fun h ↦ by
      rw [rightMulCoset_mk, leftCosetEval_mk (hinv_slice (h₁ * g)), leftCosetEval_mk (hinv_slice g)]
      change f ((h : G) * (h₁ * g)) = f (((h * ⟨h₁, hh₁⟩ : H) : G) * g)
      rw [Subgroup.coe_mul, mul_assoc]
  unfold quotientSubgroupSum
  simp_rw [hterm]
  exact (rightMulCoset (H₀.subgroupOf H) ⟨h₁, hh₁⟩).tsum_eq _
section UnfoldAndUnique
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
private lemma measurable_rightCosetBorelSection (H : Subgroup G) [DiscreteTopology H]
    [MeasurableSpace (RightCosetQuotient H)] [BorelSpace (RightCosetQuotient H)] :
    Measurable (rightCosetBorelSection H) := fun t ht ↦ by
  have hm_eq : ‹MeasurableSpace (RightCosetQuotient H)› = Quotient.instMeasurableSpace :=
    BorelSpace.measurable_eq.trans (quotientMeasurableSpace_eq_borel H).symm
  rw [hm_eq, measurableSet_quotient]
  exact (((continuous_of_discreteTopology (f := fun h : H ↦ (h⁻¹ : G))).measurable.comp
    (measurable_borelRightCosetCoord H)).mul measurable_id) ht
section UnfoldOperators
variable {H₀ H : Subgroup G} (hle : H₀ ≤ H) [DiscreteTopology H]
  [MeasurableSpace (RightCosetQuotient H)] [BorelSpace (RightCosetQuotient H)]
  [MeasurableSpace (RightCosetQuotient H₀)] [BorelSpace (RightCosetQuotient H₀)]
private def unfoldDecompEquiv :
    RightCosetQuotient H × RightCosetQuotient (H₀.subgroupOf H) ≃ᵐ RightCosetQuotient H₀ where
  toFun := unfoldToFun
  invFun := unfoldInvFun hle
  left_inv := fun ⟨z, q⟩ ↦ Quotient.inductionOn q fun h ↦ by
    dsimp only [unfoldToFun, unfoldInvFun, Quotient.liftOn_mk, Quotient.lift_mk]
    rw [borelRightCosetCoord_mul_rightCosetBorelSection]
    exact Prod.ext (mk_mul_rightCosetBorelSection H h z) rfl
  right_inv := fun y ↦ Quotient.inductionOn y fun g ↦ by
    dsimp only [unfoldToFun, unfoldInvFun, Quotient.lift_mk, Quotient.liftOn_mk]
    exact congrArg (Quotient.mk _) (coord_mul_rightCosetBorelSection H g)
  measurable_toFun := fun S hS ↦ by
    change MeasurableSet ((unfoldToFun (H₀ := H₀) (H := H)) ⁻¹' S)
    have hunion : (unfoldToFun (H₀ := H₀) (H := H)) ⁻¹' S =
        ⋃ q : RightCosetQuotient (H₀.subgroupOf H),
          ({z : RightCosetQuotient H | unfoldToFun (z, q) ∈ S} ×ˢ {q}) :=
      Set.ext fun ⟨_, _⟩ ↦ by simp
    rw [hunion]
    refine MeasurableSet.iUnion fun q ↦ MeasurableSet.prod ?_ MeasurableSet.of_discrete
    exact Quotient.inductionOn q fun h ↦ ((measurable_rightCosetMk H₀).comp
      ((continuous_const_mul (h : G)).measurable.comp (measurable_rightCosetBorelSection H))) hS
  measurable_invFun := fun S hS ↦ by
    have : DiscreteTopology H₀ := discreteTopology_of_le hle
    have : DiscreteMeasurableSpace H := discreteMeasurableSpace_of_discrete H
    have hm_eq : ‹MeasurableSpace (RightCosetQuotient H₀)› = Quotient.instMeasurableSpace :=
      BorelSpace.measurable_eq.trans (quotientMeasurableSpace_eq_borel H₀).symm
    rw [hm_eq, measurableSet_quotient]
    exact ((measurable_rightCosetMk H).prodMk
      ((measurable_quotient_mk' (s := QuotientGroup.rightRel (H₀.subgroupOf H))).comp
        (measurable_borelRightCosetCoord H))) hS

/-- Canonical lifted Borel measure on $H_0 \backslash G$ induced by $\mu$ on $H \backslash G$. -/
def unfoldCosetMeasure (μ : Measure (RightCosetQuotient H)) : Measure (RightCosetQuotient H₀) :=
  (μ.prod Measure.count).map (unfoldDecompEquiv hle)

/-- `unfoldCosetMeasure hle μ` is $\sigma$-finite whenever $\mu$ is $\sigma$-finite. -/
theorem sigmaFinite_unfoldCosetMeasure (μ : Measure (RightCosetQuotient H)) [SigmaFinite μ] :
    SigmaFinite (unfoldCosetMeasure hle μ) := (unfoldDecompEquiv hle).sigmaFinite_map

/-- `unfoldCosetMeasure hle μ` is right-$G$-invariant when $\mu$ is right-$G$-invariant. -/
theorem isRightInvariant_unfoldCosetMeasure (μ : Measure (RightCosetQuotient H))
    (hinv : IsRightInvariantCosetMeasure H μ) :
    IsRightInvariantCosetMeasure H₀ (unfoldCosetMeasure hle μ) := fun g₀ ↦ by
  have : Countable H := countable_discrete_subgroup H
  have : DiscreteMeasurableSpace H := discreteMeasurableSpace_of_discrete H
  let Ψ := unfoldDecompEquiv hle
  let α (z : RightCosetQuotient H) : H := borelRightCosetCoord H (rightCosetBorelSection H z * g₀)
  have hα : Measurable α := (measurable_borelRightCosetCoord H).comp
    ((continuous_mul_const g₀).measurable.comp (measurable_rightCosetBorelSection H))
  let T (p : RightCosetQuotient H × RightCosetQuotient (H₀.subgroupOf H)) :=
    (rightMulCoset H g₀ p.1, rightMulCoset (H₀.subgroupOf H) (α p.1) p.2)
  have hT₂ : Measurable (fun p : RightCosetQuotient H × RightCosetQuotient (H₀.subgroupOf H) ↦
      rightMulCoset (H₀.subgroupOf H) (α p.1) p.2) := fun S _ ↦ by
    have hun : (fun p : RightCosetQuotient H × RightCosetQuotient (H₀.subgroupOf H) ↦
        rightMulCoset (H₀.subgroupOf H) (α p.1) p.2) ⁻¹' S =
        ⋃ h : H, (α ⁻¹' {h}) ×ˢ (rightMulCoset (H₀.subgroupOf H) h ⁻¹' S) :=
      Set.ext fun ⟨_, _⟩ ↦ by simp
    rw [hun]
    exact MeasurableSet.iUnion fun h ↦ (hα MeasurableSet.of_discrete).prod MeasurableSet.of_discrete
  have hT : Measurable T := ((measurable_rightMulCoset H g₀).comp measurable_fst).prodMk hT₂
  have hcomp : (rightMulCoset H₀ g₀ ∘ Ψ) = Ψ ∘ T := funext fun ⟨z, q⟩ ↦ Ψ.symm.injective (by
    dsimp only [Function.comp_apply]
    rw [Ψ.symm_apply_apply]
    refine Quotient.inductionOn q fun h ↦ ?_
    change unfoldInvFun hle (Quotient.mk _ (((h : G) * rightCosetBorelSection H z) * g₀)) =
      T (z, Quotient.mk _ h)
    rw [mul_assoc]
    dsimp only [unfoldInvFun, T, Quotient.lift_mk]
    rw [borelRightCosetCoord_mul_left, rightMulCoset_mk]
    refine Prod.ext ?_ rfl
    have hmk : Quotient.mk (QuotientGroup.rightRel H)
        ((h : G) * (rightCosetBorelSection H z * g₀)) =
        Quotient.mk (QuotientGroup.rightRel H) (rightCosetBorelSection H z * g₀) :=
      Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
        have h1 : (rightCosetBorelSection H z * g₀) *
            ((h : G) * (rightCosetBorelSection H z * g₀))⁻¹ = ((h⁻¹ : H) : G) := by
          rw [Subgroup.coe_inv]
          group
        exact h1 ▸ (h⁻¹ : H).2))
    rw [hmk, ← rightMulCoset_mk, mk_rightCosetBorelSection])
  unfold unfoldCosetMeasure
  rw [Measure.map_map (measurable_rightMulCoset H₀ g₀) Ψ.measurable, hcomp,
    ← Measure.map_map Ψ.measurable hT,
    map_prod_count_skew μ (measurable_rightMulCoset H g₀) (hinv g₀)
      (fun z ↦ rightMulCoset (H₀.subgroupOf H) (α z)) hT]

/-- `unfoldCosetMeasure hle μ` is open-positive whenever $\mu$ is open-positive. -/
theorem isOpenPosMeasure_unfoldCosetMeasure (μ : Measure (RightCosetQuotient H))
    [Measure.IsOpenPosMeasure μ] : (unfoldCosetMeasure hle μ).IsOpenPosMeasure := ⟨fun U hU hne ↦ by
  let Ψ := unfoldDecompEquiv hle
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨g₀, rfl⟩ := Quotient.exists_rep y₀
  let V : Set (RightCosetQuotient H) :=
    Quotient.mk (QuotientGroup.rightRel H) '' (Quotient.mk (QuotientGroup.rightRel H₀) ⁻¹' U)
  have hV_open : IsOpen V := isOpenMap_rightCosetMk H _ (hU.preimage continuous_quot_mk)
  have hV_pos : 0 < μ V := hV_open.measure_pos μ ⟨Quotient.mk _ g₀, ⟨g₀, hy₀, rfl⟩⟩
  have hle_slice : V.indicator 1 ≤ fun z ↦ Measure.count (Prod.mk z ⁻¹' (Ψ ⁻¹' U)) := fun z ↦ by
    by_cases hz : z ∈ V
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      obtain ⟨g, hgU, rfl⟩ := hz
      let qg : RightCosetQuotient (H₀.subgroupOf H) := Quotient.mk _ (borelRightCosetCoord H g)
      have hmem : qg ∈ Prod.mk (Quotient.mk (QuotientGroup.rightRel H) g) ⁻¹' (Ψ ⁻¹' U) := by
        change unfoldToFun (Quotient.mk _ g, qg) ∈ U
        dsimp only [unfoldToFun, qg, Quotient.liftOn_mk]
        rwa [coord_mul_rightCosetBorelSection]
      exact (Measure.count_singleton qg).symm ▸ measure_mono (Set.singleton_subset_iff.mpr hmem)
    · simp [Set.indicator_of_notMem hz]
  have hge : μ V ≤ unfoldCosetMeasure hle μ U := by
    unfold unfoldCosetMeasure
    rw [Measure.map_apply Ψ.measurable hU.measurableSet,
      Measure.prod_apply (hU.measurableSet.preimage Ψ.measurable),
      ← lintegral_indicator_one hV_open.measurableSet]
    exact lintegral_mono hle_slice
  exact (hV_pos.trans_le hge).ne'⟩

private lemma quotientSubgroupSum_eval_eq_tsum_unfold {M : Type*} [TopologicalSpace M]
    [AddCommMonoid M] {f : G → M} (hf : IsLeftSubgroupInvariant H₀ f) (z : RightCosetQuotient H) :
    leftCosetEval H (quotientSubgroupSum H₀ H f) z =
      ∑' q : RightCosetQuotient (H₀.subgroupOf H),
        leftCosetEval H₀ f (unfoldDecompEquiv hle (z, q)) := by
  rw [← mk_rightCosetBorelSection H z,
    leftCosetEval_mk (isLeftSubgroupInvariant_quotientSubgroupSum hf),
    mk_rightCosetBorelSection H z]
  unfold quotientSubgroupSum
  refine tsum_congr fun q ↦ Quotient.inductionOn q fun h ↦ ?_
  have hinv_slice : IsLeftSubgroupInvariant (H₀.subgroupOf H)
      (fun k : H ↦ f ((k : G) * rightCosetBorelSection H z)) := fun k hk m ↦ by
    change f (((k * m : H) : G) * rightCosetBorelSection H z) = _
    rw [Subgroup.coe_mul, mul_assoc]
    exact hf (k : G) (Subgroup.mem_subgroupOf.mp hk) _
  exact (leftCosetEval_mk hinv_slice h).trans
    (leftCosetEval_mk hf ((h : G) * rightCosetBorelSection H z)).symm

/-- **Global Quotient Unfolding Theorem (`ENNReal`)**. -/
theorem lintegral_quotientSubgroupSum (μ : Measure (RightCosetQuotient H))
    {f : G → ℝ≥0∞} (hf_meas : Measurable f) (hf_inv : IsLeftSubgroupInvariant H₀ f) :
    ∫⁻ z, leftCosetEval H (quotientSubgroupSum H₀ H f) z ∂μ =
      ∫⁻ y, leftCosetEval H₀ f y ∂(unfoldCosetMeasure hle μ) := by
  have : DiscreteTopology H₀ := discreteTopology_of_le hle
  have hm₀_eq : ‹MeasurableSpace (RightCosetQuotient H₀)› = Quotient.instMeasurableSpace :=
    BorelSpace.measurable_eq.trans (quotientMeasurableSpace_eq_borel H₀).symm
  have hφ_meas : Measurable (leftCosetEval H₀ f) := fun S hS ↦ by
    rw [hm₀_eq, measurableSet_quotient, ← Set.preimage_comp,
      (funext (leftCosetEval_mk hf_inv) :
        leftCosetEval H₀ f ∘ Quotient.mk (QuotientGroup.rightRel H₀) = f)]
    exact hf_meas hS
  let Ψ := unfoldDecompEquiv hle
  unfold unfoldCosetMeasure
  rw [lintegral_map hφ_meas Ψ.measurable,
    lintegral_prod (fun p ↦ leftCosetEval H₀ f (Ψ p)) (hφ_meas.comp Ψ.measurable).aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  rw [lintegral_count]
  exact quotientSubgroupSum_eval_eq_tsum_unfold hle hf_inv z

private lemma integral_count_unfold_eq {f : G → ℂ} (hf_inv : IsLeftSubgroupInvariant H₀ f)
    (z : RightCosetQuotient H) :
    leftCosetEval H (quotientSubgroupSum H₀ H f) z =
      ∫ q, leftCosetEval H₀ f (unfoldDecompEquiv hle (z, q)) ∂Measure.count := by
  rw [quotientSubgroupSum_eval_eq_tsum_unfold hle hf_inv z,
    ← Measure.sum_smul_dirac (Measure.count : Measure (RightCosetQuotient (H₀.subgroupOf H))),
    integral_sum_dirac (f := fun q ↦ leftCosetEval H₀ f (unfoldDecompEquiv hle (z, q)))
      (fun _ ↦ by simp)]
  simp

/-- **Integrability of Folded Coset Series (`ℂ`)**. -/
theorem integrable_quotientSubgroupSum_complex (μ : Measure (RightCosetQuotient H))
    {f : G → ℂ} (hf_inv : IsLeftSubgroupInvariant H₀ f)
    (hf_int : Integrable (leftCosetEval H₀ f) (unfoldCosetMeasure hle μ)) :
    Integrable (leftCosetEval H (quotientSubgroupSum H₀ H f)) μ := by
  let Ψ := unfoldDecompEquiv hle
  have hmp : MeasurePreserving Ψ (μ.prod Measure.count) (unfoldCosetMeasure hle μ) :=
    ⟨Ψ.measurable, rfl⟩
  rw [funext (integral_count_unfold_eq hle hf_inv)]
  exact ((hmp.integrable_comp_emb Ψ.measurableEmbedding).mpr hf_int).integral_prod_left

/-- **Global Quotient Unfolding Theorem (`ℂ`)**. -/
theorem integral_quotientSubgroupSum_complex (μ : Measure (RightCosetQuotient H)) [SigmaFinite μ]
    {f : G → ℂ} (hf_inv : IsLeftSubgroupInvariant H₀ f)
    (hf_int : Integrable (leftCosetEval H₀ f) (unfoldCosetMeasure hle μ)) :
    ∫ z, leftCosetEval H (quotientSubgroupSum H₀ H f) z ∂μ =
      ∫ y, leftCosetEval H₀ f y ∂(unfoldCosetMeasure hle μ) := by
  let Ψ := unfoldDecompEquiv hle
  have hmp : MeasurePreserving Ψ (μ.prod Measure.count) (unfoldCosetMeasure hle μ) :=
    ⟨Ψ.measurable, rfl⟩
  rw [← hmp.integral_comp Ψ.measurableEmbedding (leftCosetEval H₀ f),
    integral_prod (fun p ↦ leftCosetEval H₀ f (Ψ p))
      ((hmp.integrable_comp_emb Ψ.measurableEmbedding).mpr hf_int)]
  exact integral_congr_ae (Eventually.of_forall (integral_count_unfold_eq hle hf_inv))
end UnfoldOperators
/-- **Measure Uniqueness on Discrete Right-Coset Quotients**. -/
theorem exists_pos_smul_eq_of_discrete (H : Subgroup G) [DiscreteTopology H]
    [MeasurableSpace (RightCosetQuotient H)] [BorelSpace (RightCosetQuotient H)]
    (μ₁ μ₂ : Measure (RightCosetQuotient H))
    [Measure.IsOpenPosMeasure μ₁] [IsFiniteMeasure μ₁] (hinv₁ : IsRightInvariantCosetMeasure H μ₁)
    [Measure.IsOpenPosMeasure μ₂] [IsFiniteMeasure μ₂] (hinv₂ : IsRightInvariantCosetMeasure H μ₂) :
    ∃ c : NNReal, 0 < (c : ℝ) ∧ μ₂ = c • μ₁ := by
  have : BorelSpace (RightCosetQuotient (⊥ : Subgroup G)) :=
    ⟨quotientMeasurableSpace_eq_borel (⊥ : Subgroup G)⟩
  let e₀ := (botRightCosetHomeomorph G).toMeasurableEquiv
  let Φ := (unfoldDecompEquiv (bot_le : (⊥ : Subgroup G) ≤ H)).trans e₀.symm
  let q₁ : RightCosetQuotient ((⊥ : Subgroup G).subgroupOf H) := Quotient.mk _ 1
  obtain ⟨K₀⟩ := PositiveCompacts.nonempty' (α := G)
  let η : Measure G := (Measure.haarMeasure K₀).inv
  have hmap_eq (μ : Measure (RightCosetQuotient H)) :
      (unfoldCosetMeasure (bot_le : (⊥ : Subgroup G) ≤ H) μ).map e₀.symm =
        (μ.prod Measure.count).map Φ :=
    Measure.map_map e₀.symm.measurable (unfoldDecompEquiv bot_le).measurable
  have hrecover (μ : Measure (RightCosetQuotient H)) {A : Set (RightCosetQuotient H)}
      (hA : MeasurableSet A) :
      ((μ.prod Measure.count).map Φ) (Φ.symm ⁻¹' (A ×ˢ {q₁})) = μ A := by
    rw [Measure.map_apply Φ.measurable ((hA.prod MeasurableSet.of_discrete).preimage
      Φ.symm.measurable)]
    have hpre : Φ ⁻¹' (Φ.symm ⁻¹' (A ×ˢ {q₁})) = A ×ˢ {q₁} := Set.ext fun p ↦ by simp
    rw [hpre, Measure.prod_prod, Measure.count_singleton, mul_one]
  let F : Set G := Φ.symm ⁻¹' (Set.univ ×ˢ {q₁})
  have hlift (μ : Measure (RightCosetQuotient H)) [Measure.IsOpenPosMeasure μ] [IsFiniteMeasure μ]
      (hinv : IsRightInvariantCosetMeasure H μ) :
      let ν := (μ.prod Measure.count).map Φ
      ν = (ν.inv K₀) • η ∧ ν.inv K₀ ≠ 0 ∧ ν.inv K₀ ≠ ∞ ∧ η F ≠ 0 := by
    let ν := (μ.prod Measure.count).map Φ
    have : SigmaFinite ν := Φ.sigmaFinite_map
    have : ν.IsMulRightInvariant := ⟨fun g₀ ↦ by
      have hinter : (· * g₀) ∘ e₀.symm = e₀.symm ∘ rightMulCoset ⊥ g₀ :=
        funext fun y ↦ Quotient.inductionOn y fun _ ↦ rfl
      change Measure.map (· * g₀) ((μ.prod Measure.count).map Φ) = (μ.prod Measure.count).map Φ
      rw [← hmap_eq μ, Measure.map_map (measurable_mul_const g₀) e₀.symm.measurable, hinter,
        ← Measure.map_map e₀.symm.measurable (measurable_rightMulCoset ⊥ g₀),
        isRightInvariant_unfoldCosetMeasure bot_le μ hinv g₀]⟩
    have hν_eq : ν = (ν.inv K₀) • η := (Measure.inv_inv ν).symm.trans
      ((congrArg Measure.inv (Measure.haarMeasure_unique ν.inv K₀)).trans
        (Measure.map_smul (ν.inv K₀) continuous_inv.measurable.aemeasurable))
    have hpos : 0 < ν F := (hrecover μ MeasurableSet.univ).symm ▸
      isOpen_univ.measure_pos μ ⟨Quotient.mk _ 1, Set.mem_univ _⟩
    have hlt : ν F < ∞ := (hrecover μ MeasurableSet.univ).symm ▸ measure_lt_top μ Set.univ
    have hη_ne : η F ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ≥0∞) (by
      rw [hν_eq, smul_apply, smul_eq_mul, h0, mul_zero] at hpos
      exact hpos)
    have hc_ne : ν.inv K₀ ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ≥0∞) (by
      rw [hν_eq, smul_apply, smul_eq_mul, h0, zero_mul] at hpos
      exact hpos)
    have hc_top : ν.inv K₀ ≠ ∞ := fun htop ↦ lt_irrefl ∞ (by
      rw [hν_eq, smul_apply, smul_eq_mul, htop, ENNReal.top_mul hη_ne] at hlt
      exact hlt)
    exact ⟨hν_eq, hc_ne, hc_top, hη_ne⟩
  let ν₁ := (μ₁.prod Measure.count).map Φ
  let ν₂ := (μ₂.prod Measure.count).map Φ
  obtain ⟨hν₁_eq, hc₁_ne, hc₁_top, _⟩ := hlift μ₁ hinv₁
  obtain ⟨hν₂_eq, hc₂_ne, hc₂_top, _⟩ := hlift μ₂ hinv₂
  let c : NNReal := (ν₂.inv K₀ / ν₁.inv K₀).toNNReal
  have hdiv_ne : ν₂.inv K₀ / ν₁.inv K₀ ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hc₂_ne, hc₁_top⟩
  have hdiv_top : ν₂.inv K₀ / ν₁.inv K₀ ≠ ∞ := ENNReal.div_ne_top hc₂_top hc₁_ne
  have hc_pos : 0 < (c : ℝ) := by exact_mod_cast ENNReal.toNNReal_pos hdiv_ne hdiv_top
  have hν_rel : ν₂ = c • ν₁ := by
    dsimp only [ν₁, ν₂]
    rw [hν₂_eq, hν₁_eq, ENNReal.smul_def, smul_smul, ENNReal.coe_toNNReal hdiv_top,
      ENNReal.div_mul_cancel hc₁_ne hc₁_top]
  refine ⟨c, hc_pos, Measure.ext fun A hA ↦ ?_⟩
  simpa only [smul_apply, ν₁, ν₂, hrecover _ hA] using
    congrArg (fun ν : Measure G ↦ ν (Φ.symm ⁻¹' (A ×ˢ {q₁}))) hν_rel
end UnfoldAndUnique
/-- **Projective Automorphic Quotient Measure Uniqueness** for any $n \ge 1$. -/
theorem exists_pos_smul_eq_projectiveQuotient {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (hn : 1 ≤ n) [MeasurableSpace (RightCosetQuotient (projectiveQuotientSubgroup F n))]
    [BorelSpace (RightCosetQuotient (projectiveQuotientSubgroup F n))]
    (μ₁ μ₂ : Measure (RightCosetQuotient (projectiveQuotientSubgroup F n)))
    [Measure.IsOpenPosMeasure μ₁] [IsFiniteMeasure μ₁]
    (hinv₁ : IsRightInvariantCosetMeasure (projectiveQuotientSubgroup F n) μ₁)
    [Measure.IsOpenPosMeasure μ₂] [IsFiniteMeasure μ₂]
    (hinv₂ : IsRightInvariantCosetMeasure (projectiveQuotientSubgroup F n) μ₂) :
    ∃ c : NNReal, 0 < (c : ℝ) ∧ μ₂ = c • μ₁ := by
  have : LocallyCompactSpace (AdeleRing (𝓞 F) F) := locallyCompactSpace_adeleRing F
  have : DiscreteTopology (rationalPGLSubgroup F n) := discreteTopology_rationalPGLSubgroup F n
  let _ : MeasurableSpace PGL(n, AdeleRing (𝓞 F) F) := borel _
  have : BorelSpace PGL(n, AdeleRing (𝓞 F) F) := ⟨rfl⟩
  let _ : MeasurableSpace (RightCosetQuotient (rationalPGLSubgroup F n)) := borel _
  have : BorelSpace (RightCosetQuotient (rationalPGLSubgroup F n)) := ⟨rfl⟩
  let e := projectiveQuotientHomeomorph F hn
  have he_meas : Measurable e := e.continuous.measurable
  have he_symm_meas : Measurable e.symm := e.symm.continuous.measurable
  let μ₁' : Measure (RightCosetQuotient (rationalPGLSubgroup F n)) := μ₁.map e
  let μ₂' : Measure (RightCosetQuotient (rationalPGLSubgroup F n)) := μ₂.map e
  have : Measure.IsOpenPosMeasure μ₁' := e.continuous.isOpenPosMeasure_map e.surjective
  have : Measure.IsOpenPosMeasure μ₂' := e.continuous.isOpenPosMeasure_map e.surjective
  have : IsFiniteMeasure μ₁' := Measure.isFiniteMeasure_map μ₁ e
  have : IsFiniteMeasure μ₂' := Measure.isFiniteMeasure_map μ₂ e
  have hinv_push (μ : Measure (RightCosetQuotient (projectiveQuotientSubgroup F n)))
      (hμ : IsRightInvariantCosetMeasure (projectiveQuotientSubgroup F n) μ) :
      IsRightInvariantCosetMeasure (rationalPGLSubgroup F n) (μ.map e) := fun q ↦ by
    obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective q
    have hinter : rightMulCoset (rationalPGLSubgroup F n) (Matrix.ProjGenLinGroup.mk g) ∘ e =
        e ∘ rightMulCoset (projectiveQuotientSubgroup F n) g :=
      funext fun z ↦ (projectiveQuotientHomeomorph_rightMulCoset F hn g z).symm
    rw [Measure.map_map (measurable_rightMulCoset (rationalPGLSubgroup F n) _) he_meas, hinter,
      ← Measure.map_map he_meas (measurable_rightMulCoset (projectiveQuotientSubgroup F n) g), hμ g]
  obtain ⟨c, hc_pos, heq'⟩ := exists_pos_smul_eq_of_discrete
    (rationalPGLSubgroup F n) μ₁' μ₂' (hinv_push μ₁ hinv₁) (hinv_push μ₂ hinv₂)
  have hpull := congrArg (Measure.map e.symm) heq'
  rw [Measure.map_map he_symm_meas he_meas, Measure.map_smul c he_symm_meas.aemeasurable,
    Measure.map_map he_symm_meas he_meas,
    (funext e.left_inv : e.symm ∘ e = id), Measure.map_id, Measure.map_id] at hpull
  exact ⟨c, hc_pos, hpull⟩
end QuotientHaarAndUnfolding

/-! ### 4. Spherical Coset Cardinality and Unitary Polynomial Satake Bounds -/

section UnitarySatakeBounds
/-- `localHyperspecialSubgroup F n v` equals `Dynamics.glIntSubgroup` on $F_v$. -/
theorem localHyperspecialSubgroup_eq_glIntSubgroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    localHyperspecialSubgroup F n v = Dynamics.glIntSubgroup (v.adicCompletion F) n := by
  ext g
  rw [localHyperspecialSubgroup_def, MonoidHom.mem_range]
  constructor
  · rintro ⟨k_int, rfl⟩
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring]
      exact (k_int.val i j).2
    · rw [← map_inv, v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring]
      exact ((k_int⁻¹ : GL (Fin n) (v.adicCompletionIntegers F)).val i j).2
  · rintro ⟨hg, hginv⟩
    have hmem {M : Matrix (Fin n) (Fin n) (v.adicCompletion F)}
        (hM : ∀ i j, M i j ∈ 𝒪[v.adicCompletion F]) (i j : Fin n) :
        M i j ∈ v.adicCompletionIntegers F := by
      have h := hM i j
      rwa [v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring] at h
    let M_int := Matrix.of fun i j ↦ (⟨g.val i j, hmem hg i j⟩ : v.adicCompletionIntegers F)
    let N_int := Matrix.of fun i j ↦ (⟨(g⁻¹ : GL (Fin n) (v.adicCompletion F)).val i j,
      hmem hginv i j⟩ : v.adicCompletionIntegers F)
    have hmul_sub (A B : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F))
        (hAB : A.map (v.adicCompletionIntegers F).subtype *
          B.map (v.adicCompletionIntegers F).subtype = 1) : A * B = 1 :=
      Matrix.ext fun i j ↦ Subtype.ext (by
        have hij := congrArg (fun M ↦ M i j) hAB
        rw [Matrix.mul_apply, Matrix.one_apply] at hij ⊢
        change (v.adicCompletionIntegers F).subtype _ = (v.adicCompletionIntegers F).subtype _
        simpa only [Matrix.map_apply, map_sum, map_mul,
          apply_ite (v.adicCompletionIntegers F).subtype, map_one, map_zero] using hij)
    exact ⟨⟨M_int, N_int, hmul_sub M_int N_int (Units.mul_inv g),
      hmul_sub N_int M_int (Units.inv_mul g)⟩, Units.ext (Matrix.ext fun _ _ ↦ rfl)⟩

/-- `localHyperspecialSubgroup F n v` is an open subgroup of $\mathrm{GL}_n(F_v)$. -/
theorem isOpen_localHyperspecialSubgroup (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) :
    IsOpen (localHyperspecialSubgroup F n v : Set (GL (Fin n) (v.adicCompletion F))) :=
  (localHyperspecialSubgroup_eq_glIntSubgroup F n v).symm ▸
    Dynamics.isOpen_glIntSubgroup (v.adicCompletion F) n

/-- `localHyperspecialSubgroup F n v` is a compact subgroup of $\mathrm{GL}_n(F_v)$. -/
theorem isCompact_localHyperspecialSubgroup (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) :
    IsCompact (localHyperspecialSubgroup F n v : Set (GL (Fin n) (v.adicCompletion F))) := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := finite_quotient_heightOne v
  have : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    v.isNonarchimedeanLocalField_adicCompletion
  exact (localHyperspecialSubgroup_eq_glIntSubgroup F n v).symm ▸
    Dynamics.isCompact_glIntSubgroup (v.adicCompletion F) n
variable {F : Type*} [Field F] [NumberField F]
private lemma mem_localHyperspecialSubgroup_iff_glInt {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (g : GL (Fin n) (v.adicCompletion F)) :
    g ∈ localHyperspecialSubgroup F n v ↔ g ∈ Dynamics.glIntSubgroup (v.adicCompletion F) n :=
  SetLike.ext_iff.mp (localHyperspecialSubgroup_eq_glIntSubgroup F n v) g

private def cosetResidueEntry (n : ℕ) {v : HeightOneSpectrum (𝓞 F)} (ϖ : (v.adicCompletion F)ˣ)
    (r : ℕ) (q : localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r)
    (p : Fin n × Fin n) : 𝓀[v.adicCompletion F] :=
  IsLocalRing.residue 𝒪[v.adicCompletion F]
    ⟨((Quotient.out q).1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) p.1 p.2,
      ((mem_localHyperspecialSubgroup_iff_glInt (Quotient.out q).1).mp
        (Quotient.out q).2).1 p.1 p.2⟩

private lemma coe_inv_diagonalGL {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → Rˣ) :
    ((diagonalGL d)⁻¹ : GL (Fin n) R).val =
      Matrix.diagonal (fun m : Fin n ↦ (((d m)⁻¹ : Rˣ) : R)) := by
  have heq : (diagonalGL d)⁻¹ = diagonalGL (fun m ↦ (d m)⁻¹) :=
    inv_eq_of_mul_eq_one_right (Units.ext (by
      rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal,
        Units.val_one]
      simp))
  rw [heq, coe_diagonalGL]

private lemma conj_fundamentalCoweight_mem_of_residue_eq {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) (r : ℕ)
    {a b : localHyperspecialSubgroup F n v}
    (hres : ∀ i j : Fin n,
      Valued.v ((b.1.val i j - a.1.val i j : v.adicCompletion F)) ≤ WithZero.exp (-1)) :
    (fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * (a.1⁻¹ * b.1) *
      fundamentalCoweightDiag (n := n) ϖ r ∈ localHyperspecialSubgroup F n v := by
  have hϖ_val : Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1) :=
    v.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
  have hϖ_inv_val : Valued.v ((ϖ⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      WithZero.exp 1 := by
    have hmul : Valued.v (ϖ : v.adicCompletion F) *
        Valued.v ((ϖ⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hϖ_val] at hmul
    have hexp : (WithZero.exp (-1) : ℤᵐ⁰) * WithZero.exp 1 = 1 := by
      rw [← WithZero.exp_add]
      simp
    exact mul_left_cancel₀ WithZero.exp_ne_zero (hmul.trans hexp.symm)
  have hmem_int_iff (x : v.adicCompletion F) : x ∈ 𝒪[v.adicCompletion F] ↔ Valued.v x ≤ 1 :=
    (Valuation.mem_integer_iff _ x).trans
      ((Valuation.vle_one_iff (ValuativeRel.valuation (v.adicCompletion F))).symm.trans
        (Valuation.vle_one_iff (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)))
  have hconj_int (u w : GL (Fin n) (v.adicCompletion F))
      (hu : u ∈ Dynamics.glIntSubgroup (v.adicCompletion F) n)
      (hw : w ∈ Dynamics.glIntSubgroup (v.adicCompletion F) n)
      (hdiff : ∀ i j, Valued.v (w.val i j - u.val i j) ≤ WithZero.exp (-1)) (i j : Fin n) :
      (((fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * (u⁻¹ * w) *
        fundamentalCoweightDiag (n := n) ϖ r).val i j) ∈ 𝒪[v.adicCompletion F] := by
    rw [hmem_int_iff]
    let d : Fin n → (v.adicCompletion F)ˣ := fun m ↦ if m.1 < r then ϖ else 1
    have hfd : fundamentalCoweightDiag (n := n) ϖ r = diagonalGL d :=
      Units.ext (by rw [coe_fundamentalCoweightDiag, coe_diagonalGL])
    rw [hfd, Units.val_mul, Units.val_mul, coe_inv_diagonalGL, coe_diagonalGL,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : i = j
    · subst hij
      have h1 : (((d i)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
          (d i : v.adicCompletion F) = 1 := by exact_mod_cast Units.inv_mul (d i)
      rw [show (((d i)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
          (u⁻¹ * w).val i i * (d i : v.adicCompletion F) = (u⁻¹ * w).val i i by
        linear_combination (u⁻¹ * w).val i i * h1, ← hmem_int_iff]
      exact (mul_mem (inv_mem hu) hw).1 i i
    · have h0 : ∑ m : Fin n, (u⁻¹ : GL (Fin n) (v.adicCompletion F)).val i m * u.val m j = 0 := by
        have h := congrArg (fun M ↦ M i j) (Units.inv_mul u)
        rwa [Matrix.mul_apply, Matrix.one_apply_ne hij] at h
      have hoff : (u⁻¹ * w).val i j = ∑ m : Fin n, (u⁻¹ : GL (Fin n) (v.adicCompletion F)).val i m *
          (w.val m j - u.val m j) := by
        rw [Units.val_mul, Matrix.mul_apply, ← sub_zero (∑ m, _), ← h0, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      have hval_off : Valued.v ((u⁻¹ * w).val i j) ≤ WithZero.exp (-1) := by
        rw [hoff]
        refine Valued.v.map_sum_le fun m _ ↦ ?_
        rw [map_mul]
        exact (mul_le_mul' ((hmem_int_iff _).mp (hu.2 i m)) (hdiff m j)).trans (one_mul _).le
      have hd_inv : Valued.v (((d i)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ≤
          WithZero.exp 1 := by
        dsimp only [d]
        split_ifs
        · exact hϖ_inv_val.le
        · rw [inv_one, Units.val_one, map_one, ← WithZero.exp_zero]
          exact WithZero.exp_le_exp.mpr (by omega)
      have hd_j : Valued.v (d j : v.adicCompletion F) ≤ 1 := by
        dsimp only [d]
        split_ifs
        · rw [hϖ_val, ← WithZero.exp_zero]
          exact WithZero.exp_le_exp.mpr (by omega)
        · rw [Units.val_one, map_one]
      rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' hd_inv hval_off) hd_j).trans ?_
      rw [mul_one, ← WithZero.exp_add]
      simp
  have ha_int := (mem_localHyperspecialSubgroup_iff_glInt a.1).mp a.2
  have hb_int := (mem_localHyperspecialSubgroup_iff_glInt b.1).mp b.2
  rw [mem_localHyperspecialSubgroup_iff_glInt]
  refine ⟨hconj_int a.1 b.1 ha_int hb_int hres, fun i j ↦ ?_⟩
  rw [show (((fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * (a.1⁻¹ * b.1) *
      fundamentalCoweightDiag (n := n) ϖ r)⁻¹) =
      (fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * (b.1⁻¹ * a.1) *
        fundamentalCoweightDiag (n := n) ϖ r by group]
  refine hconj_int b.1 a.1 hb_int ha_int (fun m l ↦ ?_) i j
  rw [show a.1.val m l - b.1.val m l = -(b.1.val m l - a.1.val m l) by ring, Valuation.map_neg]
  exact hres m l

private lemma cosetResidueEntry_injective (n : ℕ) {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) (r : ℕ) :
    Function.Injective (cosetResidueEntry n ϖ r) := fun q₁ q₂ heq ↦ by
  have hres (i j : Fin n) : Valued.v (((Quotient.out q₂).1.val i j - (Quotient.out q₁).1.val i j :
      v.adicCompletion F)) ≤ WithZero.exp (-1) := by
    let x₂ : 𝒪[v.adicCompletion F] := ⟨(Quotient.out q₂).1.val i j,
      ((mem_localHyperspecialSubgroup_iff_glInt _).mp (Quotient.out q₂).2).1 i j⟩
    let x₁ : 𝒪[v.adicCompletion F] := ⟨(Quotient.out q₁).1.val i j,
      ((mem_localHyperspecialSubgroup_iff_glInt _).mp (Quotient.out q₁).2).1 i j⟩
    have hsub : x₂ - x₁ ∈ IsLocalRing.maximalIdeal 𝒪[v.adicCompletion F] ^ 1 := by
      rw [pow_one, ← IsLocalRing.residue_eq_zero_iff, map_sub]
      exact sub_eq_zero.mpr (congrFun heq (i, j)).symm
    exact (v.mem_maximalIdeal_integer_pow_iff (n := 1)).mp hsub
  have hmk : QuotientGroup.mk (s := sphericalDoubleCosetStab F n v ϖ r) (Quotient.out q₁) =
      QuotientGroup.mk (s := sphericalDoubleCosetStab F n v ϖ r) (Quotient.out q₂) :=
    QuotientGroup.eq.mpr ((mem_sphericalDoubleCosetStab_iff ϖ r _).mpr
      (conj_fundamentalCoweight_mem_of_residue_eq hϖ r hres))
  exact (Quotient.out_eq q₁).symm.trans (hmk.trans (Quotient.out_eq q₂))

/-- Every spherical double-coset quotient $K_v / H_r(\varpi_v)$ is finite. -/
theorem finite_quotient_sphericalDoubleCosetStab {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) (r : ℕ) :
    Finite (localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r) := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := finite_quotient_heightOne v
  have : Finite 𝓀[v.adicCompletion F] :=
    Finite.of_equiv (𝓞 F ⧸ v.asIdeal) (v.residueFieldEquivAdicCompletion (K := F)).toEquiv
  exact Finite.of_injective (cosetResidueEntry n ϖ r) (cosetResidueEntry_injective n hϖ r)

/-- Explicit residue-matrix bound $|K_v / H_r(\varpi_v)| \le (\mathrm{absNorm}\,v)^{n^2}$. -/
theorem card_quotient_sphericalDoubleCosetStab_le {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) (r : ℕ) :
    Nat.card (localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r) ≤
      (Ideal.absNorm v.asIdeal) ^ (n ^ 2) := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := finite_quotient_heightOne v
  have : Finite 𝓀[v.adicCompletion F] :=
    Finite.of_equiv (𝓞 F ⧸ v.asIdeal) (v.residueFieldEquivAdicCompletion (K := F)).toEquiv
  have hle := Nat.card_le_card_of_injective (cosetResidueEntry n ϖ r)
    (cosetResidueEntry_injective n hϖ r)
  rwa [Nat.card_fun, Nat.card_prod, Nat.card_fin,
    v.natCard_residueField_adicCompletion_eq_absNorm, ← sq] at hle

private lemma fundamentalCoweightDiag_self {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) :
    fundamentalCoweightDiag (n := n) ϖ n = diagonalGL (Function.const (Fin n) ϖ) :=
  Units.ext (Matrix.ext fun i j ↦ by
    rw [coe_fundamentalCoweightDiag, coe_diagonalGL]
    simp)

private lemma sphericalDoubleCosetStab_self_eq_top (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    (ϖ : (v.adicCompletion F)ˣ) : sphericalDoubleCosetStab F n v ϖ n = ⊤ :=
  eq_top_iff.mpr fun u _ ↦ (mem_sphericalDoubleCosetStab_iff ϖ n u).mpr (by
    rw [fundamentalCoweightDiag_self]
    have hcent : u.1 * diagonalGL (Function.const (Fin n) ϖ) =
        diagonalGL (Function.const (Fin n) ϖ) * u.1 := Units.ext (Matrix.ext fun i j ↦ by
      simp only [Units.val_mul, coe_diagonalGL, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Function.const_apply]
      exact mul_comm _ _)
    rw [mul_assoc, hcent, inv_mul_cancel_left]
    exact u.2)

/-- **Top-Coweight Uniformizer Eigenvalue** for $n \ge 1$. -/
theorem top_coweight_eigenvalue {n : ℕ} (hn : 1 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    {v : HeightOneSpectrum (𝓞 F)} {α : Fin n → ℂˣ} (hα : HasUnramifiedSatakeParameter π v α) :
    ∃ x₀ : H, (∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x₀ = x₀) ∧
      x₀ ≠ 0 ∧ ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
        π (glOfAdicCompletion F n v (diagonalGL (Function.const (Fin n) ϖ))) x₀ =
          (∏ j : Fin n, (α j : ℂ)) • x₀ := by
  obtain ⟨x₀, hinv, hx₀, heig⟩ := (hasUnramifiedSatakeParameter_iff π v α).mp hα
  refine ⟨x₀, hinv, hx₀, fun ϖ hϖ ↦ ?_⟩
  let k_top : Fin n := ⟨n - 1, by omega⟩
  have hk_top : k_top.1 + 1 = n := Nat.sub_add_cancel hn
  obtain ⟨hfin, hk_eq⟩ := heig ϖ hϖ k_top
  have : Subsingleton (localHyperspecialSubgroup F n v ⧸
      sphericalDoubleCosetStab F n v ϖ (k_top.1 + 1)) := ⟨fun q₁ q₂ ↦ by
    obtain ⟨u₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨u₂, rfl⟩ := Quotient.exists_rep q₂
    refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
    rw [hk_top, sphericalDoubleCosetStab_self_eq_top]
    exact Subgroup.mem_top _⟩
  let q₀ : localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ (k_top.1 + 1) :=
    Quotient.mk (QuotientGroup.leftRel (sphericalDoubleCosetStab F n v ϖ (k_top.1 + 1))) 1
  have huniv : @Finset.univ _ (@Fintype.ofFinite _ hfin) = ({q₀} : Finset _) :=
    Finset.ext fun q ↦ by simp [Subsingleton.elim q q₀]
  rw [huniv, Finset.sum_singleton] at hk_eq
  dsimp only [q₀] at hk_eq
  rw [sphericalCosetTerm_mk, Subgroup.coe_one, one_mul, hk_top,
    fundamentalCoweightDiag_self] at hk_eq
  have hexp0 : ((((n : ℝ) * ((n - n : ℕ) : ℝ) / 2 : ℝ)) : ℂ) = 0 := by simp
  have hesymm : MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ)) (MvPolynomial.esymm (Fin n) ℂ n) =
      ∏ j : Fin n, (α j : ℂ) := by
    let s : Multiset ℂ := Finset.univ.val.map fun j : Fin n ↦ (α j : ℂ)
    have hcard : s.card = n := by simp [s]
    have hpow : Multiset.powersetCard n s = {s} := hcard ▸ Multiset.powersetCard_self s
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Multiset.esymm, hpow,
      Multiset.map_singleton, Multiset.sum_singleton]
    rfl
  rwa [hexp0, Complex.cpow_zero, one_mul, hesymm] at hk_eq

/-- **Unitary Top-Coweight Satake Product**: $\|\prod_j \alpha_j\| = 1$ for $n \ge 1$. -/
theorem norm_prod_satake_eq_one_of_unitary {n : ℕ} (hn : 1 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    {v : HeightOneSpectrum (𝓞 F)} {α : Fin n → ℂˣ} (hα : HasUnramifiedSatakeParameter π v α) :
    ‖∏ j : Fin n, (α j : ℂ)‖ = 1 := by
  obtain ⟨x₀, _, hx₀, htop⟩ := top_coweight_eigenvalue hn hα
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
  have hu : π.IsUnitary := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hunit
  have hnorm := hu.norm_map
    (glOfAdicCompletion F n v (diagonalGL (Function.const (Fin n) ϖ))) x₀
  rw [htop ϖ hϖ, norm_smul] at hnorm
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx₀) (by simpa using hnorm)

/-- **Polynomial Unitary Satake Root Bound**: $\|\alpha_j\| \le (\mathrm{absNorm}\,v)^{n^2 + n}$. -/
theorem norm_satake_le_absNorm_pow_of_unitary {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H)) {v : HeightOneSpectrum (𝓞 F)} {α : Fin n → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π v α) (j : Fin n) :
    ‖(α j : ℂ)‖ ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 + n : ℕ)) := by
  have hu : π.IsUnitary := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hunit
  have hq_two : 2 ≤ Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq_pos : 0 < Ideal.absNorm v.asIdeal := zero_lt_two.trans_le hq_two
  have hq_one : (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ Ideal.absNorm v.asIdeal)
  by_cases hlt1 : ‖(α j : ℂ)‖ ≤ 1
  · exact hlt1.trans (one_le_pow₀ hq_one)
  · push Not at hlt1
    obtain ⟨x₀, hinv, hx₀, heig⟩ := (hasUnramifiedSatakeParameter_iff π v α).mp hα
    obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
    have hesymm_le (k : Fin n) : ‖MvPolynomial.aeval (fun i : Fin n ↦ (α i : ℂ))
        (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))‖ ≤
          ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) := by
      obtain ⟨hfin, hk_eq⟩ := heig ϖ hϖ k
      let fq : Fintype (localHyperspecialSubgroup F n v ⧸
          sphericalDoubleCosetStab F n v ϖ (k.1 + 1)) := @Fintype.ofFinite _ hfin
      have hcard_le : (@Finset.univ _ fq).card ≤ (Ideal.absNorm v.asIdeal) ^ (n ^ 2) := by
        rw [Finset.card_univ, ← @Nat.card_eq_fintype_card _ fq]
        exact card_quotient_sphericalDoubleCosetStab_le hϖ (k.1 + 1)
      have hsum_norm : ‖(@Finset.univ _ fq).sum
          (sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv ϖ (k.1 + 1))‖ ≤
            ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) * ‖x₀‖ :=
        (norm_sum_le _ _).trans (by
          rw [Finset.sum_congr rfl (g := fun _ ↦ ‖x₀‖) fun q _ ↦ by
            obtain ⟨u, rfl⟩ := Quotient.exists_rep q
            rw [sphericalCosetTerm_mk, hu.norm_map]]
          simp only [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast hcard_le)
      rw [hk_eq, norm_smul, norm_mul] at hsum_norm
      have hq_ge : 1 ≤ ‖(Ideal.absNorm v.asIdeal : ℂ) ^
          ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_natCast_cpow_of_pos hq_pos, Complex.ofReal_re]
        exact Real.one_le_rpow hq_one (by positivity)
      exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (norm_nonneg _) hq_ge) (norm_nonneg x₀)).trans hsum_norm)
        (norm_pos_iff.mpr hx₀)
    let z : ℂ := ((α j : ℂ))⁻¹
    have hz_norm : ‖z‖ = ‖(α j : ℂ)‖⁻¹ := norm_inv (α j : ℂ)
    have hz_le_one : ‖z‖ ≤ 1 := hz_norm.trans_le (inv_le_one_of_one_le₀ hlt1.le)
    have heval0 : (unramifiedSatakeInvPoly (fun i : Fin n ↦ (α i : ℂ))).eval z = 0 := by
      rw [unramifiedSatakeInvPoly_def, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [z, Units.ne_zero (α j)])
    have hdeg : (unramifiedSatakeInvPoly (fun i : Fin n ↦ (α i : ℂ))).natDegree < n + 1 := by
      rw [unramifiedSatakeInvPoly_def]
      refine Nat.lt_succ_of_le ((Polynomial.natDegree_prod_le _ _).trans ?_)
      refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ 1) fun i _ ↦
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))).trans ?_
      simp
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ', pow_zero, mul_one,
      Polynomial.coeff_zero_eq_eval_zero, eval_zero_unramifiedSatakeInvPoly] at heval0
    have hone_eq : (1 : ℂ) = -∑ k ∈ Finset.range n,
        (unramifiedSatakeInvPoly (fun i : Fin n ↦ (α i : ℂ))).coeff (k + 1) * z ^ (k + 1) :=
      eq_neg_of_add_eq_zero_right heval0
    have hone_le : (1 : ℝ) ≤ ((n : ℝ) * ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ))) * ‖z‖ := by
      calc (1 : ℝ) = ‖∑ k ∈ Finset.range n,
              (unramifiedSatakeInvPoly (fun i : Fin n ↦ (α i : ℂ))).coeff (k + 1) *
                z ^ (k + 1)‖ := by rw [← norm_one (α := ℂ), hone_eq, norm_neg]
        _ ≤ ∑ k ∈ Finset.range n,
              ‖(unramifiedSatakeInvPoly (fun i : Fin n ↦ (α i : ℂ))).coeff (k + 1) * z ^ (k + 1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range n, ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) * ‖z‖ := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [norm_mul, coeff_unramifiedSatakeInvPoly, norm_mul, norm_pow, norm_neg, norm_one,
              one_pow, one_mul, norm_pow, pow_succ']
            have hpow : ‖z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_le_one
            refine (mul_le_mul (hesymm_le ⟨k, Finset.mem_range.mp hk⟩)
              (mul_le_mul_of_nonneg_left hpow (norm_nonneg z))
              (mul_nonneg (norm_nonneg z) (pow_nonneg (norm_nonneg z) k)) (by positivity)).trans ?_
            rw [mul_one]
        _ = ((n : ℝ) * ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ))) * ‖z‖ := by simp [mul_assoc]
    have hnorm_pos : 0 < ‖(α j : ℂ)‖ := zero_lt_one.trans hlt1
    have hαj_le : ‖(α j : ℂ)‖ ≤ (n : ℝ) * ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) := by
      rw [hz_norm] at hone_le
      have hmul := mul_le_mul_of_nonneg_right hone_le hnorm_pos.le
      rwa [one_mul, inv_mul_cancel_right₀ hnorm_pos.ne'] at hmul
    have hn_le : (n : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ n := by
      exact_mod_cast (Nat.lt_pow_self (by omega : 1 < 2)).le.trans (Nat.pow_le_pow_left hq_two n)
    calc ‖(α j : ℂ)‖ ≤ (n : ℝ) * ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) := hαj_le
      _ ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ n) *
            ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) := by gcongr
      _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 + n : ℕ) := by rw [← pow_add, add_comm]

/-- Relatively prime ideals in `𝓞 F` are comaximal (`I ⊔ J = ⊤`). -/
theorem sup_eq_top_of_isRelPrime_ideal {I J : Ideal (𝓞 F)} (hIJ : IsRelPrime I J) :
    I ⊔ J = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal _ hne
  exact h𝔪_max.ne_top (Ideal.isUnit_iff.mp
    (hIJ (Ideal.dvd_iff_le.mpr (le_sup_left.trans hle))
      (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle))))
end UnitarySatakeBounds
end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.QuotientHaar
end PaperLib
