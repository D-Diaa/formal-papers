/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.IsobaricContragredientDual
public import PaperLib.RepresentationTheory.ConjugateSelfDualBaseChange.GlobalBaseChange
public import PaperLib.RepresentationTheory.ConjugateSelfDualBaseChange.TwistedTraceComparison

import PaperLib.NumberTheory.Automorphic.SphericalSatake.EigenspaceTransport
import PaperLib.NumberTheory.Automorphic.SphericalSatake.CartanTranspose
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilized Twisted Trace Spectral Isolation and Conjugate-Self-Dual Isobaric Partitions

Building on `IsobaricContragredientDual`, `GlobalBaseChange`, and `TwistedTraceComparison`, this
module establishes universal Gelfand spherical uniqueness, global conjugate-self-dual summand
permutation deduction, Artin–Dedekind spectral isolation, endoscopic rank-partition gluing, and
hypothesis-sharpness counterexamples underlying CM base change for definite unitary groups:

1. **Universal Gelfand spherical Satake polynomial uniqueness**: proves via compact hyperspecial
   Haar averaging and Gelfand's double-coset transpose identity that for any unitary, strongly
   continuous, topologically irreducible Hilbert-space representation $\pi$ of
   $\mathrm{GL}_n(\mathbb{A}_F)$ and any finite place $v$, any two unramified Satake parameters for
   $\pi$ at $v$ have identical inverse Satake polynomials.
2. **Rank-one shift pinning**:
   for any single-summand ($r = 1$) rank partition $\sum_i m_i = n$ equipped with a shift-negating
   permutation $\tau \in \mathfrak{S}_r$ ($\sigma_{\tau(i)} = -\sigma_i$), forces $\sigma_0 = 0$
   and $m_0 = n$.
3. **Artin–Dedekind spectral isolation and stabilized trace comparison outside `liftBadPlaces`**:
   proves finite algebra-character separation and fiber-sum spectral isolation over arbitrary
   commutative integral domains, shows that non-negative unitary spectral multiplicities with
   $c(i_0) > 0$ force a non-vanishing twisted discrete constituent matching all unramified split
   and inert base-change Satake factors, and proves endoscopic reduction to the simple trace
   identity $2 I_{\mathrm{ell}}^{\mathrm{GL}_n, \theta}(\phi) = I_{\mathrm{ell}}^{U(n)}(f)$.
4. **Endoscopic rank-partition gluing and hypothesis sharpness**:
   glues two lower-rank conjugate-self-dual isobaric base-change transfers along
   $\mathrm{Fin}\,r_1 \oplus \mathrm{Fin}\,r_2 \simeq \mathrm{Fin}\,(r_1 + r_2)$ while excluding
   $r_1 + r_2 = 1$ for proper splits ($n_1, n_2 \ge 1$), and proves sharpness of both $r = 1$ in
   shift pinning and non-negativity of spectral multiplicities in stabilized isolation.

## Main definitions

* `CMUnramifiedPlace`: unramified CM place pairs $(v, w)$ outside `liftBadPlaces E S₀` and $S_E$.
* `cmUnramifiedSplitting`: canonical split/inert assignment on `CMUnramifiedPlace E S₀ S_E`.

## Main results

* `unramifiedSatakeInvPoly_eq_of_isTopologicallyIrreducible`
* `rank_one_shift_and_rank_of_perm`
* `exists_algHom_separator_domain`, `algHom_spectral_isolation_domain`,
  `sum_algHom_eq_zero_imp_coeff_zero_domain`, `globalHecke_spectral_isolation_domain`
* `cmUnramifiedSplitting_eq_split_iff`,
  `glSatakeInvLPoly_charOfTuple_eq_unramifiedSatakeInvPoly`,
  `exists_twistedDiscrete_of_stabilizedTrace_outside_liftBadPlaces`,
  `stabilizedTrace_principal_of_endoscopic_matching`
* `exists_glued_isobaricBaseChange`
* `exists_rank_two_perm_shift_ne_zero`, `exists_signed_weights_empty_twistedDiscrete`

## References

* J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies 120, Princeton University Press, 1989.
* I. M. Gelfand, *Spherical functions on symmetric Riemannian spaces*, Dokl. Akad. Nauk SSSR 70
  (1950), 5–8.
* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I, II*, Amer. J. Math. 103 (1981), 499–558 and 777–815.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, Astérisque 336 (2011), Thm. 5.1
  and Cor. 5.3.
* S. W. Shin, *Automorphic Plancherel density theorem*, Forum Math. Pi 2 (2014), e2, Thm. 1.1.
-/

public noncomputable section

open AutomorphicForm ConjugateSelfDualBaseChange Complex Filter Function IsDedekindDomain Matrix
open PaperLib.AutomorphicForm
open MeasureTheory NumberField Polynomial Set Topology
open TauCeti TauCeti.GlobalNumberFields
open PaperLib.NumberTheory.Automorphic.SphericalSatake
open scoped BigOperators ConjugateSelfDualBaseChange ENNReal HeckeCosetModule InnerProductSpace
open scoped MatrixGroups NNReal NumberField Pointwise RestrictedProduct Topology

universe u

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### Section 1: Universal Gelfand Spherical Uniqueness at Arbitrary Finite Places -/

section GelfandUniqueness

variable {F : Type*} [Field F] [NumberField F]

private lemma comm_glOfAdicCompletion_of_adicComponentGL_one {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {g : GL (Fin n) (AdeleRing (𝓞 F) F)}
    (hg : adicComponentGL n v g = 1)
    (h : GL (Fin n) (v.adicCompletion F)) :
    g * glOfAdicCompletion F n v h = glOfAdicCompletion F n v h * g := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ Prod.ext ?_ (FiniteAdeleRing.ext F fun w ↦ ?_)
  · let p₁ : AdeleRing (𝓞 F) F →+* InfiniteAdeleRing F := RingHom.fst _ _
    have hmap (A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
        p₁ ((A * B) i j) = (A.map p₁ * B.map p₁) i j := by simp [Matrix.mul_apply]
    have hv1 : (glOfAdicCompletion F n v h).val.map p₁ = 1 := (glOfAdicCompletion_def F n v h).1
    change p₁ ((g.val * (glOfAdicCompletion F n v h).val) i j) =
      p₁ (((glOfAdicCompletion F n v h).val * g.val) i j)
    rw [hmap, hmap, hv1, Matrix.mul_one, Matrix.one_mul]
  · let pw : AdeleRing (𝓞 F) F →+* w.adicCompletion F :=
      (RestrictedProduct.evalRingHom _ w).comp (RingHom.snd _ _)
    have hmap (A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
        pw ((A * B) i j) = (A.map pw * B.map pw) i j := by simp [Matrix.mul_apply]
    change pw ((g.val * (glOfAdicCompletion F n v h).val) i j) =
      pw (((glOfAdicCompletion F n v h).val * g.val) i j)
    rw [hmap, hmap]
    by_cases hwv : w = v
    · subst hwv
      have hg1 : g.val.map pw = 1 := congrArg Units.val hg
      rw [hg1, Matrix.one_mul, Matrix.mul_one]
    · have hh1 : (glOfAdicCompletion F n v h).val.map pw = 1 :=
        AutomorphicForm.glOfAdicCompletion_val_snd_of_ne F n hwv h
      rw [hh1, Matrix.mul_one, Matrix.one_mul]

private lemma continuous_glOfAdicCompletion (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (glOfAdicCompletion F n v) := by
  have hsame : ∀ x : v.adicCompletion F, (FiniteAdeleRing.ofAdicCompletion F v x) v = x :=
    fun x ↦ @RestrictedProduct.mulSingle_eq_same _ _ _ _
      (fun u ↦ u.adicCompletionIntegers F) (Classical.decEq _) _ _ v x
  have hne : ∀ {w : HeightOneSpectrum (𝓞 F)}, w ≠ v → ∀ x : v.adicCompletion F,
      (FiniteAdeleRing.ofAdicCompletion F v x) w = 1 :=
    fun hw x ↦ @RestrictedProduct.mulSingle_eq_of_ne _ _ _ _
      (fun u ↦ u.adicCompletionIntegers F) (Classical.decEq _) _ _ v _ x hw
  have hS : Filter.cofinite ≤ 𝓟 ({v}ᶜ : Set (HeightOneSpectrum (𝓞 F))) := by
    rw [Filter.le_principal_iff, Filter.mem_cofinite, compl_compl]
    exact Set.finite_singleton v
  let f_prin : v.adicCompletion F →
      Πʳ w : HeightOneSpectrum (𝓞 F),
        [w.adicCompletion F, w.adicCompletionIntegers F]_[𝓟 ({v}ᶜ)] :=
    fun x ↦ ⟨fun w ↦ (FiniteAdeleRing.ofAdicCompletion F v x) w, fun w hw ↦ by
      have hwv : w ≠ v := hw
      change (FiniteAdeleRing.ofAdicCompletion F v x) w ∈ w.adicCompletionIntegers F
      rw [hne hwv x]; exact one_mem _⟩
  have hc_prin : Continuous f_prin := by
    rw [RestrictedProduct.continuous_rng_of_principal_iff_forall]
    intro w
    by_cases hwv : w = v
    · subst hwv
      have hid : ((fun a : Πʳ u : HeightOneSpectrum (𝓞 F),
            [u.adicCompletion F, u.adicCompletionIntegers F]_[𝓟 ({w}ᶜ)] ↦ a w) ∘ f_prin) = id :=
        funext hsame
      rw [hid]; exact continuous_id
    · have hc1 : ((fun a : Πʳ u : HeightOneSpectrum (𝓞 F),
            [u.adicCompletion F, u.adicCompletionIntegers F]_[𝓟 ({v}ᶜ)] ↦ a w) ∘ f_prin) =
          Function.const _ 1 := funext (hne hwv)
      rw [hc1]; exact continuous_const
  have hc_fin : Continuous (FiniteAdeleRing.ofAdicCompletion F v) := by
    have heq : (FiniteAdeleRing.ofAdicCompletion F v : v.adicCompletion F →
        FiniteAdeleRing (𝓞 F) F) = RestrictedProduct.inclusion _ _ hS ∘ f_prin :=
      funext fun _ ↦ Subtype.ext rfl
    rw [heq]; exact (RestrictedProduct.continuous_inclusion hS).comp hc_prin
  have hc_adic : Continuous (AdeleRing.ofAdicCompletion (𝓞 F) F v) :=
    Continuous.prodMk continuous_const hc_fin
  let matMap : Matrix (Fin n) (Fin n) (v.adicCompletion F) →
      Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
    fun M ↦ Matrix.of fun i j ↦
      (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j +
        (AdeleRing.ofAdicCompletion (𝓞 F) F v ((M - 1) i j + 1) - 1)
  have hc_mat : Continuous matMap := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_const.add ?_
    refine (hc_adic.comp ?_).sub continuous_const
    have hij : Continuous (fun M : Matrix (Fin n) (Fin n) (v.adicCompletion F) ↦ (M - 1) i j) :=
      (continuous_apply j).comp
        ((continuous_apply (i := i)).comp (continuous_id.sub continuous_const))
    exact hij.add continuous_const
  rw [Units.continuous_iff]
  have hval : (Units.val ∘ glOfAdicCompletion F n v) = matMap ∘ Units.val :=
    funext fun g ↦ Matrix.ext fun i j ↦
      AutomorphicForm.glOfAdicCompletion_val_apply F n v g i j
  have hinv : (fun g ↦ ((glOfAdicCompletion F n v g)⁻¹).val) =
      (Units.val ∘ glOfAdicCompletion F n v) ∘ Inv.inv :=
    funext fun g ↦ by rw [← map_inv]; rfl
  rw [hinv, hval]
  exact ⟨hc_mat.comp Units.continuous_val, (hc_mat.comp Units.continuous_val).comp continuous_inv⟩

private lemma integrable_of_continuous_on_compact {X V : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup V] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → V} (hf : Continuous f) :
    Integrable f μ := by
  let _ : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  have haesm : AEStronglyMeasurable f μ :=
    (stronglyMeasurable_iff_measurable_separable.mpr
      ⟨hf.measurable, (isCompact_range hf).isSeparable⟩).aestronglyMeasurable
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.mono' (integrable_const C) haesm
    (Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))

private lemma compact_haar_right_and_inv_invariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] :
    μ.IsMulRightInvariant ∧ μ.IsInvInvariant := by
  have hright : μ.IsMulRightInvariant := ⟨fun g ↦ by
    have hconj_cont : Continuous (MulAut.conj g⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hmp := (MulAut.conj g⁻¹).toMonoidHom.measurePreserving (μ := μ) (ν := μ) hconj_cont
      (MulAut.conj g⁻¹).surjective rfl
    have hm_left : Measurable (fun x : G ↦ g * x) :=
      (continuous_const.mul continuous_id).measurable
    have hmp_eq : Measure.map (MulAut.conj g⁻¹) μ = μ := hmp.map_eq
    have hfn : (fun x : G ↦ x * g) = (fun x : G ↦ g * x) ∘ MulAut.conj g⁻¹ :=
      funext fun x ↦ by change x * g = g * (g⁻¹ * x * (g⁻¹)⁻¹); group
    rw [hfn, ← Measure.map_map hm_left hconj_cont.measurable, hmp_eq, map_mul_left_eq_self μ g]⟩
  have : μ.IsMulRightInvariant := hright
  have hinv : μ.IsInvInvariant := ⟨by
    have hleft_inv : μ.inv.IsMulLeftInvariant := ⟨fun g ↦ by
      have hm_left : Measurable (fun x : G ↦ g * x) :=
        (continuous_const.mul continuous_id).measurable
      have hm_right : Measurable (fun x : G ↦ x * g⁻¹) :=
        (continuous_id.mul continuous_const).measurable
      change Measure.map (fun x : G ↦ g * x) (Measure.map Inv.inv μ) = Measure.map Inv.inv μ
      rw [Measure.map_map hm_left continuous_inv.measurable]
      have hfn : (fun x : G ↦ g * x) ∘ (Inv.inv : G → G) =
          (Inv.inv : G → G) ∘ (fun x : G ↦ x * g⁻¹) :=
        funext fun x ↦ by change g * x⁻¹ = (x * g⁻¹)⁻¹; group
      rw [hfn, ← Measure.map_map continuous_inv.measurable hm_right,
        map_mul_right_eq_self μ g⁻¹]⟩
    have : μ.inv.IsMulLeftInvariant := hleft_inv
    have : IsProbabilityMeasure μ.inv := ⟨by
      rw [Measure.inv_def, Measure.map_apply continuous_inv.measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have : IsFiniteMeasureOnCompacts μ.inv := inferInstance
    have : μ.inv.IsOpenPosMeasure :=
      continuous_inv.isOpenPosMeasure_map inv_involutive.surjective
    have : μ.inv.IsHaarMeasure := {}
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ.inv μ⟩
  exact ⟨hright, hinv⟩

/-- **Universal Gelfand Spherical Satake Polynomial Uniqueness**: for any unitary, strongly
continuous, topologically irreducible Hilbert-space representation $\pi$ of
$\mathrm{GL}_n(\mathbb{A}_F)$ and any finite place $v$ of $F$, any two unramified Satake parameters
$\alpha, \beta$ for $\pi$ at $v$ have identical inverse Satake polynomials. -/
theorem unramifiedSatakeInvPoly_eq_of_isTopologicallyIrreducible {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hsc : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π)
    {v : HeightOneSpectrum (𝓞 F)} {α β : Fin n → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π v α)
    (hβ : HasUnramifiedSatakeParameter π v β) :
    unramifiedSatakeInvPoly (fun j ↦ (α j : ℂ)) =
      unramifiedSatakeInvPoly (fun j ↦ (β j : ℂ)) := by
  rcases eq_or_ne n 0 with rfl | _
  · simp [unramifiedSatakeInvPoly_def]
  -- Step 1: Construct the hyperspecial Haar projection P on K_v.
  have hu : π.IsUnitary := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hunit
  let K := localHyperspecialSubgroup F n v
  have : CompactSpace ↥K :=
    isCompact_iff_compactSpace.mp (isCompact_localHyperspecialSubgroup F n v)
  let K_pos : TopologicalSpace.PositiveCompacts ↥K := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have : LocallyCompactSpace ↥K := K_pos.locallyCompactSpace_of_group
  let _ : MeasurableSpace ↥K := borel ↥K
  have : BorelSpace ↥K := ⟨rfl⟩
  let μK : Measure ↥K := Measure.haarMeasure K_pos
  have : Measure.IsHaarMeasure μK := Measure.isHaarMeasure_haarMeasure K_pos
  have : IsProbabilityMeasure μK := ⟨Measure.haarMeasure_self⟩
  obtain ⟨hμK_right, hμK_inv⟩ := compact_haar_right_and_inv_invariant μK
  have : μK.IsMulRightInvariant := hμK_right
  have : μK.IsInvInvariant := hμK_inv
  let iv := glOfAdicCompletion F n v
  have hc_iv : Continuous iv := continuous_glOfAdicCompletion n v
  have hint_orb : ∀ x : H, Integrable (fun k : ↥K ↦ π (iv k.1) x) μK :=
    fun x ↦ integrable_of_continuous_on_compact μK
      ((hsc x).comp (hc_iv.comp continuous_subtype_val))
  let P : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ k : ↥K, π (iv k.1) x ∂μK
      map_add' := fun x y ↦ by simp_rw [map_add]; exact integral_add (hint_orb x) (hint_orb y)
      map_smul' := fun c x ↦ by simp_rw [ContinuousLinearMap.map_smul]; exact integral_smul c _ }
    1 (fun x ↦ by
      calc ‖∫ k : ↥K, π (iv k.1) x ∂μK‖
          ≤ ∫ k : ↥K, ‖π (iv k.1) x‖ ∂μK := norm_integral_le_integral_norm _
        _ = ∫ _ : ↥K, ‖x‖ ∂μK :=
            integral_congr_ae (Eventually.of_forall fun k ↦ hu.norm_map _ x)
        _ = 1 * ‖x‖ := by simp [integral_const])
  have hP_apply : ∀ x : H, P x = ∫ k : ↥K, π (iv k.1) x ∂μK := fun _ ↦ rfl
  have hP_of_inv : ∀ {x : H}, (∀ k ∈ K, π (iv k) x = x) → P x = x := fun {x} hinv ↦ by
    rw [hP_apply, show (fun k : ↥K ↦ π (iv k.1) x) = fun _ ↦ x from funext fun k ↦ hinv k.1 k.2,
      integral_const]; simp
  have hP_left : ∀ (k₀ : ↥K) (x : H), π (iv k₀.1) (P x) = P x := fun k₀ x ↦ by
    let L : H →L[ℂ] H := π (iv k₀.1)
    change L (P x) = P x
    rw [hP_apply, ← L.integral_comp_comm (hint_orb x)]
    have hmp : MeasurePreserving (fun k : ↥K ↦ k₀ * k) μK μK :=
      ⟨(continuous_const.mul continuous_id).measurable, map_mul_left_eq_self μK k₀⟩
    have hpt : ∀ k : ↥K, L (π (iv k.1) x) = π (iv (k₀ * k).1) x := fun k ↦ by
      change (π (iv k₀.1) * π (iv k.1)) x = _; rw [Subgroup.coe_mul, map_mul, map_mul]
    simp_rw [hpt]
    exact hmp.integral_comp (Homeomorph.mulLeft k₀).measurableEmbedding
      (fun k : ↥K ↦ π (iv k.1) x)
  have hP_idem : ∀ x : H, P (P x) = P x :=
    fun x ↦ hP_of_inv fun k hk ↦ hP_left ⟨k, hk⟩ x
  have hP_right : ∀ (k₀ : ↥K) (x : H), P (π (iv k₀.1) x) = P x := fun k₀ x ↦ by
    rw [hP_apply, hP_apply]
    have hmp : MeasurePreserving (fun k : ↥K ↦ k * k₀) μK μK :=
      ⟨(continuous_id.mul continuous_const).measurable, map_mul_right_eq_self μK k₀⟩
    have hpt : ∀ k : ↥K, π (iv k.1) (π (iv k₀.1) x) = π (iv (k * k₀).1) x := fun k ↦ by
      change (π (iv k.1) * π (iv k₀.1)) x = _; rw [Subgroup.coe_mul, map_mul, map_mul]
    simp_rw [hpt]
    exact hmp.integral_comp (Homeomorph.mulRight k₀).measurableEmbedding
      (fun k : ↥K ↦ π (iv k.1) x)
  -- Step 2: Prove commutativity of bi-invariant operators B(g) = P π(i_v g) P via Gelfand's trick.
  let θK : ↥K ≃* ↥K :=
    { toFun := fun u ↦ ⟨glTranspose u.1⁻¹,
        glTranspose_mem_localHyperspecialSubgroup (Subgroup.inv_mem _ u.2)⟩
      invFun := fun u ↦ ⟨glTranspose u.1⁻¹,
        glTranspose_mem_localHyperspecialSubgroup (Subgroup.inv_mem _ u.2)⟩
      left_inv := fun u ↦ Subtype.ext (by
        dsimp only; rw [glTranspose_inv, glTranspose_glTranspose, inv_inv])
      right_inv := fun u ↦ Subtype.ext (by
        dsimp only; rw [glTranspose_inv, glTranspose_glTranspose, inv_inv])
      map_mul' := fun a b ↦ Subtype.ext (by
        simp only [Subgroup.coe_mul]; rw [_root_.mul_inv_rev, glTranspose_mul]) }
  have hc_θK : Continuous θK :=
    Continuous.subtype_mk
      (continuous_glTranspose.comp (continuous_inv.comp continuous_subtype_val)) _
  have hmap_θK : Measure.map θK μK = μK :=
    (θK.toMonoidHom.measurePreserving (μ := μK) (ν := μK) hc_θK θK.surjective rfl).map_eq
  let τK : ↥K ≃ₜ ↥K :=
    { toFun := fun u ↦ ⟨glTranspose u.1, glTranspose_mem_localHyperspecialSubgroup u.2⟩
      invFun := fun u ↦ ⟨glTranspose u.1, glTranspose_mem_localHyperspecialSubgroup u.2⟩
      left_inv := fun u ↦ Subtype.ext (glTranspose_glTranspose u.1)
      right_inv := fun u ↦ Subtype.ext (glTranspose_glTranspose u.1)
      continuous_toFun := hc_θK.comp continuous_inv
      continuous_invFun := hc_θK.comp continuous_inv }
  have hmap_τK : Measure.map τK μK = μK := by
    have hτ_eq : (τK : ↥K → ↥K) = θK ∘ Inv.inv :=
      funext fun u ↦ Subtype.ext (by change glTranspose u.1 = glTranspose (u.1⁻¹)⁻¹; rw [inv_inv])
    rw [hτ_eq, ← Measure.map_map hc_θK.measurable continuous_inv.measurable,
      Measure.map_inv_eq_self μK, hmap_θK]
  let B : GL (Fin n) (v.adicCompletion F) → (H →L[ℂ] H) := fun g ↦ P.comp ((π (iv g)).comp P)
  have hB_dc : ∀ (u₁ u₂ : ↥K) (g : GL (Fin n) (v.adicCompletion F)),
      B (u₁.1 * g * u₂.1) = B g := fun u₁ u₂ g ↦ by
    ext x
    change P (π (iv (u₁.1 * g * u₂.1)) (P x)) = P (π (iv g) (P x))
    rw [map_mul, map_mul, map_mul, map_mul]
    change P (π (iv u₁.1) (π (iv g) (π (iv u₂.1) (P x)))) = P (π (iv g) (P x))
    rw [hP_left u₂ x, hP_right u₁]
  have hB_tr : ∀ g : GL (Fin n) (v.adicCompletion F), B (glTranspose g) = B g := fun g ↦ by
    obtain ⟨u₁, u₂, htr⟩ := exists_hyperspecial_mul_eq_transpose v g
    rw [htr, hB_dc u₁ u₂ g]
  have hB_int : ∀ (g₁ g₂ : GL (Fin n) (v.adicCompletion F)) (x : H),
      B g₁ (B g₂ x) = ∫ k : ↥K, B (g₁ * k.1 * g₂) x ∂μK := fun g₁ g₂ x ↦ by
    let L : H →L[ℂ] H := P.comp (π (iv g₁))
    change L (P (P (π (iv g₂) (P x)))) = _
    rw [hP_idem (π (iv g₂) (P x)), hP_apply (π (iv g₂) (P x)),
      ← L.integral_comp_comm (hint_orb (π (iv g₂) (P x)))]
    refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
    change P (π (iv g₁) (π (iv k.1) (π (iv g₂) (P x)))) = P (π (iv (g₁ * k.1 * g₂)) (P x))
    simp [map_mul]
  have hB_comm : ∀ (g₁ g₂ : GL (Fin n) (v.adicCompletion F)) (x : H),
      B g₁ (B g₂ x) = B g₂ (B g₁ x) := fun g₁ g₂ x ↦ by
    obtain ⟨u₁, u₂, htr₂⟩ := exists_hyperspecial_mul_eq_transpose v g₂
    obtain ⟨v₁, v₂, htr₁⟩ := exists_hyperspecial_mul_eq_transpose v g₁
    rw [hB_int g₁ g₂ x, hB_int g₂ g₁ x]
    let φ : ↥K ≃ₜ ↥K := τK.trans ((Homeomorph.mulLeft u₂).trans (Homeomorph.mulRight v₁))
    have hmp_φ : MeasurePreserving φ μK μK :=
      (MeasurePreserving.mk (continuous_id.mul continuous_const).measurable
        (map_mul_right_eq_self μK v₁)).comp
        ((MeasurePreserving.mk (continuous_const.mul continuous_id).measurable
          (map_mul_left_eq_self μK u₂)).comp ⟨τK.continuous.measurable, hmap_τK⟩)
    have hstep : ∀ k : ↥K, B (g₁ * k.1 * g₂) x = B (g₂ * (φ k).1 * g₁) x := fun k ↦ by
      rw [← hB_tr (g₁ * k.1 * g₂), glTranspose_mul, glTranspose_mul, htr₂, htr₁]
      have hassoc : (u₁.1 * g₂ * u₂.1) * (glTranspose k.1 * (v₁.1 * g₁ * v₂.1)) =
          u₁.1 * (g₂ * (u₂.1 * glTranspose k.1 * v₁.1) * g₁) * v₂.1 := by group
      rw [hassoc, hB_dc u₁ v₂]; rfl
    simp_rw [hstep]
    exact hmp_φ.integral_comp φ.measurableEmbedding (fun k : ↥K ↦ B (g₂ * k.1 * g₁) x)
  -- Step 3: Propagate the spherical eigenvector x₀ across H = W_orb via topological irreducibility.
  obtain ⟨x₀, hinv₀, hx₀_ne, heig₀⟩ := (hasUnramifiedSatakeParameter_iff π v α).mp hα
  have hx₀_eig : x₀ ∈ sphericalEigenspace n v π α := by
    refine mem_sphericalEigenspace_iff.mpr
      ⟨hinv₀, fun ϖ hϖ k hfin ↦ ?_⟩
    obtain ⟨hfin', hsum⟩ := heig₀ ϖ hϖ k
    rwa [Subsingleton.elim (@Fintype.ofFinite _ hfin) (@Fintype.ofFinite _ hfin')]
  have hT_eq_B : ∀ {y : H} (hy : ∀ k ∈ K, π (iv k) y = y) (ϖ : (v.adicCompletion F)ˣ) (r : ℕ)
      (hfin : Finite (K ⧸ sphericalDoubleCosetStab F n v ϖ r)),
      (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum (sphericalCosetTerm π iv y hy ϖ r) =
        (((@Finset.univ _ (@Fintype.ofFinite _ hfin)).card : ℕ) : ℂ) •
          B (fundamentalCoweightDiag (n := n) ϖ r) y := by
    intro y hy ϖ r hfin
    let _ : Fintype (K ⧸ sphericalDoubleCosetStab F n v ϖ r) := @Fintype.ofFinite _ hfin
    let S_r := sphericalDoubleCosetStab F n v ϖ r
    let tr := fundamentalCoweightDiag (n := n) ϖ r
    have hsum_inv : ∀ k₀ ∈ K,
        π (iv k₀) (Finset.univ.sum (sphericalCosetTerm π iv y hy ϖ r)) =
          Finset.univ.sum (sphericalCosetTerm π iv y hy ϖ r) := fun k₀ hk₀ ↦ by
      rw [map_sum]
      let perm : Equiv.Perm (K ⧸ S_r) := MulAction.toPerm (⟨k₀, hk₀⟩ : ↥K)
      have hterm : ∀ q : K ⧸ S_r, π (iv k₀) (sphericalCosetTerm π iv y hy ϖ r q) =
          sphericalCosetTerm π iv y hy ϖ r (perm q) := fun q ↦
        Quotient.inductionOn q fun u ↦ by
          have hp : perm (Quotient.mk (QuotientGroup.leftRel S_r) u) =
              Quotient.mk (QuotientGroup.leftRel S_r) (⟨k₀, hk₀⟩ * u) := rfl
          rw [hp, sphericalCosetTerm_mk, sphericalCosetTerm_mk]
          change π (iv k₀) (π (iv (u.1 * tr)) y) = π (iv ((k₀ * u.1) * tr)) y
          conv_rhs => rw [mul_assoc, map_mul, map_mul]
          rfl
      simp_rw [hterm]; exact Equiv.sum_comp perm _
    change Finset.univ.sum (sphericalCosetTerm π iv y hy ϖ r) = _
    rw [← hP_of_inv hsum_inv, map_sum]
    have hterm_B : ∀ q : K ⧸ S_r, P (sphericalCosetTerm π iv y hy ϖ r q) = B tr y :=
      fun q ↦ Quotient.inductionOn q fun u ↦ by
        rw [sphericalCosetTerm_mk]
        have h1 := hB_dc u 1 tr
        rw [Subgroup.coe_one, mul_one] at h1
        rw [← h1]; change P (π (iv (u.1 * tr)) y) = P (π (iv (u.1 * tr)) (P y)); rw [hP_of_inv hy]
    simp_rw [hterm_B, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]; rfl
  have hP_away : ∀ {g_away : GL (Fin n) (AdeleRing (𝓞 F) F)},
      adicComponentGL n v g_away = 1 → ∀ (z : H),
      P (π g_away z) = π g_away (P z) := fun {g_away} hg z ↦ by
    let L : H →L[ℂ] H := π g_away
    change P (L z) = L (P z)
    rw [hP_apply, hP_apply, ← L.integral_comp_comm (hint_orb z)]
    refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
    change (π (iv k.1) * π g_away) z = (π g_away * π (iv k.1)) z
    rw [← map_mul, ← map_mul, comm_glOfAdicCompletion_of_adicComponentGL_one hg k.1]
  have hP_orb : ∀ g : GL (Fin n) (AdeleRing (𝓞 F) F),
      P (π g x₀) ∈ sphericalEigenspace n v π α := fun g ↦ by
    let h_loc := adicComponentGL n v g
    let g_away := g * (iv h_loc)⁻¹
    have hg_eval : adicComponentGL n v g_away = 1 := by
      dsimp only [g_away]; rw [map_mul, map_inv]
      have hself : adicComponentGL n v (iv h_loc) = h_loc :=
        Units.ext (glOfAdicCompletion_def F n v h_loc).2
      rw [hself, mul_inv_cancel]
    have hPg_eq : P (π g x₀) = π g_away (B h_loc x₀) := by
      have hg_fac : g = g_away * iv h_loc := by dsimp only [g_away]; group
      rw [hg_fac, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        hP_away hg_eval]
      change π g_away (P (π (iv h_loc) x₀)) = π g_away (P (π (iv h_loc) (P x₀)))
      rw [hP_of_inv hinv₀]
    have hinv_Pg : ∀ k ∈ K, π (iv k) (P (π g x₀)) = P (π g x₀) := fun k hk ↦ hP_left ⟨k, hk⟩ _
    refine mem_sphericalEigenspace_iff.mpr
      ⟨hinv_Pg, fun ϖ hϖ k hfin ↦ ?_⟩
    let r := k.1 + 1
    let tr := fundamentalCoweightDiag (n := n) ϖ r
    obtain ⟨hinv₀', heig₀'⟩ :=
      mem_sphericalEigenspace_iff.mp hx₀_eig
    have hx₀_sum := heig₀' ϖ hϖ k hfin
    rw [hT_eq_B hinv₀' ϖ r hfin] at hx₀_sum
    have hB_away : B tr (π g_away (B h_loc x₀)) = π g_away (B tr (B h_loc x₀)) := by
      change P (π (iv tr) (P (π g_away (B h_loc x₀)))) = π g_away (P (π (iv tr) (P (B h_loc x₀))))
      rw [hP_away hg_eval]
      have hcomm : π (iv tr) (π g_away (P (B h_loc x₀))) =
          π g_away (π (iv tr) (P (B h_loc x₀))) := by
        change (π (iv tr) * π g_away) _ = (π g_away * π (iv tr)) _
        rw [← map_mul, ← map_mul, ← comm_glOfAdicCompletion_of_adicComponentGL_one hg_eval tr]
      rw [hcomm, hP_away hg_eval]
    rw [hT_eq_B hinv_Pg ϖ r hfin, hPg_eq, hB_away, hB_comm tr h_loc x₀,
      ← ContinuousLinearMap.map_smul (π g_away), ← ContinuousLinearMap.map_smul (B h_loc),
      hx₀_sum, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, ← hPg_eq]
  let E_sub := sphericalEigenspace n v π α
  have hE_cl : IsClosed (E_sub : Set H) := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq x hmem hlim
    have hmem' : ∀ m, seq m ∈ sphericalEigenspace n v π α := hmem
    have hx_inv : ∀ k ∈ K, π (iv k) x = x := fun k hk ↦
      tendsto_nhds_unique (((π (iv k)).continuous.tendsto x).comp hlim)
        (hlim.congr fun m ↦ ((mem_sphericalEigenspace_iff.mp
          (hmem' m)).choose k hk).symm)
    refine mem_sphericalEigenspace_iff.mpr
      ⟨hx_inv, fun ϖ hϖ k hfin ↦ ?_⟩
    let ftype := @Fintype.ofFinite _ hfin
    choose u_rep hu_rep using fun q : K ⧸ sphericalDoubleCosetStab F n v ϖ (k.1 + 1) ↦
      Quotient.exists_rep q
    let T_op : H →L[ℂ] H := (@Finset.univ _ ftype).sum fun q ↦
      π (iv ((u_rep q).1 * fundamentalCoweightDiag (n := n) ϖ (k.1 + 1)))
    have hT_eq : ∀ (z : H) (hz : ∀ k₀ ∈ K, π (iv k₀) z = z),
        (@Finset.univ _ ftype).sum (sphericalCosetTerm π iv z hz ϖ (k.1 + 1)) = T_op z := by
      intro z hz
      have happ := map_sum (ContinuousLinearMap.apply ℂ H z)
        (fun q ↦ π (iv ((u_rep q).1 * fundamentalCoweightDiag (n := n) ϖ (k.1 + 1))))
        (@Finset.univ _ ftype)
      change T_op z = _ at happ
      rw [happ]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      conv_lhs => rw [← hu_rep q, sphericalCosetTerm_mk]
      rfl
    rw [hT_eq x hx_inv]
    refine tendsto_nhds_unique ((T_op.continuous.tendsto x).comp hlim)
      ((hlim.const_smul _).congr fun m ↦ ?_)
    have hm_eig := mem_sphericalEigenspace_iff.mp (hmem' m)
    change _ = T_op (seq m)
    rw [← hT_eq (seq m) hm_eig.choose]
    exact (hm_eig.choose_spec ϖ hϖ k hfin).symm
  let S_orb := Submodule.span ℂ
    (Set.range fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x₀)
  let W_orb := S_orb.topologicalClosure
  have hW_cl : IsClosed (W_orb : Set H) := S_orb.isClosed_topologicalClosure
  have hW_inv : ∀ g (w : H), w ∈ W_orb → π g w ∈ W_orb := fun g w hw ↦ by
    have hle : W_orb ≤ W_orb.comap (π g).toLinearMap := by
      refine S_orb.topologicalClosure_minimal ?_ (hW_cl.preimage (π g).continuous)
      rw [Submodule.span_le]; rintro _ ⟨h, rfl⟩
      change (π g * π h) x₀ ∈ W_orb; rw [← map_mul]
      exact S_orb.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self (g * h)))
    exact hle hw
  have hW_ne : W_orb ≠ ⊥ := fun hbot ↦ hx₀_ne <| by
    have h1 : x₀ ∈ W_orb := by
      have hid : π 1 x₀ = x₀ := by rw [map_one]; rfl
      rw [← hid]
      exact S_orb.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self 1))
    rwa [hbot, Submodule.mem_bot] at h1
  have hW_top : W_orb = ⊤ := (hirr.eq_bot_or_eq_top W_orb hW_cl hW_inv).resolve_left hW_ne
  have hW_le : W_orb ≤ E_sub.comap P.toLinearMap := by
    refine S_orb.topologicalClosure_minimal ?_ (hE_cl.preimage P.continuous)
    rw [Submodule.span_le]; rintro _ ⟨g, rfl⟩; exact hP_orb g
  exact unramifiedSatakeInvPoly_eq_of_forall_hasUnramifiedSatakeParameter π v
    (fun x hinv ϖ hϖ k ↦ by
      have hx_E : P x ∈ E_sub := hW_le (hW_top ▸ Submodule.mem_top)
      rw [hP_of_inv hinv] at hx_E
      exact ⟨finite_quotient_sphericalDoubleCosetStab (n := n) hϖ (k.1 + 1),
        (mem_sphericalEigenspace_iff.mp hx_E).choose_spec
          ϖ hϖ k _⟩) hβ

end GelfandUniqueness

/-! ### Section 2: Conjugate-Self-Dual Isobaric Summand Permutation and Rank-One Pinning -/

section IsobaricConjugateSelfDualPermutation

/-- **Single-Summand Shift Vanishing and Rank Identity ($r = 1$)**: when $r = 1$, any permutation
$\tau \in \mathfrak{S}_r$ with $\sigma_{\tau(i)} = -\sigma_i$ and $\sum_i m_i = n$ forces
$\sigma_0 = 0$ and $m_0 = n$. -/
theorem rank_one_shift_and_rank_of_perm {r n : ℕ} {m : Fin r → ℕ} {σ : Fin r → ℝ}
    (τ_perm : Equiv.Perm (Fin r))
    (hsum : (∑ i : Fin r, m i) = n)
    (hσ : ∀ i : Fin r, σ (τ_perm i) = -σ i)
    (hr1 : r = 1) :
    let i₀ : Fin r := hr1 ▸ (0 : Fin 1)
    σ i₀ = 0 ∧ m i₀ = n := by
  subst hr1
  have hτ0 : τ_perm 0 = 0 := Subsingleton.elim _ _
  have hσ0 : σ 0 = -σ 0 := by simpa only [hτ0] using hσ 0
  exact ⟨by linarith, by simpa only [Fin.sum_univ_one] using hsum⟩

end IsobaricConjugateSelfDualPermutation

/-! ### Section 3: Artin–Dedekind Spectral Isolation over Integral Domains -/

section ArtinDedekindSpectralIsolation

/-- **Artin–Dedekind Algebra-Character Separator over Integral Domains**: for any commutative
integral domain $R$, commutative $R$-algebra $A$, finite set $S$ of $R$-algebra characters
$A \to_R R$, and target character $\chi_0$, there exists $h \in A$ with $\chi_0(h) \neq 0$ and
$\chi(h) = 0$ for all $\chi \in S \setminus \{\chi_0\}$. -/
theorem exists_algHom_separator_domain {R A : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A]
    (S : Finset (A →ₐ[R] R)) (χ₀ : A →ₐ[R] R) :
    ∃ h : A, χ₀ h ≠ 0 ∧ ∀ χ ∈ S, χ ≠ χ₀ → χ h = 0 := by
  classical
  have hsep : ∀ χ : A →ₐ[R] R, χ ≠ χ₀ → ∃ b : A, χ₀ b ≠ 0 ∧ χ b = 0 := fun χ hne ↦ by
    obtain ⟨a, ha⟩ : ∃ a : A, χ a ≠ χ₀ a := by
      by_contra hall; push Not at hall; exact hne (AlgHom.ext hall)
    refine ⟨a - algebraMap R A (χ a), ?_, by simp [AlgHom.commutes]⟩
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply]
    exact sub_ne_zero.mpr ha.symm
  choose b hb₀ hb using fun (χ : A →ₐ[R] R) (h : χ ≠ χ₀) ↦ hsep χ h
  let f : (A →ₐ[R] R) → A := fun χ ↦ if h : χ ≠ χ₀ then b χ h else 1
  refine ⟨∏ χ ∈ S.erase χ₀, f χ, ?_, ?_⟩
  · rw [map_prod]; refine Finset.prod_ne_zero_iff.mpr fun χ hχ ↦ ?_
    have hne : χ ≠ χ₀ := (Finset.mem_erase.mp hχ).1
    dsimp only [f]; split_ifs; exact hb₀ χ hne
  · intro χ hχ hne; rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hχ⟩) ?_
    dsimp only [f]; split_ifs; exact hb χ hne

/-- **Artin–Dedekind Spectral Isolation over Integral Domains**: if two finite $R$-linear
combinations of $R$-algebra characters $A \to_R R$ over a commutative integral domain $R$ agree on
all $h \in A$, then for every target character $\chi_0$, their fiber sums over $\chi_0$ are equal.
-/
theorem algHom_spectral_isolation_domain {R A I J : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A] [DecidableEq (A →ₐ[R] R)]
    (sI : Finset I) (sJ : Finset J)
    (χI : I → (A →ₐ[R] R)) (χJ : J → (A →ₐ[R] R))
    (c : I → R) (d : J → R)
    (htrace : ∀ h : A, ∑ i ∈ sI, c i * χI i h = ∑ j ∈ sJ, d j * χJ j h)
    (χ₀ : A →ₐ[R] R) :
    ∑ i ∈ sI.filter (fun i ↦ χI i = χ₀), c i =
      ∑ j ∈ sJ.filter (fun j ↦ χJ j = χ₀), d j := by
  let S : Finset (A →ₐ[R] R) := sI.image χI ∪ sJ.image χJ
  obtain ⟨h, hχ₀_ne, hvan⟩ := exists_algHom_separator_domain S χ₀
  have hlhs : ∑ i ∈ sI, c i * χI i h =
      (∑ i ∈ sI.filter (fun i ↦ χI i = χ₀), c i) * χ₀ h := by
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hEq : χI i = χ₀; · simp [hEq]
    · simp [hEq, hvan _ (Finset.mem_union_left _ (Finset.mem_image_of_mem χI hi)) hEq]
  have hrhs : ∑ j ∈ sJ, d j * χJ j h =
      (∑ j ∈ sJ.filter (fun j ↦ χJ j = χ₀), d j) * χ₀ h := by
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hEq : χJ j = χ₀; · simp [hEq]
    · simp [hEq, hvan _ (Finset.mem_union_right _ (Finset.mem_image_of_mem χJ hj)) hEq]
  have heq := htrace h; rw [hlhs, hrhs] at heq; exact mul_right_cancel₀ hχ₀_ne heq

/-- **Artin–Dedekind Linear Independence over Integral Domains**: distinct $R$-algebra characters
$A \to_R R$ over any commutative integral domain $R$ are $R$-linearly independent. -/
theorem sum_algHom_eq_zero_imp_coeff_zero_domain {R A I : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A]
    (sI : Finset I) (χI : I → (A →ₐ[R] R)) (c : I → R)
    (hinj : Set.InjOn χI sI)
    (hzero : ∀ h : A, ∑ i ∈ sI, c i * χI i h = 0) :
    ∀ i ∈ sI, c i = 0 := by
  classical
  intro i hi
  have hiso := algHom_spectral_isolation_domain sI (∅ : Finset Empty) χI Empty.elim c Empty.elim
    (fun h ↦ by simpa using hzero h) (χI i)
  have hfilt : sI.filter (fun i' ↦ χI i' = χI i) = {i} := by
    ext i'; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hi', hEq⟩ ↦ hinj hi' hi hEq, fun hEq ↦ by subst hEq; exact ⟨hi, rfl⟩⟩
  rwa [hfilt, Finset.sum_singleton, Finset.filter_empty, Finset.sum_empty] at hiso

/-- **Global Unramified Spherical Hecke Spectral Isolation over Integral Domains**: over any
commutative integral domain $R$, any trace identity comparing unitary spherical Hecke characters
pulled back along `globalHeckeTransfer splitting n η` with $\mathrm{GL}_n$ spherical Hecke
characters forces exact fiber-sum equality over every target Satake family $s_0$. -/
theorem globalHecke_spectral_isolation_domain {Place : Type*}
    {splitting : Place → PlaceSplitting} {n : ℕ}
    {R : Type*} [CommRing R] [IsDomain R] {η : Rˣ} {UIdx TIdx : Type*}
    [DecidableEq (GLSatakeFamily splitting n R)]
    (uDisc : Finset UIdx) (tDisc : Finset TIdx)
    (uSatake : UIdx → UnitarySatakeFamily splitting n R)
    (tSatake : TIdx → GLSatakeFamily splitting n R)
    (c : UIdx → R) (d : TIdx → R)
    (htrace : ∀ f : GlobalSphericalHecke splitting n R,
      ∑ i ∈ uDisc, c i * evalUnitaryHecke R (uSatake i) (globalHeckeTransfer splitting n η f) =
        ∑ j ∈ tDisc, d j * evalGLHecke R (tSatake j) f)
    (s₀ : GLSatakeFamily splitting n R) :
    ∑ i ∈ uDisc.filter (fun i ↦ globalUnramifiedBaseChange splitting n η (uSatake i) = s₀), c i =
      ∑ j ∈ tDisc.filter (fun j ↦ tSatake j = s₀), d j := by
  classical
  have htrace' : ∀ f : GlobalSphericalHecke splitting n R,
      ∑ i ∈ uDisc,
          c i * evalGLHecke R (globalUnramifiedBaseChange splitting n η (uSatake i)) f =
        ∑ j ∈ tDisc, d j * evalGLHecke R (tSatake j) f := fun f ↦ by
    rw [← htrace f]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdual := AlgHom.congr_fun
      (evalUnitaryBaseChangeHecke_eq_evalGLHecke (splitting := splitting) (n := n)
        η (uSatake i)) f
    simpa only [evalUnitaryBaseChangeHecke_apply] using congrArg (c i * ·) hdual.symm
  have hiso := algHom_spectral_isolation_domain uDisc tDisc
    (fun i ↦ evalGLHecke R (globalUnramifiedBaseChange splitting n η (uSatake i)))
    (fun j ↦ evalGLHecke R (tSatake j)) c d htrace' (evalGLHecke R s₀)
  have hu : uDisc.filter (fun i ↦
      evalGLHecke R (globalUnramifiedBaseChange splitting n η (uSatake i)) = evalGLHecke R s₀) =
      uDisc.filter (fun i ↦ globalUnramifiedBaseChange splitting n η (uSatake i) = s₀) := by
    ext i; simp only [Finset.mem_filter, evalGLHecke_injective.eq_iff]
  have ht : tDisc.filter (fun j ↦ evalGLHecke R (tSatake j) = evalGLHecke R s₀) =
      tDisc.filter (fun j ↦ tSatake j = s₀) := by
    ext j; simp only [Finset.mem_filter, evalGLHecke_injective.eq_iff]
  rwa [hu, ht] at hiso

end ArtinDedekindSpectralIsolation

/-! ### Section 4: Stabilized Twisted Trace Comparison Outside `liftBadPlaces` -/

section StabilizedTwistedTraceComparison

/-- Unramified CM place pairs $(v, w)$ outside `liftBadPlaces E S₀` and $S_E$ with $w \mid v$ and
$\bar{w} \notin S_E$. -/
@[ext]
structure CMUnramifiedPlace (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (S₀ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E))))
    (S_E : Finset (HeightOneSpectrum (𝓞 E))) where
  /-- Underlying prime of $\mathcal{O}_{E^+}$. -/
  basePlace : HeightOneSpectrum (𝓞 (maximalRealSubfield E))
  /-- Chosen prime of $\mathcal{O}_E$ lying over `basePlace`. -/
  cmPlace : HeightOneSpectrum (𝓞 E)
  /-- `cmPlace` lies over `basePlace`. -/
  liesOver : cmPlace.asIdeal.LiesOver basePlace.asIdeal
  /-- `cmPlace` lies outside `liftBadPlaces E S₀`. -/
  notMem_liftBadPlaces : cmPlace ∉ liftBadPlaces E S₀
  /-- `cmPlace` lies outside $S_E$. -/
  notMem_badSet : cmPlace ∉ S_E
  /-- `conjPrime E cmPlace` lies outside $S_E$. -/
  conjPrime_notMem_badSet : conjPrime E cmPlace ∉ S_E

/-- Canonical `PlaceSplitting` assignment on `CMUnramifiedPlace E S₀ S_E`: `.split` when
$w \neq \bar{w}$ and `.inert` otherwise. -/
def cmUnramifiedSplitting (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (S₀ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E))))
    (S_E : Finset (HeightOneSpectrum (𝓞 E)))
    (p : CMUnramifiedPlace E S₀ S_E) : PlaceSplitting :=
  @ite _ (p.cmPlace ≠ conjPrime E p.cmPlace) (Classical.propDecidable _) .split .inert

/-- Split-place characterization for `cmUnramifiedSplitting E S₀ S_E`. -/
@[simp, grind =]
theorem cmUnramifiedSplitting_eq_split_iff {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {S₀ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))}
    {S_E : Finset (HeightOneSpectrum (𝓞 E))}
    (p : CMUnramifiedPlace E S₀ S_E) :
    cmUnramifiedSplitting E S₀ S_E p = .split ↔ p.cmPlace ≠ conjPrime E p.cmPlace := by
  simp [cmUnramifiedSplitting]

/-- Bridge identifying `ConjugateSelfDualBaseChange.glSatakeInvLPoly` on `charOfTuple α` with
`AutomorphicForm.unramifiedSatakeInvPoly`. -/
theorem glSatakeInvLPoly_charOfTuple_eq_unramifiedSatakeInvPoly {n : ℕ} (α : Fin n → ℂˣ) :
    glSatakeInvLPoly (SatakeOrbit.mk (W := Equiv.Perm (Fin n)) (charOfTuple α)) =
      unramifiedSatakeInvPoly (fun j ↦ (α j : ℂ)) := by
  rw [glSatakeInvLPoly_mk, satakeInvLPoly_def, unramifiedSatakeInvPoly_def]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [charOfTuple_stdCoweight]

/-- **Stabilized Spectral Isolation Outside `liftBadPlaces E S₀`**: if a stabilized trace identity
holds on `GlobalSphericalHecke (cmUnramifiedSplitting E S₀ S_E) n ℂ` with non-negative real unitary
spectral multiplicities $c(i) \ge 0$ and $c(i_0) > 0$, then there exists a contributing twisted
discrete constituent $j_0 \in \mathrm{tDisc}$ with $d(j_0) \neq 0$ matching
$\chi_{\mathrm{BC}(i_0)}$ at all unramified places and matching `unramifiedSatakeInvPoly` at every
split place $p$ ($w \neq \bar{w}$, $v \notin S_0$, $w, \bar{w} \notin S_E$). -/
theorem exists_twistedDiscrete_of_stabilizedTrace_outside_liftBadPlaces
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n : ℕ}
    (S₀ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E))))
    (S_E : Finset (HeightOneSpectrum (𝓞 E)))
    {η : ℂˣ} (hη : η ^ 2 = 1)
    {UIdx TIdx : Type*}
    (uDisc : Finset UIdx) (tDisc : Finset TIdx)
    (uSatake : UIdx → UnitarySatakeFamily (cmUnramifiedSplitting E S₀ S_E) n ℂ)
    (tSatake : TIdx → GLSatakeFamily (cmUnramifiedSplitting E S₀ S_E) n ℂ)
    (c : UIdx → ℝ) (d : TIdx → ℂ)
    (hc_nonneg : ∀ i ∈ uDisc, 0 ≤ c i)
    {i₀ : UIdx} (hi₀ : i₀ ∈ uDisc) (hc_pos : 0 < c i₀)
    (htrace : ∀ f : GlobalSphericalHecke (cmUnramifiedSplitting E S₀ S_E) n ℂ,
      ∑ i ∈ uDisc,
          (c i : ℂ) *
            evalUnitaryHecke ℂ (uSatake i)
              (globalHeckeTransfer (cmUnramifiedSplitting E S₀ S_E) n η f) =
        ∑ j ∈ tDisc, d j * evalGLHecke ℂ (tSatake j) f) :
    ∃ j₀ ∈ tDisc,
      d j₀ ≠ 0 ∧
      evalGLHecke ℂ (tSatake j₀) =
        (evalUnitaryHecke ℂ (uSatake i₀)).comp
          (globalHeckeTransfer (cmUnramifiedSplitting E S₀ S_E) n η) ∧
      tSatake j₀ = globalUnramifiedBaseChange (cmUnramifiedSplitting E S₀ S_E) n η (uSatake i₀) ∧
      IsGlobalConjugateSelfDual (tSatake j₀) ∧
      ∀ (p : CMUnramifiedPlace E S₀ S_E)
        (hp_sp : cmUnramifiedSplitting E S₀ S_E p = .split)
        (α_sp β_w β_cw : Fin n → ℂˣ),
        cast (congrArg (LocalUnitarySatake n ℂ) hp_sp) (uSatake i₀ p) =
          SatakeOrbit.mk (W := Equiv.Perm (Fin n)) (charOfTuple α_sp) →
        cast (congrArg (LocalGLSatake n ℂ) hp_sp) (tSatake j₀ p) =
          (SatakeOrbit.mk (W := Equiv.Perm (Fin n)) (charOfTuple β_w),
           SatakeOrbit.mk (W := Equiv.Perm (Fin n)) (charOfTuple β_cw)) →
        unramifiedSatakeInvPoly (fun k ↦ (β_w k : ℂ)) =
          unramifiedSatakeInvPoly (fun k ↦ (α_sp k : ℂ)) ∧
        unramifiedSatakeInvPoly (fun k ↦ (β_cw k : ℂ)) =
          unramifiedSatakeInvPoly (fun k ↦ (((α_sp k)⁻¹ : ℂˣ) : ℂ)) := by
  classical
  let sp := cmUnramifiedSplitting E S₀ S_E
  let s₀ := globalUnramifiedBaseChange sp n η (uSatake i₀)
  have hiso := globalHecke_spectral_isolation_domain uDisc tDisc uSatake tSatake
    (fun i ↦ (c i : ℂ)) d htrace s₀
  have hi₀_filt : i₀ ∈ uDisc.filter (fun i ↦ globalUnramifiedBaseChange sp n η (uSatake i) = s₀) :=
    Finset.mem_filter.mpr ⟨hi₀, rfl⟩
  have hsum_pos : 0 < ∑ i ∈ uDisc.filter
      (fun i ↦ globalUnramifiedBaseChange sp n η (uSatake i) = s₀), c i :=
    lt_of_lt_of_le hc_pos (Finset.single_le_sum
      (fun i hi ↦ hc_nonneg i (Finset.mem_filter.mp hi).1) hi₀_filt)
  have hsum_ne : (∑ i ∈ uDisc.filter
      (fun i ↦ globalUnramifiedBaseChange sp n η (uSatake i) = s₀), (c i : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_sum]; exact Complex.ofReal_ne_zero.mpr hsum_pos.ne'
  rw [hiso] at hsum_ne
  obtain ⟨j₀, hj₀_filt, hdj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  obtain ⟨hj₀_mem, hj₀_eq⟩ := Finset.mem_filter.mp hj₀_filt
  have heval_eq : evalGLHecke ℂ (tSatake j₀) =
      (evalUnitaryHecke ℂ (uSatake i₀)).comp (globalHeckeTransfer sp n η) := by
    rw [hj₀_eq]
    refine AlgHom.ext fun f ↦ ?_
    have hdual := AlgHom.congr_fun (evalUnitaryBaseChangeHecke_eq_evalGLHecke η (uSatake i₀)) f
    simpa only [evalUnitaryBaseChangeHecke_apply, AlgHom.comp_apply] using hdual.symm
  refine ⟨j₀, hj₀_mem, hdj₀_ne, heval_eq, hj₀_eq,
    by rw [hj₀_eq]; exact isGlobalConjugateSelfDual_globalUnramifiedBaseChange hη (uSatake i₀),
    ?_⟩
  intro p hp_sp α_sp β_w β_cw hu_sp ht_sp
  have hcast_bc : ∀ (t : PlaceSplitting) (ht : t = .split) (u : LocalUnitarySatake n ℂ t)
      (g : LocalGLSatake n ℂ t), g = localBaseChange n η t u →
      cast (congrArg (LocalGLSatake n ℂ) ht) g =
        splitBaseChangeSatake (cast (congrArg (LocalUnitarySatake n ℂ) ht) u) := by
    rintro _ rfl u g rfl
    simp only [cast_eq, localBaseChange_split]
  have hloc : tSatake j₀ p = localBaseChange n η (sp p) (uSatake i₀ p) :=
    (congrFun hj₀_eq p).trans (globalUnramifiedBaseChange_apply sp n η (uSatake i₀) p)
  have hpair := hcast_bc (sp p) hp_sp (uSatake i₀ p) (tSatake j₀ p) hloc
  rw [ht_sp, hu_sp] at hpair
  have hfst : SatakeOrbit.mk (W := Equiv.Perm (Fin n)) (charOfTuple β_w) =
      SatakeOrbit.mk (W := Equiv.Perm (Fin n)) (charOfTuple α_sp) := by
    simpa only [splitBaseChangeSatake_fst] using congrArg Prod.fst hpair
  have hsnd : SatakeOrbit.mk (W := Equiv.Perm (Fin n)) (charOfTuple β_cw) =
      glSatakeDual (SatakeOrbit.mk (W := Equiv.Perm (Fin n)) (charOfTuple α_sp)) := by
    simpa only [splitBaseChangeSatake_snd] using congrArg Prod.snd hpair
  have hdual_tuple : glSatakeDual (SatakeOrbit.mk (W := Equiv.Perm (Fin n)) (charOfTuple α_sp)) =
      SatakeOrbit.mk (W := Equiv.Perm (Fin n)) (charOfTuple fun k ↦ (α_sp k)⁻¹) := by
    rw [glSatakeDual_mk]; congr 1; apply MonoidHom.ext; intro ν
    change (charOfTuple α_sp ν)⁻¹ = charOfTuple (fun k ↦ (α_sp k)⁻¹) ν
    rw [charOfTuple_apply, charOfTuple_apply, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ (inv_zpow (α_sp k) _).symm
  rw [hdual_tuple] at hsnd
  exact ⟨by rw [← glSatakeInvLPoly_charOfTuple_eq_unramifiedSatakeInvPoly,
      ← glSatakeInvLPoly_charOfTuple_eq_unramifiedSatakeInvPoly, hfst],
    by rw [← glSatakeInvLPoly_charOfTuple_eq_unramifiedSatakeInvPoly,
      ← glSatakeInvLPoly_charOfTuple_eq_unramifiedSatakeInvPoly, hsnd]⟩

/-- **Stabilized Endoscopic Cancellation to Principal Simple Trace Identity**: in any
`StabilizedTraceComparison` over a $\mathbb{Q}$-algebra $K$, when lower-rank pure-standard sections
exist and the proper endoscopic terms of $\phi$ match those of $f$ with $\phi^+ = f$ and
$\phi^- = 0$, the twisted elliptic trace satisfies $2 I_{\mathrm{ell}}^{\mathrm{GL}_n, \theta}(\phi)
= I_{\mathrm{ell}}^{U(n)}(f)$. -/
theorem stabilizedTrace_principal_of_endoscopic_matching {K : Type*} [CommRing K] [Algebra ℚ K]
    {TestU TestGL : ℕ → Type*}
    (T : StabilizedTraceComparison K TestU TestGL) {n : ℕ} (hn : 1 ≤ n)
    (lift : ∀ k, 1 ≤ k → k < n → TestU k → TestGL k)
    (hstd : ∀ k (hk : 1 ≤ k) (hkn : k < n) (g : TestU k),
      T.transferStd k (lift k hk hkn g) = g)
    (htw : ∀ k (hk : 1 ≤ k) (hkn : k < n) (g : TestU k),
      T.transferTw k (lift k hk hkn g) = T.zeroU k)
    (hvan : ∀ k (hk : 1 ≤ k) (hkn : k < n) (g : TestU k),
      T.HasVanishingProperTransferGL (lift k hk hkn g))
    {φ : TestGL n} {f : TestU n}
    (hpos : T.transferStd n φ = f) (hneg : T.transferTw n φ = T.zeroU n)
    (hzero_ell : T.ellipticU n (T.zeroU n) = 0)
    (hmatch : ∀ p : ProperEndoscopicSplit n,
      T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferGL p φ).1) *
          T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferGL p φ).2) =
        (1 / 2 : ℚ) •
          (T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferU p f).1) *
            T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferU p f).2)) +
        (1 / 2 : ℚ) •
          (T.twistedGL p.1.1 (lift p.1.1 p.2.1 p.fst_lt (T.endoTransferU p (T.zeroU n)).1) *
            T.twistedGL p.1.2 (lift p.1.2 p.2.2.1 p.snd_lt (T.endoTransferU p (T.zeroU n)).2))) :
    (2 : K) * T.twistedGL n φ = T.ellipticU n f := by
  have hhalf := T.twistedGL_eq_half_ellipticU_sum_of_matching hn lift hstd htw hvan hpos hneg hmatch
  rw [hzero_ell, smul_zero, add_zero] at hhalf
  rw [hhalf, Algebra.smul_def, ← mul_assoc]
  have h2 : (2 : K) * algebraMap ℚ K (1 / 2) = 1 := by
    have hc2 : (2 : K) = algebraMap ℚ K 2 := (map_ofNat (algebraMap ℚ K) 2).symm
    rw [hc2, ← map_mul]; norm_num
  rw [h2, one_mul]

end StabilizedTwistedTraceComparison

/-! ### Section 5: Endoscopic Rank-Partition Gluing -/

section EndoscopicRankPartitionGluing

private abbrev glContRep (E : Type*) [Field E] [NumberField E] (m : ℕ) (V : Type u)
    (hN : NormedAddCommGroup V)
    (_hI : @InnerProductSpace ℂ V _ hN.toSeminormedAddCommGroup) : Type _ :=
  ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 E) E)) V

private abbrev isGluedSummand (E : Type*) [Field E] [NumberField E] {m : ℕ} {V : Type u}
    (hN : NormedAddCommGroup V)
    (hI : @InnerProductSpace ℂ V _ hN.toSeminormedAddCommGroup)
    (_hC : @CompleteSpace V hN.toUniformSpace)
    (ω : HeckeCharacter E) (π : glContRep E m V hN hI)
    (S_E : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin m → ℂˣ) : Prop :=
  IsUnitaryCuspidalAutomorphicRep ω π ∧
    ∀ w ∉ S_E, HasUnramifiedSatakeParameter π w (α w)

/-- **Endoscopic Rank-Partition Gluing of Conjugate-Self-Dual Isobaric Transfers**: given two
conjugate-self-dual isobaric base-change transfers of ranks $n_1$ and $n_2$ over a CM field $E$,
gluing along `finSumFinEquiv : Fin r₁ ⊕ Fin r₂ ≃ Fin (r₁ + r₂)` produces a rank-$(n_1 + n_2)$
conjugate-self-dual isobaric transfer preserving total rank, summand cuspidality, permutation
symmetry, split-place Euler product factorization, and proper-split exclusion $r_1 + r_2 \neq 1$
whenever $n_1, n_2 \ge 1$. -/
theorem exists_glued_isobaricBaseChange
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n₁ n₂ : ℕ}
    {S₀ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))}
    {α_split₁ : ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
      (w : HeightOneSpectrum (𝓞 E)),
      w.asIdeal.LiesOver v.asIdeal → w ≠ conjPrime E w → v ∉ S₀ → Fin n₁ → ℂˣ}
    {α_split₂ : ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
      (w : HeightOneSpectrum (𝓞 E)),
      w.asIdeal.LiesOver v.asIdeal → w ≠ conjPrime E w → v ∉ S₀ → Fin n₂ → ℂˣ}
    {α_split : ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
      (w : HeightOneSpectrum (𝓞 E)),
      w.asIdeal.LiesOver v.asIdeal → w ≠ conjPrime E w → v ∉ S₀ → Fin (n₁ + n₂) → ℂˣ}
    (hsplit_mul : ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
      (w : HeightOneSpectrum (𝓞 E))
      (hw : w.asIdeal.LiesOver v.asIdeal) (hsp : w ≠ conjPrime E w) (hv : v ∉ S₀),
      unramifiedSatakeInvPoly (fun j ↦ (α_split v w hw hsp hv j : ℂ)) =
        unramifiedSatakeInvPoly (fun j ↦ (α_split₁ v w hw hsp hv j : ℂ)) *
          unramifiedSatakeInvPoly (fun j ↦ (α_split₂ v w hw hsp hv j : ℂ)))
    {r₁ : ℕ} {m₁ : Fin r₁ → ℕ} {H₁ : Fin r₁ → Type u}
    (hNorm₁ : ∀ i, NormedAddCommGroup (H₁ i))
    (hInner₁ : ∀ i, InnerProductSpace ℂ (H₁ i))
    (hComp₁ : ∀ i, CompleteSpace (H₁ i))
    (ω₁ : Fin r₁ → HeckeCharacter E)
    (πE₁ : ∀ i,
      let _ := hNorm₁ i
      let _ := hInner₁ i
      ContRepresentation ℂ (GL (Fin (m₁ i)) (AdeleRing (𝓞 E) E)) (H₁ i))
    (σ₁ : Fin r₁ → ℝ)
    (S_E₁ : Finset (HeightOneSpectrum (𝓞 E)))
    (α_E₁ : ∀ i, HeightOneSpectrum (𝓞 E) → Fin (m₁ i) → ℂˣ)
    (τ_perm₁ : Equiv.Perm (Fin r₁))
    (hrank₁ : (∑ i : Fin r₁, m₁ i) = n₁)
    (hcusp₁ : ∀ i : Fin r₁,
      let _ := hNorm₁ i
      let _ := hInner₁ i
      let _ := hComp₁ i
      IsUnitaryCuspidalAutomorphicRep (ω₁ i) (πE₁ i) ∧
      ∀ w ∉ S_E₁, HasUnramifiedSatakeParameter (πE₁ i) w (α_E₁ i w))
    (hcsd₁ : ∀ i : Fin r₁,
      m₁ (τ_perm₁ i) = m₁ i ∧
      σ₁ (τ_perm₁ i) = -σ₁ i ∧
      ∀ w ∉ S_E₁, conjPrime E w ∉ S_E₁ →
        unramifiedSatakeInvPoly (fun k ↦ (α_E₁ (τ_perm₁ i) (conjPrime E w) k : ℂ)) =
          unramifiedSatakeInvPoly (fun k ↦ (((α_E₁ i w k)⁻¹ : ℂˣ) : ℂ)))
    (hsp_eq₁ : ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
      (w : HeightOneSpectrum (𝓞 E))
      (hw : w.asIdeal.LiesOver v.asIdeal) (hsp : w ≠ conjPrime E w) (hv : v ∉ S₀),
      w ∉ S_E₁ →
        (∏ i : Fin r₁, unramifiedSatakeInvPoly (fun k ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ₁ i : ℂ))) * (α_E₁ i w k : ℂ))) =
          unramifiedSatakeInvPoly (fun j ↦ (α_split₁ v w hw hsp hv j : ℂ)))
    {r₂ : ℕ} {m₂ : Fin r₂ → ℕ} {H₂ : Fin r₂ → Type u}
    (hNorm₂ : ∀ j, NormedAddCommGroup (H₂ j))
    (hInner₂ : ∀ j, InnerProductSpace ℂ (H₂ j))
    (hComp₂ : ∀ j, CompleteSpace (H₂ j))
    (ω₂ : Fin r₂ → HeckeCharacter E)
    (πE₂ : ∀ j,
      let _ := hNorm₂ j
      let _ := hInner₂ j
      ContRepresentation ℂ (GL (Fin (m₂ j)) (AdeleRing (𝓞 E) E)) (H₂ j))
    (σ₂ : Fin r₂ → ℝ)
    (S_E₂ : Finset (HeightOneSpectrum (𝓞 E)))
    (α_E₂ : ∀ j, HeightOneSpectrum (𝓞 E) → Fin (m₂ j) → ℂˣ)
    (τ_perm₂ : Equiv.Perm (Fin r₂))
    (hrank₂ : (∑ j : Fin r₂, m₂ j) = n₂)
    (hcusp₂ : ∀ j : Fin r₂,
      let _ := hNorm₂ j
      let _ := hInner₂ j
      let _ := hComp₂ j
      IsUnitaryCuspidalAutomorphicRep (ω₂ j) (πE₂ j) ∧
      ∀ w ∉ S_E₂, HasUnramifiedSatakeParameter (πE₂ j) w (α_E₂ j w))
    (hcsd₂ : ∀ j : Fin r₂,
      m₂ (τ_perm₂ j) = m₂ j ∧
      σ₂ (τ_perm₂ j) = -σ₂ j ∧
      ∀ w ∉ S_E₂, conjPrime E w ∉ S_E₂ →
        unramifiedSatakeInvPoly (fun k ↦ (α_E₂ (τ_perm₂ j) (conjPrime E w) k : ℂ)) =
          unramifiedSatakeInvPoly (fun k ↦ (((α_E₂ j w k)⁻¹ : ℂˣ) : ℂ)))
    (hsp_eq₂ : ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
      (w : HeightOneSpectrum (𝓞 E))
      (hw : w.asIdeal.LiesOver v.asIdeal) (hsp : w ≠ conjPrime E w) (hv : v ∉ S₀),
      w ∉ S_E₂ →
        (∏ j : Fin r₂, unramifiedSatakeInvPoly (fun k ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ₂ j : ℂ))) * (α_E₂ j w k : ℂ))) =
          unramifiedSatakeInvPoly (fun j ↦ (α_split₂ v w hw hsp hv j : ℂ))) :
    ∃ (r : ℕ) (m : Fin r → ℕ)
      (H : Fin r → Type u)
      (hNorm : ∀ i, NormedAddCommGroup (H i))
      (hInner : ∀ i, InnerProductSpace ℂ (H i))
      (hComp : ∀ i, CompleteSpace (H i))
      (ω : Fin r → HeckeCharacter E)
      (πE : ∀ i,
        let _ := hNorm i
        let _ := hInner i
        ContRepresentation ℂ (GL (Fin (m i)) (AdeleRing (𝓞 E) E)) (H i))
      (σ : Fin r → ℝ)
      (S_E : Finset (HeightOneSpectrum (𝓞 E)))
      (α_E : ∀ i, HeightOneSpectrum (𝓞 E) → Fin (m i) → ℂˣ)
      (τ_perm : Equiv.Perm (Fin r)),
      r = r₁ + r₂ ∧
      (∑ i : Fin r, m i) = n₁ + n₂ ∧
      (∀ i : Fin r,
        let _ := hNorm i
        let _ := hInner i
        let _ := hComp i
        IsUnitaryCuspidalAutomorphicRep (ω i) (πE i) ∧
        ∀ w ∉ S_E, HasUnramifiedSatakeParameter (πE i) w (α_E i w)) ∧
      (∀ i : Fin r,
        m (τ_perm i) = m i ∧
        σ (τ_perm i) = -σ i ∧
        ∀ w ∉ S_E, conjPrime E w ∉ S_E →
          unramifiedSatakeInvPoly (fun k ↦ (α_E (τ_perm i) (conjPrime E w) k : ℂ)) =
            unramifiedSatakeInvPoly (fun k ↦ (((α_E i w k)⁻¹ : ℂˣ) : ℂ))) ∧
      (∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
        (w : HeightOneSpectrum (𝓞 E))
        (hw : w.asIdeal.LiesOver v.asIdeal)
        (hsplit : w ≠ conjPrime E w)
        (hv : v ∉ S₀),
        w ∉ S_E →
          (∏ i : Fin r, unramifiedSatakeInvPoly (fun k ↦
            ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ))) * (α_E i w k : ℂ))) =
            unramifiedSatakeInvPoly (fun j ↦ (α_split v w hw hsplit hv j : ℂ))) ∧
      (1 ≤ n₁ → 1 ≤ n₂ → r ≠ 1) := by
  classical
  let e : Fin r₁ ⊕ Fin r₂ ≃ Fin (r₁ + r₂) := finSumFinEquiv
  let mS : Fin r₁ ⊕ Fin r₂ → ℕ := fun s ↦ Sum.casesOn s m₁ m₂
  let HS : Fin r₁ ⊕ Fin r₂ → Type u := fun s ↦ Sum.casesOn s H₁ H₂
  let hNormS : ∀ s, NormedAddCommGroup (HS s) := fun s ↦ Sum.casesOn s hNorm₁ hNorm₂
  let hInnerS : ∀ s, @InnerProductSpace ℂ (HS s) _ (hNormS s).toSeminormedAddCommGroup :=
    fun s ↦ Sum.casesOn s hInner₁ hInner₂
  let hCompS : ∀ s, @CompleteSpace (HS s) (hNormS s).toUniformSpace :=
    fun s ↦ Sum.casesOn s hComp₁ hComp₂
  let ωS : Fin r₁ ⊕ Fin r₂ → HeckeCharacter E := fun s ↦ Sum.casesOn s ω₁ ω₂
  let πES : ∀ s, glContRep E (mS s) (HS s) (hNormS s) (hInnerS s) := fun s ↦
    match s with
    | Sum.inl i => πE₁ i
    | Sum.inr j => πE₂ j
  let σS : Fin r₁ ⊕ Fin r₂ → ℝ := fun s ↦ Sum.casesOn s σ₁ σ₂
  let S_E : Finset (HeightOneSpectrum (𝓞 E)) := S_E₁ ∪ S_E₂
  let α_ES : ∀ s, HeightOneSpectrum (𝓞 E) → Fin (mS s) → ℂˣ :=
    fun s ↦ Sum.casesOn s α_E₁ α_E₂
  let τS : Equiv.Perm (Fin r₁ ⊕ Fin r₂) := Equiv.Perm.sumCongr τ_perm₁ τ_perm₂
  let m : Fin (r₁ + r₂) → ℕ := fun k ↦ mS (e.symm k)
  let H : Fin (r₁ + r₂) → Type u := fun k ↦ HS (e.symm k)
  let hNorm : ∀ k, NormedAddCommGroup (H k) := fun k ↦ hNormS (e.symm k)
  let hInner : ∀ k, @InnerProductSpace ℂ (H k) _ (hNorm k).toSeminormedAddCommGroup :=
    fun k ↦ hInnerS (e.symm k)
  let hComp : ∀ k, @CompleteSpace (H k) (hNorm k).toUniformSpace := fun k ↦ hCompS (e.symm k)
  let ω : Fin (r₁ + r₂) → HeckeCharacter E := fun k ↦ ωS (e.symm k)
  let πE : ∀ k, glContRep E (m k) (H k) (hNorm k) (hInner k) := fun k ↦ πES (e.symm k)
  let σ : Fin (r₁ + r₂) → ℝ := fun k ↦ σS (e.symm k)
  let α_E : ∀ k, HeightOneSpectrum (𝓞 E) → Fin (m k) → ℂˣ := fun k ↦ α_ES (e.symm k)
  let τ_perm : Equiv.Perm (Fin (r₁ + r₂)) := e.symm.trans (τS.trans e)
  have hcuspS : ∀ s : Fin r₁ ⊕ Fin r₂,
      isGluedSummand E (hNormS s) (hInnerS s) (hCompS s) (ωS s) (πES s) S_E (α_ES s) := fun s ↦
    match s with
    | Sum.inl i => ⟨(hcusp₁ i).1,
        fun w hw ↦ (hcusp₁ i).2 w (fun hm ↦ hw (Finset.mem_union_left _ hm))⟩
    | Sum.inr j => ⟨(hcusp₂ j).1,
        fun w hw ↦ (hcusp₂ j).2 w (fun hm ↦ hw (Finset.mem_union_right _ hm))⟩
  have hcsdS : ∀ s : Fin r₁ ⊕ Fin r₂,
      mS (τS s) = mS s ∧
      σS (τS s) = -σS s ∧
      ∀ w ∉ S_E, conjPrime E w ∉ S_E →
        unramifiedSatakeInvPoly
            (fun l : Fin (mS (τS s)) ↦ Units.val (α_ES (τS s) (conjPrime E w) l)) =
          unramifiedSatakeInvPoly
            (fun l : Fin (mS s) ↦ Units.val (α_ES s w l)⁻¹) := fun s ↦
    match s with
    | Sum.inl i => ⟨(hcsd₁ i).1, (hcsd₁ i).2.1, fun w hw hcw ↦ (hcsd₁ i).2.2 w
        (fun hm ↦ hw (Finset.mem_union_left _ hm))
        (fun hm ↦ hcw (Finset.mem_union_left _ hm))⟩
    | Sum.inr j => ⟨(hcsd₂ j).1, (hcsd₂ j).2.1, fun w hw hcw ↦ (hcsd₂ j).2.2 w
        (fun hm ↦ hw (Finset.mem_union_right _ hm))
        (fun hm ↦ hcw (Finset.mem_union_right _ hm))⟩
  refine ⟨r₁ + r₂, m, H, hNorm, hInner, hComp, ω, πE, σ, S_E, α_E, τ_perm, rfl, ?_,
    fun k ↦ hcuspS (e.symm k), ?_, ?_, ?_⟩
  · rw [← Equiv.sum_comp e m, Fintype.sum_sum_type]
    have hs1 : (∑ i : Fin r₁, m (e (Sum.inl i))) = ∑ i : Fin r₁, m₁ i :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [m]; rw [e.symm_apply_apply]
    have hs2 : (∑ j : Fin r₂, m (e (Sum.inr j))) = ∑ j : Fin r₂, m₂ j :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [m]; rw [e.symm_apply_apply]
    rw [hs1, hs2, hrank₁, hrank₂]
  · intro k
    change (fun s' ↦ mS s' = mS (e.symm k) ∧ σS s' = -σS (e.symm k) ∧
        ∀ w ∉ S_E, conjPrime E w ∉ S_E →
          unramifiedSatakeInvPoly
              (fun l : Fin (mS s') ↦ Units.val (α_ES s' (conjPrime E w) l)) =
            unramifiedSatakeInvPoly
              (fun l : Fin (mS (e.symm k)) ↦ Units.val (α_ES (e.symm k) w l)⁻¹))
      (e.symm (τ_perm k))
    have he_τ : e.symm (τ_perm k) = τS (e.symm k) := e.symm_apply_apply (τS (e.symm k))
    rw [he_τ]
    exact hcsdS (e.symm k)
  · intro v w hw hsplit hv hw_SE
    let polyS : Fin r₁ ⊕ Fin r₂ → ℂ[X] := fun s ↦
      unramifiedSatakeInvPoly (fun l : Fin (mS s) ↦
        ((Ideal.absNorm w.asIdeal : ℂ) ^ (-Complex.ofReal (σS s))) * Units.val (α_ES s w l))
    change (∏ k : Fin (r₁ + r₂), polyS (e.symm k)) = _
    rw [← Equiv.prod_comp e (fun k ↦ polyS (e.symm k))]
    simp_rw [e.symm_apply_apply]
    rw [Fintype.prod_sum_type]
    change (∏ i : Fin r₁, unramifiedSatakeInvPoly (fun k ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ₁ i : ℂ))) * (α_E₁ i w k : ℂ))) *
        (∏ j : Fin r₂, unramifiedSatakeInvPoly (fun k ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ₂ j : ℂ))) * (α_E₂ j w k : ℂ))) = _
    rw [hsp_eq₁ v w hw hsplit hv (fun hm ↦ hw_SE (Finset.mem_union_left _ hm)),
      hsp_eq₂ v w hw hsplit hv (fun hm ↦ hw_SE (Finset.mem_union_right _ hm)),
      hsplit_mul v w hw hsplit hv]
  · intro hn₁ hn₂ hr1
    have hr₁_pos : 1 ≤ r₁ := by
      by_contra hr₁0; have h0 : r₁ = 0 := by omega
      subst h0; simp at hrank₁; omega
    have hr₂_pos : 1 ≤ r₂ := by
      by_contra hr₂0; have h0 : r₂ = 0 := by omega
      subst h0; simp at hrank₂; omega
    omega

end EndoscopicRankPartitionGluing

/-! ### Section 6: Hypothesis-Sharpness Counterexamples -/

section HypothesisSharpness

/-- **Sharpness of Single-Summand Hypothesis ($r = 1$) in `rank_one_shift_and_rank_of_perm`**:
for $r = 2$ and $n = 2$, there exist $m : \mathrm{Fin}\,2 \to \mathbb{N}$, $\sigma : \mathrm{Fin}\,2
\to \mathbb{R}$, and $\tau \in \mathfrak{S}_2$ satisfying $\sum_i m_i = 2$, $m_{\tau(i)} = m_i$, and
$\sigma_{\tau(i)} = -\sigma_i$, yet $\sigma_0 \neq 0$ (modeling real-shifted endoscopic Arthur
packets). -/
theorem exists_rank_two_perm_shift_ne_zero :
    ∃ (m : Fin 2 → ℕ) (σ : Fin 2 → ℝ) (τ_perm : Equiv.Perm (Fin 2)),
      (∑ i : Fin 2, m i) = 2 ∧
      (∀ i : Fin 2, m (τ_perm i) = m i) ∧
      (∀ i : Fin 2, σ (τ_perm i) = -σ i) ∧
      σ 0 ≠ 0 := by
  let m : Fin 2 → ℕ := fun _ ↦ 1
  let σ : Fin 2 → ℝ := ![1 / 2, -(1 / 2)]
  let τ_perm : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  refine ⟨m, σ, τ_perm, by norm_num [m, Fin.sum_univ_two], fun _ ↦ rfl, ?_, by norm_num [σ]⟩
  intro i
  fin_cases i
  · change σ (Equiv.swap 0 1 0) = -σ 0
    simp [σ]
  · change σ (Equiv.swap 0 1 1) = -σ 1
    simp [σ]

/-- **Sharpness of Non-Negative Multiplicities in Stabilized Spectral Isolation**: if the
non-negativity hypothesis $\forall i, 0 \le c(i)$ is omitted, two distinct spectral indices sharing
the same unramified Satake family with opposite weights $c = (+1, -1)$ satisfy the global spherical
Hecke trace identity against an empty twisted discrete spectrum ($\mathrm{tDisc} = \emptyset$) even
though $c(0) = 1 > 0$. -/
theorem exists_signed_weights_empty_twistedDiscrete
    {Place : Type*} (splitting : Place → PlaceSplitting) (n : ℕ) (η : ℂˣ)
    (u₀ : UnitarySatakeFamily splitting n ℂ) :
    ∃ (uDisc : Finset (Fin 2)) (tDisc : Finset Empty)
      (uSatake : Fin 2 → UnitarySatakeFamily splitting n ℂ)
      (tSatake : Empty → GLSatakeFamily splitting n ℂ)
      (c : Fin 2 → ℝ) (d : Empty → ℂ),
      (0 : Fin 2) ∈ uDisc ∧
      0 < c 0 ∧
      (∀ f : GlobalSphericalHecke splitting n ℂ,
        ∑ i ∈ uDisc,
            (c i : ℂ) * evalUnitaryHecke ℂ (uSatake i) (globalHeckeTransfer splitting n η f) =
          ∑ j ∈ tDisc, d j * evalGLHecke ℂ (tSatake j) f) ∧
      ¬ ∃ j₀ ∈ tDisc, d j₀ ≠ 0 := by
  refine ⟨Finset.univ, ∅, fun _ ↦ u₀, Empty.elim, ![1, -1], Empty.elim,
    Finset.mem_univ 0, by norm_num, fun f ↦ ?_, by simp⟩
  rw [Fin.sum_univ_two, Finset.sum_empty]
  simp

end HypothesisSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
