/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.ArchimedeanSmoothVec
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothAutomorphicConv
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothCuspForm
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothSphericalVector

import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicSiegelReduction
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicHaarDomination
import PaperLib.NumberTheory.Automorphic.RankinSelberg.EnvelopingSmoothJet
import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothRightDeriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Unconditional Smooth Factorized Convolutions and Central Scalar Transfer

Instantiates `hex_smooth_op` of `GardingCasimirScalar` unconditionally for every unitary cuspidal
automorphic representation $\pi$ of $\mathrm{GL}_n(\mathbb{A}_F)$ and transfers Hilbert-space
extended convolution scalars to `smoothCuspForm` across `admBumpSubmodule F n`.

## Main declarations

- `cuspidalAdelicGLHaarMeasure`, `isFiniteMeasureOnCompacts_cuspidalAdelicGLHaarMeasure`,
  `isMulLeftInvariant_cuspidalAdelicGLHaarMeasure`, `cuspidalModelSub`, `cuspidalModelEmb`,
  `cuspidalModel_dense`, `cuspidalModel_continuous`, `admSliceSmoothUGL`,
  `admSliceSmoothUGL_apply`, `exists_hex_smooth_op_cuspidal`,
  `transfer_central_scalar_to_admBumpSubmodule`, `admUEAEndReal`, `admUEAEndReal_ι`.

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm
namespace PaperLib
open AutomorphicForm.RankinSelberg
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.ArchSmoothJet
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CongruenceCompact
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.GardingCasimir
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothConv
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothCuspidal
open Complex Filter Function IsDedekindDomain Matrix _root_.NumberField Set TopologicalSpace
open MeasureTheory hiding RightCosetQuotient
open Topology TauCeti TauCeti.GlobalNumberFields ValuativeRel
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix.Norms.Operator
open scoped MatrixGroups NNReal _root_.NumberField Pointwise RestrictedProduct WithZero

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Unconditional `hex_smooth_op` and Slice Transfer to `admBumpSubmodule` -/

section CentralScalarTransfer

private lemma exists_congruenceFinGL_subset_nhds {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {U : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}
    (hU : U ∈ 𝓝 (1 : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ),
      (congruenceFinGL F n S m : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) ⊆ U := by
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let MatFin := Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let IntTuple := ∀ v : HeightOneSpectrum (𝓞 F), Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F)
  let emb : G_fin → MatFin × MatFin := fun g ↦ (g.val, (g⁻¹).val)
  have hemb : Topology.IsInducing emb := by
    let hhomeo := (Homeomorph.refl MatFin).prodCongr (MulOpposite.opHomeomorph (M := MatFin)).symm
    exact hhomeo.isInducing.comp Units.isInducing_embedProduct
  rw [hemb.nhds_eq_comap, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hV
  obtain ⟨V₁, hV₁, V₂, hV₂, hVprod⟩ := hV
  let toMat : IntTuple → MatFin := fun M i j ↦
    RestrictedProduct.structureMap _ _ _ fun v ↦ M v i j
  have htoMat_cont : Continuous toMat :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      RestrictedProduct.isEmbedding_structureMap.continuous.comp
        (continuous_pi fun v ↦ (continuous_apply j).comp ((continuous_apply i).comp
          (continuous_apply v)))
  let F_one : IntTuple := fun _ ↦ 1
  have htoMat_one : toMat F_one = 1 := Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ by
    change ((1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F)) i j : v.adicCompletion F) =
      ((1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) i j) v
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq, OneMemClass.coe_one]
      rfl
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, ZeroMemClass.coe_zero]
      rfl
  have hnhds_int : toMat ⁻¹' (V₁ ∩ V₂) ∈ 𝓝 F_one :=
    htoMat_cont.continuousAt (htoMat_one ▸ Filter.inter_mem hV₁ hV₂)
  rw [nhds_pi, Filter.mem_pi'] at hnhds_int
  obtain ⟨S, W_v, hW_v, hS_sub⟩ := hnhds_int
  have hex_v : ∀ v ∈ S, ∃ m_v : ℕ, ∀ M : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F),
      (∀ i j : Fin n, Valued.v ((M i j : v.adicCompletion F) -
        (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j) ≤ WithZero.exp (-(m_v : ℤ))) →
      M ∈ W_v v := fun v _ ↦ by
    let U_v : Set (Fin n → Fin n → v.adicCompletionIntegers F) := W_v v
    have hWv : U_v ∈ 𝓝 (fun i : Fin n ↦
        (1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F)) i) := hW_v v
    rw [nhds_pi, Filter.mem_pi'] at hWv
    obtain ⟨_, Y_i, hY_i, hYi_sub⟩ := hWv
    have hex_i : ∀ i : Fin n, ∃ m_i : ℕ, ∀ row : Fin n → v.adicCompletionIntegers F,
        (∀ j : Fin n, Valued.v ((row j : v.adicCompletion F) -
          (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j) ≤ WithZero.exp (-(m_i : ℤ))) →
        row ∈ Y_i i := fun i ↦ by
      have hYi := hY_i i
      rw [nhds_pi, Filter.mem_pi'] at hYi
      obtain ⟨_, Z_j, hZ_j, hZj_sub⟩ := hYi
      have hex_j : ∀ j : Fin n, ∃ m_j : ℕ, ∀ x : v.adicCompletionIntegers F,
          Valued.v ((x : v.adicCompletion F) -
            (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j) ≤ WithZero.exp (-(m_j : ℤ)) →
          x ∈ Z_j j := fun j ↦ by
        have hZj := hZ_j j
        rw [mem_nhds_subtype] at hZj
        obtain ⟨O_j, hOj_nhds, hOj_sub⟩ := hZj
        obtain ⟨γ, hγ_sub⟩ := Valued.mem_nhds.mp hOj_nhds
        let γ_emb : ℤᵐ⁰ˣ := Units.map MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom γ
        obtain ⟨g_m, hg_m⟩ := WithZero.ne_zero_iff_exists.mp γ_emb.ne_zero
        let z₀ : ℤ := Multiplicative.toAdd g_m
        let m_j : ℕ := (-z₀ + 1).toNat
        have hlt_exp : WithZero.exp (-(m_j : ℤ)) < (γ_emb : ℤᵐ⁰) := by
          rw [← hg_m]
          change WithZero.exp (-(m_j : ℤ)) < WithZero.exp z₀
          rw [WithZero.exp_lt_exp]
          omega
        refine ⟨m_j, fun x hx ↦ hOj_sub (hγ_sub ?_)⟩
        have h1_eq : (((1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F)) i j :
            v.adicCompletionIntegers F) : v.adicCompletion F) =
            (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j := by
          by_cases hij : i = j
          · subst hij
            simp
          · simp [Matrix.one_apply_ne hij]
        change Valued.v.restrict ((x : v.adicCompletion F) - _) < γ.1
        rw [Valuation.restrict_lt_iff_lt_embedding, h1_eq]
        exact hx.trans_lt hlt_exp
      choose m_j hm_j using hex_j
      refine ⟨Finset.univ.sup m_j, fun row hrow ↦ hZj_sub fun j _ ↦ hm_j j (row j)
        ((hrow j).trans (WithZero.exp_le_exp.mpr (by
          have hle := Finset.le_sup (f := m_j) (Finset.mem_univ j)
          omega)))⟩
    choose m_i hm_i using hex_i
    refine ⟨Finset.univ.sup m_i, fun M hM ↦ hYi_sub fun i _ ↦ hm_i i (M i) fun j ↦
      (hM i j).trans (WithZero.exp_le_exp.mpr (by
        have hle := Finset.le_sup (f := m_i) (Finset.mem_univ i)
        omega))⟩
  choose! m_v hm_v using hex_v
  let m : ℕ := S.sup m_v
  refine ⟨S, m, fun k hk ↦ hVU ?_⟩
  obtain ⟨hk_int, hk_cond⟩ := mem_congruenceFinGL_iff.mp hk
  obtain ⟨hk_val_int, hk_inv_int⟩ := mem_integralFinGL_iff.mp hk_int
  let M_val : IntTuple := fun v i j ↦ ⟨k.val i j v, FiniteAdeleRing.mem_integralAdeles.mp
    (hk_val_int i j) v⟩
  let M_inv : IntTuple := fun v i j ↦ ⟨(k⁻¹).val i j v, FiniteAdeleRing.mem_integralAdeles.mp
    (hk_inv_int i j) v⟩
  have hto_val : toMat M_val = k.val := Matrix.ext fun _ _ ↦ FiniteAdeleRing.ext F fun _ ↦ rfl
  have hto_inv : toMat M_inv = (k⁻¹).val := Matrix.ext fun _ _ ↦ FiniteAdeleRing.ext F fun _ ↦ rfl
  have hval_in : toMat M_val ∈ V₁ ∩ V₂ := hS_sub fun v hv ↦ hm_v v hv (M_val v) fun i j ↦
    (hk_cond v hv i j).trans (WithZero.exp_le_exp.mpr (by
      have hle := Finset.le_sup (f := m_v) hv
      omega))
  have hk_inv := mem_congruenceFinGL_iff.mp ((congruenceFinGL F n S m).inv_mem hk)
  have hinv_in : toMat M_inv ∈ V₁ ∩ V₂ := hS_sub fun v hv ↦ hm_v v hv (M_inv v) fun i j ↦
    (hk_inv.2 v hv i j).trans (WithZero.exp_le_exp.mpr (by
      have hle := Finset.le_sup (f := m_v) hv
      omega))
  change (k.val, (k⁻¹).val) ∈ V
  rw [← hto_val, ← hto_inv]
  exact hVprod ⟨hval_in.1, hinv_in.2⟩

private lemma isFiniteMeasureOnCompacts_adelicGLHaarMeasure {F : Type*} [Field F] [NumberField F]
    (n : ℕ) :
    let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (AdeleRing (𝓞 F) F))
    IsFiniteMeasureOnCompacts (adelicGLHaarMeasure F n) := by
  let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) := borel _
  let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) := borel _
  let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := borel _
  have _ : BorelSpace (GL (Fin n) (InfiniteAdeleRing F)) := ⟨rfl⟩
  have _ : BorelSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) := ⟨rfl⟩
  have _ : BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := ⟨rfl⟩
  have _ : SecondCountableTopology (GL (Fin n) (InfiniteAdeleRing F)) :=
    secondCountableTopology_infiniteAdeleGL F n
  have _ : SecondCountableTopology (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    secondCountableTopology_finiteAdeleGL F n
  have _ : LocallyCompactSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    locallyCompactSpace_finiteAdeleGL F n
  have _ : T2Space (GL (Fin n) (AdeleRing (𝓞 F) F)) := QuotientHaar.t2Space_adelicGL F n
  have _ : IsLocallyFiniteMeasure (infGLHaarMeasure F n) :=
    isLocallyFiniteMeasure_infGLHaarMeasure F n
  have _ : SigmaFinite (infGLHaarMeasure F n) := sigmaFinite_infGLHaarMeasure F n
  have _ : Measure.IsHaarMeasure (finGLHaarMeasure F n) := isHaarMeasure_finGLHaarMeasure F n
  refine ⟨fun K hK ↦ ?_⟩
  let K₁ := glInfProj F n '' K
  let K₂ := glFinProj F n '' K
  have hK₁ : IsCompact K₁ := hK.image (continuous_glInfProj F n)
  have hK₂ : IsCompact K₂ := hK.image (continuous_glFinProj F n)
  have hpre : adelicGLProdHomeomorph F n ⁻¹' K ⊆ K₁ ×ˢ K₂ := fun p hp ↦ by
    have h1 : glInfProj F n (adelicGLProdHomeomorph F n p) = p.1 :=
      congrArg Prod.fst ((adelicGLProdHomeomorph F n).symm_apply_apply p)
    have h2 : glFinProj F n (adelicGLProdHomeomorph F n p) = p.2 :=
      congrArg Prod.snd ((adelicGLProdHomeomorph F n).symm_apply_apply p)
    exact ⟨h1 ▸ ⟨_, hp, rfl⟩, h2 ▸ ⟨_, hp, rfl⟩⟩
  calc adelicGLHaarMeasure F n K
      = ((infGLHaarMeasure F n).prod (finGLHaarMeasure F n))
          (adelicGLProdHomeomorph F n ⁻¹' K) :=
        Measure.map_apply (adelicGLProdHomeomorph F n).continuous.measurable
          hK.isClosed.measurableSet
    _ ≤ ((infGLHaarMeasure F n).prod (finGLHaarMeasure F n)) (K₁ ×ˢ K₂) := measure_mono hpre
    _ = infGLHaarMeasure F n K₁ * finGLHaarMeasure F n K₂ := Measure.prod_prod K₁ K₂
    _ < ⊤ := ENNReal.mul_lt_top hK₁.measure_lt_top hK₂.measure_lt_top

private def awayArchToMixedMat {F : Type*} [Field F] {n : ℕ}
    (w : InfinitePlace F)
    (z : (v : {v : InfinitePlace F // v ≠ w}) → GL (Fin n) v.1.Completion) :
    AwayMixedMat F n w :=
  fun i j ↦
    (fun v ↦ InfinitePlace.Completion.ringEquivRealOfIsReal v.2.1 ((z ⟨v.1, v.2.2⟩).val i j),
     fun v ↦ InfinitePlace.Completion.ringEquivComplexOfIsComplex v.2.1 ((z ⟨v.1, v.2.2⟩).val i j))

private lemma continuous_awayArchToMixedMat {F : Type*} [Field F] {n : ℕ}
    (w : InfinitePlace F) : Continuous (awayArchToMixedMat (F := F) (n := n) w) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_pi fun v ↦
      (InfinitePlace.Completion.isometryEquivRealOfIsReal v.2.1).continuous.comp
        ((Units.continuous_val.matrix_elem i j).comp
          (continuous_apply (⟨v.1, v.2.2⟩ : {u : InfinitePlace F // u ≠ w})))).prodMk
      (continuous_pi fun v ↦
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex v.2.1).continuous.comp
          ((Units.continuous_val.matrix_elem i j).comp
            (continuous_apply (⟨v.1, v.2.2⟩ : {u : InfinitePlace F // u ≠ w}))))

private lemma isCompact_preimage_awayArchToMixedMat {F : Type*} [Field F] {n : ℕ}
    (w : InfinitePlace F) {K : Set (AwayMixedMat F n w)} (hK : IsCompact K)
    (hK_loc : K ⊆ awayGLLocus F n w) :
    IsCompact (awayArchToMixedMat w ⁻¹' K) := by
  let contAtV : ∀ v : {v : InfinitePlace F // v ≠ w},
      Continuous (fun B : AwayMixedMat F n w ↦ awayMatAt v B) := fun v ↦
    continuous_matrix fun i j ↦ by
      simp_rw [awayMatAt_apply]
      by_cases hvr : v.1.IsReal
      · simp only [hvr, ↓reduceDIte]
        exact (InfinitePlace.Completion.isometryEquivRealOfIsReal hvr).symm.continuous.comp
          ((continuous_apply (⟨v.1, hvr, v.2⟩ : {u : InfinitePlace F // u.IsReal ∧ u ≠ w})).comp
            (continuous_fst.comp ((continuous_apply j).comp (continuous_apply i))))
      · simp only [hvr, ↓reduceDIte]
        have hvc := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hvr
        exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hvc).symm.continuous.comp
          ((continuous_apply (⟨v.1, hvc, v.2⟩ : {u : InfinitePlace F // u.IsComplex ∧ u ≠ w})).comp
            (continuous_snd.comp ((continuous_apply j).comp (continuous_apply i))))
  let invOnK : ∀ v : {v : InfinitePlace F // v ≠ w}, K → GL (Fin n) v.1.Completion := fun v b ↦
    (hK_loc b.2 v).unit
  have hinv_cont :
      Continuous (fun b : K ↦ fun v : {v : InfinitePlace F // v ≠ w} ↦ invOnK v b) := by
    refine continuous_pi fun v ↦ Units.continuous_iff.mpr ⟨?_, ?_⟩
    · exact (contAtV v).comp continuous_subtype_val
    · have hdet_cont : Continuous (fun b : K ↦ (awayMatAt v b.1).det) :=
        ((contAtV v).comp continuous_subtype_val).matrix_det
      have hdet_ne : ∀ b : K, (awayMatAt v b.1).det ≠ 0 := fun b ↦
        isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hK_loc b.2 v))
      have hadj_cont : Continuous (fun b : K ↦ (awayMatAt v b.1).adjugate) :=
        Continuous.matrix_adjugate ((contAtV v).comp continuous_subtype_val)
      have heq : (fun b : K ↦ ((invOnK v b)⁻¹ : GL (Fin n) v.1.Completion).val) =
          fun b : K ↦ ((awayMatAt v b.1).det)⁻¹ • (awayMatAt v b.1).adjugate := funext fun b ↦ by
        calc ((invOnK v b)⁻¹ : GL (Fin n) v.1.Completion).val
            = ((invOnK v b)⁻¹).val * (awayMatAt v b.1 *
                (((awayMatAt v b.1).det)⁻¹ • (awayMatAt v b.1).adjugate)) := by
              rw [Matrix.mul_smul, Matrix.mul_adjugate,
                inv_smul_smul₀ (hdet_ne b), Matrix.mul_one]
          _ = (((invOnK v b)⁻¹).val * awayMatAt v b.1) *
                (((awayMatAt v b.1).det)⁻¹ • (awayMatAt v b.1).adjugate) := by
              rw [Matrix.mul_assoc]
          _ = ((awayMatAt v b.1).det)⁻¹ • (awayMatAt v b.1).adjugate := by
              change ((invOnK v b)⁻¹ * invOnK v b).val * _ = _
              rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
      rw [heq]
      exact (hdet_cont.inv₀ hdet_ne).smul hadj_cont
  have himg : awayArchToMixedMat w ⁻¹' K =
      (fun b : K ↦ fun v ↦ invOnK v b) '' Set.univ := Set.ext fun z ↦ by
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_univ, true_and]
    refine ⟨fun hz ↦ ⟨⟨awayArchToMixedMat w z, hz⟩,
        funext fun v ↦ Units.ext <| Matrix.ext fun i j ↦ ?_⟩,
      fun ⟨b, hb⟩ ↦ hb ▸ ?_⟩
    · change awayMatAt v (awayArchToMixedMat w z) i j = (z v).val i j
      rw [awayMatAt_apply]
      dsimp only [awayArchToMixedMat]
      by_cases hvr : v.1.IsReal
      · simp only [hvr, ↓reduceDIte, RingEquiv.symm_apply_apply]
      · simp only [hvr, ↓reduceDIte, RingEquiv.symm_apply_apply]
    · have hb_eq : awayArchToMixedMat w (fun v ↦ invOnK v b) = b.1 :=
        funext fun i ↦ funext fun j ↦ Prod.ext
          (funext fun u ↦ by
            change InfinitePlace.Completion.ringEquivRealOfIsReal u.2.1
              (awayMatAt ⟨u.1, u.2.2⟩ b.1 i j) = (b.1 i j).1 u
            rw [awayMatAt_apply]
            simp only [u.2.1, ↓reduceDIte, RingEquiv.apply_symm_apply])
          (funext fun u ↦ by
            have hnr : ¬ u.1.IsReal :=
              NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr u.2.1
            change InfinitePlace.Completion.ringEquivComplexOfIsComplex u.2.1
              (awayMatAt ⟨u.1, u.2.2⟩ b.1 i j) = (b.1 i j).2 u
            rw [awayMatAt_apply]
            simp only [hnr, ↓reduceDIte, RingEquiv.apply_symm_apply])
      rw [hb_eq]
      exact b.2
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [himg]
  exact isCompact_univ.image hinv_cont

private def tensorAdmBump {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂}
    (he : Continuous e) (he_symm : Continuous e.symm)
    (φ : smoothUGLSubmodule 𝕂 n) {ψ_inf : AwayMixedMat F n w → ℂ}
    (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_inf) (hψ_supp : HasCompactSupport ψ_inf)
    (hψ_loc : tsupport ψ_inf ⊆ awayGLLocus F n w) : admBumpSubmodule F n :=
  ⟨fun A ↦ φ.1 (placeMixedMatEquiv n e he he_symm A).1 *
      ψ_inf (placeMixedMatEquiv n e he he_symm A).2, by
    let eqv := placeMixedMatEquiv n e he he_symm
    have hcd₁ : ContDiff ℝ (⊤ : ℕ∞) (fun A ↦ φ.1 (eqv A).1) :=
      φ.2.1.comp ((ContinuousLinearMap.fst ℝ (Matrix (Fin n) (Fin n) 𝕂)
        (AwayMixedMat F n w)).contDiff.comp eqv.contDiff)
    have hcd₂ : ContDiff ℝ (⊤ : ℕ∞) (fun A ↦ ψ_inf (eqv A).2) :=
      hψ_cd.comp ((ContinuousLinearMap.snd ℝ (Matrix (Fin n) (Fin n) 𝕂)
        (AwayMixedMat F n w)).contDiff.comp eqv.contDiff)
    have hsub : tsupport (fun A ↦ φ.1 (eqv A).1 * ψ_inf (eqv A).2) ⊆
        eqv.symm '' (tsupport φ.1 ×ˢ tsupport ψ_inf) := by
      refine closure_minimal (fun A hA ↦ ?_)
        (eqv.symm.toHomeomorph.isClosedMap _ ((isClosed_tsupport _).prod (isClosed_tsupport _)))
      exact ⟨eqv A, ⟨subset_tsupport _ (left_ne_zero_of_mul hA),
        subset_tsupport _ (right_ne_zero_of_mul hA)⟩, eqv.symm_apply_apply A⟩
    refine isAdmissibleArchBump_iff.mpr
      ⟨hcd₁.mul hcd₂, IsCompact.of_isClosed_subset
        ((φ.2.2.1.prod hψ_supp).image eqv.symm.continuous) (isClosed_tsupport _) hsub,
        fun A hA ↦ ?_⟩
    obtain ⟨⟨M, B⟩, ⟨hM, hB⟩, rfl⟩ := hsub hA
    obtain ⟨uM, rfl⟩ := φ.2.2.2 hM
    refine mem_archGLLocus_iff.mp ((archGLLocus_iff_placeMixedMatEquiv he he_symm _).mpr ?_)
    rw [eqv.apply_symm_apply]
    exact ⟨uM.isUnit, hψ_loc hB⟩⟩

private def awayFactorFun {F : Type*} [Field F] [NumberField F] {n : ℕ} (w : InfinitePlace F)
    (ψ_inf : AwayMixedMat F n w → ℂ)
    (Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)))
    (p : AwayArchFinGL F n w) : ℂ :=
  ψ_inf (awayArchToMixedMat w p.1) *
    (Kf : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))).indicator 1 p.2

private lemma continuous_and_compactSupport_awayFactorFun {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {w : InfinitePlace F} {ψ_inf : AwayMixedMat F n w → ℂ}
    (hψ_cont : Continuous ψ_inf) (hψ_supp : HasCompactSupport ψ_inf)
    (hψ_loc : tsupport ψ_inf ⊆ awayGLLocus F n w)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf) :
    Continuous (awayFactorFun w ψ_inf Kf) ∧ HasCompactSupport (awayFactorFun w ψ_inf Kf) := by
  obtain ⟨hKf_open, hKf_comp⟩ := isOpenCompactSubgroup_iff.mp hKf
  have hKf_cl : IsClosed (Kf : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) :=
    Kf.isClosed_of_isOpen hKf_open
  have hind_cont : Continuous
      ((Kf : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))).indicator
        (1 : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) → ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro k
    by_cases hk : k ∈ Kf
    · exact (continuousAt_const (y := (1 : ℂ))).congr
        (Filter.mem_of_superset (hKf_open.mem_nhds hk) fun x hx ↦
          (Set.indicator_of_mem hx (1 : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) → ℂ)).symm)
    · exact (continuousAt_const (y := (0 : ℂ))).congr
        (Filter.mem_of_superset (hKf_cl.isOpen_compl.mem_nhds hk) fun x hx ↦
          (Set.indicator_of_notMem hx (1 : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) → ℂ)).symm)
  have hc : Continuous (awayFactorFun w ψ_inf Kf) :=
    (hψ_cont.comp ((continuous_awayArchToMixedMat w).comp continuous_fst)).mul
      (hind_cont.comp continuous_snd)
  let K₁ := awayArchToMixedMat w ⁻¹' tsupport ψ_inf
  have hK₁ : IsCompact K₁ := isCompact_preimage_awayArchToMixedMat w hψ_supp hψ_loc
  have hsub : tsupport (awayFactorFun w ψ_inf Kf) ⊆ K₁ ×ˢ (Kf : Set _) := by
    refine closure_minimal (fun p hp ↦ ⟨subset_tsupport _ (left_ne_zero_of_mul hp), ?_⟩)
      ((hψ_supp.isClosed.preimage (continuous_awayArchToMixedMat w)).prod hKf_cl)
    by_contra hnot
    exact right_ne_zero_of_mul hp (Set.indicator_of_notMem hnot _)
  exact ⟨hc, IsCompact.of_isClosed_subset (hK₁.prod hKf_comp) (isClosed_tsupport _) hsub⟩

private lemma placeFactorKernel_awayFactorFun_eq {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂]
    {e : w.Completion ≃+* 𝕂} (he : Continuous e) (he_symm : Continuous e.symm)
    (φ : smoothUGLSubmodule 𝕂 n) {ψ_inf : AwayMixedMat F n w → ℂ}
    (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_inf) (hψ_supp : HasCompactSupport ψ_inf)
    (hψ_loc : tsupport ψ_inf ⊆ awayGLLocus F n w)
    (Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)))
    (h_inf : GL (Fin n) (InfiniteAdeleRing F))
    (h_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    placeFactorKernel e φ.1 (awayFactorFun w ψ_inf Kf)
        (glOfInfiniteAdele F n h_inf * glOfFiniteAdele F n h_fin) =
      (tensorAdmBump he he_symm φ hψ_cd hψ_supp hψ_loc).1 (archInfToMixedMat h_inf) *
        (Kf : Set _).indicator 1 h_fin := by
  let g := glOfInfiniteAdele F n h_inf * glOfFiniteAdele F n h_fin
  have hg_fst : ∀ (v : InfinitePlace F) (i j : Fin n), (g.val i j).1 v = h_inf.val i j v :=
    fun v i j ↦ by
      have hp : glInfProj F n g = h_inf :=
        congrArg Prod.fst
          ((adelicGLProdHomeomorph F n).symm_apply_apply (h_inf, h_fin))
      have ha := congrArg (fun u : GL (Fin n) (InfiniteAdeleRing F) ↦ u.val i j v) hp
      rwa [glInfProj_val_apply] at ha
  have hg_snd : awayPlaceGLProj F n w g =
      (fun v : {v : InfinitePlace F // v ≠ w} ↦ glProjCompletion F n v.1 g, h_fin) :=
    Prod.ext
      (funext fun v ↦ Units.ext <| Matrix.ext fun i j ↦
        (awayPlaceGLProj_fst_val_apply F n w g v i j).trans
          (glProjCompletion_val_apply F n v.1 g i j).symm) <| by
      have hp : glFinProj F n g = h_fin :=
        congrArg Prod.snd
          ((adelicGLProdHomeomorph F n).symm_apply_apply (h_inf, h_fin))
      rw [← hp]
      exact Units.ext <| Matrix.ext fun i j ↦
        (awayPlaceGLProj_snd_val_apply F n w g i j).trans (glFinProj_val_apply g i j).symm
  have hw_mat : (glProjCompletion F n w g).val.map e =
      (placeMixedMatEquiv n e he he_symm (archInfToMixedMat h_inf)).1 := Matrix.ext fun i j ↦ by
    rw [Matrix.map_apply, placeMixedMatEquiv_fst_apply, glProjCompletion_val_apply,
      archInfToMixedMat_apply, RingEquiv.symm_apply_apply, hg_fst w i j]
  have haway_mat : awayArchToMixedMat w (fun v ↦ glProjCompletion F n v.1 g) =
      (placeMixedMatEquiv n e he he_symm (archInfToMixedMat h_inf)).2 :=
    funext fun i ↦ funext fun j ↦ Prod.ext
      (funext fun v ↦ by
        rw [placeMixedMatEquiv_snd_apply]
        dsimp only [awayArchToMixedMat]
        rw [glProjCompletion_val_apply, hg_fst v.1 i j, archInfToMixedMat_apply]
        rfl)
      (funext fun v ↦ by
        rw [placeMixedMatEquiv_snd_apply]
        dsimp only [awayArchToMixedMat]
        rw [glProjCompletion_val_apply, hg_fst v.1 i j, archInfToMixedMat_apply]
        rfl)
  rw [placeFactorKernel_apply, hg_snd, awayFactorFun, hw_mat, haway_mat, ← mul_assoc]
  rfl

private lemma continuous_mul_gl_acs_comp {X R : Type*} [TopologicalSpace X] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ}
    {f g : X → GL (Fin n) R} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ f x * g x) :=
  (@continuous_mul_gl R _ _ _ n).comp (hf.prodMk hg)

private lemma smoothAutomorphicConv_placeFactorKernel_eq_smoothCuspForm
    {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂}
    (he : Continuous e) (he_symm : Continuous e.symm)
    (φ : smoothUGLSubmodule 𝕂 n) {ψ_inf : AwayMixedMat F n w → ℂ}
    (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_inf) (hψ_supp : HasCompactSupport ψ_inf)
    (hψ_loc : tsupport ψ_inf ⊆ awayGLLocus F n w)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (u : repSub hπ) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (AdeleRing (𝓞 F) F))
    let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    smoothAutomorphicConv (adelicGLHaarMeasure F n) (repEmb hπ)
        (placeFactorKernel e φ.1 (awayFactorFun w ψ_inf Kf)) u g =
      (finGLHaarMeasure F n (Kf : Set _)).toReal *
        smoothCuspForm ω π
          (haarWeightEquiv (tensorAdmBump he he_symm φ hψ_cd hψ_supp hψ_loc)).1 Kf u.1 g := by
  dsimp only
  let G_inf := GL (Fin n) (InfiniteAdeleRing F); let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let G := GL (Fin n) (AdeleRing (𝓞 F) F); let _ : MeasurableSpace G_inf := borel G_inf
  let _ : MeasurableSpace G_fin := borel G_fin; let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G_inf := ⟨rfl⟩; have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : BorelSpace G := ⟨rfl⟩; have _ : T2Space G := QuotientHaar.t2Space_adelicGL F n
  have _ : LocallyCompactSpace G := QuotientHaar.locallyCompactSpace_adelicGL F n
  have _ : SecondCountableTopology G_inf := secondCountableTopology_infiniteAdeleGL F n
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  have _ : LocallyCompactSpace G_fin := locallyCompactSpace_finiteAdeleGL F n
  have _ : SigmaFinite (infGLHaarMeasure F n) := sigmaFinite_infGLHaarMeasure F n
  have _ : Measure.IsHaarMeasure (finGLHaarMeasure F n) := isHaarMeasure_finGLHaarMeasure F n
  have _ : IsFiniteMeasureOnCompacts (adelicGLHaarMeasure F n) :=
    isFiniteMeasureOnCompacts_adelicGLHaarMeasure n
  obtain ⟨hψa_c, hψa_s⟩ :=
    continuous_and_compactSupport_awayFactorFun hψ_cd.continuous hψ_supp hψ_loc hKf
  let Φ := placeFactorKernel e φ.1 (awayFactorFun w ψ_inf Kf)
  have hΦ_c := continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψa_c
  have hΦ_s := hasCompactSupport_placeFactorKernel he_symm φ hψa_s
  have hu_cont : Continuous (repEmb hπ u) := (repSpec hπ).2.2.2.2.2.2.2.2.1 u |>.1
  let intG : G → ℂ := fun h ↦ Φ h * repEmb hπ u (g * h)
  have hintG_cont : Continuous intG :=
    hΦ_c.mul (hu_cont.comp (continuous_mul_gl_acs_comp continuous_const continuous_id))
  have hintG_int : Integrable intG (adelicGLHaarMeasure F n) :=
    hintG_cont.integrable_of_hasCompactSupport
      (IsCompact.of_isClosed_subset hΦ_s (isClosed_tsupport _)
        (closure_mono (support_mul_subset_left _ _)))
  let ph := adelicGLProdHomeomorph F n
  have hprod_int : Integrable (intG ∘ ph)
      ((infGLHaarMeasure F n).prod (finGLHaarMeasure F n)) :=
    (ph.measurableEmbedding.integrable_map_iff).mp hintG_int
  rw [smoothAutomorphicConv_apply]
  change ∫ h, intG h ∂Measure.map ph ((infGLHaarMeasure F n).prod (finGLHaarMeasure F n)) = _
  rw [integral_map ph.continuous.aemeasurable hintG_cont.aestronglyMeasurable]
  change ∫ x, (intG ∘ ph) x ∂((infGLHaarMeasure F n).prod (finGLHaarMeasure F n)) = _
  rw [MeasureTheory.integral_prod _ hprod_int]
  let ψ_adm := tensorAdmBump he he_symm φ hψ_cd hψ_supp hψ_loc
  obtain ⟨hKf_open, hKf_comp⟩ := isOpenCompactSubgroup_iff.mp hKf
  have hvol_pos : 0 < finGLHaarMeasure F n (Kf : Set G_fin) :=
    hKf_open.measure_pos (finGLHaarMeasure F n) ⟨1, Kf.one_mem⟩
  have hvol_lt : finGLHaarMeasure F n (Kf : Set G_fin) < ⊤ := hKf_comp.measure_lt_top
  have hfin_inner : ∀ h_inf : G_inf,
      (∫ h_fin : G_fin, intG (ph (h_inf, h_fin)) ∂finGLHaarMeasure F n) =
        ψ_adm.1 (archInfToMixedMat h_inf) * ((finGLHaarMeasure F n (Kf : Set G_fin)).toReal *
          convInner (repEmb hπ u) Kf g (archInfToMixedMat h_inf)) := fun h_inf ↦ by
    have hpt : ∀ h_fin : G_fin, intG (ph (h_inf, h_fin)) =
        ψ_adm.1 (archInfToMixedMat h_inf) *
          ((Kf : Set G_fin).indicator 1 h_fin *
            repEmb hπ u (g * (glOfInfiniteAdele F n h_inf * glOfFiniteAdele F n h_fin))) :=
      fun h_fin ↦ by
        change placeFactorKernel e φ.1 (awayFactorFun w ψ_inf Kf)
            (glOfInfiniteAdele F n h_inf * glOfFiniteAdele F n h_fin) *
          repEmb hπ u (g * (glOfInfiniteAdele F n h_inf * glOfFiniteAdele F n h_fin)) = _
        rw [placeFactorKernel_awayFactorFun_eq he he_symm φ hψ_cd hψ_supp hψ_loc Kf h_inf h_fin,
          mul_assoc]
    change (∫ h_fin : G_fin, intG (ph (h_inf, h_fin)) ∂finGLHaarMeasure F n) = _
    rw [funext hpt, integral_const_mul]
    congr 1
    have hind_eq : ∀ h_fin : G_fin,
        (Kf : Set G_fin).indicator (1 : G_fin → ℂ) h_fin *
          repEmb hπ u (g * (glOfInfiniteAdele F n h_inf * glOfFiniteAdele F n h_fin)) =
        (Kf : Set G_fin).indicator
          (fun kf ↦ repEmb hπ u (g * (glOfInfiniteAdele F n h_inf * glOfFiniteAdele F n kf)))
          h_fin := fun h_fin ↦ by
      by_cases hk : h_fin ∈ Kf <;> simp [hk]
    rw [funext hind_eq, integral_indicator hKf_open.measurableSet]
    have hprob_eq : (finGLHaarMeasure F n).restrict (Kf : Set G_fin) =
        finGLHaarMeasure F n (Kf : Set G_fin) • openCompactProbMeasure Kf := by
      rw [openCompactProbMeasure_def, smul_smul,
        ENNReal.mul_inv_cancel hvol_pos.ne' hvol_lt.ne, one_smul]
    rw [hprob_eq, integral_smul_measure, Complex.real_smul]
    simp [convInner_eq, archMixedToInfGL_archInfToMixedMat]
  change (∫ h_inf : G_inf, (∫ h_fin : G_fin, intG (ph (h_inf, h_fin)) ∂finGLHaarMeasure F n)
    ∂infGLHaarMeasure F n) = _
  rw [funext hfin_inner]
  let outerInf : G_inf → ℂ := fun h_inf ↦
    ψ_adm.1 (archInfToMixedMat h_inf) *
      ((finGLHaarMeasure F n (Kf : Set G_fin)).toReal *
        convInner (repEmb hπ u) Kf g (archInfToMixedMat h_inf))
  have houter_cont : Continuous outerInf := by
    obtain ⟨hc_in, _⟩ := continuousOn_convInner hu_cont hKf
    have hc_ci : Continuous (fun h_inf : G_inf ↦
        convInner (repEmb hπ u) Kf g (archInfToMixedMat h_inf)) := by
      change Continuous ((Function.uncurry (convInner (repEmb hπ u) Kf)) ∘
        fun h_inf : G_inf ↦ (g, archInfToMixedMat h_inf))
      exact hc_in.comp_continuous (continuous_const.prodMk continuous_archInfToMixedMat)
        fun h_inf ↦ ⟨trivial, archInfToMixedMat_mem_locus h_inf⟩
    exact ((isAdmissibleArchBump_iff.mp ψ_adm.2).1.continuous.comp
      continuous_archInfToMixedMat).mul (continuous_const.mul hc_ci)
  change ∫ h_inf, outerInf h_inf
    ∂Measure.map archMixedToInfGL
      ((Measure.addHaar : Measure (ArchMixedMat F n)).withDensity archJacDensity) = _
  have haemeas_toInf : AEMeasurable archMixedToInfGL
      ((Measure.addHaar : Measure (ArchMixedMat F n)).withDensity archJacDensity) :=
    measurable_archMixedToInfGL.aemeasurable
  have hlt_jac : ∀ᵐ A ∂(Measure.addHaar : Measure (ArchMixedMat F n)), archJacDensity A < ⊤ :=
    Filter.Eventually.of_forall fun A ↦ by
      by_cases hA : A ∈ archGLLocus F n <;> simp [archJacDensity_apply, hA]
  rw [integral_map haemeas_toInf houter_cont.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul measurable_archJacDensity hlt_jac,
    smoothCuspForm_coe_repSub hπ (haarWeightEquiv ψ_adm).2 hKf u g, convFun_eq,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
  by_cases hA : A ∈ archGLLocus F n
  · have hjac_eq : (archJacDensity A).toReal = |LinearMap.det (leftMulMixedLin A)|⁻¹ := by
      rw [archJacDensity_apply, Set.indicator_of_mem hA, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_det_inv_eq_det_inv_of_locus hA]
    dsimp only [outerInf]
    rw [archInfToMixedMat_archMixedToInfGL hA, hjac_eq, Complex.real_smul, haarWeightEquiv_apply]
    ring
  · have hψ0 : ψ_adm.1 A = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
      hA (mem_archGLLocus_iff.mpr ((isAdmissibleArchBump_iff.mp ψ_adm.2).2.2 A hm))
    have hjac0 : (archJacDensity A).toReal = 0 := by simp [archJacDensity_apply, hA]
    dsimp only
    rw [hjac0, zero_smul, haarWeightEquiv_apply, hψ0, mul_zero, zero_mul, mul_zero]

/-- Product Borel Haar measure on $\mathrm{GL}_n(\mathbb{A}_F)$ used for adelic smooth
convolutions on unitary cuspidal automorphic representations. -/
def cuspidalAdelicGLHaarMeasure (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    @Measure (GL (Fin n) (AdeleRing (𝓞 F) F))
      (borel (GL (Fin n) (AdeleRing (𝓞 F) F))) :=
  adelicGLHaarMeasure F n

/-- Compact finiteness of `cuspidalAdelicGLHaarMeasure F n`. -/
theorem isFiniteMeasureOnCompacts_cuspidalAdelicGLHaarMeasure {F : Type*} [Field F]
    [NumberField F] (n : ℕ) :
    let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (AdeleRing (𝓞 F) F))
    IsFiniteMeasureOnCompacts (cuspidalAdelicGLHaarMeasure F n) :=
  isFiniteMeasureOnCompacts_adelicGLHaarMeasure n

/-- Left multiplication invariance of `cuspidalAdelicGLHaarMeasure F n`. -/
theorem isMulLeftInvariant_cuspidalAdelicGLHaarMeasure (F : Type*) [Field F] [NumberField F]
    (n : ℕ) :
    let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (AdeleRing (𝓞 F) F))
    (cuspidalAdelicGLHaarMeasure F n).IsMulLeftInvariant := by
  let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (AdeleRing (𝓞 F) F))
  exact ⟨fun g ↦ map_mul_left_adelicGLHaarMeasure g⟩

/-- Dense invariant model subspace extracted from a unitary cuspidal automorphic representation
witness `hπ`. -/
abbrev cuspidalModelSub {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) : Submodule ℂ H :=
  hπ.2.2.2.2.2.2.1.choose_spec.choose

/-- Automorphic function embedding on `cuspidalModelSub hπ`. -/
abbrev cuspidalModelEmb {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) :
    cuspidalModelSub hπ →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) :=
  hπ.2.2.2.2.2.2.1.choose_spec.choose_spec.choose

/-- Density of `cuspidalModelSub hπ` inside the representation Hilbert space `H`. -/
theorem cuspidalModel_dense {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) :
    Dense (cuspidalModelSub hπ : Set H) :=
  (repSpec hπ).2.2.2.2.1

/-- Continuity of the automorphic function realization `cuspidalModelEmb hπ u` for each
`u : cuspidalModelSub hπ`. -/
@[fun_prop] theorem cuspidalModel_continuous {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) (u : cuspidalModelSub hπ) :
    Continuous (cuspidalModelEmb hπ u) :=
  ((repSpec hπ).2.2.2.2.2.2.2.2.1 u).1

/-- Place-$w$ slice of an admissible archimedean bump `φ : admBumpSubmodule F n` at fixed
away-from-$w$ matrix coordinate `B : AwayMixedMat F n w`. -/
def admSliceSmoothUGL {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂}
    (he : Continuous e) (he_symm : Continuous e.symm)
    (B : AwayMixedMat F n w) (φ : admBumpSubmodule F n) : smoothUGLSubmodule 𝕂 n :=
  sliceSmoothUGL he he_symm B φ

/-- Pointwise evaluation formula for `admSliceSmoothUGL`. -/
@[simp] theorem admSliceSmoothUGL_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂}
    (he : Continuous e) (he_symm : Continuous e.symm)
    (B : AwayMixedMat F n w) (φ : admBumpSubmodule F n) (M : Matrix (Fin n) (Fin n) 𝕂) :
    (admSliceSmoothUGL he he_symm B φ).1 M =
      φ.1 ((placeMixedMatEquiv n e he he_symm).symm (M, B)) := by
  rfl

/-- Unconditional existence of a nonzero smooth factorized convolution operator at place $w$
satisfying a uniform $L^2$-norm pointwise bound on `smoothAutomorphicConv`. -/
theorem exists_hex_smooth_op_cuspidal {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ω : HeckeCharacter F}
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂}
    (he : Continuous e) (he_symm : Continuous e.symm) :
    let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (AdeleRing (𝓞 F) F))
    let _ : BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := ⟨rfl⟩
    let _ : IsFiniteMeasureOnCompacts (cuspidalAdelicGLHaarMeasure F n) :=
      isFiniteMeasureOnCompacts_cuspidalAdelicGLHaarMeasure n
    ∃ (φ₀ : smoothUGLSubmodule 𝕂 n) (ψ₀ : AwayArchFinGL F n w → ℂ)
      (hψ₀_cont : Continuous ψ₀) (hψ₀_supp : HasCompactSupport ψ₀) (B₀ : ℝ),
      adelicConvOp (cuspidalAdelicGLHaarMeasure F n) π hπ.2.2.1 hπ.2.2.2.1
        (placeFactorKernel e φ₀.1 ψ₀)
        (continuous_placeFactorKernel he (contDiff_smoothUGL φ₀).continuous hψ₀_cont)
        (hasCompactSupport_placeFactorKernel he_symm φ₀ hψ₀_supp) ≠ 0 ∧
      ∀ (u : cuspidalModelSub hπ) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
        ‖smoothAutomorphicConv (cuspidalAdelicGLHaarMeasure F n) (cuspidalModelEmb hπ)
          (placeFactorKernel e φ₀.1 ψ₀) u g‖ ≤ B₀ * ‖u.1‖ := by
  dsimp only
  let G_inf := GL (Fin n) (InfiniteAdeleRing F); let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let G := GL (Fin n) (AdeleRing (𝓞 F) F); let _ : MeasurableSpace G_inf := borel G_inf
  let _ : MeasurableSpace G_fin := borel G_fin; let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G_inf := ⟨rfl⟩; have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : BorelSpace G := ⟨rfl⟩; have _ : T2Space G := QuotientHaar.t2Space_adelicGL F n
  have _ : SecondCountableTopology G_inf := secondCountableTopology_infiniteAdeleGL F n
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  have _ : LocallyCompactSpace G_fin := locallyCompactSpace_finiteAdeleGL F n
  have _ : SigmaFinite (infGLHaarMeasure F n) := sigmaFinite_infGLHaarMeasure F n
  have _ : Measure.IsHaarMeasure (finGLHaarMeasure F n) := isHaarMeasure_finGLHaarMeasure F n
  have _ : IsFiniteMeasureOnCompacts (adelicGLHaarMeasure F n) :=
    isFiniteMeasureOnCompacts_adelicGLHaarMeasure n
  have _ : Nontrivial H := hπ.2.2.2.2.1.nontrivial
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let c₀ : ℝ := ‖x₀‖ ^ 2 / 2
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hc₀_pos : 0 < c₀ := half_pos (sq_pos_of_pos hx₀_pos)
  let f_re : G → ℝ := fun g ↦ RCLike.re ⟪x₀, π g x₀⟫_ℂ
  have hf_re_cont : Continuous f_re :=
    Complex.reCLM.continuous.comp (continuous_const.inner (hπ.2.2.2.1 x₀))
  have hf_re_one : c₀ < f_re 1 := by
    change ‖x₀‖ ^ 2 / 2 < RCLike.re ⟪x₀, π 1 x₀⟫_ℂ
    rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq]
    linarith [sq_pos_of_pos hx₀_pos]
  let eqv := placeMixedMatEquiv n e he he_symm
  let B₁ : AwayMixedMat F n w := (eqv (archInfToMixedMat 1)).2
  have h1_eqv : eqv (archInfToMixedMat 1) = (1, B₁) := Prod.ext
    (Matrix.ext fun i j ↦ by
      rw [placeMixedMatEquiv_fst_apply]
      change e ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (archInfToMixedMat 1 i j) w) =
        (1 : Matrix (Fin n) (Fin n) 𝕂) i j
      rw [archInfToMixedMat_apply, RingEquiv.symm_apply_apply, Units.val_one]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq, Pi.one_apply, map_one]
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, Pi.zero_apply, map_zero])
    rfl
  have h1B₁_loc : eqv.symm (1, B₁) ∈ archGLLocus F n := by
    rw [← h1_eqv, eqv.symm_apply_apply]
    exact archInfToMixedMat_mem_locus 1
  have hB₁_loc : B₁ ∈ awayGLLocus F n w := by
    have h := ((archGLLocus_iff_placeMixedMatEquiv he he_symm (eqv.symm (1, B₁))).mp h1B₁_loc).2
    rwa [eqv.apply_symm_apply] at h
  let actMap : (Matrix (Fin n) (Fin n) 𝕂 × AwayMixedMat F n w) × G_fin → G := fun p ↦
    glOfInfiniteAdele F n (archMixedToInfGL (eqv.symm p.1)) * glOfFiniteAdele F n p.2
  have hact_contOn : ContinuousOn actMap
      ((matUGL 𝕂 n ×ˢ awayGLLocus F n w) ×ˢ Set.univ) := by
    refine ContinuousOn.mul ?_ ((continuous_glOfFiniteAdele F n).comp continuous_snd).continuousOn
    refine (continuous_glOfInfiniteAdele F n).continuousOn.comp ?_ (mapsTo_univ _ _)
    refine continuousOn_archMixedToInfGL.comp
      (eqv.symm.continuous.comp continuous_fst).continuousOn fun p hp ↦ ?_
    obtain ⟨u_p, hu_p⟩ := hp.1.1
    rw [archGLLocus_iff_placeMixedMatEquiv he he_symm, eqv.apply_symm_apply]
    exact ⟨hu_p ▸ u_p.isUnit, hp.1.2⟩
  have hact_one : actMap ((1, B₁), 1) = 1 := by
    dsimp only [actMap]
    rw [← h1_eqv, eqv.symm_apply_apply, archMixedToInfGL_archInfToMixedMat, map_one, map_one,
      mul_one]
  have hnhds_prod :
      actMap ⁻¹' {g : G | c₀ < f_re g} ∈ 𝓝 (((1 : Matrix (Fin n) (Fin n) 𝕂), B₁), 1) := by
    have hopen_dom : IsOpen ((matUGL 𝕂 n ×ˢ awayGLLocus F n w) ×ˢ (Set.univ : Set G_fin)) :=
      ((isOpen_matUGL 𝕂 n).prod (isOpen_awayGLLocus w)).prod isOpen_univ
    have hcontAt : ContinuousAt actMap ((1, B₁), 1) :=
      hact_contOn.continuousAt (hopen_dom.mem_nhds ⟨⟨⟨1, rfl⟩, hB₁_loc⟩, trivial⟩)
    exact hcontAt ((isOpen_lt continuous_const hf_re_cont).mem_nhds (hact_one.symm ▸ hf_re_one))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds_prod
  obtain ⟨U_arch, hU_arch, U_fin, hU_fin, hU_sub⟩ := hnhds_prod
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU_arch
  obtain ⟨U_w, hU_w, U_away, hU_away, hUw_sub⟩ := hU_arch
  obtain ⟨S, m_lvl, hKf_sub⟩ := exists_congruenceFinGL_subset_nhds hU_fin
  let Kf₀ := congruenceFinGL F n S m_lvl
  have hKf₀ : IsOpenCompactSubgroup Kf₀ := isOpenCompactSubgroup_congruenceFinGL F n S m_lvl
  obtain ⟨φR, hφR_tsupp, hφR_supp, hφR_cd, hφR_range, hφR_one⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (Filter.inter_mem ((isOpen_matUGL 𝕂 n).mem_nhds ⟨1, rfl⟩) hU_w)
  obtain ⟨ψR, hψR_tsupp, hψR_supp, hψR_cd, hψR_range, hψR_one⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (Filter.inter_mem ((isOpen_awayGLLocus w).mem_nhds hB₁_loc) hU_away)
  have hts_φ : tsupport (fun M ↦ (φR M : ℂ)) ⊆ tsupport φR :=
    closure_mono fun M hM ↦ Function.mem_support.mpr fun h0 ↦ hM (by simp [h0])
  have hts_ψ : tsupport (fun B ↦ (ψR B : ℂ)) ⊆ tsupport ψR :=
    closure_mono fun B hB ↦ Function.mem_support.mpr fun h0 ↦ hB (by simp [h0])
  let φ₀ : smoothUGLSubmodule 𝕂 n :=
    ⟨fun M ↦ (φR M : ℂ), Complex.ofRealCLM.contDiff.comp hφR_cd,
      IsCompact.of_isClosed_subset hφR_supp (isClosed_tsupport _) hts_φ,
      hts_φ.trans (hφR_tsupp.trans Set.inter_subset_left)⟩
  let ψ_inf₀ : AwayMixedMat F n w → ℂ := fun B ↦ (ψR B : ℂ)
  have hψ_inf_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_inf₀ := Complex.ofRealCLM.contDiff.comp hψR_cd
  have hψ_inf_supp : HasCompactSupport ψ_inf₀ :=
    IsCompact.of_isClosed_subset hψR_supp (isClosed_tsupport _) hts_ψ
  have hψ_inf_loc : tsupport ψ_inf₀ ⊆ awayGLLocus F n w :=
    hts_ψ.trans (hψR_tsupp.trans Set.inter_subset_left)
  let ψ₀ := awayFactorFun w ψ_inf₀ Kf₀
  obtain ⟨hψ₀_cont, hψ₀_supp⟩ :=
    continuous_and_compactSupport_awayFactorFun hψ_inf_cd.continuous hψ_inf_supp hψ_inf_loc hKf₀
  let ψ_adm₀ := tensorAdmBump he he_symm φ₀ hψ_inf_cd hψ_inf_supp hψ_inf_loc
  obtain ⟨B_unif, _, hB_unif⟩ :=
    exists_uniform_norm_smoothCuspForm_le hπ (haarWeightEquiv ψ_adm₀).2 hKf₀
  let V_fin : ℝ := (finGLHaarMeasure F n (Kf₀ : Set G_fin)).toReal
  refine ⟨φ₀, ψ₀, hψ₀_cont, hψ₀_supp, V_fin * B_unif, ?_, fun u g ↦ ?_⟩
  · intro hzero
    let Φ₀ := placeFactorKernel e φ₀.1 ψ₀
    have hΦ₀_c := continuous_placeFactorKernel he (contDiff_smoothUGL φ₀).continuous hψ₀_cont
    have hΦ₀_s := hasCompactSupport_placeFactorKernel he_symm φ₀ hψ₀_supp
    have hre0 : RCLike.re ⟪x₀, adelicConvOp (adelicGLHaarMeasure F n) π hπ.2.2.1 hπ.2.2.2.1
        Φ₀ hΦ₀_c hΦ₀_s x₀⟫_ℂ = 0 := by
      dsimp only [cuspidalAdelicGLHaarMeasure] at hzero
      rw [congrArg (fun T : H →L[ℂ] H ↦ T x₀) hzero, zero_apply, inner_zero_right, map_zero]
    have hvec_int : Integrable (fun g : G ↦ Φ₀ g • π g x₀) (adelicGLHaarMeasure F n) :=
      (hΦ₀_c.smul (hπ.2.2.2.1 x₀)).integrable_of_hasCompactSupport
        (IsCompact.of_isClosed_subset hΦ₀_s (isClosed_tsupport _)
          (closure_mono fun g hg ↦ Function.mem_support.mpr fun h0 : Φ₀ g = 0 ↦
            hg (by change Φ₀ g • π g x₀ = 0; rw [h0, zero_smul])))
    let ΦR : G → ℝ := fun g ↦ (Φ₀ g).re
    have hΦ₀_real : ∀ g : G, Φ₀ g = (ΦR g : ℂ) := fun g ↦ by
      dsimp only [ΦR, Φ₀]
      rw [placeFactorKernel_apply]
      dsimp only [ψ₀, awayFactorFun, φ₀, ψ_inf₀]
      by_cases hk : (awayPlaceGLProj F n w g).2 ∈ Kf₀
      · simp [hk, Complex.ofReal_mul]
      · simp [hk]
    have hΦR_nn : ∀ g : G, 0 ≤ ΦR g := fun g ↦ by
      dsimp only [ΦR, Φ₀]
      rw [placeFactorKernel_apply]
      dsimp only [ψ₀, awayFactorFun, φ₀, ψ_inf₀]
      by_cases hk : (awayPlaceGLProj F n w g).2 ∈ Kf₀
      · simp only [Set.indicator_of_mem hk, Pi.one_apply, mul_one, ← Complex.ofReal_mul,
          Complex.ofReal_re]
        exact mul_nonneg (hφR_range ⟨_, rfl⟩).1 (hψR_range ⟨_, rfl⟩).1
      · simp [hk]
    have hre_int : RCLike.re ⟪x₀, adelicConvOp (adelicGLHaarMeasure F n) π hπ.2.2.1 hπ.2.2.2.1
        Φ₀ hΦ₀_c hΦ₀_s x₀⟫_ℂ = ∫ g : G, ΦR g * f_re g ∂adelicGLHaarMeasure F n := by
      rw [adelicConvOp_apply]
      have hc := (Complex.reCLM.comp ((innerSL ℂ x₀).restrictScalars ℝ)).integral_comp_comm hvec_int
      refine hc.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_))
      change (⟪x₀, Φ₀ g • π g x₀⟫_ℂ).re = ΦR g * (⟪x₀, π g x₀⟫_ℂ).re
      rw [inner_smul_right, hΦ₀_real g, Complex.re_ofReal_mul]
    have hΦR_cont : Continuous ΦR := Complex.reCLM.continuous.comp hΦ₀_c
    have hΦR_int : Integrable ΦR (adelicGLHaarMeasure F n) :=
      (Complex.reCLM.integrable_comp (hΦ₀_c.integrable_of_hasCompactSupport hΦ₀_s))
    have hprod_int : Integrable (fun g : G ↦ ΦR g * f_re g) (adelicGLHaarMeasure F n) :=
      (hΦR_cont.mul hf_re_cont).integrable_of_hasCompactSupport
        (IsCompact.of_isClosed_subset hΦ₀_s (isClosed_tsupport _)
          (closure_mono fun g hg ↦ Function.mem_support.mpr fun h0 : Φ₀ g = 0 ↦
            hg (by change ΦR g * f_re g = 0; rw [show ΦR g = 0 by simp [ΦR, h0], zero_mul])))
    have hpt_ge : ∀ g : G, ΦR g * c₀ ≤ ΦR g * f_re g := fun g ↦ by
      by_cases hg0 : ΦR g = 0
      · simp [hg0]
      · have hdecomp := glOfInfiniteAdele_mul_glOfFiniteAdele_proj F g
        have hΦ₀_ne : placeFactorKernel e φ₀.1 ψ₀ g ≠ 0 := fun h0 ↦
          hg0 (by change (placeFactorKernel e φ₀.1 ψ₀ g).re = 0; rw [h0, Complex.zero_re])
        rw [← hdecomp, placeFactorKernel_awayFactorFun_eq he he_symm φ₀ hψ_inf_cd hψ_inf_supp
          hψ_inf_loc Kf₀] at hΦ₀_ne
        have h1_ne := left_ne_zero_of_mul hΦ₀_ne
        have h2_ne := right_ne_zero_of_mul hΦ₀_ne
        have hk_mem : glFinProj F n g ∈ Kf₀ := by
          by_contra hnot
          exact h2_ne (Set.indicator_of_notMem hnot _)
        let p_eqv := eqv (archInfToMixedMat (glInfProj F n g))
        have hp1_ne : φR p_eqv.1 ≠ 0 := fun h0 ↦
          left_ne_zero_of_mul h1_ne (by change (φR p_eqv.1 : ℂ) = 0; rw [h0, Complex.ofReal_zero])
        have hp2_ne : ψR p_eqv.2 ≠ 0 := fun h0 ↦
          right_ne_zero_of_mul h1_ne (by change (ψR p_eqv.2 : ℂ) = 0; rw [h0, Complex.ofReal_zero])
        have hm1 := hφR_tsupp (subset_tsupport φR hp1_ne)
        have hm2 := hψR_tsupp (subset_tsupport ψR hp2_ne)
        have hact_g : actMap (p_eqv, glFinProj F n g) = g := by
          dsimp only [actMap, p_eqv]
          rw [eqv.symm_apply_apply, archMixedToInfGL_archInfToMixedMat, hdecomp]
        have hg_in : g ∈ {h : G | c₀ < f_re h} :=
          hact_g ▸ hU_sub ⟨hUw_sub ⟨hm1.2, hm2.2⟩, hKf_sub hk_mem⟩
        exact mul_le_mul_of_nonneg_left (le_of_lt hg_in) (hΦR_nn g)
    have hlow : (∫ g : G, ΦR g ∂adelicGLHaarMeasure F n) * c₀ ≤
        ∫ g : G, ΦR g * f_re g ∂adelicGLHaarMeasure F n := by
      rw [← integral_mul_const]
      exact integral_mono_ae (hΦR_int.mul_const c₀) hprod_int (Filter.Eventually.of_forall hpt_ge)
    let ph := adelicGLProdHomeomorph F n
    have hΦR_fub : ∫ g : G, ΦR g ∂adelicGLHaarMeasure F n =
        V_fin * ∫ A : ArchMixedMat F n,
          |LinearMap.det (leftMulMixedLin A)|⁻¹ *
            (φR (eqv A).1 * ψR (eqv A).2) ∂Measure.addHaar := by
      have hp_int : Integrable (ΦR ∘ ph) ((infGLHaarMeasure F n).prod (finGLHaarMeasure F n)) :=
        (ph.measurableEmbedding.integrable_map_iff).mp hΦR_int
      change ∫ g, ΦR g ∂Measure.map ph ((infGLHaarMeasure F n).prod (finGLHaarMeasure F n)) = _
      rw [integral_map ph.continuous.aemeasurable hΦR_cont.aestronglyMeasurable]
      change ∫ x, (ΦR ∘ ph) x ∂((infGLHaarMeasure F n).prod (finGLHaarMeasure F n)) = _
      rw [MeasureTheory.integral_prod _ hp_int]
      have hfin_c : ∀ h_inf : G_inf,
          (∫ h_fin : G_fin, ΦR (ph (h_inf, h_fin)) ∂finGLHaarMeasure F n) =
            (φR (eqv (archInfToMixedMat h_inf)).1 * ψR (eqv (archInfToMixedMat h_inf)).2) *
              V_fin := fun h_inf ↦ by
        have hpt : ∀ h_fin : G_fin, ΦR (ph (h_inf, h_fin)) =
            (φR (eqv (archInfToMixedMat h_inf)).1 * ψR (eqv (archInfToMixedMat h_inf)).2) *
              (Kf₀ : Set G_fin).indicator (1 : G_fin → ℝ) h_fin := fun h_fin ↦ by
          have hc := congrArg Complex.re
            (placeFactorKernel_awayFactorFun_eq he he_symm φ₀ hψ_inf_cd hψ_inf_supp hψ_inf_loc
              Kf₀ h_inf h_fin)
          change (placeFactorKernel e φ₀.1 ψ₀
              (glOfInfiniteAdele F n h_inf * glOfFiniteAdele F n h_fin)).re = _
          rw [hc]
          dsimp only [tensorAdmBump, φ₀, ψ_inf₀]
          by_cases hk : h_fin ∈ Kf₀
          · simp only [Set.indicator_of_mem hk, Pi.one_apply, mul_one, ← Complex.ofReal_mul,
              Complex.ofReal_re]
            rfl
          · simp only [Set.indicator_of_notMem hk, mul_zero, Complex.zero_re]
        rw [funext hpt, integral_const_mul]
        congr 1
        rw [integral_indicator (isOpenCompactSubgroup_iff.mp hKf₀).1.measurableSet]
        change ∫ _ in (Kf₀ : Set G_fin), (1 : ℝ) ∂finGLHaarMeasure F n = V_fin
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
        rfl
      change (∫ h_inf : G_inf, (∫ h_fin : G_fin, ΦR (ph (h_inf, h_fin)) ∂finGLHaarMeasure F n)
        ∂infGLHaarMeasure F n) = _
      rw [funext hfin_c]
      let fnI : G_inf → ℝ := fun h_inf ↦
        (φR (eqv (archInfToMixedMat h_inf)).1 * ψR (eqv (archInfToMixedMat h_inf)).2) * V_fin
      have hfnI_cont : Continuous fnI :=
        (((hφR_cd.continuous.comp ((ContinuousLinearMap.fst ℝ _ _).continuous.comp
          (eqv.continuous.comp continuous_archInfToMixedMat))).mul
          (hψR_cd.continuous.comp ((ContinuousLinearMap.snd ℝ _ _).continuous.comp
            (eqv.continuous.comp continuous_archInfToMixedMat)))).mul continuous_const)
      change ∫ h_inf, fnI h_inf ∂Measure.map archMixedToInfGL
        ((Measure.addHaar : Measure (ArchMixedMat F n)).withDensity archJacDensity) = _
      have hlt_jac : ∀ᵐ A ∂(Measure.addHaar : Measure (ArchMixedMat F n)), archJacDensity A < ⊤ :=
        Filter.Eventually.of_forall fun A ↦ by
          by_cases hA : A ∈ archGLLocus F n <;> simp [archJacDensity_apply, hA]
      rw [integral_map measurable_archMixedToInfGL.aemeasurable hfnI_cont.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul measurable_archJacDensity hlt_jac,
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
      by_cases hA : A ∈ archGLLocus F n
      · have hjac_eq : (archJacDensity A).toReal = |LinearMap.det (leftMulMixedLin A)|⁻¹ := by
          rw [archJacDensity_apply, Set.indicator_of_mem hA, ENNReal.toReal_ofReal (abs_nonneg _),
            abs_det_inv_eq_det_inv_of_locus hA]
        dsimp only [fnI]
        rw [archInfToMixedMat_archMixedToInfGL hA, hjac_eq, smul_eq_mul]
        ring
      · have hψ0 : ψ_adm₀.1 A = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hA (mem_archGLLocus_iff.mpr ((isAdmissibleArchBump_iff.mp ψ_adm₀.2).2.2 A hm))
        have hprod0 : φR (eqv A).1 * ψR (eqv A).2 = 0 := by
          have hc0 := congrArg Complex.re hψ0
          simpa [ψ_adm₀, tensorAdmBump, φ₀, ψ_inf₀, eqv, ← Complex.ofReal_mul] using hc0
        have hjac0 : (archJacDensity A).toReal = 0 := by simp [archJacDensity_apply, hA]
        dsimp only
        rw [hjac0, smul_eq_mul, zero_mul, hprod0, mul_zero, mul_zero]
    have hV_pos : 0 < V_fin :=
      ENNReal.toReal_pos
        ((isOpenCompactSubgroup_iff.mp hKf₀).1.measure_pos (finGLHaarMeasure F n)
          ⟨1, Kf₀.one_mem⟩).ne'
        (isOpenCompactSubgroup_iff.mp hKf₀).2.measure_lt_top.ne
    let A_int : ArchMixedMat F n → ℝ := fun A ↦
      ((haarWeightEquiv ψ_adm₀).1 A).re
    have hA_eq : ∀ A : ArchMixedMat F n,
        |LinearMap.det (leftMulMixedLin A)|⁻¹ * (φR (eqv A).1 * ψR (eqv A).2) = A_int A :=
      fun A ↦ by
      dsimp only [A_int, haarWeightEquiv_apply, ψ_adm₀, tensorAdmBump, φ₀, ψ_inf₀]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hA_eq] at hΦR_fub
    have hA_cont : Continuous A_int :=
      Complex.reCLM.continuous.comp
        (isAdmissibleArchBump_iff.mp (haarWeightEquiv ψ_adm₀).2).1.continuous
    have hA_supp : HasCompactSupport A_int :=
      IsCompact.of_isClosed_subset (isAdmissibleArchBump_iff.mp (haarWeightEquiv ψ_adm₀).2).2.1
        (isClosed_tsupport _) (closure_mono fun A hA ↦
          Function.mem_support.mpr fun h0 : (haarWeightEquiv ψ_adm₀).1 A = 0 ↦
            hA (by change ((haarWeightEquiv ψ_adm₀).1 A).re = 0; rw [h0, Complex.zero_re]))
    have hA_int : Integrable A_int Measure.addHaar :=
      hA_cont.integrable_of_hasCompactSupport hA_supp
    have hA_nn : ∀ A, 0 ≤ A_int A := fun A ↦ by
      rw [← hA_eq A]
      exact mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
        (mul_nonneg (hφR_range ⟨_, rfl⟩).1 (hψR_range ⟨_, rfl⟩).1)
    have hA_pos_at_1 : 0 < A_int (archInfToMixedMat 1) := by
      rw [← hA_eq, h1_eqv]
      dsimp only
      have hφ1 : φR 1 = 1 := by simpa using hφR_one
      have hψ1 : ψR B₁ = 1 := by simpa using hψR_one
      rw [hφ1, hψ1, mul_one, leftMulMixedLin_one, LinearMap.det_id, abs_one, inv_one, mul_one]
      exact zero_lt_one
    have hA_int_pos : 0 < ∫ A, A_int A ∂Measure.addHaar := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg hA_nn hA_int]
      exact hA_cont.isOpen_support.measure_pos Measure.addHaar
        ⟨archInfToMixedMat 1, Function.mem_support.mpr hA_pos_at_1.ne'⟩
    rw [hre_int] at hre0
    rw [hre0, hΦR_fub] at hlow
    linarith [mul_pos (mul_pos hV_pos hA_int_pos) hc₀_pos]
  · change ‖smoothAutomorphicConv (adelicGLHaarMeasure F n) (repEmb hπ)
        (placeFactorKernel e φ₀.1 ψ₀) u g‖ ≤ V_fin * B_unif * ‖u.1‖
    rw [smoothAutomorphicConv_placeFactorKernel_eq_smoothCuspForm hπ he he_symm φ₀ hψ_inf_cd
      hψ_inf_supp hψ_inf_loc hKf₀ u g, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB_unif u.1 g) ENNReal.toReal_nonneg

/-- Fubini slice transfer of an extended factorized convolution scalar `χZ` from place-$w$
matrix operators `D_mat` to the global admissible bump operator `D_adm` on `smoothCuspForm`. -/
theorem transfer_central_scalar_to_admBumpSubmodule
    {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {𝕂 : Type*} [RCLike 𝕂] {e : w.Completion ≃+* 𝕂}
    (he : Continuous e) (he_symm : Continuous e.symm)
    (D_mat : Module.End ℂ (smoothUGLSubmodule 𝕂 n))
    (D_adm : Module.End ℂ (admBumpSubmodule F n))
    (hslice : ∀ (B : AwayMixedMat F n w) (φ : admBumpSubmodule F n),
      admSliceSmoothUGL he he_symm B (D_adm φ) = D_mat (admSliceSmoothUGL he he_symm B φ))
    {χZ : ℂ}
    (hext_scalar :
      let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
        borel (GL (Fin n) (AdeleRing (𝓞 F) F))
      let _ : BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := ⟨rfl⟩
      let _ : IsFiniteMeasureOnCompacts (cuspidalAdelicGLHaarMeasure F n) :=
        isFiniteMeasureOnCompacts_cuspidalAdelicGLHaarMeasure n
      ∀ (φ : smoothUGLSubmodule 𝕂 n) (ψ : AwayArchFinGL F n w → ℂ)
        (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) {B B' : ℝ}
        (hbound : ∀ (u : cuspidalModelSub hπ) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
          ‖smoothAutomorphicConv (cuspidalAdelicGLHaarMeasure F n) (cuspidalModelEmb hπ)
            (placeFactorKernel e φ.1 ψ) u g‖ ≤ B * ‖u.1‖)
        (hbound' : ∀ (u : cuspidalModelSub hπ) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
          ‖smoothAutomorphicConv (cuspidalAdelicGLHaarMeasure F n) (cuspidalModelEmb hπ)
            (placeFactorKernel e (D_mat φ).1 ψ) u g‖ ≤ B' * ‖u.1‖)
        (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
        adelicExtendedConv (cuspidalAdelicGLHaarMeasure F n) (cuspidalModel_dense hπ)
            (cuspidalModelEmb hπ) (cuspidalModel_continuous hπ)
            (placeFactorKernel e (D_mat φ).1 ψ)
            (continuous_placeFactorKernel he (contDiff_smoothUGL (D_mat φ)).continuous hψ_cont)
            (hasCompactSupport_placeFactorKernel he_symm (D_mat φ) hψ_supp) hbound' x g =
          χZ * adelicExtendedConv (cuspidalAdelicGLHaarMeasure F n) (cuspidalModel_dense hπ)
            (cuspidalModelEmb hπ) (cuspidalModel_continuous hπ)
            (placeFactorKernel e φ.1 ψ)
            (continuous_placeFactorKernel he (contDiff_smoothUGL φ).continuous hψ_cont)
            (hasCompactSupport_placeFactorKernel he_symm φ hψ_supp) hbound x g)
    (Ψ : admBumpSubmodule F n)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    smoothCuspForm ω π (haarWeightEquiv (D_adm Ψ)).1 Kf x g =
      χZ * smoothCuspForm ω π (haarWeightEquiv Ψ).1 Kf x g := by
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_fin := borel G_fin
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : Measure.IsHaarMeasure (finGLHaarMeasure F n) := isHaarMeasure_finGLHaarMeasure F n
  have _ : IsFiniteMeasureOnCompacts (adelicGLHaarMeasure F n) :=
    isFiniteMeasureOnCompacts_adelicGLHaarMeasure n
  have _ : IsFiniteMeasureOnCompacts (cuspidalAdelicGLHaarMeasure F n) :=
    isFiniteMeasureOnCompacts_cuspidalAdelicGLHaarMeasure n
  obtain ⟨_, _, _, _, hdense, _, _, _, hι_props, _⟩ := repSpec hπ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmodel, _⟩ :=
    exists_dense_model_smoothCuspForm hπ
  have hcl : IsClosed {y : H | smoothCuspForm ω π (haarWeightEquiv (D_adm Ψ)).1 Kf y g =
      χZ * smoothCuspForm ω π (haarWeightEquiv Ψ).1 Kf y g} :=
    isClosed_eq ((hmodel (haarWeightEquiv (D_adm Ψ)).2 hKf).1 g)
      (continuous_const.mul ((hmodel (haarWeightEquiv Ψ).2 hKf).1 g))
  refine hcl.closure_subset_iff.mpr ?_ (hdense x)
  intro y hy
  let u : repSub hπ := ⟨y, hy⟩
  have hV_ne : ((finGLHaarMeasure F n (Kf : Set G_fin)).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos
      ((isOpenCompactSubgroup_iff.mp hKf).1.measure_pos (finGLHaarMeasure F n) ⟨1, Kf.one_mem⟩).ne'
      (isOpenCompactSubgroup_iff.mp hKf).2.measure_lt_top.ne).ne'
  have htensor : ∀ (φ : smoothUGLSubmodule 𝕂 n) {ψ_inf : AwayMixedMat F n w → ℂ}
      (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_inf) (hψ_supp : HasCompactSupport ψ_inf)
      (hψ_loc : tsupport ψ_inf ⊆ awayGLLocus F n w),
      smoothCuspForm ω π (haarWeightEquiv (tensorAdmBump he he_symm (D_mat φ) hψ_cd hψ_supp
          hψ_loc)).1 Kf u.1 g =
        χZ * smoothCuspForm ω π (haarWeightEquiv (tensorAdmBump he he_symm φ hψ_cd hψ_supp
          hψ_loc)).1 Kf u.1 g := fun φ {ψ_inf} hψ_cd hψ_supp hψ_loc ↦ by
    let ψa := awayFactorFun w ψ_inf Kf
    obtain ⟨hψa_c, hψa_s⟩ :=
      continuous_and_compactSupport_awayFactorFun hψ_cd.continuous hψ_supp hψ_loc hKf
    obtain ⟨B₀, _, hB₀⟩ := exists_uniform_norm_smoothCuspForm_le hπ
      (haarWeightEquiv (tensorAdmBump he he_symm φ hψ_cd hψ_supp hψ_loc)).2 hKf
    obtain ⟨B₁, _, hB₁⟩ := exists_uniform_norm_smoothCuspForm_le hπ
      (haarWeightEquiv (tensorAdmBump he he_symm (D_mat φ) hψ_cd hψ_supp hψ_loc)).2 hKf
    let V_fin : ℝ := (finGLHaarMeasure F n (Kf : Set G_fin)).toReal
    have hb₀ : ∀ (v : cuspidalModelSub hπ) (h : G),
        ‖smoothAutomorphicConv (cuspidalAdelicGLHaarMeasure F n) (cuspidalModelEmb hπ)
          (placeFactorKernel e φ.1 ψa) v h‖ ≤ (V_fin * B₀) * ‖v.1‖ := fun v h ↦ by
      change ‖smoothAutomorphicConv (adelicGLHaarMeasure F n) (repEmb hπ)
        (placeFactorKernel e φ.1 ψa) v h‖ ≤ (V_fin * B₀) * ‖v.1‖
      rw [smoothAutomorphicConv_placeFactorKernel_eq_smoothCuspForm hπ he he_symm φ hψ_cd
        hψ_supp hψ_loc hKf v h, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB₀ v.1 h) ENNReal.toReal_nonneg
    have hb₁ : ∀ (v : cuspidalModelSub hπ) (h : G),
        ‖smoothAutomorphicConv (cuspidalAdelicGLHaarMeasure F n) (cuspidalModelEmb hπ)
          (placeFactorKernel e (D_mat φ).1 ψa) v h‖ ≤ (V_fin * B₁) * ‖v.1‖ := fun v h ↦ by
      change ‖smoothAutomorphicConv (adelicGLHaarMeasure F n) (repEmb hπ)
        (placeFactorKernel e (D_mat φ).1 ψa) v h‖ ≤ (V_fin * B₁) * ‖v.1‖
      rw [smoothAutomorphicConv_placeFactorKernel_eq_smoothCuspForm hπ he he_symm (D_mat φ) hψ_cd
        hψ_supp hψ_loc hKf v h, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB₁ v.1 h) ENNReal.toReal_nonneg
    let u' : cuspidalModelSub hπ := ⟨y, hy⟩
    have heq := hext_scalar φ ψa hψa_c hψa_s hb₀ hb₁ u'.1 g
    rw [adelicExtendedConv_coe_mem, adelicExtendedConv_coe_mem] at heq
    change smoothAutomorphicConv (adelicGLHaarMeasure F n) (repEmb hπ)
        (placeFactorKernel e (D_mat φ).1 ψa) u g =
      χZ * smoothAutomorphicConv (adelicGLHaarMeasure F n) (repEmb hπ)
        (placeFactorKernel e φ.1 ψa) u g at heq
    rw [smoothAutomorphicConv_placeFactorKernel_eq_smoothCuspForm hπ he he_symm (D_mat φ) hψ_cd
        hψ_supp hψ_loc hKf u g,
      smoothAutomorphicConv_placeFactorKernel_eq_smoothCuspForm hπ he he_symm φ hψ_cd
        hψ_supp hψ_loc hKf u g] at heq
    exact mul_left_cancel₀ hV_ne (heq.trans (mul_left_comm _ _ _))
  have hFu_cont : Continuous (repEmb hπ u) := (hι_props u).1
  obtain ⟨hc_in_u, _⟩ := continuousOn_convInner hFu_cont hKf
  let ci_g : ArchMixedMat F n → ℂ := fun A ↦ convInner (repEmb hπ u) Kf g A
  have hci_g_contOn : ContinuousOn ci_g (archGLLocus F n) :=
    (hc_in_u.comp ((continuousOn_const (c := g)).prodMk continuousOn_id)
      fun A hA ↦ ⟨trivial, hA⟩).congr fun _ _ ↦ rfl
  let eqv := placeMixedMatEquiv n e he he_symm
  let K_M := Matrix (Fin n) (Fin n) 𝕂
  let A_M := AwayMixedMat F n w
  have _ : ProperSpace 𝕂 := @FiniteDimensional.proper_rclike 𝕂 𝕂 _ _ _ inferInstance
  have _ : SecondCountableTopology ℂ :=
    Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology
  have _ : SecondCountableTopology K_M :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝕂))
  have _ : LocallyCompactSpace K_M :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → 𝕂))
  have _ : BorelSpace K_M :=
    inferInstanceAs (BorelSpace (Fin n → Fin n → 𝕂))
  have _ : Countable {v : InfinitePlace F // v.IsReal ∧ v ≠ w} := Finite.to_countable
  have _ : Countable {v : InfinitePlace F // v.IsComplex ∧ v ≠ w} := Finite.to_countable
  have _ : SecondCountableTopology A_M := inferInstance
  have _ : BorelSpace A_M := inferInstance
  let kerPair : K_M × A_M → ℂ := fun p ↦
    ((|LinearMap.det (leftMulMixedLin (eqv.symm p))|⁻¹ : ℝ) : ℂ) * ci_g (eqv.symm p)
  have hker_contOn : ContinuousOn kerPair (matUGL 𝕂 n ×ˢ awayGLLocus F n w) := by
    have hmaps : MapsTo eqv.symm (matUGL 𝕂 n ×ˢ awayGLLocus F n w) (archGLLocus F n) :=
      fun p hp ↦ by
        obtain ⟨u_p, hu_p⟩ := hp.1
        rw [archGLLocus_iff_placeMixedMatEquiv he he_symm, eqv.apply_symm_apply]
        exact ⟨hu_p ▸ u_p.isUnit, hp.2⟩
    have hjac_c : ContinuousOn
        (fun A : ArchMixedMat F n ↦ ((|LinearMap.det (leftMulMixedLin A)|⁻¹ : ℝ) : ℂ))
        (archGLLocus F n) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((contDiffOn_abs_det_leftMulMixedLin.inv fun A hA ↦
          abs_ne_zero.mpr (leftMulMixedLin_det_ne_zero_of_locus hA)).continuousOn)
    have h1 : ContinuousOn
        (fun p : K_M × A_M ↦ ((|LinearMap.det (leftMulMixedLin (eqv.symm p))|⁻¹ : ℝ) : ℂ))
        (matUGL 𝕂 n ×ˢ awayGLLocus F n w) :=
      hjac_c.comp eqv.symm.continuous.continuousOn hmaps
    have h2 : ContinuousOn (fun p : K_M × A_M ↦ ci_g (eqv.symm p))
        (matUGL 𝕂 n ×ˢ awayGLLocus F n w) :=
      hci_g_contOn.comp eqv.symm.continuous.continuousOn hmaps
    exact h1.mul h2
  let sliceInt : smoothUGLSubmodule 𝕂 n → A_M → ℂ := fun φ B ↦
    ∫ M : K_M, φ.1 M * kerPair (M, B) ∂Measure.addHaar
  have hsliceInt_contOn : ∀ φ : smoothUGLSubmodule 𝕂 n,
      ContinuousOn (sliceInt φ) (awayGLLocus F n w) := fun φ ↦ by
    let μK : Measure K_M := (Measure.addHaar : Measure K_M).restrict (tsupport φ.1)
    have _ : IsFiniteMeasure μK := ⟨by
      rw [Measure.restrict_apply_univ]
      exact φ.2.2.1.measure_lt_top⟩
    let Ψp : A_M → K_M → ℂ := fun B M ↦ φ.1 M * kerPair (M, B)
    have hΨp_contOn : ContinuousOn (Function.uncurry Ψp)
        (awayGLLocus F n w ×ˢ (Set.univ : Set K_M)) := by
      rintro ⟨B, M⟩ ⟨hB, _⟩
      by_cases hM : M ∈ matUGL 𝕂 n
      · have hU : IsOpen (awayGLLocus F n w ×ˢ matUGL 𝕂 n) :=
          (isOpen_awayGLLocus w).prod (isOpen_matUGL 𝕂 n)
        have hcOn : ContinuousOn (Function.uncurry Ψp) (awayGLLocus F n w ×ˢ matUGL 𝕂 n) :=
          (φ.2.1.continuous.comp continuous_snd).continuousOn.mul
            (hker_contOn.comp (continuous_snd.prodMk continuous_fst).continuousOn
              fun q hq ↦ ⟨hq.2, hq.1⟩)
        exact (hcOn.continuousAt (hU.mem_nhds ⟨hB, hM⟩)).continuousWithinAt
      · have hU : IsOpen ((Set.univ : Set A_M) ×ˢ (tsupport φ.1)ᶜ) :=
          isOpen_univ.prod (isClosed_tsupport φ.1).isOpen_compl
        have hnot : M ∉ tsupport φ.1 := fun hmem ↦ hM (φ.2.2.2 hmem)
        exact ((continuousAt_const (y := (0 : ℂ))).congr
          (Filter.mem_of_superset (hU.mem_nhds ⟨trivial, hnot⟩) fun q hq ↦ by
            change (0 : ℂ) = Ψp q.1 q.2
            dsimp only [Ψp]
            rw [image_eq_zero_of_notMem_tsupport hq.2, zero_mul])).continuousWithinAt
    have hc : ContinuousOn (fun B ↦ ∫ M, Ψp B M ∂μK) (awayGLLocus F n w) :=
      continuousOn_integral_of_compact_support φ.2.2.1 hΨp_contOn
        fun _ _ _ hM ↦ by dsimp only [Ψp]; rw [image_eq_zero_of_notMem_tsupport hM, zero_mul]
    refine hc.congr fun B _ ↦ ?_
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun M hM ↦ by
      dsimp only [Ψp]
      rw [image_eq_zero_of_notMem_tsupport hM, zero_mul]
  let μ_push : Measure (K_M × A_M) :=
    Measure.map eqv (Measure.addHaar : Measure (ArchMixedMat F n))
  let μ_prod : Measure (K_M × A_M) :=
    (Measure.addHaar : Measure K_M).prod (Measure.addHaar : Measure A_M)
  have _ : Measure.IsAddHaarMeasure μ_prod := inferInstance
  have _ : μ_push.IsAddLeftInvariant := ⟨fun p ↦ by
    dsimp only [μ_push]
    rw [Measure.map_map (continuous_const_add p).measurable eqv.continuous.measurable]
    have hcomp : ((p + ·) ∘ eqv) = (eqv ∘ (eqv.symm p + ·)) :=
      funext fun A ↦ by simp
    rw [hcomp, ← Measure.map_map eqv.continuous.measurable
      (continuous_const_add (eqv.symm p)).measurable,
      map_add_left_eq_self]⟩
  have _ : IsFiniteMeasureOnCompacts μ_push := ⟨fun K hK ↦ by
    rw [Measure.map_apply eqv.continuous.measurable hK.isClosed.measurableSet]
    have hpre : eqv ⁻¹' K = eqv.symm '' K := Set.ext fun A ↦
      ⟨fun h ↦ ⟨eqv A, h, eqv.symm_apply_apply A⟩,
        fun ⟨p, hp, hAp⟩ ↦ by
          change eqv A ∈ K
          rwa [← hAp, eqv.apply_symm_apply]⟩
    rw [hpre]
    exact (hK.image eqv.symm.continuous).measure_lt_top⟩
  have hpush_open : μ_push.IsOpenPosMeasure :=
    eqv.continuous.isOpenPosMeasure_map eqv.surjective
  have hmap_eqv : μ_push = (Measure.addHaarScalarFactor μ_push μ_prod : ℝ≥0∞) • μ_prod :=
    Measure.isAddLeftInvariant_eq_smul μ_push μ_prod
  let c_det : ℝ := (Measure.addHaarScalarFactor μ_push μ_prod : ℝ)
  have hc_det_pos : 0 < c_det := by
    have hne : Measure.addHaarScalarFactor μ_push μ_prod ≠ 0 := fun h0 ↦ by
      have huniv : μ_push Set.univ = 0 := by
        rw [hmap_eqv, h0]
        simp
      exact (isOpen_univ.measure_pos μ_push ⟨0, trivial⟩).ne' huniv
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hne)
  have hfub_adm : ∀ Φ : admBumpSubmodule F n,
      smoothCuspForm ω π (haarWeightEquiv Φ).1 Kf u.1 g =
        (c_det : ℂ) * ∫ B : A_M, sliceInt (sliceSmoothUGL he he_symm B Φ) B ∂Measure.addHaar :=
    fun Φ ↦ by
      rw [smoothCuspForm_coe_repSub hπ (haarWeightEquiv Φ).2 hKf u g, convFun_eq]
      let pullP : K_M × A_M → ℂ := fun p ↦ Φ.1 (eqv.symm p) * kerPair p
      have hpull_eq : ∀ A : ArchMixedMat F n,
          (haarWeightEquiv Φ).1 A * convInner (repEmb hπ u) Kf g A = pullP (eqv A) := fun A ↦ by
        dsimp only [pullP, kerPair, ci_g, haarWeightEquiv_apply]
        rw [eqv.symm_apply_apply]
        ring
      simp_rw [hpull_eq]
      have hpull_cont : Continuous pullP := by
        have hc0 : Continuous (fun A : ArchMixedMat F n ↦ (haarWeightEquiv Φ).1 A * ci_g A) := by
          simpa only [smul_eq_mul] using
            continuous_smul_of_tsupport_subset_open (isOpen_archGLLocus F n)
              (isAdmissibleArchBump_iff.mp (haarWeightEquiv Φ).2).1.continuous
              (fun A hA ↦ mem_archGLLocus_iff.mpr
                ((isAdmissibleArchBump_iff.mp (haarWeightEquiv Φ).2).2.2 A hA)) hci_g_contOn
        exact (hc0.comp eqv.symm.continuous).congr fun p ↦ by
          dsimp only [Function.comp_apply, pullP, kerPair, haarWeightEquiv_apply]
          ring
      have hpull_supp : HasCompactSupport pullP := by
        have hsub : tsupport pullP ⊆ eqv '' tsupport Φ.1 :=
          closure_minimal (fun p hp ↦ ⟨eqv.symm p, subset_tsupport _ (left_ne_zero_of_mul hp),
            eqv.apply_symm_apply p⟩)
            (eqv.toHomeomorph.isClosedMap _ (isClosed_tsupport _))
        exact IsCompact.of_isClosed_subset
          ((isAdmissibleArchBump_iff.mp Φ.2).2.1.image eqv.continuous) (isClosed_tsupport _) hsub
      have hprod_int : Integrable pullP
          ((Measure.addHaar : Measure K_M).prod (Measure.addHaar : Measure A_M)) :=
        hpull_cont.integrable_of_hasCompactSupport hpull_supp
      rw [← integral_map eqv.continuous.aemeasurable hpull_cont.aestronglyMeasurable]
      change ∫ x, pullP x ∂μ_push = _
      rw [hmap_eqv, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul,
        MeasureTheory.integral_prod_symm _ hprod_int]
      rfl
  have hslice_pt : ∀ B₀ : A_M,
      sliceInt (sliceSmoothUGL he he_symm B₀ (D_adm Ψ)) B₀ =
        χZ * sliceInt (sliceSmoothUGL he he_symm B₀ Ψ) B₀ := fun B₀ ↦ by
    by_cases hB₀ : B₀ ∈ awayGLLocus F n w
    · have hslice' : sliceSmoothUGL he he_symm B₀ (D_adm Ψ) =
          D_mat (sliceSmoothUGL he he_symm B₀ Ψ) := hslice B₀ Ψ
      rw [hslice']
      let φ₀ := sliceSmoothUGL he he_symm B₀ Ψ
      let diffB : A_M → ℂ := fun B ↦ sliceInt (D_mat φ₀) B - χZ * sliceInt φ₀ B
      have hdiff_contOn : ContinuousOn diffB (awayGLLocus F n w) :=
        (hsliceInt_contOn (D_mat φ₀)).sub (continuousOn_const.mul (hsliceInt_contOn φ₀))
      by_contra hne
      let z₀ : ℂ := star (diffB B₀)
      have hpos₀ : 0 < (z₀ * diffB B₀).re := by
        dsimp only [z₀]
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
      let V_pos : Set A_M := awayGLLocus F n w ∩ {B : A_M | 0 < (z₀ * diffB B).re}
      have hV_open : IsOpen V_pos :=
        (Complex.reCLM.continuous.comp_continuousOn
          (continuousOn_const.mul hdiff_contOn)).isOpen_inter_preimage
          (isOpen_awayGLLocus w) (isOpen_lt continuous_const continuous_id)
      obtain ⟨ψR, hψR_tsupp, hψR_supp, hψR_cd, hψR_range, hψR_one⟩ :=
        exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hV_open.mem_nhds ⟨hB₀, hpos₀⟩)
      have hts_ψ : tsupport (fun B ↦ (ψR B : ℂ)) ⊆ tsupport ψR :=
        closure_mono fun B hB ↦ Function.mem_support.mpr fun h0 ↦ hB (by simp [h0])
      let ψ_inf : A_M → ℂ := fun B ↦ (ψR B : ℂ)
      have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_inf := Complex.ofRealCLM.contDiff.comp hψR_cd
      have hψ_supp : HasCompactSupport ψ_inf :=
        IsCompact.of_isClosed_subset hψR_supp (isClosed_tsupport _) hts_ψ
      have hψ_loc : tsupport ψ_inf ⊆ awayGLLocus F n w :=
        hts_ψ.trans (hψR_tsupp.trans Set.inter_subset_left)
      have hten := htensor φ₀ hψ_cd hψ_supp hψ_loc
      have hslice_ten : ∀ φ_t : smoothUGLSubmodule 𝕂 n, ∀ B : A_M,
          sliceInt (sliceSmoothUGL he he_symm B
            (tensorAdmBump he he_symm φ_t hψ_cd hψ_supp hψ_loc)) B =
            ψ_inf B * sliceInt φ_t B := fun φ_t B ↦ by
        dsimp only [sliceInt]
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun M ↦ ?_)
        dsimp only
        rw [sliceSmoothUGL_apply]
        dsimp only [tensorAdmBump]
        rw [eqv.apply_symm_apply]
        ring
      rw [hfub_adm, hfub_adm, mul_left_comm] at hten
      have hint_eq := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc_det_pos.ne') hten
      simp_rw [hslice_ten] at hint_eq
      have hint_sub : ∀ φ_t : smoothUGLSubmodule 𝕂 n,
          Integrable (fun B : A_M ↦ ψ_inf B * sliceInt φ_t B) Measure.addHaar := fun φ_t ↦ by
        have hc_B : Continuous (fun B : A_M ↦ ψ_inf B * sliceInt φ_t B) := by
          simpa only [smul_eq_mul] using
            continuous_smul_of_tsupport_subset_open (isOpen_awayGLLocus w)
              hψ_cd.continuous hψ_loc (hsliceInt_contOn φ_t)
        exact hc_B.integrable_of_hasCompactSupport
          (IsCompact.of_isClosed_subset hψ_supp (isClosed_tsupport _)
            (closure_mono (support_mul_subset_left _ _)))
      have hint_diff0 : ∫ B : A_M, ψ_inf B * diffB B ∂Measure.addHaar = 0 := by
        have hfn : (fun B : A_M ↦ ψ_inf B * diffB B) =
            fun B : A_M ↦ ψ_inf B * sliceInt (D_mat φ₀) B - χZ * (ψ_inf B * sliceInt φ₀ B) :=
          funext fun B ↦ by dsimp only [diffB]; ring
        rw [hfn, integral_sub (hint_sub (D_mat φ₀)) ((hint_sub φ₀).const_mul χZ),
          integral_const_mul, hint_eq, sub_self]
      let gR : A_M → ℝ := fun B ↦ ψR B * (z₀ * diffB B).re
      have hgR_eq : ∀ B : A_M, gR B = (z₀ * (ψ_inf B * diffB B)).re := fun B ↦ by
        dsimp only [gR, ψ_inf]
        rw [← mul_assoc, mul_comm z₀ (ψR B : ℂ), mul_assoc, Complex.re_ofReal_mul]
      have hgR_int0 : ∫ B : A_M, gR B ∂Measure.addHaar = 0 := by
        simp_rw [hgR_eq]
        have hi := ((hint_sub (D_mat φ₀)).sub ((hint_sub φ₀).const_mul χZ)).const_mul z₀
        have hi' : Integrable (fun B : A_M ↦ z₀ * (ψ_inf B * diffB B)) Measure.addHaar :=
          hi.congr (Filter.Eventually.of_forall fun B ↦ by
            dsimp only [diffB, Pi.sub_apply]
            ring)
        have hc_re := Complex.reCLM.integral_comp_comm hi'
        simp only [Complex.reCLM_apply] at hc_re
        rw [hc_re, integral_const_mul, hint_diff0, mul_zero, Complex.zero_re]
      have hgR_cont : Continuous gR := by
        rw [funext hgR_eq]
        refine Complex.reCLM.continuous.comp (continuous_const.mul ?_)
        simpa only [smul_eq_mul] using
          continuous_smul_of_tsupport_subset_open (isOpen_awayGLLocus w)
            hψ_cd.continuous hψ_loc hdiff_contOn
      have hgR_int : Integrable gR Measure.addHaar :=
        hgR_cont.integrable_of_hasCompactSupport
          (IsCompact.of_isClosed_subset hψR_supp (isClosed_tsupport _)
            (closure_mono fun B hB ↦ Function.mem_support.mpr fun h0 ↦ hB (by simp [gR, h0])))
      have hgR_nn : ∀ B : A_M, 0 ≤ gR B := fun B ↦ by
        by_cases hB : ψR B = 0
        · simp [gR, hB]
        · have hm := hψR_tsupp (subset_tsupport ψR hB)
          exact mul_nonneg (hψR_range ⟨_, rfl⟩).1 hm.2.le
      have hgR_pos : 0 < ∫ B : A_M, gR B ∂Measure.addHaar := by
        rw [MeasureTheory.integral_pos_iff_support_of_nonneg hgR_nn hgR_int]
        refine hgR_cont.isOpen_support.measure_pos Measure.addHaar ⟨B₀, Function.mem_support.mpr ?_⟩
        dsimp only [gR]
        rw [hψR_one, one_mul]
        exact hpos₀.ne'
      linarith
    · have hzero_slice : ∀ Φ : admBumpSubmodule F n, sliceSmoothUGL he he_symm B₀ Φ = 0 :=
        fun Φ ↦ Subtype.ext <| funext fun M ↦ by
          by_contra hne
          have hm : eqv.symm (M, B₀) ∈ archGLLocus F n :=
            mem_archGLLocus_iff.mpr ((isAdmissibleArchBump_iff.mp Φ.2).2.2 _
              (subset_tsupport Φ.1 hne))
          have ha := ((archGLLocus_iff_placeMixedMatEquiv he he_symm _).mp hm).2
          exact hB₀ (by simpa [eqv] using ha)
      rw [hzero_slice (D_adm Ψ), hzero_slice Ψ]
      simp [sliceInt]
  change smoothCuspForm ω π (haarWeightEquiv (D_adm Ψ)).1 Kf u.1 g =
    χZ * smoothCuspForm ω π (haarWeightEquiv Ψ).1 Kf u.1 g
  rw [hfub_adm (D_adm Ψ), hfub_adm Ψ, mul_left_comm]
  congr 1
  simp_rw [hslice_pt]
  exact integral_const_mul χZ _

end CentralScalarTransfer

/-! ### 2. Placewise Universal Enveloping Algebra Actions on `admBumpSubmodule` -/

section PlacewiseUEA

/-- Real-place universal enveloping algebra action of $U(\mathfrak{gl}_n(\mathbb{C}))$ on
`admBumpSubmodule F n` induced by a continuous isomorphism $e : F_w \simeq_{+*} \mathbb{R}$. -/
@[expose] def admUEAEndReal {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    (e : w.Completion ≃+* ℝ) (he : Continuous e) (he_symm : Continuous e.symm) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (admBumpSubmodule F n) :=
  UniversalEnvelopingAlgebra.lift ℂ
    { toFun X := admPlaceLeftLie e he he_symm (X.map Complex.re) +
        Complex.I • admPlaceLeftLie e he he_symm (X.map Complex.im)
      map_add' X Y := by
        have hre : (X + Y).map Complex.re = X.map Complex.re + Y.map Complex.re :=
          Matrix.ext fun _ _ ↦ Complex.add_re _ _
        have him : (X + Y).map Complex.im = X.map Complex.im + Y.map Complex.im :=
          Matrix.ext fun _ _ ↦ Complex.add_im _ _
        rw [hre, him, admPlaceLeftLie_add, admPlaceLeftLie_add, smul_add]
        abel
      map_smul' c X := by
        have hre : (c • X).map Complex.re = c.re • X.map Complex.re - c.im • X.map Complex.im :=
          Matrix.ext fun i j ↦ by simp [Complex.mul_re, sub_eq_add_neg]
        have him : (c • X).map Complex.im = c.re • X.map Complex.im + c.im • X.map Complex.re :=
          Matrix.ext fun i j ↦ by simp [Complex.mul_im]
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        rw [RingHom.id_apply, hre, him, sub_eq_add_neg, admPlaceLeftLie_add,
          admPlaceLeftLie_add, ← neg_smul, admPlaceLeftLie_real_smul,
          admPlaceLeftLie_real_smul, admPlaceLeftLie_real_smul, admPlaceLeftLie_real_smul]
        apply LinearMap.ext fun φ ↦ Subtype.ext <| funext fun M ↦ ?_
        simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
          Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg]
        conv_rhs => rw [hc]
        linear_combination -(c.im * (admPlaceLeftLie e he he_symm (X.map Complex.im) φ).1 M) *
          Complex.I_sq
      map_lie' {X Y} := by
        let XR := X.map Complex.re
        let XI := X.map Complex.im
        let YR := Y.map Complex.re
        let YI := Y.map Complex.im
        have hbr_re : (X * Y - Y * X).map Complex.re =
            (XR * YR - YR * XR) - (XI * YI - YI * XI) :=
          Matrix.ext fun i j ↦ by
            simp only [XR, XI, YR, YI, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply,
              Complex.sub_re, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
            abel
        have hbr_im : (X * Y - Y * X).map Complex.im =
            (XR * YI - YI * XR) + (XI * YR - YR * XI) :=
          Matrix.ext fun i j ↦ by
            simp only [XR, XI, YR, YI, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
              Matrix.mul_apply, Complex.sub_im, Complex.im_sum, Complex.mul_im,
              Finset.sum_add_distrib]
            abel
        change admPlaceLeftLie e he he_symm ((X * Y - Y * X).map Complex.re) +
            Complex.I • admPlaceLeftLie e he he_symm ((X * Y - Y * X).map Complex.im) =
          (admPlaceLeftLie e he he_symm XR + Complex.I • admPlaceLeftLie e he he_symm XI) *
              (admPlaceLeftLie e he he_symm YR + Complex.I • admPlaceLeftLie e he he_symm YI) -
            (admPlaceLeftLie e he he_symm YR + Complex.I • admPlaceLeftLie e he he_symm YI) *
              (admPlaceLeftLie e he he_symm XR + Complex.I • admPlaceLeftLie e he he_symm XI)
        have hneg (A : Matrix (Fin n) (Fin n) ℝ) :
            admPlaceLeftLie e he he_symm (-A) = -admPlaceLeftLie e he he_symm A := by
          rw [← neg_one_smul ℝ A, admPlaceLeftLie_real_smul, Complex.ofReal_neg,
            Complex.ofReal_one, neg_one_smul ℂ (admPlaceLeftLie e he he_symm A)]
        rw [hbr_re, sub_eq_add_neg, admPlaceLeftLie_add, hneg, hbr_im, admPlaceLeftLie_add,
          ← admPlaceLeftLie_commutator he he_symm XR YR,
          ← admPlaceLeftLie_commutator he he_symm XI YI,
          ← admPlaceLeftLie_commutator he he_symm XR YI,
          ← admPlaceLeftLie_commutator he he_symm XI YR]
        apply LinearMap.ext fun φ ↦ Subtype.ext <| funext fun M ↦ ?_
        simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, map_add,
          LinearMap.map_smul, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_neg,
          Submodule.coe_smul_of_tower, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
          smul_eq_mul]
        linear_combination
          -(((admPlaceLeftLie e he he_symm XI (admPlaceLeftLie e he he_symm YI φ)).1 M -
            (admPlaceLeftLie e he he_symm YI (admPlaceLeftLie e he he_symm XI φ)).1 M)) *
            Complex.I_sq }

/-- Generator evaluation formula for `admUEAEndReal`. -/
theorem admUEAEndReal_ι {F : Type*} [Field F] [NumberField F] {n : ℕ} {w : InfinitePlace F}
    (e : w.Completion ≃+* ℝ) (he : Continuous e) (he_symm : Continuous e.symm)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    admUEAEndReal e he he_symm (UniversalEnvelopingAlgebra.ι ℂ X) =
      admPlaceLeftLie e he he_symm (X.map Complex.re) +
        Complex.I • admPlaceLeftLie e he he_symm (X.map Complex.im) :=
  UniversalEnvelopingAlgebra.lift_ι_apply _ _ X

end PlacewiseUEA

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg

end PaperLib
