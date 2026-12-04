module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.IBPLipschitzCore

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SnapperMultilinear
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValSerre
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetricExistence

/-!
# IBP Lipschitz Continuity on Algebraic Semipositive Model Tuples

Establishes uniform Lipschitz continuity of `∫ h d(algModelMeasure K Ls ms)` for any `ℤ`-model
function `h ∈ zModelFunctions K X` under perturbations of a single metric slot `ms 0` in
`metricDist`, with a Lipschitz constant depending only on `(h, Ls)`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter MeasureTheory
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre
open AlgebraicGeometry.ValLocalization AlgebraicGeometry.ValLocalizationEval
open AlgebraicGeometry.ValComponentExact AlgebraicGeometry.CokernelSnapper
open AlgebraicGeometry.CokernelEval AlgebraicGeometry.CokernelBound
open AlgebraicGeometry.CokernelCaseA AlgebraicGeometry.ModelIBP
open scoped BigOperators Cardinal ENNReal NNReal Topology

namespace AlgebraicGeometry.IBPLipschitz

section MainIBPLipschitz

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

private lemma zModel_ibp_single_eval
    {X' Y 𝒳₀' 𝒳₁' 𝒴 : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X'] [IsIntegral Y] [IsIntegral 𝒴]
    [IsProper (Y ↘ Spec (.of K))]
    [Scheme.IsProjectiveOver (X := 𝒳₀') (NormedField.valuationSubring K)]
    [Scheme.IsProjectiveOver (X := 𝒴) (NormedField.valuationSubring K)]
    {j₀' : X' ⟶ 𝒳₀'} {j₁' : X' ⟶ 𝒳₁'} {jY : Y ⟶ 𝒴}
    (h𝒳₀' : IsProperFlatModelOver K X' 𝒳₀' j₀')
    (h𝒳₁' : IsProperFlatModelOver K X' 𝒳₁' j₁')
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (φ' : Y ⟶ X') [Scheme.Hom.IsOver φ' (Spec (.of K))]
    [IsDominant φ'] [IsIso φ'.functionFieldMap]
    (π₁₀' : 𝒳₁' ⟶ 𝒳₀') (ψ' : 𝒴 ⟶ 𝒳₁')
    (hπ₁₀'_over : π₁₀' ≫ (𝒳₀' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁' ↘ Spec (.of (NormedField.valuationSubring K)))
    (hψ'_over : ψ' ≫ (𝒳₁' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hj₁₀' : j₁' ≫ π₁₀' = j₀') (hjY_comm : jY ≫ ψ' = φ' ≫ j₁')
    (hInj' : Set.InjOn (reductionCenter h𝒳₁') (topDimReductionSet K h𝒳₀'))
    {n : ℕ} (hnX' : X'.varietyDim K = n + 1) (hdim_Y : Y.varietyDim K = X'.varietyDim K)
    {𝒜₁' 𝒜₂' : InvertibleSheaf 𝒴} (Φ : 𝒜₂'.obj ⟶ 𝒜₁'.obj) [Mono Φ]
    (ht : IsBaseTorsion (NormedField.valuationSubring K) 𝒴 (cokernel Φ))
    (eS₂ : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
      𝒜₂'.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1] 𝒴.presheaf.stalk ξ.1)
    (eS₁ : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
      𝒜₁'.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1] 𝒴.presheaf.stalk ξ.1)
    (ℳ₀ : Fin n → InvertibleSheaf 𝒳₀') (ℳs : Fin n → InvertibleSheaf 𝒴)
    (hℳs : ∀ k : Fin n, ℳs k = (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj (ℳ₀ k))
    (S_filt' : Finset (topSpecialFiberPoints K Y 𝒴 h𝒴))
    (hS_filt' : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
      ξ ∈ S_filt' ↔ π₁₀' (ψ' ξ.1) ∈ topSpecialFiberPoints K X' 𝒳₀' h𝒳₀')
    (f : topSpecialFiberPoints K Y 𝒴 h𝒴 → ℝ) (c : ℝ)
    (hf : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
      let _ : IsOpenImmersion jY := isOpenImmersion_of_isProperFlatModelOver K h𝒴;
      let hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2;
      let hξ_tr := trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2;
      let q_ξ := (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose;
      let hq_gen : q_ξ.point = genericPoint Y :=
        (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose_spec.1;
      let toRes : Y.functionField →+* Y.residueField q_ξ.point :=
        (Y.residueFieldCongr hq_gen.symm).hom.hom.comp (Y.residue (genericPoint Y)).hom;
      let iB : 𝒴.presheaf.stalk ξ.1 →+* Y.functionField :=
        jY.functionFieldMap.hom.comp (algebraMap (𝒴.presheaf.stalk ξ.1) 𝒴.functionField);
      -Real.log (q_ξ.seminorm (toRes (iB ((eS₁ ξ) (stalkMapLinear ξ.1 Φ
          ((eS₂ ξ).symm 1)))))) = f ξ + c)
    (𝒢₀ : InvertibleSheaf 𝒳₀') :
    let _ := h𝒴.isProper_model
    let _ := h𝒴.flat_model
    let R := NormedField.valuationSubring K
    let _ : 𝒴.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    let _ : 𝒜₁'.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒜₁'.obj)
    let _ : 𝒜₂'.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒜₂'.obj)
    let _ : (cokernel Φ).IsCoherent := inferInstance
    let mult : topSpecialFiberPoints K Y 𝒴 h𝒴 → ℝ :=
      fun ξ ↦ (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ)
    let sp : topSpecialFiberPoints K Y 𝒴 h𝒴 → ℤ := fun ξ ↦
      specialFiberPtSnapper K 𝒴 (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
        (Y.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
          ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀') 𝒢₀ ℳ₀)
            (finCongr hnX' (finCongr hdim_Y i))))
    valSnapperSheaf K 𝒴 (n + 1) (cokernel Φ) ht
        (Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒴)
          ((InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj 𝒢₀) ℳs) =
      (∑ ξ ∈ S_filt', f ξ * mult ξ * (sp ξ : ℝ)) +
        c * ∑ ξ ∈ S_filt', mult ξ * (sp ξ : ℝ) := by
  classical
  dsimp only
  let _ := h𝒴.isProper_model
  let _ := h𝒴.flat_model
  let R := NormedField.valuationSubring K
  let _ : 𝒴.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
  let _ : 𝒜₁'.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒜₁'.obj)
  let _ : 𝒜₂'.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒜₂'.obj)
  let _ : (cokernel Φ).IsCoherent := inferInstance
  let hnY : Y.varietyDim K = n + 1 := hdim_Y.trans hnX'
  have heval_tuple : ∀ i_ξ : Fin (Y.varietyDim K),
      (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
          ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀') 𝒢₀ ℳ₀)
            (finCongr hnX' (finCongr hdim_Y i_ξ))) ≅
        (Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒴)
          ((InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj 𝒢₀) ℳs)
          (finCongr hnY i_ξ) := fun i_ξ ↦ by
    have hidx : finCongr hnX' (finCongr hdim_Y i_ξ) = finCongr hnY i_ξ := by ext; simp
    rw [hidx]
    exact Fin.cases
      (motive := fun j : Fin (n + 1) ↦
        (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
            ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀') 𝒢₀ ℳ₀) j) ≅
          (Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒴)
            ((InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj 𝒢₀) ℳs) j)
      (Iso.refl _) (fun k ↦ eqToIso (hℳs k).symm) (finCongr hnY i_ξ)
  rw [← valSnapperSheaf_finCongr hnY (cokernel Φ) ht,
    valSnapperSheaf_congr_Ls K 𝒴 (Y.varietyDim K) (cokernel Φ) ht heval_tuple,
    valSnapperSheaf_cokernel_eval_sum h𝒳₀' h𝒳₁' h𝒴 π₁₀' hπ₁₀'_over
      hj₁₀' hInj' φ' ψ' hψ'_over hjY_comm hdim_Y Φ ht eS₂ eS₁
      (fun i ↦ (Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀') 𝒢₀ ℳ₀)
        (finCongr hnX' i))]
  have hS_filt'_eq :
      Finset.univ.filter (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
        π₁₀' (ψ' ξ.1) ∈ topSpecialFiberPoints K X' 𝒳₀' h𝒳₀') = S_filt' := by
    ext ξ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hS_filt' ξ).symm
  rw [hS_filt'_eq]
  exact zModel_rewrite_shilov S_filt' _ f
    (fun ξ ↦ (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ))
    (fun ξ ↦ (specialFiberPtSnapper K 𝒴 (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
      (Y.varietyDim K) (fun i ↦ (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
        ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀') 𝒢₀ ℳ₀)
          (finCongr hnX' (finCongr hdim_Y i)))) : ℝ)) c hf

private lemma zModel_ibp_rewritten_identity
    {X X_h X' Y 𝒳₀ 𝒳₁ 𝒳_h' 𝒳₀' 𝒳₁' 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over X_h (Spec (.of K))]
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳_h' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₀' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral X_h] [IsIntegral X'] [IsIntegral Y]
    [IsIntegral 𝒴]
    [IsProper (Y ↘ Spec (.of K))]
    [Scheme.IsProjectiveOver (X := 𝒳₀') (NormedField.valuationSubring K)]
    [Scheme.IsProjectiveOver (X := 𝒴) (NormedField.valuationSubring K)]
    {j₀ : X ⟶ 𝒳₀} {j₁ : X ⟶ 𝒳₁} {j_h' : X_h ⟶ 𝒳_h'}
    {j₀' : X' ⟶ 𝒳₀'} {j₁' : X' ⟶ 𝒳₁'} {jY : Y ⟶ 𝒴}
    (h𝒳₀ : IsProperFlatModelOver K X 𝒳₀ j₀)
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (h𝒳_h' : IsProperFlatModelOver K X_h 𝒳_h' j_h')
    (h𝒳₀' : IsProperFlatModelOver K X' 𝒳₀' j₀')
    (h𝒳₁' : IsProperFlatModelOver K X' 𝒳₁' j₁')
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (φ_h : X_h ⟶ X) [Scheme.Hom.IsOver φ_h (Spec (.of K))] [IsDominant φ_h]
    (φ₀ : X' ⟶ X_h) [Scheme.Hom.IsOver φ₀ (Spec (.of K))]
    [IsDominant φ₀]
    (φ' : Y ⟶ X') [Scheme.Hom.IsOver φ' (Spec (.of K))]
    [IsDominant φ'] [IsIso φ'.functionFieldMap]
    (π₁₀ : 𝒳₁ ⟶ 𝒳₀) (π₁₀' : 𝒳₁' ⟶ 𝒳₀')
    (ψ : 𝒴 ⟶ 𝒳₁) (ψ' : 𝒴 ⟶ 𝒳₁')
    (ψ_h' : 𝒳₀' ⟶ 𝒳_h') (ψ_0' : 𝒳₀' ⟶ 𝒳₀)
    (hπ₁₀'_over : π₁₀' ≫ (𝒳₀' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁' ↘ Spec (.of (NormedField.valuationSubring K)))
    (hψ'_over : ψ' ≫ (𝒳₁' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hψ_h'_over : ψ_h' ≫ (𝒳_h' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₀' ↘ Spec (.of (NormedField.valuationSubring K)))
    (hψ_0'_over : ψ_0' ≫ (𝒳₀ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₀' ↘ Spec (.of (NormedField.valuationSubring K)))
    (hj₁₀ : j₁ ≫ π₁₀ = j₀) (hj₁₀' : j₁' ≫ π₁₀' = j₀')
    (hjY_comm : jY ≫ ψ' = φ' ≫ j₁')
    (hj₀'_h : j₀' ≫ ψ_h' = φ₀ ≫ j_h')
    (hjψ : jY ≫ ψ = (φ' ≫ φ₀ ≫ φ_h) ≫ j₁)
    (hψπ_eq : ψ ≫ π₁₀ = (ψ' ≫ π₁₀') ≫ ψ_0')
    (hInj' : Set.InjOn (reductionCenter h𝒳₁') (topDimReductionSet K h𝒳₀'))
    {n : ℕ} (hn : X.varietyDim K = n + 1) (hn_Xh : X_h.varietyDim K = n + 1)
    (hdim_Xh : X_h.varietyDim K = X.varietyDim K)
    (hdim_X' : X'.varietyDim K = X_h.varietyDim K) (hdim_Y : Y.varietyDim K = X'.varietyDim K)
    (h : C(X.BerkovichAnalytification K, ℝ))
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms₁ ms₂ : ∀ i, ContinuousMetric K (Ls i))
    (ℒs_fam : Fin (n + 2) → InvertibleSheaf 𝒳₀)
    (t0 t1 : Fin (n + 2))
    (ts : Fin n → Fin (n + 2))
    {eA_0 : (InvertibleSheaf.pullback j₀).obj (ℒs_fam t0) ≅ Ls (finCongr hn.symm 0)}
    {eA_1 : (InvertibleSheaf.pullback j₀).obj (ℒs_fam t1) ≅ Ls (finCongr hn.symm 0)}
    (hind_t0 : IsInducedByModel h𝒳₀ (ℒs_fam t0) eA_0 (ms₁ (finCongr hn.symm 0)))
    (hind_t1 : IsInducedByModel h𝒳₀ (ℒs_fam t1) eA_1 (ms₂ (finCongr hn.symm 0)))
    (ℬ₁_h ℬ₂_h : InvertibleSheaf 𝒳_h')
    {L_B_h : InvertibleSheaf X_h}
    (eB₁_h : (InvertibleSheaf.pullback j_h').obj ℬ₁_h ≅ L_B_h)
    (eB₂_h : (InvertibleSheaf.pullback j_h').obj ℬ₂_h ≅ L_B_h)
    {mB₁_h mB₂_h : ContinuousMetric K L_B_h}
    (hind_B₁_h : IsInducedByModel h𝒳_h' ℬ₁_h eB₁_h mB₁_h)
    (hind_B₂_h : IsInducedByModel h𝒳_h' ℬ₂_h eB₂_h mB₂_h)
    (hmB_rel : mB₂_h.relPotential mB₁_h = -(h.comp (φ_h.berkovichMap K)))
    (S_filt' : Finset (topSpecialFiberPoints K Y 𝒴 h𝒴))
    (hS_filt' : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
      ξ ∈ S_filt' ↔ π₁₀' (ψ' ξ.1) ∈ topSpecialFiberPoints K X' 𝒳₀' h𝒳₀') :
    ∃ (c_A c_B : ℝ),
      let _ := h𝒴.isProper_model
      let R := NormedField.valuationSubring K
      let mult : topSpecialFiberPoints K Y 𝒴 h𝒴 → ℝ :=
        fun ξ ↦ (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ)
      let sp : InvertibleSheaf 𝒳₀' → topSpecialFiberPoints K Y 𝒴 h𝒴 → ℤ :=
        fun 𝒢₀ ξ ↦
          specialFiberPtSnapper K 𝒴 (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
            (Y.varietyDim K)
            (fun i ↦ (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
              ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀') 𝒢₀
                (fun k ↦ (InvertibleSheaf.pullback ψ_0').obj (ℒs_fam (ts k))))
                (finCongr (hdim_X'.trans hn_Xh) (finCongr hdim_Y i))))
      let mA₁ := (ms₁ (finCongr hn.symm 0)).pullback (φ' ≫ φ₀ ≫ φ_h)
      let mA₂ := (ms₂ (finCongr hn.symm 0)).pullback (φ' ≫ φ₀ ≫ φ_h)
      ((∑ ξ ∈ S_filt',
          mA₂.relPotential mA₁ (exists_shilovPoint_of_trdeg_eq h𝒴
            (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
            (trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2)).choose *
            mult ξ * (sp ((InvertibleSheaf.pullback ψ_h').obj ℬ₂_h) ξ : ℝ)) +
          c_A * ∑ ξ ∈ S_filt',
            mult ξ * (sp ((InvertibleSheaf.pullback ψ_h').obj ℬ₂_h) ξ : ℝ)) -
        ((∑ ξ ∈ S_filt',
            mA₂.relPotential mA₁ (exists_shilovPoint_of_trdeg_eq h𝒴
              (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
              (trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2)).choose *
              mult ξ * (sp ((InvertibleSheaf.pullback ψ_h').obj ℬ₁_h) ξ : ℝ)) +
            c_A * ∑ ξ ∈ S_filt',
              mult ξ * (sp ((InvertibleSheaf.pullback ψ_h').obj ℬ₁_h) ξ : ℝ)) =
      ((∑ ξ ∈ S_filt',
          (-(h ((φ' ≫ φ₀ ≫ φ_h).berkovichMap K (exists_shilovPoint_of_trdeg_eq h𝒴
            (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
            (trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2)).choose))) *
            mult ξ * (sp ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t1)) ξ : ℝ)) +
          c_B * ∑ ξ ∈ S_filt',
            mult ξ * (sp ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t1)) ξ : ℝ)) -
        ((∑ ξ ∈ S_filt',
            (-(h ((φ' ≫ φ₀ ≫ φ_h).berkovichMap K (exists_shilovPoint_of_trdeg_eq h𝒴
              (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
              (trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2)).choose))) *
              mult ξ * (sp ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t0)) ξ : ℝ)) +
            c_B * ∑ ξ ∈ S_filt',
              mult ξ * (sp ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t0)) ξ : ℝ)) := by
  classical
  let R := NormedField.valuationSubring K
  let _ := h𝒴.flat_model
  let _ := h𝒳₀.isProper_model; let _ := h𝒳₁.isProper_model
  let _ := h𝒳_h'.isProper_model; let _ := h𝒳₀'.isProper_model
  let _ := h𝒳₁'.isProper_model; let _ := h𝒴.isProper_model
  let φ_Xh : Y ⟶ X_h := φ' ≫ φ₀
  let φ : Y ⟶ X := φ_Xh ≫ φ_h
  have hφ_over : φ.IsOver (Spec (.of K)) := inferInstance
  have hφ_dom : IsDominant φ := inferInstance
  have hdim_YX : Y.varietyDim K = X.varietyDim K := hdim_Y.trans (hdim_X'.trans hdim_Xh)
  let hnY : Y.varietyDim K = n + 1 := hdim_YX.trans hn
  let hnX' : X'.varietyDim K = n + 1 := hdim_X'.trans hn_Xh
  let i₀ : Fin (X.varietyDim K) := finCongr hn.symm 0
  let 𝒜₁₀ : InvertibleSheaf 𝒳₀' := (InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t0)
  let 𝒜₂₀ : InvertibleSheaf 𝒳₀' := (InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t1)
  let ℬ₁₀ : InvertibleSheaf 𝒳₀' := (InvertibleSheaf.pullback ψ_h').obj ℬ₁_h
  let ℬ₂₀ : InvertibleSheaf 𝒳₀' := (InvertibleSheaf.pullback ψ_h').obj ℬ₂_h
  let ℳ₀ : Fin n → InvertibleSheaf 𝒳₀' :=
    fun k ↦ (InvertibleSheaf.pullback ψ_0').obj (ℒs_fam (ts k))
  let 𝒜₁ : InvertibleSheaf 𝒴 :=
    (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj 𝒜₁₀
  let 𝒜₂ : InvertibleSheaf 𝒴 :=
    (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj 𝒜₂₀
  let ℬ₁ : InvertibleSheaf 𝒴 := (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj ℬ₁₀
  let ℬ₂ : InvertibleSheaf 𝒴 := (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj ℬ₂₀
  let ℳs : Fin n → InvertibleSheaf 𝒴 :=
    fun k ↦ (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj (ℳ₀ k)
  have hY0_over :
      ((ψ' ≫ π₁₀') ≫ ψ_0') ≫ (𝒳₀ ↘ Spec (.of R)) = 𝒴 ↘ Spec (.of R) := by
    rw [Category.assoc, hψ_0'_over, Category.assoc, hπ₁₀'_over, hψ'_over]
  have hcomp_Y0 : jY ≫ (ψ' ≫ π₁₀') ≫ ψ_0' = φ ≫ j₀ := by
    calc jY ≫ (ψ' ≫ π₁₀') ≫ ψ_0'
        = jY ≫ (ψ ≫ π₁₀) := by rw [hψπ_eq]
      _ = (jY ≫ ψ) ≫ π₁₀ := by rw [← Category.assoc]
      _ = ((φ' ≫ φ₀ ≫ φ_h) ≫ j₁) ≫ π₁₀ := by rw [hjψ]
      _ = φ ≫ (j₁ ≫ π₁₀) := by simp only [φ, φ_Xh, Category.assoc]
      _ = φ ≫ j₀ := by rw [hj₁₀]
  have hYh_over :
      ((ψ' ≫ π₁₀') ≫ ψ_h') ≫ (𝒳_h' ↘ Spec (.of R)) = 𝒴 ↘ Spec (.of R) := by
    rw [Category.assoc, hψ_h'_over, Category.assoc, hπ₁₀'_over, hψ'_over]
  have hcomp_Yh : jY ≫ (ψ' ≫ π₁₀') ≫ ψ_h' = φ_Xh ≫ j_h' := by
    calc jY ≫ (ψ' ≫ π₁₀') ≫ ψ_h'
        = ((jY ≫ ψ') ≫ π₁₀') ≫ ψ_h' := by simp only [Category.assoc]
      _ = ((φ' ≫ j₁') ≫ π₁₀') ≫ ψ_h' := by rw [hjY_comm]
      _ = (φ' ≫ (j₁' ≫ π₁₀')) ≫ ψ_h' := by simp only [Category.assoc]
      _ = (φ' ≫ j₀') ≫ ψ_h' := by rw [hj₁₀']
      _ = φ' ≫ (j₀' ≫ ψ_h') := by simp only [Category.assoc]
      _ = φ' ≫ (φ₀ ≫ j_h') := by rw [hj₀'_h]
      _ = (φ' ≫ φ₀) ≫ j_h' := by simp only [Category.assoc]
  obtain ⟨eA₁, hind_A₁⟩ :=
    isInducedByModel_pullback_comp h𝒳₀ h𝒴 φ ψ_0' (ψ' ≫ π₁₀')
      hY0_over hcomp_Y0 hind_t0
  obtain ⟨eA₂, hind_A₂⟩ :=
    isInducedByModel_pullback_comp h𝒳₀ h𝒴 φ ψ_0' (ψ' ≫ π₁₀')
      hY0_over hcomp_Y0 hind_t1
  obtain ⟨eB₁, hind_B₁⟩ :=
    isInducedByModel_pullback_comp h𝒳_h' h𝒴 φ_Xh ψ_h' (ψ' ≫ π₁₀')
      hYh_over hcomp_Yh hind_B₁_h
  obtain ⟨eB₂, hind_B₂⟩ :=
    isInducedByModel_pullback_comp h𝒳_h' h𝒴 φ_Xh ψ_h' (ψ' ≫ π₁₀')
      hYh_over hcomp_Yh hind_B₂_h
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := exists_pseudoUniformizer_gp K
  let _ : IsLocalization.Away ϖ K := isLocalization_away_valuationSubring hϖ0 hϖ1
  obtain ⟨N_A, Φ_A, hMono_A, ht_A, hΦ_A⟩ :=
    exists_pow_extend_iso_with_torsion h𝒴 hϖ0 𝒜₁ 𝒜₂ eA₁ eA₂
  obtain ⟨N_B, Φ_B, hMono_B, ht_B, hΦ_B⟩ :=
    exists_pow_extend_iso_with_torsion h𝒴 hϖ0 ℬ₁ ℬ₂ eB₁ eB₂
  have hibp := valSnapperSheaf_ibp_symmetry K h𝒴 hnY Φ_A Φ_B ht_A ht_B ℳs
  dsimp only at hibp
  let eS_fn (𝒢 : InvertibleSheaf 𝒴) (ξ : topSpecialFiberPoints K Y 𝒴 h𝒴) :
      𝒢.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1] 𝒴.presheaf.stalk ξ.1 :=
    (stalk_inv_equiv 𝒢 ξ.1).some
  let c_A : ℝ := (N_A : ℝ) * (-Real.log ‖(ϖ : K)‖)
  let c_B : ℝ := (N_B : ℝ) * (-Real.log ‖(ϖ : K)‖)
  let f_A : topSpecialFiberPoints K Y 𝒴 h𝒴 → ℝ := fun ξ ↦
    ((ms₂ i₀).pullback (φ' ≫ φ₀ ≫ φ_h)).relPotential
      ((ms₁ i₀).pullback (φ' ≫ φ₀ ≫ φ_h))
      (exists_shilovPoint_of_trdeg_eq h𝒴 (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
        (trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2)).choose
  let f_B : topSpecialFiberPoints K Y 𝒴 h𝒴 → ℝ := fun ξ ↦
    -(h ((φ' ≫ φ₀ ≫ φ_h).berkovichMap K (exists_shilovPoint_of_trdeg_eq h𝒴
      (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
      (trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2)).choose))
  have hf_A : ∀ ξ, -Real.log ((exists_shilovPoint_of_trdeg_eq h𝒴
        (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
        (trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2)).choose.seminorm _) = f_A ξ + c_A :=
    fun ξ ↦ shilov_ratio_eval h𝒴 hϖ0 eA₁ eA₂ hind_A₁ hind_A₂ hΦ_A ξ
      (eS_fn 𝒜₁ ξ) (eS_fn 𝒜₂ ξ)
  have hf_B : ∀ ξ, -Real.log ((exists_shilovPoint_of_trdeg_eq h𝒴
        (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
        (trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2)).choose.seminorm _) = f_B ξ + c_B :=
    fun ξ ↦ by
      have h1 := shilov_ratio_eval h𝒴 hϖ0 eB₁ eB₂ hind_B₁ hind_B₂ hΦ_B ξ
        (eS_fn ℬ₁ ξ) (eS_fn ℬ₂ ξ)
      let q_ξ := (exists_shilovPoint_of_trdeg_eq h𝒴
        (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
        (trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2)).choose
      have hrel' :
          (mB₂_h.pullback φ_Xh).relPotential (mB₁_h.pullback φ_Xh) q_ξ = f_B ξ := by
        rw [ContinuousMetric.relPotential_pullback φ_Xh mB₂_h mB₁_h,
          ContinuousMap.comp_apply, hmB_rel, ContinuousMap.neg_apply, ContinuousMap.comp_apply]
        congr 2
        change ((φ_h.berkovichMap K).comp (φ_Xh.berkovichMap K)) q_ξ =
          ((φ' ≫ φ₀ ≫ φ_h).berkovichMap K) q_ξ
        rw [← Scheme.Hom.berkovichMap_comp]
        congr 1
      exact h1.trans (congrArg (· + c_B) hrel')
  have hA := fun 𝒢₀ ↦ zModel_ibp_single_eval h𝒳₀' h𝒳₁' h𝒴 φ' π₁₀' ψ'
    hπ₁₀'_over hψ'_over hj₁₀' hjY_comm hInj' hnX' hdim_Y Φ_A ht_A
    (eS_fn 𝒜₂) (eS_fn 𝒜₁) ℳ₀ ℳs (fun _ ↦ rfl)
    S_filt' hS_filt' f_A c_A hf_A 𝒢₀
  have hB := fun 𝒢₀ ↦ zModel_ibp_single_eval h𝒳₀' h𝒳₁' h𝒴 φ' π₁₀' ψ'
    hπ₁₀'_over hψ'_over hj₁₀' hjY_comm hInj' hnX' hdim_Y Φ_B ht_B
    (eS_fn ℬ₂) (eS_fn ℬ₁) ℳ₀ ℳs (fun _ ↦ rfl) S_filt' hS_filt' f_B c_B hf_B 𝒢₀
  refine ⟨c_A, c_B, ?_⟩
  have hibp' := congrArg (- ·) hibp
  simp only [neg_sub] at hibp'
  rw [hA ℬ₂₀, hA ℬ₁₀, hB 𝒜₂₀, hB 𝒜₁₀] at hibp'
  exact hibp'

private lemma zModel_ibp_hsub_S
    {X X_h X' Y 𝒳₀ 𝒳₁ 𝒳₀' 𝒳₁' 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over X_h (Spec (.of K))]
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₀' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral X_h] [IsIntegral X'] [IsIntegral Y]
    [IsIntegral 𝒳₀']
    [IsProper (X' ↘ Spec (.of K))]
    {j₀ : X ⟶ 𝒳₀} {j₀' : X' ⟶ 𝒳₀'} {jY : Y ⟶ 𝒴}
    (h𝒳₀ : IsProperFlatModelOver K X 𝒳₀ j₀)
    (h𝒳₀' : IsProperFlatModelOver K X' 𝒳₀' j₀')
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (π₁₀ : 𝒳₁ ⟶ 𝒳₀) (π₁₀' : 𝒳₁' ⟶ 𝒳₀')
    (ψ : 𝒴 ⟶ 𝒳₁) (ψ' : 𝒴 ⟶ 𝒳₁') (ψ_0' : 𝒳₀' ⟶ 𝒳₀)
    (hπ₁₀'_over : π₁₀' ≫ (𝒳₀' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁' ↘ Spec (.of (NormedField.valuationSubring K)))
    (hψ'_over : ψ' ≫ (𝒳₁' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hψ_0'_over : ψ_0' ≫ (𝒳₀ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₀' ↘ Spec (.of (NormedField.valuationSubring K)))
    (hψπ_eq : ψ ≫ π₁₀ = (ψ' ≫ π₁₀') ≫ ψ_0')
    (hdim_Xh : X_h.varietyDim K = X.varietyDim K)
    (hdim_X' : X'.varietyDim K = X_h.varietyDim K)
    (S_filt S_filt' : Finset (topSpecialFiberPoints K Y 𝒴 h𝒴))
    (hS_filt : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
      ξ ∈ S_filt ↔ π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)
    (hS_filt' : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
      ξ ∈ S_filt' ↔ π₁₀' (ψ' ξ.1) ∈ topSpecialFiberPoints K X' 𝒳₀' h𝒳₀') :
    S_filt ⊆ S_filt' := by
  let R := NormedField.valuationSubring K
  have hY'_over : (ψ' ≫ π₁₀') ≫ (𝒳₀' ↘ Spec (.of R)) = 𝒴 ↘ Spec (.of R) := by
    rw [Category.assoc, hπ₁₀'_over, hψ'_over]
  intro ξ hξ
  have hξ₀ := (hS_filt ξ).mp hξ
  have hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
  have hξ₀'_sf :
      (𝒳₀' ↘ Spec (.of R)) (π₁₀' (ψ' ξ.1)) = IsLocalRing.closedPoint R := by
    change ((ψ' ≫ π₁₀') ≫ (𝒳₀' ↘ Spec (.of R))) ξ.1 = IsLocalRing.closedPoint R
    rw [hY'_over]; exact hξ_sf
  have htr₀ := trdeg_of_mem_topSpecialFiberPoints h𝒳₀ hξ₀
  have htr₀' : let _ := (specialFiberResidueFieldHom K 𝒳₀' hξ₀'_sf).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField R) (𝒳₀'.residueField (π₁₀' (ψ' ξ.1))) =
        (X'.varietyDim K : Cardinal) := by
    refine le_antisymm (trdeg_residueField_le_varietyDim_of_model K h𝒳₀' hξ₀'_sf) ?_
    have h1 := GraphCompactification.trdeg_le_of_hom_specialFiber K ψ_0' hψ_0'_over hξ₀'_sf
    have hψ₀'_pt : ψ_0' (π₁₀' (ψ' ξ.1)) = π₁₀ (ψ ξ.1) := by
      change ((ψ' ≫ π₁₀') ≫ ψ_0') ξ.1 = (ψ ≫ π₁₀) ξ.1
      rw [hψπ_eq]
    have htr_eq : ∀ {p : 𝒳₀}
        (hp : (𝒳₀ ↘ Spec (.of R)) p = IsLocalRing.closedPoint R),
        p = π₁₀ (ψ ξ.1) →
        (let _ := (specialFiberResidueFieldHom K 𝒳₀ hp).toAlgebra;
          Algebra.trdeg (IsLocalRing.ResidueField R) (𝒳₀.residueField p)) =
          (let _ := (specialFiberResidueFieldHom K 𝒳₀
            (closedPoint_of_mem_topSpecialFiberPoints h𝒳₀ hξ₀)).toAlgebra;
          Algebra.trdeg (IsLocalRing.ResidueField R)
            (𝒳₀.residueField (π₁₀ (ψ ξ.1)))) := by
      intro p hp heq; subst heq; rfl
    have h2 := h1 (by
      rw [hψ₀'_pt]; exact closedPoint_of_mem_topSpecialFiberPoints h𝒳₀ hξ₀)
    rw [htr_eq _ hψ₀'_pt] at h2
    rw [hdim_X', hdim_Xh, ← htr₀]
    exact h2
  exact (hS_filt' ξ).mpr ((mem_topSpecialFiberPoints_iff h𝒳₀').mpr
    ⟨hξ₀'_sf, maximal_of_trdeg_eq_varietyDim h𝒳₀' hξ₀'_sf htr₀', htr₀'⟩)

private lemma zModel_ibp_sum_B
    {X X_h X' Y 𝒳₀ 𝒳₀' 𝒳₁' 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over X_h (Spec (.of K))]
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral X_h] [IsIntegral X'] [IsIntegral Y]
    [IsIntegral 𝒳₀'] [IsIntegral 𝒴]
    [IsProper (X_h ↘ Spec (.of K))]
    [IsProper (X' ↘ Spec (.of K))] [IsProper (Y ↘ Spec (.of K))]
    {j₀ : X ⟶ 𝒳₀} {j₀' : X' ⟶ 𝒳₀'} {j₁' : X' ⟶ 𝒳₁'} {jY : Y ⟶ 𝒴}
    (h𝒳₀' : IsProperFlatModelOver K X' 𝒳₀' j₀')
    (h𝒳₁' : IsProperFlatModelOver K X' 𝒳₁' j₁')
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (φ_h : X_h ⟶ X)
    (φ₀ : X' ⟶ X_h) [Scheme.Hom.IsOver φ₀ (Spec (.of K))]
    [IsDominant φ₀] [IsIso φ₀.functionFieldMap]
    (φ' : Y ⟶ X') [Scheme.Hom.IsOver φ' (Spec (.of K))]
    [IsDominant φ'] [IsIso φ'.functionFieldMap]
    (π₁₀' : 𝒳₁' ⟶ 𝒳₀') (ψ' : 𝒴 ⟶ 𝒳₁') (ψ_0' : 𝒳₀' ⟶ 𝒳₀)
    (hπ₁₀'_over : π₁₀' ≫ (𝒳₀' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁' ↘ Spec (.of (NormedField.valuationSubring K)))
    (hψ'_over : ψ' ≫ (𝒳₁' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hj₁₀' : j₁' ≫ π₁₀' = j₀') (hjY_comm : jY ≫ ψ' = φ' ≫ j₁')
    (hj₀'_0 : j₀' ≫ ψ_0' = (φ₀ ≫ φ_h) ≫ j₀)
    {n : ℕ} (hn : X.varietyDim K = n + 1) (hn_Xh : X_h.varietyDim K = n + 1)
    (hdim_X' : X'.varietyDim K = X_h.varietyDim K) (hdim_Y : Y.varietyDim K = X'.varietyDim K)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ℒs_fam : Fin (n + 2) → InvertibleSheaf 𝒳₀) (ts : Fin n → Fin (n + 2))
    (hfam_i_L : ∀ (k : Fin n),
      (InvertibleSheaf.pullback j₀).obj (ℒs_fam (ts k)) ≅ Ls (finCongr hn.symm k.succ))
    (L_B_h : InvertibleSheaf X_h) (𝒢₀ : InvertibleSheaf 𝒳₀')
    (hpb :
      (InvertibleSheaf.pullback j₀').obj 𝒢₀ ≅ (InvertibleSheaf.pullback φ₀).obj L_B_h)
    (S_filt' : Finset (topSpecialFiberPoints K Y 𝒴 h𝒴))
    (hS_filt' : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
      ξ ∈ S_filt' ↔ π₁₀' (ψ' ξ.1) ∈ topSpecialFiberPoints K X' 𝒳₀' h𝒳₀') :
    let _ := h𝒴.isProper_model
    let R := NormedField.valuationSubring K
    (∑ ξ ∈ S_filt',
      (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
        (specialFiberPtSnapper K 𝒴 (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
          (Y.varietyDim K)
          (fun i ↦ (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
            ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀') 𝒢₀
              (fun k ↦ (InvertibleSheaf.pullback ψ_0').obj (ℒs_fam (ts k))))
              (finCongr (hdim_X'.trans hn_Xh) (finCongr hdim_Y i)))) : ℝ)) =
      (snapperIntersection K (n + 1)
        (Fin.cons L_B_h (fun k ↦ (InvertibleSheaf.pullback φ_h).obj
          (Ls (finCongr hn.symm k.succ)))) : ℝ) := by
  classical
  dsimp only
  let _ := h𝒴.isProper_model
  let hnX' : X'.varietyDim K = n + 1 := hdim_X'.trans hn_Xh
  let Ls_succ_h : Fin n → InvertibleSheaf X_h :=
    fun k ↦ (InvertibleSheaf.pullback φ_h).obj (Ls (finCongr hn.symm k.succ))
  let ℳ₀ : Fin n → InvertibleSheaf 𝒳₀' :=
    fun k ↦ (InvertibleSheaf.pullback ψ_0').obj (ℒs_fam (ts k))
  have hsum := sum_shilov_snapper_eq_snapperIntersection h𝒳₀' h𝒳₁' h𝒴 π₁₀'
    hπ₁₀'_over hj₁₀' φ' ψ' hψ'_over hjY_comm hdim_Y
    (fun i ↦ (Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀') 𝒢₀ ℳ₀)
      (finCongr hnX' i))
  refine Eq.trans (Finset.sum_congr (by ext ξ; simp [hS_filt']) fun ξ _ ↦ rfl)
    (hsum.trans ?_)
  congr 1
  have hpb_ℳ : ∀ k : Fin n,
      (InvertibleSheaf.pullback j₀').obj (ℳ₀ k) ≅
        (InvertibleSheaf.pullback φ₀).obj (Ls_succ_h k) := fun k ↦ by
    have h1 : (InvertibleSheaf.pullback j₀').obj (ℳ₀ k) ≅
        (InvertibleSheaf.pullback (φ₀ ≫ φ_h)).obj ((InvertibleSheaf.pullback j₀).obj
          (ℒs_fam (ts k))) :=
      ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X')
        (((Scheme.Modules.pullbackComp j₀' ψ_0').app (ℒs_fam (ts k)).obj) ≪≫
          ((Scheme.Modules.pullbackCongr hj₀'_0).app (ℒs_fam (ts k)).obj) ≪≫
          ((Scheme.Modules.pullbackComp (φ₀ ≫ φ_h) j₀).app (ℒs_fam (ts k)).obj).symm)
    have h2 : (InvertibleSheaf.pullback j₀).obj (ℒs_fam (ts k)) ≅
        Ls (finCongr hn.symm k.succ) := hfam_i_L k
    have h3 : (InvertibleSheaf.pullback (φ₀ ≫ φ_h)).obj (Ls (finCongr hn.symm k.succ)) ≅
        (InvertibleSheaf.pullback φ₀).obj (Ls_succ_h k) :=
      ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X')
        ((Scheme.Modules.pullbackComp φ₀ φ_h).app _).symm
    exact h1 ≪≫ (InvertibleSheaf.pullback (φ₀ ≫ φ_h)).mapIso h2 ≪≫ h3
  calc snapperIntersection K (X'.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback j₀').obj
          ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀') 𝒢₀ ℳ₀) (finCongr hnX' i)))
      = snapperIntersection K (X'.varietyDim K)
          (fun i ↦ (InvertibleSheaf.pullback φ₀).obj
            ((Fin.cons (α := fun _ ↦ InvertibleSheaf X_h) L_B_h Ls_succ_h)
              (finCongr hnX' i))) :=
        (snapperIntersection_congr_iso K fun i ↦
          Fin.cases (motive := fun j : Fin (n + 1) ↦
            (InvertibleSheaf.pullback j₀').obj
                ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀') 𝒢₀ ℳ₀) j) ≅
              (InvertibleSheaf.pullback φ₀).obj
                ((Fin.cons (α := fun _ ↦ InvertibleSheaf X_h) L_B_h Ls_succ_h) j))
            hpb hpb_ℳ (finCongr hnX' i)).symm
    _ = snapperIntersection K (n + 1) (Fin.cons L_B_h Ls_succ_h) :=
        snapperIntersection_fin_succ_pullback φ₀ hnX' hn_Xh L_B_h Ls_succ_h

private lemma zModel_ibp_sum_A
    {X X_h X' Y 𝒳₀ 𝒳₀' 𝒳₁' 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over X_h (Spec (.of K))]
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral X_h] [IsIntegral X'] [IsIntegral Y]
    [IsIntegral 𝒳₀'] [IsIntegral 𝒴]
    [IsProper (X' ↘ Spec (.of K))] [IsProper (Y ↘ Spec (.of K))]
    {j₀ : X ⟶ 𝒳₀} {j₀' : X' ⟶ 𝒳₀'} {j₁' : X' ⟶ 𝒳₁'} {jY : Y ⟶ 𝒴}
    (h𝒳₀' : IsProperFlatModelOver K X' 𝒳₀' j₀')
    (h𝒳₁' : IsProperFlatModelOver K X' 𝒳₁' j₁')
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (φ_h : X_h ⟶ X)
    (φ₀ : X' ⟶ X_h)
    (φ' : Y ⟶ X') [Scheme.Hom.IsOver φ' (Spec (.of K))]
    [IsDominant φ'] [IsIso φ'.functionFieldMap]
    (π₁₀' : 𝒳₁' ⟶ 𝒳₀') (ψ' : 𝒴 ⟶ 𝒳₁') (ψ_0' : 𝒳₀' ⟶ 𝒳₀)
    (hπ₁₀'_over : π₁₀' ≫ (𝒳₀' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁' ↘ Spec (.of (NormedField.valuationSubring K)))
    (hψ'_over : ψ' ≫ (𝒳₁' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hj₁₀' : j₁' ≫ π₁₀' = j₀') (hjY_comm : jY ≫ ψ' = φ' ≫ j₁')
    (hj₀'_0 : j₀' ≫ ψ_0' = (φ₀ ≫ φ_h) ≫ j₀)
    {n : ℕ} (hn : X.varietyDim K = n + 1) (hn_Xh : X_h.varietyDim K = n + 1)
    (hdim_X' : X'.varietyDim K = X_h.varietyDim K) (hdim_Y : Y.varietyDim K = X'.varietyDim K)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ℒs_fam : Fin (n + 2) → InvertibleSheaf 𝒳₀)
    (t0 t1 : Fin (n + 2)) (ts : Fin n → Fin (n + 2))
    (eA_0 : (InvertibleSheaf.pullback j₀).obj (ℒs_fam t0) ≅ Ls (finCongr hn.symm 0))
    (eA_1 : (InvertibleSheaf.pullback j₀).obj (ℒs_fam t1) ≅ Ls (finCongr hn.symm 0))
    (S_filt' : Finset (topSpecialFiberPoints K Y 𝒴 h𝒴))
    (hS_filt' : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
      ξ ∈ S_filt' ↔ π₁₀' (ψ' ξ.1) ∈ topSpecialFiberPoints K X' 𝒳₀' h𝒳₀') :
    let _ := h𝒴.isProper_model
    let R := NormedField.valuationSubring K
    (∑ ξ ∈ S_filt',
      (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
        (specialFiberPtSnapper K 𝒴 (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
          (Y.varietyDim K)
          (fun i ↦ (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
            ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀')
              ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t1))
              (fun k ↦ (InvertibleSheaf.pullback ψ_0').obj (ℒs_fam (ts k))))
              (finCongr (hdim_X'.trans hn_Xh) (finCongr hdim_Y i)))) : ℝ)) =
      ∑ ξ ∈ S_filt',
        (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
          (specialFiberPtSnapper K 𝒴 (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
            (Y.varietyDim K)
            (fun i ↦ (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
              ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀')
                ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t0))
                (fun k ↦ (InvertibleSheaf.pullback ψ_0').obj (ℒs_fam (ts k))))
                (finCongr (hdim_X'.trans hn_Xh) (finCongr hdim_Y i)))) : ℝ) := by
  classical
  dsimp only
  let _ := h𝒴.isProper_model
  let hnX' : X'.varietyDim K = n + 1 := hdim_X'.trans hn_Xh
  let i₀ : Fin (X.varietyDim K) := finCongr hn.symm 0
  let ℳ₀ : Fin n → InvertibleSheaf 𝒳₀' :=
    fun k ↦ (InvertibleSheaf.pullback ψ_0').obj (ℒs_fam (ts k))
  have hsum₁ := sum_shilov_snapper_eq_snapperIntersection h𝒳₀' h𝒳₁' h𝒴 π₁₀'
    hπ₁₀'_over hj₁₀' φ' ψ' hψ'_over hjY_comm hdim_Y
    (fun i ↦ (Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀')
      ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t1)) ℳ₀) (finCongr hnX' i))
  have hsum₀ := sum_shilov_snapper_eq_snapperIntersection h𝒳₀' h𝒳₁' h𝒴 π₁₀'
    hπ₁₀'_over hj₁₀' φ' ψ' hψ'_over hjY_comm hdim_Y
    (fun i ↦ (Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀')
      ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t0)) ℳ₀) (finCongr hnX' i))
  refine Eq.trans (Finset.sum_congr (by ext ξ; simp [hS_filt']) fun ξ _ ↦ rfl)
    (hsum₁.trans (Eq.trans ?_
      (hsum₀.symm.trans (Finset.sum_congr (by ext ξ; simp [hS_filt']) fun ξ _ ↦ rfl))))
  congr 1
  have hpb_A : ∀ {t : Fin (n + 2)}
      (e_t : (InvertibleSheaf.pullback j₀).obj (ℒs_fam t) ≅ Ls i₀),
      (InvertibleSheaf.pullback j₀').obj ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t)) ≅
        (InvertibleSheaf.pullback (φ₀ ≫ φ_h)).obj (Ls i₀) := fun {t} e_t ↦
    ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X')
      (((Scheme.Modules.pullbackComp j₀' ψ_0').app (ℒs_fam t).obj) ≪≫
        ((Scheme.Modules.pullbackCongr hj₀'_0).app (ℒs_fam t).obj) ≪≫
        ((Scheme.Modules.pullbackComp (φ₀ ≫ φ_h) j₀).app (ℒs_fam t).obj).symm) ≪≫
      (InvertibleSheaf.pullback (φ₀ ≫ φ_h)).mapIso e_t
  refine (snapperIntersection_congr_iso K fun i ↦ ?_).symm
  exact Fin.cases
    (motive := fun j : Fin (n + 1) ↦
      (InvertibleSheaf.pullback j₀').obj
          ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀')
            ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t1)) ℳ₀) j) ≅
        (InvertibleSheaf.pullback j₀').obj
          ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀')
            ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t0)) ℳ₀) j))
    ((hpb_A eA_1) ≪≫ (hpb_A eA_0).symm)
    (fun k ↦ Iso.refl ((InvertibleSheaf.pullback j₀').obj (ℳ₀ k)))
    (finCongr hnX' i)

private lemma zModel_ibp_bound
    {X X_h X' Y 𝒳₀ 𝒳₁ 𝒳_h' 𝒳₀' 𝒳₁' 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over X_h (Spec (.of K))]
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳_h' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₀' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral X_h] [IsIntegral X'] [IsIntegral Y]
    [IsIntegral 𝒳₀] [IsIntegral 𝒳₀'] [IsIntegral 𝒴]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    [IsProper (X_h ↘ Spec (.of K))]
    [IsProper (X' ↘ Spec (.of K))] [IsProper (Y ↘ Spec (.of K))]
    [Scheme.IsProjectiveOver (X := 𝒳₀') (NormedField.valuationSubring K)]
    [Scheme.IsProjectiveOver (X := 𝒴) (NormedField.valuationSubring K)]
    {j₀ : X ⟶ 𝒳₀} {j₁ : X ⟶ 𝒳₁} {j_h' : X_h ⟶ 𝒳_h'}
    {j₀' : X' ⟶ 𝒳₀'} {j₁' : X' ⟶ 𝒳₁'} {jY : Y ⟶ 𝒴}
    (h𝒳₀ : IsProperFlatModelOver K X 𝒳₀ j₀)
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (h𝒳_h' : IsProperFlatModelOver K X_h 𝒳_h' j_h')
    (h𝒳₀' : IsProperFlatModelOver K X' 𝒳₀' j₀')
    (h𝒳₁' : IsProperFlatModelOver K X' 𝒳₁' j₁')
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (φ_h : X_h ⟶ X) [Scheme.Hom.IsOver φ_h (Spec (.of K))] [IsDominant φ_h]
    (φ₀ : X' ⟶ X_h) [Scheme.Hom.IsOver φ₀ (Spec (.of K))]
    [IsDominant φ₀] [IsIso φ₀.functionFieldMap]
    (φ' : Y ⟶ X') [Scheme.Hom.IsOver φ' (Spec (.of K))]
    [IsDominant φ'] [IsIso φ'.functionFieldMap]
    (π₁₀ : 𝒳₁ ⟶ 𝒳₀) (π₁₀' : 𝒳₁' ⟶ 𝒳₀')
    (ψ : 𝒴 ⟶ 𝒳₁) (ψ' : 𝒴 ⟶ 𝒳₁')
    (ψ_h' : 𝒳₀' ⟶ 𝒳_h') (ψ_0' : 𝒳₀' ⟶ 𝒳₀)
    (hπ₁₀_over : π₁₀ ≫ (𝒳₀ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K)))
    (hπ₁₀'_over : π₁₀' ≫ (𝒳₀' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁' ↘ Spec (.of (NormedField.valuationSubring K)))
    (hψ_over : ψ ≫ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hψ'_over : ψ' ≫ (𝒳₁' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hψ_h'_over : ψ_h' ≫ (𝒳_h' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₀' ↘ Spec (.of (NormedField.valuationSubring K)))
    (hψ_0'_over : ψ_0' ≫ (𝒳₀ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₀' ↘ Spec (.of (NormedField.valuationSubring K)))
    (hj₁₀ : j₁ ≫ π₁₀ = j₀) (hj₁₀' : j₁' ≫ π₁₀' = j₀')
    (hjY_comm : jY ≫ ψ' = φ' ≫ j₁')
    (hj₀'_h : j₀' ≫ ψ_h' = φ₀ ≫ j_h')
    (hj₀'_0 : j₀' ≫ ψ_0' = (φ₀ ≫ φ_h) ≫ j₀)
    (hjψ : jY ≫ ψ = (φ' ≫ φ₀ ≫ φ_h) ≫ j₁)
    (hψπ_eq : ψ ≫ π₁₀ = (ψ' ≫ π₁₀') ≫ ψ_0')
    (hInj' : Set.InjOn (reductionCenter h𝒳₁') (topDimReductionSet K h𝒳₀'))
    {n : ℕ} (hn : X.varietyDim K = n + 1) (hn_Xh : X_h.varietyDim K = n + 1)
    (hdim_Xh : X_h.varietyDim K = X.varietyDim K)
    (hdim_X' : X'.varietyDim K = X_h.varietyDim K) (hdim_Y : Y.varietyDim K = X'.varietyDim K)
    (h : C(X.BerkovichAnalytification K, ℝ))
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms₁ ms₂ : ∀ i, ContinuousMetric K (Ls i))
    (hms₁ : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms₁ i))
    (hms₂ : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms₂ i))
    (ℒs_fam : Fin (n + 2) → InvertibleSheaf 𝒳₀)
    (hnef_fam : ∀ t, IsVerticallyNefOver K 𝒳₀ (ℒs_fam t))
    (t0 t1 : Fin (n + 2))
    (ts : Fin n → Fin (n + 2))
    (hfam_i_L : ∀ (k : Fin n),
      (InvertibleSheaf.pullback j₀).obj (ℒs_fam (ts k)) ≅ Ls (finCongr hn.symm k.succ))
    {eA_0 : (InvertibleSheaf.pullback j₀).obj (ℒs_fam t0) ≅ Ls (finCongr hn.symm 0)}
    {eA_1 : (InvertibleSheaf.pullback j₀).obj (ℒs_fam t1) ≅ Ls (finCongr hn.symm 0)}
    (hind_t0 : IsInducedByModel h𝒳₀ (ℒs_fam t0) eA_0 (ms₁ (finCongr hn.symm 0)))
    (hind_t1 : IsInducedByModel h𝒳₀ (ℒs_fam t1) eA_1 (ms₂ (finCongr hn.symm 0)))
    (ℒs₀_1 ℒs₀_2 : Fin (X.varietyDim K) → InvertibleSheaf 𝒳₀)
    (h0_1 : ℒs₀_1 (finCongr hn.symm 0) = ℒs_fam t0)
    (hs_1 : ∀ k : Fin n, ℒs₀_1 (finCongr hn.symm k.succ) = ℒs_fam (ts k))
    (h0_2 : ℒs₀_2 (finCongr hn.symm 0) = ℒs_fam t1)
    (hs_2 : ∀ k : Fin n, ℒs₀_2 (finCongr hn.symm k.succ) = ℒs_fam (ts k))
    (ℬ₁_h ℬ₂_h : InvertibleSheaf 𝒳_h')
    (hℬ₁_gg : ℬ₁_h.IsGloballyGenerated) (hℬ₂_gg : ℬ₂_h.IsGloballyGenerated)
    {L_B_h : InvertibleSheaf X_h}
    (eB₁_h : (InvertibleSheaf.pullback j_h').obj ℬ₁_h ≅ L_B_h)
    (eB₂_h : (InvertibleSheaf.pullback j_h').obj ℬ₂_h ≅ L_B_h)
    {mB₁_h mB₂_h : ContinuousMetric K L_B_h}
    (hind_B₁_h : IsInducedByModel h𝒳_h' ℬ₁_h eB₁_h mB₁_h)
    (hind_B₂_h : IsInducedByModel h𝒳_h' ℬ₂_h eB₂_h mB₂_h)
    (hmB_rel : mB₂_h.relPotential mB₁_h = -(h.comp (φ_h.berkovichMap K)))
    (S_filt : Finset (topSpecialFiberPoints K Y 𝒴 h𝒴))
    (hS_filt : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
      ξ ∈ S_filt ↔ π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)
    (hsum_int₁ :
      let _ := h𝒴.isProper_model
      let R := NormedField.valuationSubring K
      (∫ x, h x ∂(algModelMeasure K Ls ms₁ hms₁ :
          Measure (X.BerkovichAnalytification K))) =
        ∑ ξ ∈ S_filt,
          let hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
          let hξ_tr := trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2
          let q_ξ := (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose
          h ((φ' ≫ φ₀ ≫ φ_h).berkovichMap K q_ξ) *
            (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
            (specialFiberPtSnapper K 𝒴 hξ_sf (Y.varietyDim K)
              (fun i ↦ (InvertibleSheaf.pullback (ψ ≫ π₁₀)).obj
                (ℒs₀_1 (finCongr (hdim_Y.trans (hdim_X'.trans hdim_Xh)) i))) : ℝ))
    (hsum_int₂ :
      let _ := h𝒴.isProper_model
      let R := NormedField.valuationSubring K
      (∫ x, h x ∂(algModelMeasure K Ls ms₂ hms₂ :
          Measure (X.BerkovichAnalytification K))) =
        ∑ ξ ∈ S_filt,
          let hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
          let hξ_tr := trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2
          let q_ξ := (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose
          h ((φ' ≫ φ₀ ≫ φ_h).berkovichMap K q_ξ) *
            (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
            (specialFiberPtSnapper K 𝒴 hξ_sf (Y.varietyDim K)
              (fun i ↦ (InvertibleSheaf.pullback (ψ ≫ π₁₀)).obj
                (ℒs₀_2 (finCongr (hdim_Y.trans (hdim_X'.trans hdim_Xh)) i))) : ℝ)) :
    |∫ x, h x ∂(algModelMeasure K Ls ms₁ hms₁ :
        Measure (X.BerkovichAnalytification K)) -
      ∫ x, h x ∂(algModelMeasure K Ls ms₂ hms₂ :
        Measure (X.BerkovichAnalytification K))| ≤
      2 * |(snapperIntersection K (n + 1) (Fin.cons L_B_h
        (fun k ↦ (InvertibleSheaf.pullback φ_h).obj
          (Ls (finCongr hn.symm k.succ)))) : ℝ)| *
        (ms₁ (finCongr hn.symm 0)).metricDist (ms₂ (finCongr hn.symm 0)) := by
  classical
  let R := NormedField.valuationSubring K
  let _ := h𝒳₀.isProper_model
  let _ := h𝒳_h'.isProper_model
  let _ := h𝒳₀'.isProper_model
  let _ := h𝒳₁'.isProper_model
  let _ := h𝒴.isProper_model
  let φ : Y ⟶ X := φ' ≫ φ₀ ≫ φ_h
  have hdim_YX : Y.varietyDim K = X.varietyDim K := hdim_Y.trans (hdim_X'.trans hdim_Xh)
  let hnX' : X'.varietyDim K = n + 1 := hdim_X'.trans hn_Xh
  let i₀ : Fin (X.varietyDim K) := finCongr hn.symm 0
  let ℳ₀ : Fin n → InvertibleSheaf 𝒳₀' :=
    fun k ↦ (InvertibleSheaf.pullback ψ_0').obj (ℒs_fam (ts k))
  let S_filt' := Finset.univ.filter (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
    π₁₀' (ψ' ξ.1) ∈ topSpecialFiberPoints K X' 𝒳₀' h𝒳₀')
  have hS_filt' : ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
      ξ ∈ S_filt' ↔ π₁₀' (ψ' ξ.1) ∈ topSpecialFiberPoints K X' 𝒳₀' h𝒳₀' :=
    fun ξ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ ξ))
  obtain ⟨c_A, c_B, hibp⟩ := zModel_ibp_rewritten_identity
    h𝒳₀ h𝒳₁ h𝒳_h' h𝒳₀' h𝒳₁' h𝒴 φ_h φ₀ φ' π₁₀ π₁₀' ψ ψ'
    ψ_h' ψ_0' hπ₁₀'_over hψ'_over hψ_h'_over hψ_0'_over
    hj₁₀ hj₁₀' hjY_comm hj₀'_h hjψ hψπ_eq hInj' hn hn_Xh hdim_Xh hdim_X' hdim_Y
    h Ls ms₁ ms₂ ℒs_fam t0 t1 ts hind_t0 hind_t1 ℬ₁_h ℬ₂_h eB₁_h eB₂_h
    hind_B₁_h hind_B₂_h hmB_rel S_filt' hS_filt'
  have hpb_ℬ : ∀ {ℬ_h : InvertibleSheaf 𝒳_h'}
      (e_h' : (InvertibleSheaf.pullback j_h').obj ℬ_h ≅ L_B_h),
      (InvertibleSheaf.pullback j₀').obj ((InvertibleSheaf.pullback ψ_h').obj ℬ_h) ≅
        (InvertibleSheaf.pullback φ₀).obj L_B_h := fun {ℬ_h} e_h' ↦
    ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X')
      (((Scheme.Modules.pullbackComp j₀' ψ_h').app ℬ_h.obj) ≪≫
        ((Scheme.Modules.pullbackCongr hj₀'_h).app ℬ_h.obj) ≪≫
        ((Scheme.Modules.pullbackComp φ₀ j_h').app ℬ_h.obj).symm) ≪≫
      (InvertibleSheaf.pullback φ₀).mapIso e_h'
  have hsum_B₁ := zModel_ibp_sum_B h𝒳₀' h𝒳₁' h𝒴 φ_h φ₀ φ' π₁₀' ψ' ψ_0'
    hπ₁₀'_over hψ'_over hj₁₀' hjY_comm hj₀'_0 hn hn_Xh hdim_X' hdim_Y Ls ℒs_fam ts
    hfam_i_L L_B_h ((InvertibleSheaf.pullback ψ_h').obj ℬ₁_h)
    (hpb_ℬ eB₁_h) S_filt' hS_filt'
  have hsum_B₂ := zModel_ibp_sum_B h𝒳₀' h𝒳₁' h𝒴 φ_h φ₀ φ' π₁₀' ψ' ψ_0'
    hπ₁₀'_over hψ'_over hj₁₀' hjY_comm hj₀'_0 hn hn_Xh hdim_X' hdim_Y Ls ℒs_fam ts
    hfam_i_L L_B_h ((InvertibleSheaf.pullback ψ_h').obj ℬ₂_h)
    (hpb_ℬ eB₂_h) S_filt' hS_filt'
  have hsum_A := zModel_ibp_sum_A h𝒳₀' h𝒳₁' h𝒴 φ_h φ₀ φ' π₁₀' ψ' ψ_0'
    hπ₁₀'_over hψ'_over hj₁₀' hjY_comm hj₀'_0 hn hn_Xh hdim_X' hdim_Y
    Ls ℒs_fam t0 t1 ts eA_0 eA_1 S_filt' hS_filt'
  dsimp only at hibp hsum_B₁ hsum_B₂ hsum_A
  rw [hsum_B₂, hsum_B₁, hsum_A] at hibp
  have hY'_over : (ψ' ≫ π₁₀') ≫ (𝒳₀' ↘ Spec (.of R)) = 𝒴 ↘ Spec (.of R) := by
    rw [Category.assoc, hπ₁₀'_over, hψ'_over]
  have hsp_nn : ∀ (𝒢₀ : InvertibleSheaf 𝒳₀'),
      IsVerticallyNefOver K 𝒳₀' 𝒢₀ → ∀ ξ : topSpecialFiberPoints K Y 𝒴 h𝒴,
        0 ≤ specialFiberPtSnapper K 𝒴 (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
          (Y.varietyDim K)
          (fun i ↦ (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
            ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀') 𝒢₀ ℳ₀)
              (finCongr (hdim_X'.trans hn_Xh) (finCongr hdim_Y i)))) :=
    fun 𝒢₀ h𝒢₀ ξ ↦ by
      refine specialFiberPtSnapper_nonneg_of_isVerticallyNefOver h𝒴
        (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2) le_rfl _ fun i ↦ ?_
      refine IsVerticallyNefOver.pullback (ψ' ≫ π₁₀') hY'_over ?_
      exact Fin.cases h𝒢₀ (fun k ↦ (hnef_fam (ts k)).pullback ψ_0' hψ_0'_over)
        (finCongr (hdim_X'.trans hn_Xh) (finCongr hdim_Y i))
  have hℬ₁_nef :
      IsVerticallyNefOver K 𝒳₀' ((InvertibleSheaf.pullback ψ_h').obj ℬ₁_h) :=
    (isVerticallyNefOver_of_isGloballyGenerated K hℬ₁_gg).pullback ψ_h' hψ_h'_over
  have hℬ₂_nef :
      IsVerticallyNefOver K 𝒳₀' ((InvertibleSheaf.pullback ψ_h').obj ℬ₂_h) :=
    (isVerticallyNefOver_of_isGloballyGenerated K hℬ₂_gg).pullback ψ_h' hψ_h'_over
  have hsub_S : S_filt ⊆ S_filt' :=
    zModel_ibp_hsub_S h𝒳₀ h𝒳₀' h𝒴 π₁₀ π₁₀' ψ ψ' ψ_0'
      hπ₁₀'_over hψ'_over hψ_0'_over hψπ_eq hdim_Xh hdim_X' S_filt S_filt' hS_filt hS_filt'
  have hzero_A : ∀ (t : Fin (n + 2)),
      ∀ ξ ∈ S_filt', ξ ∉ S_filt →
        specialFiberPtSnapper K 𝒴 (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
          (Y.varietyDim K)
          (fun i ↦ (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
            ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀')
              ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t)) ℳ₀)
              (finCongr (hdim_X'.trans hn_Xh) (finCongr hdim_Y i)))) = 0 :=
    fun t ξ _ hnot ↦
      zModel_zero_A h𝒳₀ h𝒴 π₁₀ π₁₀' ψ ψ' ψ_0' hπ₁₀_over hψ_over hψπ_eq
        hnX' hdim_Y hdim_YX ℒs_fam ts ℳ₀ (fun _ ↦ rfl) t ξ
        fun hmem ↦ hnot ((hS_filt ξ).mpr hmem)
  have hmatch_A : ∀ (t : Fin (n + 2))
      (ℒs₀_t : Fin (X.varietyDim K) → InvertibleSheaf 𝒳₀)
      (h0 : ℒs₀_t i₀ = ℒs_fam t)
      (hs : ∀ (k : Fin n), ℒs₀_t (finCongr hn.symm k.succ) = ℒs_fam (ts k))
      (ξ : topSpecialFiberPoints K Y 𝒴 h𝒴),
      specialFiberPtSnapper K 𝒴 (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
          (Y.varietyDim K)
          (fun i ↦ (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
            ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀')
              ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t)) ℳ₀)
              (finCongr (hdim_X'.trans hn_Xh) (finCongr hdim_Y i)))) =
        specialFiberPtSnapper K 𝒴 (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
          (Y.varietyDim K)
          (fun i ↦ (InvertibleSheaf.pullback (ψ ≫ π₁₀)).obj
            (ℒs₀_t (finCongr hdim_YX i))) := fun t ℒs₀_t h0 hs ξ ↦
    zModel_match_A h𝒴 π₁₀ π₁₀' ψ ψ' ψ_0' hψπ_eq hn hnX' hdim_Y hdim_YX ℒs_fam ts
      ℳ₀ (fun _ ↦ rfl) t ℒs₀_t h0 hs ξ
  have hA₁_int :
      (∑ ξ ∈ S_filt',
        (-(h (φ.berkovichMap K (exists_shilovPoint_of_trdeg_eq h𝒴
          (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
          (trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2)).choose))) *
          (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
          (specialFiberPtSnapper K 𝒴 (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
            (Y.varietyDim K)
            (fun i ↦ (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
              ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀')
                ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t0)) ℳ₀)
                (finCongr (hdim_X'.trans hn_Xh) (finCongr hdim_Y i)))) : ℝ)) =
      -(∫ x, h x ∂(algModelMeasure K Ls ms₁ hms₁ :
        Measure (X.BerkovichAnalytification K))) := by
    rw [hsum_int₁, ← Finset.sum_neg_distrib, ← Finset.sum_subset hsub_S]
    · refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [hmatch_A t0 ℒs₀_1 h0_1 hs_1 ξ]
      ring
    · intro ξ hmem hnot
      have h0 := hzero_A t0 ξ hmem hnot
      rw [h0, Int.cast_zero, mul_zero]
  have hA₂_int :
      (∑ ξ ∈ S_filt',
        (-(h (φ.berkovichMap K (exists_shilovPoint_of_trdeg_eq h𝒴
          (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
          (trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2)).choose))) *
          (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
          (specialFiberPtSnapper K 𝒴 (closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2)
            (Y.varietyDim K)
            (fun i ↦ (InvertibleSheaf.pullback (ψ' ≫ π₁₀')).obj
              ((Fin.cons (α := fun _ ↦ InvertibleSheaf 𝒳₀')
                ((InvertibleSheaf.pullback ψ_0').obj (ℒs_fam t1)) ℳ₀)
                (finCongr (hdim_X'.trans hn_Xh) (finCongr hdim_Y i)))) : ℝ)) =
      -(∫ x, h x ∂(algModelMeasure K Ls ms₂ hms₂ :
        Measure (X.BerkovichAnalytification K))) := by
    rw [hsum_int₂, ← Finset.sum_neg_distrib, ← Finset.sum_subset hsub_S]
    · refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [hmatch_A t1 ℒs₀_2 h0_2 hs_2 ξ]
      ring
    · intro ξ hmem hnot
      have h0 := hzero_A t1 ξ hmem hnot
      rw [h0, Int.cast_zero, mul_zero]
  refine ibp_real_estimate S_filt' _ _ _ _ _ _ _ _ _ _ _
    (snapperIntersection K (n + 1) (Fin.cons L_B_h
      (fun k ↦ (InvertibleSheaf.pullback φ_h).obj
        (Ls (finCongr hn.symm k.succ)))) : ℝ) _
    hibp hA₁_int hA₂_int (fun _ ↦ Nat.cast_nonneg _)
    (fun ξ ↦ Int.cast_nonneg (hsp_nn _ hℬ₁_nef ξ))
    (fun ξ ↦ Int.cast_nonneg (hsp_nn _ hℬ₂_nef ξ))
    (fun ξ ↦ by
      rw [ContinuousMetric.relPotential_pullback φ (ms₂ i₀) (ms₁ i₀),
        ContinuousMap.comp_apply, ContinuousMetric.metricDist_symm]
      exact ContinuousMetric.abs_relPotential_le_metricDist (ms₂ i₀) (ms₁ i₀) _)
    hsum_B₁ hsum_B₂ (le_abs_self _) (ContinuousMetric.metricDist_nonneg _ _)

/-- Uniform Lipschitz bound for integrals of a `ℤ`-model function `h ∈ zModelFunctions K X`
against `algModelMeasure` under perturbations of slot `0` when `X.varietyDim K = n + 1`. -/
theorem algModelMeasure_integralContinuous_zModel_lipschitz_zero
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    {n : ℕ} (hn : X.varietyDim K = n + 1)
    (h : C(X.BerkovichAnalytification K, ℝ)) (hh : h ∈ zModelFunctions K X) :
    ∃ (X_h : Scheme.{u}) (_ : Scheme.Over X_h (Spec (.of K))) (_ : IsIntegral X_h)
      (_ : IsProper (X_h ↘ Spec (.of K))) (φ_h : X_h ⟶ X) (_ : φ_h.IsOver (Spec (.of K)))
      (_ : X_h.varietyDim K = n + 1) (L_B_h : InvertibleSheaf X_h),
      ∀ (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
        (ms₁ ms₂ : ∀ i, ContinuousMetric K (Ls i))
        (hms₁ : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms₁ i))
        (hms₂ : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms₂ i)),
        (∀ i : Fin (X.varietyDim K), i ≠ finCongr hn.symm 0 → ms₁ i = ms₂ i) →
        |∫ x, h x ∂(algModelMeasure K Ls ms₁ hms₁ :
            Measure (X.BerkovichAnalytification K)) -
          ∫ x, h x ∂(algModelMeasure K Ls ms₂ hms₂ :
            Measure (X.BerkovichAnalytification K))| ≤
          2 * |(snapperIntersection K (n + 1) (Fin.cons L_B_h
            (fun k ↦ (InvertibleSheaf.pullback φ_h).obj
              (Ls (finCongr hn.symm k.succ)))) : ℝ)| *
            (ms₁ (finCongr hn.symm 0)).metricDist (ms₂ (finCongr hn.symm 0)) := by
  classical
  let R := NormedField.valuationSubring K
  obtain ⟨𝒳_h, hOv_h, j_h, h𝒳_h, ℒ_h, e_h, hind_h⟩ :=
    (mem_zModelFunctions_iff K).mp hh
  have _ : IsIntegral 𝒳_h := isIntegral_of_isProperFlatModelOver K h𝒳_h
  obtain ⟨X_h, 𝒳_h', hOv_Xh, hOv_𝒳h', hInt_Xh, hInt_𝒳h', hVar_Xh, hProj_𝒳h',
      j_h', h𝒳_h', φ_h, ψ_h, hφ_h_over, hφ_h_dom, hφ_h_ff, hψ_h_prop, hψ_h_over,
      hj_h_comm, hdim_Xh⟩ :=
    exists_projective_birational_model K h𝒳_h
  have _ : IsDominant φ_h := hφ_h_dom
  have _ : Flat (𝒳_h' ↘ Spec (.of R)) := h𝒳_h'.flat_model
  let ℒ_h' : InvertibleSheaf 𝒳_h' := (InvertibleSheaf.pullback ψ_h).obj ℒ_h
  obtain ⟨e_h_pb, hind_h_pb⟩ :=
    hind_h.pullback φ_h h𝒳_h h𝒳_h' ψ_h hψ_h_over hj_h_comm
  let e_h_Xh : (InvertibleSheaf.pullback j_h').obj ℒ_h' ≅ InvertibleSheaf.trivial X_h :=
    e_h_pb ≪≫ ModelMetric.pullbackTrivialIso φ_h
  have hind_h_Xh : IsInducedByModel h𝒳_h' ℒ_h' e_h_Xh
      ((ContinuousMetric.trivialMetric K X_h).twist (h.comp (φ_h.berkovichMap K))) := by
    have h1 := hind_h_pb.ofIso (ModelMetric.pullbackTrivialIso φ_h)
    rwa [pullback_twist_eq_ofIso φ_h (φ_h.berkovichMap K) rfl h] at h1
  obtain ⟨ℋ, hℋ⟩ := ValSerre.exists_isVeryAmple_of_isProjectiveOver R (X := 𝒳_h')
  obtain ⟨m, _hm_pos, hm_va⟩ := ValSerre.exists_tensor_npow_isVeryAmple R ℒ_h' ℋ hℋ
  let ℬ₂_h : InvertibleSheaf 𝒳_h' := ℒ_h'.tensorProduct (ℋ.npow m)
  let ℬ₁_h : InvertibleSheaf 𝒳_h' :=
    (InvertibleSheaf.trivial 𝒳_h').tensorProduct (ℋ.npow m)
  have hℬ₂_gg : ℬ₂_h.IsGloballyGenerated := hm_va.isGloballyGenerated
  have hℬ₁_gg : ℬ₁_h.IsGloballyGenerated :=
    isGloballyGenerated_tensorProduct (isGloballyGenerated_trivial 𝒳_h')
      (isGloballyGenerated_npow hℋ.isGloballyGenerated m)
  let L_H_h : InvertibleSheaf X_h := (InvertibleSheaf.pullback j_h').obj (ℋ.npow m)
  obtain ⟨m_H, hm_H⟩ :=
    exists_continuousMetric_isInducedByModel h𝒳_h' (ℋ.npow m) (Iso.refl L_H_h)
  let L_B_h : InvertibleSheaf X_h := (InvertibleSheaf.trivial X_h).tensorProduct L_H_h
  let mB₁_h : ContinuousMetric K L_B_h := (ContinuousMetric.trivialMetric K X_h).tensorProduct m_H
  let mB₂_h : ContinuousMetric K L_B_h :=
    ((ContinuousMetric.trivialMetric K X_h).twist (h.comp (φ_h.berkovichMap K))).tensorProduct m_H
  obtain ⟨e_triv_h, he_triv_h⟩ := IsInducedByModel.trivialMetric h𝒳_h'
  obtain ⟨eB₁_h, hind_B₁_h⟩ := he_triv_h.tensorProduct hm_H
  obtain ⟨eB₂_h, hind_B₂_h⟩ := hind_h_Xh.tensorProduct hm_H
  have hmB_rel : mB₂_h.relPotential mB₁_h = -(h.comp (φ_h.berkovichMap K)) := by
    rw [relPotential_tensorProduct_right_const, ContinuousMetric.relPotential_symm,
      ContinuousMetric.relPotential_twist]
  let hn_Xh : X_h.varietyDim K = n + 1 := hdim_Xh.trans hn
  refine ⟨X_h, hOv_Xh, hInt_Xh, inferInstance, φ_h, hφ_h_over, hn_Xh, L_B_h, ?_⟩
  intro Ls ms₁ ms₂ hms₁ hms₂ hsame
  let i₀ : Fin (X.varietyDim K) := finCongr hn.symm 0
  let idx : Fin (n + 2) → Fin (X.varietyDim K) := fun t ↦
    if ht : t.val = 0 then i₀
    else if ht1 : t.val = 1 then i₀
    else finCongr hn.symm ⟨t.val - 1, by omega⟩
  let famLs : Fin (n + 2) → InvertibleSheaf X := fun t ↦ Ls (idx t)
  let famMs : ∀ t : Fin (n + 2), ContinuousMetric K (famLs t) := fun t ↦
    if ht1 : t.val = 1 then
      have hidx : idx t = i₀ := by
        dsimp only [idx]
        rw [dite_eq_right (by omega), dite_eq_left ht1]
      (ms₂ i₀).ofIso (eqToIso (congrArg Ls hidx.symm))
    else ms₁ (idx t)
  have hfamMs : ∀ t, IsAlgebraicSemipositiveModelMetric K (famMs t) := fun t ↦ by
    dsimp only [famMs]
    by_cases ht1 : t.val = 1
    · rw [dite_eq_left ht1]
      exact (hms₂ i₀).ofIso _
    · rw [dite_eq_right ht1]
      exact hms₁ _
  obtain ⟨𝒳₀, hOv₀, hInt₀, j₀, h𝒳₀, ℒs_fam, es_fam, hnef_fam, hind_fam⟩ :=
    exists_common_model_of_algebraicSemipositiveModelMetrics famLs famMs hfamMs
  have hfin₀ := finite_topDim_reduction_points h𝒳₀
  obtain ⟨𝒳₁, hOv₁, hInt₁, j₁, h𝒳₁, π₁₀, hπ₁₀_prop, hπ₁₀_over,
      hj₁₀, hInj⟩ :=
    exists_separating_integral_model K h𝒳₀ (topDimReductionSet K h𝒳₀)
      hfin₀.1 hfin₀.2
  obtain ⟨𝒴_mid, hOv_mid, hInt_mid, j_mid, h𝒴_mid, π_h, Φ₁, hπ_h_prop, hΦ₁_prop,
      hπ_h_over, hΦ₁_over, hj_mid_h, hj_mid_1⟩ :=
    exists_dominating_integral_model_of_models K φ_h h𝒳₁ h𝒳_h'
  obtain ⟨X', 𝒳₀', hOv_X', hOv_𝒳₀', hInt_X', hInt_𝒳₀', hVar_X', hProj_𝒳₀',
      j₀', h𝒳₀', φ₀, ψ₀, hφ₀_over, hφ₀_dom, hφ₀_ff, hψ₀_prop, hψ₀_over,
      hj₀'_comm, hdim_X'⟩ :=
    exists_projective_birational_model K h𝒴_mid
  have _ : IsDominant φ₀ := hφ₀_dom
  have hfin₀' := finite_topDim_reduction_points h𝒳₀'
  obtain ⟨𝒳₁', hOv₁', hInt₁', j₁', h𝒳₁', π₁₀', hπ₁₀'_prop,
      hπ₁₀'_over, hj₁₀', hInj'⟩ :=
    exists_separating_integral_model K h𝒳₀' (topDimReductionSet K h𝒳₀')
      hfin₀'.1 hfin₀'.2
  obtain ⟨Y, 𝒴, hOv_Y, hOv_𝒴, hInt_Y, hInt_𝒴, hVar_Y, hProj_𝒴,
      jY, h𝒴, φ', ψ', hφ'_over, hφ'_dom, hφ'_ff, hψ'_prop, hψ'_over,
      hjY_comm, hdim_Y⟩ :=
    exists_projective_birational_model K h𝒳₁'
  have _ : IsDominant φ' := hφ'_dom
  let _ := h𝒳₀.isProper_model; let _ := h𝒳₁.isProper_model
  let _ := h𝒳₀'.isProper_model; let _ := h𝒳₁'.isProper_model
  let _ := h𝒴.isProper_model
  let φ_Xh : Y ⟶ X_h := φ' ≫ φ₀
  let φ : Y ⟶ X := φ_Xh ≫ φ_h
  have hφ_over : φ.IsOver (Spec (.of K)) := inferInstance
  have hφ_dom : IsDominant φ := inferInstance
  have hφ_ff : IsIso φ.functionFieldMap := by
    rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp]
    infer_instance
  have hdim_YX : Y.varietyDim K = X.varietyDim K := hdim_Y.trans (hdim_X'.trans hdim_Xh)
  let ψ : 𝒴 ⟶ 𝒳₁ := ψ' ≫ π₁₀' ≫ ψ₀ ≫ Φ₁
  have hψ_over : ψ ≫ (𝒳₁ ↘ Spec (.of R)) = 𝒴 ↘ Spec (.of R) := by
    dsimp only [ψ]
    rw [Category.assoc, Category.assoc, Category.assoc, hΦ₁_over, hψ₀_over, hπ₁₀'_over,
      hψ'_over]
  have hjψ : jY ≫ ψ = φ ≫ j₁ := by
    dsimp only [ψ, φ, φ_Xh]
    calc jY ≫ ψ' ≫ π₁₀' ≫ ψ₀ ≫ Φ₁
        = (jY ≫ ψ') ≫ π₁₀' ≫ ψ₀ ≫ Φ₁ := by simp only [Category.assoc]
      _ = φ' ≫ (j₁' ≫ π₁₀') ≫ ψ₀ ≫ Φ₁ := by
          rw [hjY_comm]; simp only [Category.assoc]
      _ = φ' ≫ (j₀' ≫ ψ₀) ≫ Φ₁ := by rw [hj₁₀']; simp only [Category.assoc]
      _ = (φ' ≫ φ₀) ≫ (j_mid ≫ Φ₁) := by rw [hj₀'_comm]; simp only [Category.assoc]
      _ = (φ' ≫ φ₀ ≫ φ_h) ≫ j₁ := by rw [hj_mid_1]; simp only [Category.assoc]
  let ψ_h' : 𝒳₀' ⟶ 𝒳_h' := ψ₀ ≫ π_h
  have hψ_h'_over : ψ_h' ≫ (𝒳_h' ↘ Spec (.of R)) = 𝒳₀' ↘ Spec (.of R) := by
    rw [Category.assoc, hπ_h_over, hψ₀_over]
  have hj₀'_h : j₀' ≫ ψ_h' = φ₀ ≫ j_h' := by
    rw [← Category.assoc, hj₀'_comm, Category.assoc, hj_mid_h]
  let ψ_0' : 𝒳₀' ⟶ 𝒳₀ := ψ₀ ≫ Φ₁ ≫ π₁₀
  have hψ_0'_over : ψ_0' ≫ (𝒳₀ ↘ Spec (.of R)) = 𝒳₀' ↘ Spec (.of R) := by
    rw [Category.assoc, Category.assoc, hπ₁₀_over, hΦ₁_over, hψ₀_over]
  have hj₀'_0 : j₀' ≫ ψ_0' = (φ₀ ≫ φ_h) ≫ j₀ := by
    rw [← Category.assoc, hj₀'_comm, Category.assoc, ← Category.assoc j_mid, hj_mid_1,
      Category.assoc φ_h, hj₁₀, Category.assoc]
  have hψπ_eq : ψ ≫ π₁₀ = (ψ' ≫ π₁₀') ≫ ψ_0' := by
    simp only [ψ, ψ_0', Category.assoc]
  let t0 : Fin (n + 2) := ⟨0, by omega⟩
  let t1 : Fin (n + 2) := ⟨1, by omega⟩
  let ts : Fin n → Fin (n + 2) := fun k ↦ ⟨k.val + 1 + 1, by omega⟩
  have hidx0 : idx t0 = i₀ := by simp [idx, t0]
  have hidx1 : idx t1 = i₀ := by simp [idx, t1]
  have hfam_0_L : famLs t0 = Ls i₀ := congrArg Ls hidx0
  have hfam_1_L : famLs t1 = Ls i₀ := congrArg Ls hidx1
  have hidx_i : ∀ (i : Fin (X.varietyDim K)), i.val ≠ 0 →
      idx ⟨i.val + 1, by omega⟩ = i := fun i hi ↦ by
    dsimp only [idx]
    have hne0 : i.val + 1 ≠ 0 := by omega
    have hne1 : i.val + 1 ≠ 1 := by omega
    rw [dite_eq_right hne0, dite_eq_right hne1]
    exact Fin.ext (by simp)
  have hfam_i_L : ∀ (i : Fin (X.varietyDim K)) (hi : i.val ≠ 0),
      famLs ⟨i.val + 1, by omega⟩ = Ls i := fun i hi ↦ congrArg Ls (hidx_i i hi)
  have hind_t0 : IsInducedByModel h𝒳₀ (ℒs_fam t0)
      (es_fam t0 ≪≫ eqToIso hfam_0_L) (ms₁ i₀) := by
    have h1 := (hind_fam t0).ofIso (eqToIso hfam_0_L)
    have hfm : (famMs t0).ofIso (eqToIso hfam_0_L) = ms₁ i₀ := by
      have hne1 : t0.val ≠ 1 := by simp [t0]
      dsimp only [famMs]
      rw [dite_eq_right hne1]
      exact ofIso_eqToIso_apply Ls ms₁ hidx0
    rwa [hfm] at h1
  have hind_t1 : IsInducedByModel h𝒳₀ (ℒs_fam t1)
      (es_fam t1 ≪≫ eqToIso hfam_1_L) (ms₂ i₀) := by
    have h1 := (hind_fam t1).ofIso (eqToIso hfam_1_L)
    have hfm : (famMs t1).ofIso (eqToIso hfam_1_L) = ms₂ i₀ := by
      have ht1 : t1.val = 1 := rfl
      dsimp only [famMs]
      rw [dite_eq_left ht1, ContinuousMetric.ofIso_ofIso, eqToIso_trans, eqToIso_refl,
        ContinuousMetric.ofIso_refl]
    rwa [hfm] at h1
  have hind_ti : ∀ (i : Fin (X.varietyDim K)) (hi : i.val ≠ 0),
      IsInducedByModel h𝒳₀ (ℒs_fam ⟨i.val + 1, by omega⟩)
        (es_fam ⟨i.val + 1, by omega⟩ ≪≫ eqToIso (hfam_i_L i hi)) (ms₁ i) :=
    fun i hi ↦ by
      let t_i : Fin (n + 2) := ⟨i.val + 1, by omega⟩
      have hfm : (famMs t_i).ofIso (eqToIso (hfam_i_L i hi)) = ms₁ i := by
        have hne1 : t_i.val ≠ 1 := by dsimp only [t_i]; omega
        dsimp only [famMs]
        rw [dite_eq_right hne1]
        exact ofIso_eqToIso_apply Ls ms₁ (hidx_i i hi)
      have h1 := (hind_fam t_i).ofIso (eqToIso (hfam_i_L i hi))
      rwa [hfm] at h1
  let ℒs₀_1 : Fin (X.varietyDim K) → InvertibleSheaf 𝒳₀ := fun i ↦
    if hi : i.val = 0 then ℒs_fam t0 else ℒs_fam ⟨i.val + 1, by omega⟩
  let es₀_1 : ∀ i, (InvertibleSheaf.pullback j₀).obj (ℒs₀_1 i) ≅ Ls i := fun i ↦
    if hi : i.val = 0 then
      have hi₀ : i = i₀ := Fin.ext (by simp [i₀, hi])
      eqToIso (congrArg (InvertibleSheaf.pullback j₀).obj (by simp [ℒs₀_1, hi])) ≪≫
        (es_fam t0 ≪≫ eqToIso (hfam_0_L.trans (congrArg Ls hi₀.symm)))
    else
      eqToIso (congrArg (InvertibleSheaf.pullback j₀).obj (by simp [ℒs₀_1, hi])) ≪≫
        (es_fam ⟨i.val + 1, by omega⟩ ≪≫ eqToIso (hfam_i_L i hi))
  have hnef₀_1 : ∀ i, IsVerticallyNefOver K 𝒳₀ (ℒs₀_1 i) := fun i ↦ by
    dsimp only [ℒs₀_1]
    split_ifs <;> exact hnef_fam _
  have hind₀_1 :
      ∀ i, IsInducedByModel h𝒳₀ (ℒs₀_1 i) (es₀_1 i) (ms₁ i) := fun i ↦ by
    by_cases hi : i.val = 0
    · have hi₀ : i = i₀ := Fin.ext (by simp [i₀, hi])
      subst hi₀
      have heq_e : es₀_1 i₀ =
          eqToIso (congrArg (InvertibleSheaf.pullback j₀).obj (by simp [ℒs₀_1, hi])) ≪≫
            (es_fam t0 ≪≫ eqToIso hfam_0_L) := by
        dsimp only [es₀_1]
        rw [dite_eq_left hi]
      rw [heq_e]
      exact isInducedByModel_eqToIso_left (by simp [ℒs₀_1, hi]) hind_t0
    · have heq_e : es₀_1 i =
          eqToIso (congrArg (InvertibleSheaf.pullback j₀).obj (by simp [ℒs₀_1, hi])) ≪≫
            (es_fam ⟨i.val + 1, by omega⟩ ≪≫ eqToIso (hfam_i_L i hi)) := by
        dsimp only [es₀_1]
        rw [dite_eq_right hi]
      rw [heq_e]
      exact isInducedByModel_eqToIso_left (by simp [ℒs₀_1, hi]) (hind_ti i hi)
  let ℒs₀_2 : Fin (X.varietyDim K) → InvertibleSheaf 𝒳₀ := fun i ↦
    if hi : i.val = 0 then ℒs_fam t1 else ℒs_fam ⟨i.val + 1, by omega⟩
  let es₀_2 : ∀ i, (InvertibleSheaf.pullback j₀).obj (ℒs₀_2 i) ≅ Ls i := fun i ↦
    if hi : i.val = 0 then
      have hi₀ : i = i₀ := Fin.ext (by simp [i₀, hi])
      eqToIso (congrArg (InvertibleSheaf.pullback j₀).obj (by simp [ℒs₀_2, hi])) ≪≫
        (es_fam t1 ≪≫ eqToIso (hfam_1_L.trans (congrArg Ls hi₀.symm)))
    else
      eqToIso (congrArg (InvertibleSheaf.pullback j₀).obj (by simp [ℒs₀_2, hi])) ≪≫
        (es_fam ⟨i.val + 1, by omega⟩ ≪≫ eqToIso (hfam_i_L i hi))
  have hnef₀_2 : ∀ i, IsVerticallyNefOver K 𝒳₀ (ℒs₀_2 i) := fun i ↦ by
    dsimp only [ℒs₀_2]
    split_ifs <;> exact hnef_fam _
  have hind₀_2 :
      ∀ i, IsInducedByModel h𝒳₀ (ℒs₀_2 i) (es₀_2 i) (ms₂ i) := fun i ↦ by
    by_cases hi : i.val = 0
    · have hi₀ : i = i₀ := Fin.ext (by simp [i₀, hi])
      subst hi₀
      have heq_e : es₀_2 i₀ =
          eqToIso (congrArg (InvertibleSheaf.pullback j₀).obj (by simp [ℒs₀_2, hi])) ≪≫
            (es_fam t1 ≪≫ eqToIso hfam_1_L) := by
        dsimp only [es₀_2]
        rw [dite_eq_left hi]
      rw [heq_e]
      exact isInducedByModel_eqToIso_left (by simp [ℒs₀_2, hi]) hind_t1
    · have hne : i ≠ i₀ := fun heq ↦ hi (by simp [heq, i₀])
      rw [← hsame i hne]
      have heq_e : es₀_2 i =
          eqToIso (congrArg (InvertibleSheaf.pullback j₀).obj (by simp [ℒs₀_2, hi])) ≪≫
            (es_fam ⟨i.val + 1, by omega⟩ ≪≫ eqToIso (hfam_i_L i hi)) := by
        dsimp only [es₀_2]
        rw [dite_eq_right hi]
      rw [heq_e]
      exact isInducedByModel_eqToIso_left (by simp [ℒs₀_2, hi]) (hind_ti i hi)
  have hsum_int₁ := integralContinuous_algModelMeasure_eq_sum_shilov
    h𝒳₀ h𝒳₁ h𝒴 π₁₀ hπ₁₀_over hj₁₀ hInj φ ψ hψ_over hjψ hdim_YX
    Ls ms₁ hms₁ ℒs₀_1 es₀_1 hnef₀_1 hind₀_1 h
  have hsum_int₂ := integralContinuous_algModelMeasure_eq_sum_shilov
    h𝒳₀ h𝒳₁ h𝒴 π₁₀ hπ₁₀_over hj₁₀ hInj φ ψ hψ_over hjψ hdim_YX
    Ls ms₂ hms₂ ℒs₀_2 es₀_2 hnef₀_2 hind₀_2 h
  dsimp only at hsum_int₁ hsum_int₂
  let S_filt := Finset.univ.filter (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
    π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)
  refine zModel_ibp_bound h𝒳₀ h𝒳₁ h𝒳_h' h𝒳₀' h𝒳₁' h𝒴 φ_h φ₀ φ'
    π₁₀ π₁₀' ψ ψ' ψ_h' ψ_0' hπ₁₀_over hπ₁₀'_over hψ_over hψ'_over
    hψ_h'_over hψ_0'_over hj₁₀ hj₁₀' hjY_comm hj₀'_h hj₀'_0 hjψ hψπ_eq
    hInj' hn hn_Xh hdim_Xh hdim_X' hdim_Y h Ls ms₁ ms₂ hms₁ hms₂
    ℒs_fam hnef_fam t0 t1 ts
    (fun k ↦ es_fam (ts k) ≪≫ eqToIso (hfam_i_L (finCongr hn.symm k.succ) (by simp)))
    hind_t0 hind_t1 ℒs₀_1 ℒs₀_2 (by simp [ℒs₀_1])
    (fun k ↦ by dsimp only [ℒs₀_1, ts]; rw [dite_eq_right (by simp)]; rfl)
    (by simp [ℒs₀_2])
    (fun k ↦ by dsimp only [ℒs₀_2, ts]; rw [dite_eq_right (by simp)]; rfl)
    ℬ₁_h ℬ₂_h hℬ₁_gg hℬ₂_gg eB₁_h eB₂_h hind_B₁_h hind_B₂_h hmB_rel
    S_filt (fun ξ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ ξ)))
    hsum_int₁ hsum_int₂

end MainIBPLipschitz

end AlgebraicGeometry.IBPLipschitz
