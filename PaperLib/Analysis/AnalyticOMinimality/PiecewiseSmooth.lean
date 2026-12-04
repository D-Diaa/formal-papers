/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.CellSlicing
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import PaperLib.Analysis.AnalyticOMinimality.SmoothCell

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Arbitrary-Order Smooth Cell Decomposition and Piecewise Smooth Regularity

This module extends the `C¹`/`C²` cell decomposition theory (`SmoothCell`) to arbitrary finite
differentiability orders `r : ℕ` for any geometric o-minimal structure `D : Real.OMinimalStructure`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Arbitrary-order partial-derivative regularity**:
   - `contDiffOn_succ_of_contDiffOn_partialDeriv`: if all `n` coordinate partial derivatives of `f`
     exist and are `C^r` on an open set `W ⊆ Fin n → ℝ`, then `f` is `C^(r+1)` on `W`.
   - `hasDerivAt_partialDeriv_of_contDiffOn_one`, `contDiffOn_partialDeriv_of_contDiffOn_succ`, and
     `IsCellFunOn.contDiffOn`.
2. **Dense open `C^r` smoothness (`r : ℕ`)**:
   - `exists_open_dense_contDiffOn_nat`: every `D`-definable function on an open definable set `V`
     is `C^r` on an open definable dense subset `W ⊆ V` with `interior (V \ W) = ∅`.
3. **Arbitrary-order `C^r` Cell Decomposition Theorem (`r : ℕ`)**:
   - `exists_cellPartition_smooth_fin_nat`, `exists_cellPartition_smooth_nat`: finite `C^r` cell
     partitions compatible with finitely many definable sets and making finitely many definable
     functions `C^r` cell functions.
4. **Piecewise `C^r` open cell decomposition and regular-closed closure formulas**:
   - `exists_open_cells_contDiffOn`: every `D`-definable function `f` on `A ⊆ Fin d → ℝ` admits a
     finite pairwise-disjoint family `𝒲` of full-dimensional `C^r` open cells `M ⊆ A` on which
     `f` is `C^r`, with `interior (A \ ⋃ M ∈ 𝒲, M) = ∅` and
     `(⋃ M ∈ 𝒲, closure M) = closure (interior A)`.
   - `exists_open_cells_contDiffOn_of_closure_interior_eq`, `interior_pi_Icc`,
     `closure_interior_pi_Icc`, and `exists_open_cells_contDiffOn_pi_Icc`.
5. **Positive and sharpness witnesses**:
   - Semialgebraic `C^r` open-cell decomposition of `x ↦ |x 0|` on `[-1, 1]` despite
     non-`C¹` singularity at `0`, together with sharpness witnesses for `closure (interior A) = A`
     on the open interval `(-1, 1)` and on the compact set `[-1, 1] ∪ {2}`.

## Main declarations

* `Real.OMinimalStructure.contDiffOn_succ_of_contDiffOn_partialDeriv`
* `Real.OMinimalStructure.hasDerivAt_partialDeriv_of_contDiffOn_one`
* `Real.OMinimalStructure.contDiffOn_partialDeriv_of_contDiffOn_succ`
* `Real.OMinimalStructure.IsCellFunOn.contDiffOn`
* `Real.OMinimalStructure.IsSmoothCell.isOpen_allBand`
* `Real.OMinimalStructure.exists_open_dense_contDiffOn_nat`
* `Real.OMinimalStructure.exists_cellPartition_smooth_fin_nat`
* `Real.OMinimalStructure.exists_cellPartition_smooth_nat`
* `Real.OMinimalStructure.exists_open_cells_contDiffOn`
* `Real.OMinimalStructure.exists_open_cells_contDiffOn_of_closure_interior_eq`
* `Real.OMinimalStructure.interior_pi_Icc`, `Real.OMinimalStructure.closure_interior_pi_Icc`
* `Real.OMinimalStructure.exists_open_cells_contDiffOn_pi_Icc`
* `Real.OMinimalStructure.exists_open_cells_contDiffOn_abs_Icc`,
  `Real.OMinimalStructure.not_contDiffOn_one_abs_interior_Icc`
* `Real.OMinimalStructure.not_exists_finset_biUnion_closure_eq_Ioo`,
  `Real.OMinimalStructure.not_exists_open_finset_biUnion_closure_eq_Icc_union_singleton`
-/

@[expose] public section

open Set Filter Topology

namespace Real

namespace OMinimalStructure

/-! ### Arbitrary-Order `C^(r+1)` Upgrade and Partial-Derivative Regularity -/

private lemma hasDerivAt_update_single {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
  classical
  refine hasDerivAt_pi.mpr fun j ↦ ?_
  by_cases h : j = i
  · subst h; simpa using hasDerivAt_id' (x j)
  · simp only [Function.update_of_ne h, Pi.single_eq_of_ne h]
    exact hasDerivAt_const (x i) (x j)

/-- **Arbitrary-order `C^(r+1)` criterion**: if all `n` coordinate partial derivatives of `f`
exist and are `C^r` on an open set `W ⊆ Fin n → ℝ`, then `f` is `C^(r+1)` on `W`. -/
theorem contDiffOn_succ_of_contDiffOn_partialDeriv {n r : ℕ} {W : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {g : Fin n → (Fin n → ℝ) → ℝ} (hWo : IsOpen W)
    (hpd : ∀ y ∈ W, ∀ i : Fin n,
      HasDerivAt (fun t : ℝ ↦ f (Function.update y i t)) (g i y) (y i))
    (hgr : ∀ i : Fin n, ContDiffOn ℝ r (g i) W) :
    ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) f W := by
  have hfd : ∀ x ∈ W,
      HasFDerivAt f
        (∑ i : Fin n, g i x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
    fun x hx ↦ hasFDerivAt_of_continuousAt_partialDeriv hWo hx hpd
      (fun i ↦ ((hgr i).continuousOn x hx).continuousAt (hWo.mem_nhds hx))
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hWo.uniqueDiffOn]
  refine ⟨fun x hx ↦ (hfd x hx).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  have hcdr : ContDiffOn ℝ (r : WithTop ℕ∞) (fun x : Fin n → ℝ ↦
      ∑ i : Fin n, g i x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) W :=
    ContDiffOn.sum fun i _ ↦ (hgr i).smul
      (contDiffOn_const (c := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i))
  exact hcdr.congr fun x hx ↦ by
    rw [fderivWithin_of_isOpen hWo hx, (hfd x hx).fderiv]

/-- On an open set `W` where `f` is `C^1`, every coordinate partial derivative exists with
`HasDerivAt` equal to `OMinimalStructure.partialDeriv i f x`. -/
theorem hasDerivAt_partialDeriv_of_contDiffOn_one {n : ℕ} {W : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hWo : IsOpen W) (hf : ContDiffOn ℝ 1 f W) :
    ∀ x ∈ W, ∀ i : Fin n,
      HasDerivAt (fun t : ℝ ↦ f (Function.update x i t))
        (OMinimalStructure.partialDeriv i f x) (x i) := by
  intro x hx i
  have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact ((hf.contDiffAt (hWo.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hpd := hfd.comp_hasDerivAt (x i) (hasDerivAt_update_single x i)
  have hder : OMinimalStructure.partialDeriv i f x = fderiv ℝ f x (Pi.single i (1 : ℝ)) :=
    hpd.deriv
  rw [hder]
  exact hpd

/-- If `f` is `C^(r+1)` on an open set `W ⊆ Fin n → ℝ`, then every coordinate partial derivative
`OMinimalStructure.partialDeriv i f` is `C^r` on `W`. -/
theorem contDiffOn_partialDeriv_of_contDiffOn_succ {n r : ℕ} {W : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hWo : IsOpen W)
    (hf : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) f W) (i : Fin n) :
    ContDiffOn ℝ (r : WithTop ℕ∞) (OMinimalStructure.partialDeriv i f) W := by
  have hf1 : ContDiffOn ℝ 1 f W := hf.of_le (by exact_mod_cast Nat.succ_pos r)
  have hfw : ContDiffOn ℝ (r : WithTop ℕ∞) (fderivWithin ℝ f W) W := by
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hWo.uniqueDiffOn] at hf
    exact hf.2.2
  have heval : ContDiffOn ℝ (r : WithTop ℕ∞)
      (fun x ↦ fderivWithin ℝ f W x (Pi.single i (1 : ℝ))) W :=
    hfw.clm_apply contDiffOn_const
  refine heval.congr fun x hx ↦ ?_
  have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact ((hf1.contDiffAt (hWo.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hpd := hfd.comp_hasDerivAt (x i) (hasDerivAt_update_single x i)
  have hder : OMinimalStructure.partialDeriv i f x = fderiv ℝ f x (Pi.single i (1 : ℝ)) :=
    hpd.deriv
  rw [fderivWithin_of_isOpen hWo hx, ← hder]

/-- Every `C^r` cell function on a cell `B` is `C^r` on `B` (`ContDiffOn ℝ r f B`). -/
theorem IsCellFunOn.contDiffOn {D : OMinimalStructure} {r n : ℕ} {τ : CellType n}
    {B : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hf : D.IsCellFunOn r τ B f) :
    ContDiffOn ℝ (r : WithTop ℕ∞) f B := by
  rcases hf with ⟨_, g, hg, hfg⟩
  exact (hg.comp (τ.contDiff_openProj.of_le le_top).contDiffOn (mapsTo_image _ _)).congr hfg

/-! ### Arbitrary-Order Dense Open `C^r` Smoothness (`r : ℕ`) -/

private lemma interior_sdiff_inter_eq_empty_of_sdiff {α : Type*} [TopologicalSpace α]
    {V U₁ U₂ : Set α} (hU₁o : IsOpen U₁)
    (h1 : interior (V \ U₁) = ∅) (h2 : interior (U₁ \ U₂) = ∅) :
    interior (V \ (U₁ ∩ U₂)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  let O : Set α := interior (V \ (U₁ ∩ U₂))
  by_cases hne : (O ∩ U₁).Nonempty
  · obtain ⟨y, hyO, hyU₁⟩ := hne
    have hsub : O ∩ U₁ ⊆ U₁ \ U₂ := fun z ⟨hzO, hzU₁⟩ ↦
      ⟨hzU₁, fun hzU₂ ↦ (interior_subset hzO).2 ⟨hzU₁, hzU₂⟩⟩
    have hy' : y ∈ interior (U₁ \ U₂) :=
      interior_maximal hsub (isOpen_interior.inter hU₁o) ⟨hyO, hyU₁⟩
    rwa [h2] at hy'
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : O ⊆ V \ U₁ := fun z hzO ↦
      ⟨(interior_subset hzO).1, fun hzU₁ ↦ Set.notMem_empty z (hne ▸ ⟨hzO, hzU₁⟩)⟩
    have hx' : x ∈ interior (V \ U₁) := interior_maximal hsub isOpen_interior hx
    rwa [h1] at hx'

private lemma interior_sdiff_iInter_fin_eq_empty {α : Type*} [TopologicalSpace α]
    {d : ℕ} {V : Set α} {U : Fin d → Set α}
    (hVo : IsOpen V) (hUo : ∀ i : Fin d, IsOpen (U i))
    (hnd : ∀ i : Fin d, interior (V \ U i) = ∅) :
    interior (V \ (V ∩ ⋂ i : Fin d, U i)) = ∅ := by
  classical
  have hfinset : ∀ s : Finset (Fin d), interior (V \ (V ∩ ⋂ i ∈ s, U i)) = ∅ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hEq : V \ (V ∩ ⋂ i ∈ (∅ : Finset (Fin d)), U i) = ∅ := by ext x; simp
      rw [hEq, interior_empty]
    | @insert i s his ih =>
      let W₀ : Set α := V ∩ ⋂ j ∈ s, U j
      have hW₀o : IsOpen W₀ := hVo.inter (isOpen_biInter_finset fun j _ ↦ hUo j)
      have hW₀_sdiff : interior (W₀ \ U i) = ∅ := by
        rw [← Set.subset_empty_iff, ← hnd i]
        exact interior_mono (Set.sdiff_subset_sdiff_left Set.inter_subset_left)
      have hEq : V \ (V ∩ ⋂ j ∈ insert i s, U j) = V \ (W₀ ∩ U i) := by
        ext x
        simp only [W₀, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert,
          forall_eq_or_imp]
        tauto
      rw [hEq]
      exact interior_sdiff_inter_eq_empty_of_sdiff hW₀o ih hW₀_sdiff
  simpa only [Finset.mem_univ, Set.iInter_true] using hfinset Finset.univ

/-- **Arbitrary-Order Dense `C^r` Smoothness (`r : ℕ`)**: for any `r : ℕ` and any `D`-definable
function `f` on an open definable set `V ⊆ Fin d → ℝ`, there exists an open definable subset
`W ⊆ V` such that `ContDiffOn ℝ r f W` and `interior (V \ W) = ∅`. -/
theorem exists_open_dense_contDiffOn_nat {D : OMinimalStructure} {d : ℕ}
    {V : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ}
    (hVo : IsOpen V) (hf : D.IsDefinableFun V f) (r : ℕ) :
    ∃ W : Set (Fin d → ℝ), IsOpen W ∧ D.IsDefinable W ∧ W ⊆ V ∧
      ContDiffOn ℝ (r : WithTop ℕ∞) f W ∧ interior (V \ W) = ∅ := by
  induction r generalizing V f with
  | zero =>
    exact exists_open_dense_contDiffOn hVo hf (by omega : 0 ≤ 2)
  | succ r ih =>
    obtain ⟨W₁, hW₁o, hW₁_def, hW₁V, hW₁cd, hW₁int⟩ :=
      exists_open_dense_contDiffOn hVo hf (by omega : 1 ≤ 2)
    have hpd_at : ∀ x ∈ W₁, ∀ i : Fin d,
        HasDerivAt (fun t : ℝ ↦ f (Function.update x i t))
          (OMinimalStructure.partialDeriv i f x) (x i) :=
      hasDerivAt_partialDeriv_of_contDiffOn_one hW₁o (by simpa only [Nat.cast_one] using hW₁cd)
    have hpd_def : ∀ i : Fin d, D.IsDefinableFun W₁ (OMinimalStructure.partialDeriv i f) :=
      fun i ↦ by
        have hsub : W₁ ⊆ {x | x ∈ V ∧
            DifferentiableAt ℝ (fun t : ℝ ↦ f (Function.update x i t)) (x i)} :=
          fun x hx ↦ ⟨hW₁V hx, (hpd_at x hx i).differentiableAt⟩
        exact (IsDefinableFun.partialDeriv hVo hf i).restrict hW₁_def hsub
    choose W₂ hW₂o hW₂_def hW₂sub hW₂cd hW₂int using fun i : Fin d ↦ ih hW₁o (hpd_def i)
    let W : Set (Fin d → ℝ) := W₁ ∩ ⋂ i : Fin d, W₂ i
    have hWo : IsOpen W := hW₁o.inter (isOpen_iInter_of_finite hW₂o)
    have hW_def : D.IsDefinable W := hW₁_def.inter (IsDefinable.iInter_fin hW₂_def)
    have hWV : W ⊆ V := Set.inter_subset_left.trans hW₁V
    have hWcd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) f W :=
      contDiffOn_succ_of_contDiffOn_partialDeriv hWo
        (fun y hy i ↦ hpd_at y hy.1 i)
        (fun i ↦ (hW₂cd i).mono (Set.inter_subset_right.trans (Set.iInter_subset W₂ i)))
    have hW₁_sdiff : interior (W₁ \ W) = ∅ :=
      interior_sdiff_iInter_fin_eq_empty hW₁o hW₂o hW₂int
    have hV_sdiff : interior (V \ W) = ∅ := by
      have hEq : V \ W = V \ (W₁ ∩ W) := by
        ext x; simp only [W, Set.mem_sdiff, Set.mem_inter_iff]; tauto
      rw [hEq]
      exact interior_sdiff_inter_eq_empty_of_sdiff hW₁o hW₁int hW₁_sdiff
    exact ⟨W, hWo, hW_def, hWV, hWcd, hV_sdiff⟩

/-! ### Arbitrary-Order `C^r` Cell Decomposition Theorem (`r : ℕ`) -/

private def SmoothSetsPropNat (D : OMinimalStructure) (r n : ℕ) : Prop :=
  ∀ (𝒜 : Finset (Set (Fin n → ℝ))), (∀ A ∈ 𝒜, D.IsDefinable A) →
    ∃ 𝒟 : Finset (Set (Fin n → ℝ)), D.IsSmoothCellPartition r 𝒟 ∧
      ∀ C ∈ 𝒟, ∀ A ∈ 𝒜, C ⊆ A ∨ Disjoint C A

private lemma biUnion_attach_pairwiseDisjoint_and_iUnion {α ι : Type*}
    (ℐ : Finset ι) (piece : ℐ → Set α) (ℱ : ℐ → Finset (Set α))
    (hpiece_disj : ∀ i j : ℐ, i ≠ j → Disjoint (piece i) (piece j))
    (hℱ_disj : ∀ i : ℐ, (ℱ i : Set (Set α)).PairwiseDisjoint id)
    (hℱ_cov : ∀ i : ℐ, ⋃ S ∈ ℱ i, S = piece i) :
    (ℐ.attach.biUnion ℱ : Set (Set α)).PairwiseDisjoint id ∧
    ⋃ S ∈ ℐ.attach.biUnion ℱ, S = ⋃ i : ℐ, piece i := by
  classical
  refine ⟨fun S₁ hS₁ S₂ hS₂ hne ↦ ?_, ?_⟩
  · obtain ⟨i₁, _, hS₁i⟩ := Finset.mem_biUnion.mp hS₁
    obtain ⟨i₂, _, hS₂i⟩ := Finset.mem_biUnion.mp hS₂
    by_cases hi : i₁ = i₂
    · subst hi; exact hℱ_disj i₁ hS₁i hS₂i hne
    · exact (hpiece_disj i₁ i₂ hi).mono
        (hℱ_cov i₁ ▸ Set.subset_biUnion_of_mem (u := fun S ↦ S) hS₁i)
        (hℱ_cov i₂ ▸ Set.subset_biUnion_of_mem (u := fun S ↦ S) hS₂i)
  · ext x
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_biUnion, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨S, ⟨i, hSi⟩, hxS⟩
      exact ⟨i, hℱ_cov i ▸ Set.mem_biUnion hSi hxS⟩
    · rintro ⟨i, hxi⟩
      obtain ⟨S, hSi, hxS⟩ := Set.mem_iUnion₂.mp ((hℱ_cov i).symm ▸ hxi)
      exact ⟨S, ⟨i, hSi⟩, hxS⟩

private lemma refine_cell_isCellFunOn_of_smoothSets_nat {D : OMinimalStructure} {r n : ℕ}
    (hSets : ∀ d ≤ n, SmoothSetsPropNat D r d)
    {τ : CellType n} {C U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hC : D.IsSmoothCell r τ C) (hCU : C ⊆ U) (hf : D.IsDefinableFun U f) :
    ∃ 𝒞 : Finset (Set (Fin n → ℝ)),
      (∀ B ∈ 𝒞, ∃ σ : CellType n, D.IsSmoothCell r σ B) ∧
      (𝒞 : Set (Set (Fin n → ℝ))).PairwiseDisjoint id ∧
      ⋃ B ∈ 𝒞, B = C ∧
      ∀ B ∈ 𝒞, ∀ σ : CellType n, D.IsSmoothCell r σ B → D.IsCellFunOn r σ B f := by
  classical
  have hmain : ∀ d : ℕ, d ≤ n → ∀ {τ : CellType n} {C : Set (Fin n → ℝ)},
      τ.dim = d → D.IsSmoothCell r τ C → C ⊆ U →
      ∃ 𝒞 : Finset (Set (Fin n → ℝ)),
        (∀ B ∈ 𝒞, ∃ σ : CellType n, D.IsSmoothCell r σ B) ∧
        (𝒞 : Set (Set (Fin n → ℝ))).PairwiseDisjoint id ∧
        ⋃ B ∈ 𝒞, B = C ∧
        ∀ B ∈ 𝒞, ∀ σ : CellType n, D.IsSmoothCell r σ B → D.IsCellFunOn r σ B f := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd τ C hdim hC hCU
      subst hdim
      let V : Set (Fin τ.dim → ℝ) := τ.openProj '' C
      obtain ⟨hVo, Ψ, hΨ_def, _, hΨ_in, hΨ_inv⟩ := hC.exists_param
      have hV_def : D.IsDefinable V := hΨ_def.1
      let g : (Fin τ.dim → ℝ) → ℝ := fun u ↦ f (Ψ u)
      have hg_def : D.IsDefinableFun V g := hf.comp_map hΨ_def fun u hu ↦ hCU (hΨ_in u hu).1
      obtain ⟨Ugood, _, hUgood_def, _, hg_cd, hE_int⟩ :=
        exists_open_dense_contDiffOn_nat hVo hg_def r
      let E : Set (Fin τ.dim → ℝ) := V \ Ugood
      obtain ⟨𝒟, h𝒟, hcompat⟩ := hSets τ.dim hd {V, E} fun S hS ↦ by
        rcases Finset.mem_insert.mp hS with rfl | hS'
        · exact hV_def
        · rw [Finset.mem_singleton.mp hS']; exact hV_def.sdiff hUgood_def
      let 𝒟V : Finset (Set (Fin τ.dim → ℝ)) := 𝒟.filter fun W ↦ W ⊆ V
      have h𝒟V_cov : ⋃ W ∈ 𝒟V, W = V := by
        ext u
        simp only [Set.mem_iUnion, exists_prop, 𝒟V, Finset.mem_filter]
        refine ⟨fun ⟨W, ⟨_, hWV⟩, huW⟩ ↦ hWV huW, fun huV ↦ ?_⟩
        obtain ⟨W, hW𝒟, huW⟩ := Set.mem_iUnion₂.mp (h𝒟.2.2 ▸ Set.mem_univ u)
        rcases hcompat W hW𝒟 V (Finset.mem_insert_self V {E}) with hWV | hdisj
        · exact ⟨W, ⟨hW𝒟, hWV⟩, huW⟩
        · exact False.elim (Set.disjoint_left.mp hdisj huW huV)
      have hpiece : ∀ W ∈ 𝒟V,
          ∃ 𝒞W : Finset (Set (Fin n → ℝ)),
            (∀ B ∈ 𝒞W, ∃ σ : CellType n, D.IsSmoothCell r σ B) ∧
            (𝒞W : Set (Set (Fin n → ℝ))).PairwiseDisjoint id ∧
            ⋃ B ∈ 𝒞W, B = Ψ '' W ∧
            ∀ B ∈ 𝒞W, ∀ σ : CellType n, D.IsSmoothCell r σ B → D.IsCellFunOn r σ B f := by
        intro W hW
        have hW𝒟 : W ∈ 𝒟 := (Finset.mem_filter.mp hW).1
        have hWV : W ⊆ V := (Finset.mem_filter.mp hW).2
        obtain ⟨σ, hWcell⟩ := h𝒟.1 W hW𝒟
        obtain ⟨τW, hCW_cell, hdimW⟩ := hC.image_param_cell hΨ_in hΨ_inv hWcell hWV
        have hCW_sub : Ψ '' W ⊆ U := by
          rintro _ ⟨u, huW, rfl⟩; exact hCU (hΨ_in u (hWV huW)).1
        rcases hcompat W hW𝒟 E (Finset.mem_insert_of_mem (Finset.mem_singleton_self E)) with
            hWE | hWdisj
        · have hlt : τW.dim < τ.dim := by
            rw [hdimW]
            refine lt_of_le_of_ne σ.dim_le fun heq ↦ ?_
            obtain ⟨u₀, hu₀⟩ := hWcell.nonempty
            have hint : u₀ ∈ interior E := (interior_maximal hWE (hWcell.isOpen_of_dim_eq heq)) hu₀
            rw [hE_int] at hint
            exact hint
          exact ih τW.dim hlt (hlt.le.trans hd) rfl hCW_cell hCW_sub
        · refine ⟨{Ψ '' W}, fun B hB ↦ ?_, by simp, by simp, fun B hB σ' hBcell ↦ ?_⟩
          · rw [Finset.mem_singleton.mp hB]; exact ⟨τW, hCW_cell⟩
          · rw [Finset.mem_singleton.mp hB] at hBcell ⊢
            have hσeq : σ' = τW := hBcell.eq_type hCW_cell
            subst hσeq
            obtain ⟨_, ΨW, _, hΨW_cd, hΨW_in, hΨW_inv⟩ := hCW_cell.exists_param
            refine ⟨hf.restrict hCW_cell.isDefinable hCW_sub,
              fun u ↦ g (τ.openProj (ΨW u)), ?_, ?_⟩
            · have hmaps1 : Set.MapsTo ΨW (σ'.openProj '' (Ψ '' W)) (Ψ '' W) :=
                fun u hu ↦ (hΨW_in u hu).1
              have hmaps2 : Set.MapsTo τ.openProj (Ψ '' W) Ugood := by
                rintro _ ⟨u, huW, rfl⟩
                rw [(hΨ_in u (hWV huW)).2]
                by_contra hng
                exact Set.disjoint_left.mp hWdisj huW ⟨hWV huW, hng⟩
              exact hg_cd.comp
                ((τ.contDiff_openProj.of_le le_top).contDiffOn.comp hΨW_cd hmaps1)
                (hmaps2.comp hmaps1)
            · intro x hx
              dsimp only
              rw [hΨW_inv x hx]
              obtain ⟨u, huW, rfl⟩ := hx
              simp [g, (hΨ_in u (hWV huW)).2]
      choose 𝒞W h𝒞W_cell h𝒞W_disj h𝒞W_cov h𝒞W_fun using fun W : 𝒟V ↦ hpiece W.1 W.2
      have hΨ_disj : ∀ W₁ W₂ : 𝒟V, W₁ ≠ W₂ → Disjoint (Ψ '' W₁.1) (Ψ '' W₂.1) := by
        intro W₁ W₂ hne
        refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
        obtain ⟨u₁, hu₁, rfl⟩ := hz1
        obtain ⟨u₂, hu₂, hEq⟩ := hz2
        have hu_eq : u₁ = u₂ := by
          have h1 := (hΨ_in u₁ ((Finset.mem_filter.mp W₁.2).2 hu₁)).2
          have h2 := (hΨ_in u₂ ((Finset.mem_filter.mp W₂.2).2 hu₂)).2
          rw [← h1, ← h2, hEq]
        subst hu_eq
        exact Set.disjoint_left.mp
          (h𝒟.2.1 (Finset.mem_filter.mp W₁.2).1 (Finset.mem_filter.mp W₂.2).1
            fun h ↦ hne (Subtype.ext h)) hu₁ hu₂
      obtain ⟨hdisj, hcov⟩ := biUnion_attach_pairwiseDisjoint_and_iUnion
        𝒟V (fun W ↦ Ψ '' W.1) 𝒞W hΨ_disj h𝒞W_disj h𝒞W_cov
      refine ⟨𝒟V.attach.biUnion 𝒞W, ?_, hdisj, ?_, ?_⟩
      · intro B hB; obtain ⟨W, _, hBW⟩ := Finset.mem_biUnion.mp hB; exact h𝒞W_cell W B hBW
      · rw [hcov]
        ext x
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨W, ⟨u, huW, rfl⟩⟩
          exact (hΨ_in u ((Finset.mem_filter.mp W.2).2 huW)).1
        · intro hxC
          have huV : τ.openProj x ∈ ⋃ W ∈ 𝒟V, W := h𝒟V_cov.symm ▸ ⟨x, hxC, rfl⟩
          obtain ⟨W, hW, huW⟩ := Set.mem_iUnion₂.mp huV
          exact ⟨⟨W, hW⟩, τ.openProj x, huW, hΨ_inv x hxC⟩
      · intro B hB σ' hBcell
        obtain ⟨W, _, hBW⟩ := Finset.mem_biUnion.mp hB
        exact h𝒞W_fun W B hBW σ' hBcell
  exact hmain τ.dim τ.dim_le rfl hC hCU

private lemma smoothCellFin_of_smoothSets_nat {D : OMinimalStructure} {r n : ℕ}
    (hSets : ∀ d ≤ n, SmoothSetsPropNat D r d)
    (𝒜 : Finset (Set (Fin n → ℝ))) (h𝒜 : ∀ A ∈ 𝒜, D.IsDefinable A)
    {m : ℕ} (U : Fin m → Set (Fin n → ℝ)) (ℱ : Fin m → (Fin n → ℝ) → ℝ)
    (hℱ : ∀ j : Fin m, D.IsDefinableFun (U j) (ℱ j)) :
    ∃ 𝒟 : Finset (Set (Fin n → ℝ)), D.IsSmoothCellPartition r 𝒟 ∧
      (∀ C ∈ 𝒟, ∀ A ∈ 𝒜, C ⊆ A ∨ Disjoint C A) ∧
      (∀ C ∈ 𝒟, ∀ j : Fin m, C ⊆ U j ∨ Disjoint C (U j)) ∧
      (∀ C ∈ 𝒟, ∀ τ : CellType n, D.IsSmoothCell r τ C →
        ∀ j : Fin m, C ⊆ U j → D.IsCellFunOn r τ C (ℱ j)) := by
  classical
  induction m generalizing 𝒜 with
  | zero =>
    obtain ⟨𝒟, h𝒟, hcompat⟩ := hSets n le_rfl 𝒜 h𝒜
    exact ⟨𝒟, h𝒟, hcompat, fun _ _ j ↦ Fin.elim0 j, fun _ _ _ _ j ↦ Fin.elim0 j⟩
  | succ m ih =>
    let 𝒜' : Finset (Set (Fin n → ℝ)) := insert (U (Fin.last m)) 𝒜
    have h𝒜' : ∀ A ∈ 𝒜', D.IsDefinable A := fun A hA ↦ by
      rcases Finset.mem_insert.mp hA with rfl | hA'
      · exact (hℱ (Fin.last m)).definable_domain
      · exact h𝒜 A hA'
    obtain ⟨𝒟₀, h𝒟₀, hcompat₀, hU₀, hfun₀⟩ :=
      ih 𝒜' h𝒜' (fun j ↦ U j.castSucc) (fun j ↦ ℱ j.castSucc) (fun j ↦ hℱ j.castSucc)
    have hrefine : ∀ C ∈ 𝒟₀,
        ∃ 𝒞 : Finset (Set (Fin n → ℝ)),
          (∀ B ∈ 𝒞, ∃ σ : CellType n, D.IsSmoothCell r σ B) ∧
          (𝒞 : Set (Set (Fin n → ℝ))).PairwiseDisjoint id ∧
          ⋃ B ∈ 𝒞, B = C ∧
          (∀ B ∈ 𝒞, ∀ σ : CellType n, D.IsSmoothCell r σ B →
            C ⊆ U (Fin.last m) → D.IsCellFunOn r σ B (ℱ (Fin.last m))) := by
      intro C hC
      by_cases hsub : C ⊆ U (Fin.last m)
      · obtain ⟨τ, hCcell⟩ := h𝒟₀.1 C hC
        obtain ⟨𝒞, h1, h2, h3, h4⟩ :=
          refine_cell_isCellFunOn_of_smoothSets_nat hSets hCcell hsub (hℱ (Fin.last m))
        exact ⟨𝒞, h1, h2, h3, fun B hB σ hBcell _ ↦ h4 B hB σ hBcell⟩
      · refine ⟨{C}, fun B hB ↦ ?_, by simp, by simp, fun _ _ _ _ h ↦ absurd h hsub⟩
        rw [Finset.mem_singleton.mp hB]; exact h𝒟₀.1 C hC
    choose 𝒞 h𝒞_cell h𝒞_disj h𝒞_cov h𝒞_fun using fun C : 𝒟₀ ↦ hrefine C.1 C.2
    obtain ⟨hdisj, hcov⟩ := biUnion_attach_pairwiseDisjoint_and_iUnion
      𝒟₀ (fun C ↦ C.1) 𝒞 (fun C₁ C₂ hne ↦ h𝒟₀.2.1 C₁.2 C₂.2 fun h ↦ hne (Subtype.ext h))
      h𝒞_disj h𝒞_cov
    let 𝒟 : Finset (Set (Fin n → ℝ)) := 𝒟₀.attach.biUnion 𝒞
    have hcov_univ : ⋃ B ∈ 𝒟, B = Set.univ := by
      rw [hcov]
      ext x
      have hx : x ∈ ⋃ C ∈ 𝒟₀, C := h𝒟₀.2.2 ▸ Set.mem_univ x
      simpa using hx
    have hsub_parent : ∀ {B : Set (Fin n → ℝ)} {C : 𝒟₀}, B ∈ 𝒞 C → B ⊆ C.1 := fun hBC ↦
      h𝒞_cov _ ▸ Set.subset_biUnion_of_mem (u := fun B ↦ B) hBC
    refine ⟨𝒟, ⟨?_, hdisj, hcov_univ⟩, ?_, ?_, ?_⟩
    · intro B hB; obtain ⟨C, _, hBC⟩ := Finset.mem_biUnion.mp hB; exact h𝒞_cell C B hBC
    · intro B hB A hA
      obtain ⟨C, _, hBC⟩ := Finset.mem_biUnion.mp hB
      rcases hcompat₀ C.1 C.2 A (Finset.mem_insert_of_mem hA) with hCA | hdisjA
      · exact Or.inl ((hsub_parent hBC).trans hCA)
      · exact Or.inr (hdisjA.mono_left (hsub_parent hBC))
    · intro B hB j
      obtain ⟨C, _, hBC⟩ := Finset.mem_biUnion.mp hB
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rcases hcompat₀ C.1 C.2 (U (Fin.last m)) (Finset.mem_insert_self _ _) with hCU | hdisjU
        · exact Or.inl ((hsub_parent hBC).trans hCU)
        · exact Or.inr (hdisjU.mono_left (hsub_parent hBC))
      · rcases hU₀ C.1 C.2 i with hCU | hdisjU
        · exact Or.inl ((hsub_parent hBC).trans hCU)
        · exact Or.inr (hdisjU.mono_left (hsub_parent hBC))
    · intro B hB σ hBcell j hBU
      obtain ⟨C, _, hBC⟩ := Finset.mem_biUnion.mp hB
      obtain ⟨x₀, hx₀⟩ := hBcell.nonempty
      refine Fin.lastCases (fun hBU' ↦ ?_) (fun i hBU' ↦ ?_) j hBU
      · have hCU : C.1 ⊆ U (Fin.last m) := by
          rcases hcompat₀ C.1 C.2 (U (Fin.last m)) (Finset.mem_insert_self _ _) with h | hd
          · exact h
          · exact False.elim (Set.disjoint_left.mp hd (hsub_parent hBC hx₀) (hBU' hx₀))
        exact h𝒞_fun C B hBC σ hBcell hCU
      · have hCU : C.1 ⊆ U i.castSucc := by
          rcases hU₀ C.1 C.2 i with h | hd
          · exact h
          · exact False.elim (Set.disjoint_left.mp hd (hsub_parent hBC hx₀) (hBU' hx₀))
        obtain ⟨τC, hCcell⟩ := h𝒟₀.1 C.1 C.2
        exact hBcell.isCellFunOn_subset (hsub_parent hBC) (hfun₀ C.1 C.2 τC hCcell i hCU)

private lemma init_image_eq_of_pred {n : ℕ} {B : Set (Fin n → ℝ)} {C : Set (Fin (n + 1) → ℝ)}
    (h1 : ∀ z ∈ C, Fin.init z ∈ B) (h2 : ∀ x ∈ B, ∃ y : ℝ, Fin.snoc x y ∈ C) :
    B = Fin.init '' C := by
  ext x
  exact ⟨fun hx ↦ let ⟨y, hy⟩ := h2 x hx; ⟨Fin.snoc x y, hy, by simp⟩,
    fun ⟨z, hz, h⟩ ↦ h ▸ h1 z hz⟩

private lemma smooth_boundary_data_of_cell0 {D : OMinimalStructure} {r n : ℕ}
    {σ : CellType (n + 1)} {C : Set (Fin (n + 1) → ℝ)} (hC : D.IsSmoothCell 0 σ C) :
    ∃ (B : Set (Fin n → ℝ)) (f₁ f₂ : (Fin n → ℝ) → ℝ),
      B = Fin.init '' C ∧ D.IsDefinableFun B f₁ ∧ D.IsDefinableFun B f₂ ∧
      ∀ {τ' : CellType n} {B' : Set (Fin n → ℝ)},
        D.IsSmoothCell r τ' B' → B' ⊆ B →
        D.IsCellFunOn r τ' B' f₁ → D.IsCellFunOn r τ' B' f₂ →
        ∃ σ' : CellType (n + 1), D.IsSmoothCell r σ' (C ∩ {z | Fin.init z ∈ B'}) := by
  cases hC with
  | @graph _ _ B f hB hf =>
    refine ⟨B, f, fun _ ↦ 0,
      init_image_eq_of_pred (fun _ hz ↦ hz.1) (fun x hx ↦ ⟨f x, by simp [hx]⟩),
      hf.1, IsDefinableFun.const hB.isDefinable 0, fun hB' hsub hf₁ _ ↦
        ⟨.graph _, (IsSmoothCell.graph hB' hf₁).of_eq (by
          ext z; simp only [mem_inter_iff, mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hsub h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩)⟩⟩
  | @bandOpen _ _ B hB =>
    refine ⟨B, fun _ ↦ 0, fun _ ↦ 0,
      init_image_eq_of_pred (fun _ hz ↦ hz) (fun x hx ↦ ⟨0, by simpa using hx⟩),
      IsDefinableFun.const hB.isDefinable 0, IsDefinableFun.const hB.isDefinable 0,
      fun hB' hsub _ _ ↦ ⟨.band _, (IsSmoothCell.bandOpen hB').of_eq (by
        ext z; simp only [mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h1 ↦ ⟨hsub h1, h1⟩, fun ⟨_, h1⟩ ↦ h1⟩)⟩⟩
  | @bandLower _ _ B f hB hf =>
    refine ⟨B, f, fun _ ↦ 0,
      init_image_eq_of_pred (fun _ hz ↦ hz.1) (fun x hx ↦ ⟨f x + 1, by simp [hx]⟩),
      hf.1, IsDefinableFun.const hB.isDefinable 0, fun hB' hsub hf₁ _ ↦
        ⟨.band _, (IsSmoothCell.bandLower hB' hf₁).of_eq (by
          ext z; simp only [mem_inter_iff, mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hsub h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩)⟩⟩
  | @bandUpper _ _ B g hB hg =>
    refine ⟨B, fun _ ↦ 0, g,
      init_image_eq_of_pred (fun _ hz ↦ hz.1) (fun x hx ↦ ⟨g x - 1, by simp [hx]⟩),
      IsDefinableFun.const hB.isDefinable 0, hg.1, fun hB' hsub _ hg₂ ↦
        ⟨.band _, (IsSmoothCell.bandUpper hB' hg₂).of_eq (by
          ext z; simp only [mem_inter_iff, mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hsub h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩)⟩⟩
  | @bandBounded _ _ B f g hB hf hg hlt =>
    refine ⟨B, f, g,
      init_image_eq_of_pred (fun _ hz ↦ hz.1) (fun x hx ↦ ⟨(f x + g x) / 2, by
        simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
        exact ⟨hx, by linarith [hlt x hx], by linarith [hlt x hx]⟩⟩),
      hf.1, hg.1, fun hB' hsub hf₁ hg₂ ↦
        ⟨.band _, (IsSmoothCell.bandBounded hB' hf₁ hg₂ fun x hx ↦ hlt x (hsub hx)).of_eq (by
          ext z; simp only [mem_inter_iff, mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨hsub h1, h2, h3⟩, h1⟩,
            fun ⟨⟨_, h2, h3⟩, h1⟩ ↦ ⟨h1, h2, h3⟩⟩)⟩⟩

private lemma smoothSets_all_nat (D : OMinimalStructure) (r n : ℕ) :
    SmoothSetsPropNat D r n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      intro 𝒜 _
      refine ⟨{Set.univ}, ⟨fun C hC ↦ ?_, by simp, by simp⟩, fun C hC A _ ↦ ?_⟩
      · rw [Finset.mem_singleton.mp hC]; exact ⟨.nil, IsSmoothCell.nil⟩
      · rw [Finset.mem_singleton.mp hC]
        by_cases hne : A.Nonempty
        · obtain ⟨x₀, hx₀⟩ := hne
          exact Or.inl fun x _ ↦ (Subsingleton.elim x x₀).symm ▸ hx₀
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          exact Or.inr (by simp [hne])
    | succ m =>
      intro 𝒜 h𝒜
      obtain ⟨𝒟₀, h𝒟₀, hcompat₀⟩ := exists_cellPartition_zero 𝒜 h𝒜
      choose BC f₁ f₂ hBC_eq hf₁ hf₂ hlift using fun C : 𝒟₀ ↦
        smooth_boundary_data_of_cell0 (r := r) (h𝒟₀.1 C.1 C.2).choose_spec
      let e : Fin 𝒟₀.card ≃ 𝒟₀ := (𝒟₀.equivFin).symm
      let Uall : Fin (𝒟₀.card + 𝒟₀.card) → Set (Fin m → ℝ) :=
        Fin.addCases (fun i ↦ BC (e i)) (fun i ↦ BC (e i))
      let ℱall : Fin (𝒟₀.card + 𝒟₀.card) → (Fin m → ℝ) → ℝ :=
        Fin.addCases (fun i ↦ f₁ (e i)) (fun i ↦ f₂ (e i))
      have hℱall : ∀ j : Fin (𝒟₀.card + 𝒟₀.card), D.IsDefinableFun (Uall j) (ℱall j) := fun j ↦
        Fin.addCases
          (fun i ↦ by simp only [Uall, ℱall, Fin.addCases_left]; exact hf₁ (e i))
          (fun i ↦ by simp only [Uall, ℱall, Fin.addCases_right]; exact hf₂ (e i)) j
      obtain ⟨ℬ, hℬ, _, hℬU, hℬfun⟩ :=
        smoothCellFin_of_smoothSets_nat (fun d hd ↦ ih d (Nat.lt_succ_of_le hd))
          ∅ (fun _ h ↦ False.elim (Finset.notMem_empty _ h)) Uall ℱall hℱall
      let piece : Set (Fin (m + 1) → ℝ) → Set (Fin m → ℝ) → Set (Fin (m + 1) → ℝ) :=
        fun C B' ↦ C ∩ {z | Fin.init z ∈ B'}
      let pairs : Finset (Set (Fin (m + 1) → ℝ) × Set (Fin m → ℝ)) :=
        (𝒟₀ ×ˢ ℬ).filter fun p ↦ p.2 ⊆ Fin.init '' p.1
      let 𝒟 : Finset (Set (Fin (m + 1) → ℝ)) := pairs.image fun p ↦ piece p.1 p.2
      refine ⟨𝒟, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro P hP
        obtain ⟨⟨C, B'⟩, hp, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨hCB', _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hC, hB'⟩ := Finset.mem_product.mp hCB'
        obtain ⟨τ', hB'cell⟩ := hℬ.1 B' hB'
        let i : Fin 𝒟₀.card := e.symm ⟨C, hC⟩
        have hei : e i = ⟨C, hC⟩ := e.apply_symm_apply ⟨C, hC⟩
        have hsubBC : B' ⊆ BC ⟨C, hC⟩ := by
          rw [hBC_eq ⟨C, hC⟩]; exact (Finset.mem_filter.mp hp).2
        have hsub1 : B' ⊆ Uall (Fin.castAdd 𝒟₀.card i) := by
          simp only [Uall, Fin.addCases_left, hei]; exact hsubBC
        have hsub2 : B' ⊆ Uall (Fin.natAdd 𝒟₀.card i) := by
          simp only [Uall, Fin.addCases_right, hei]; exact hsubBC
        have hcf1 : D.IsCellFunOn r τ' B' (f₁ ⟨C, hC⟩) := by
          simpa only [ℱall, Fin.addCases_left, hei] using
            hℬfun B' hB' τ' hB'cell (Fin.castAdd 𝒟₀.card i) hsub1
        have hcf2 : D.IsCellFunOn r τ' B' (f₂ ⟨C, hC⟩) := by
          simpa only [ℱall, Fin.addCases_right, hei] using
            hℬfun B' hB' τ' hB'cell (Fin.natAdd 𝒟₀.card i) hsub2
        exact hlift ⟨C, hC⟩ hB'cell hsubBC hcf1 hcf2
      · intro P₁ hP₁ P₂ hP₂ hne
        obtain ⟨⟨C₁, B₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp hP₁
        obtain ⟨⟨C₂, B₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp hP₂
        obtain ⟨hC₁, hB₁⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
        obtain ⟨hC₂, hB₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
        refine Set.disjoint_left.mpr fun z ⟨hzC₁, hzB₁⟩ ⟨hzC₂, hzB₂⟩ ↦ ?_
        have hCeq : C₁ = C₂ := by
          by_contra hCne; exact Set.disjoint_left.mp (h𝒟₀.2.1 hC₁ hC₂ hCne) hzC₁ hzC₂
        have hBeq : B₁ = B₂ := by
          by_contra hBne; exact Set.disjoint_left.mp (hℬ.2.1 hB₁ hB₂ hBne) hzB₁ hzB₂
        exact hne (by rw [hCeq, hBeq])
      · ext z
        simp only [𝒟, pairs, piece, Set.mem_iUnion, exists_prop, Finset.mem_image,
          Finset.mem_filter, Finset.mem_product, mem_univ, iff_true]
        obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp (h𝒟₀.2.2 ▸ Set.mem_univ z)
        obtain ⟨B', hB', hzB'⟩ := Set.mem_iUnion₂.mp (hℬ.2.2 ▸ Set.mem_univ (Fin.init z))
        let i : Fin 𝒟₀.card := e.symm ⟨C, hC⟩
        have hei : e i = ⟨C, hC⟩ := e.apply_symm_apply ⟨C, hC⟩
        have hsub_img : B' ⊆ Fin.init '' C := by
          rcases hℬU B' hB' (Fin.castAdd 𝒟₀.card i) with hsub | hdisj
          · have hsub' : B' ⊆ BC ⟨C, hC⟩ := by
              simpa [Uall, Fin.addCases_left, hei] using hsub
            rwa [hBC_eq ⟨C, hC⟩] at hsub'
          · exfalso
            have hmem : Fin.init z ∈ Uall (Fin.castAdd 𝒟₀.card i) := by
              simp only [Uall, Fin.addCases_left, hei, hBC_eq ⟨C, hC⟩]
              exact ⟨z, hzC, rfl⟩
            exact Set.disjoint_left.mp hdisj hzB' hmem
        exact ⟨piece C B', ⟨(C, B'), ⟨⟨hC, hB'⟩, hsub_img⟩, rfl⟩, hzC, hzB'⟩
      · intro P hP A hA
        obtain ⟨⟨C, B'⟩, hp, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨hC, _⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        rcases hcompat₀ C hC A hA with hCA | hdisj
        · exact Or.inl (Set.inter_subset_left.trans hCA)
        · exact Or.inr (hdisj.mono_left Set.inter_subset_left)

/-- **Arbitrary-Order `C^r` Cell Decomposition Theorem (Sets and Finite Family of Functions)**:
for any `r : ℕ`, any finite definable family `𝒜`, and finitely many definable functions `ℱ j` on
`U j` in `Fin n → ℝ`, there exists a `C^r` cell partition `𝒟` of `Fin n → ℝ` compatible with
every `A ∈ 𝒜` and `U j` such that `ℱ j` is a `C^r` cell function on every cell `C ∈ 𝒟`
contained in `U j`. -/
theorem exists_cellPartition_smooth_fin_nat {D : OMinimalStructure} {n m : ℕ} (r : ℕ)
    (𝒜 : Finset (Set (Fin n → ℝ))) (h𝒜 : ∀ A ∈ 𝒜, D.IsDefinable A)
    (U : Fin m → Set (Fin n → ℝ)) (ℱ : Fin m → (Fin n → ℝ) → ℝ)
    (hℱ : ∀ j : Fin m, D.IsDefinableFun (U j) (ℱ j)) :
    ∃ 𝒟 : Finset (Set (Fin n → ℝ)), D.IsSmoothCellPartition r 𝒟 ∧
      (∀ C ∈ 𝒟, ∀ A ∈ 𝒜, C ⊆ A ∨ Disjoint C A) ∧
      (∀ C ∈ 𝒟, ∀ j : Fin m, C ⊆ U j ∨ Disjoint C (U j)) ∧
      (∀ C ∈ 𝒟, ∀ τ : CellType n, D.IsSmoothCell r τ C →
        ∀ j : Fin m, C ⊆ U j → D.IsCellFunOn r τ C (ℱ j)) :=
  smoothCellFin_of_smoothSets_nat (fun d _ ↦ smoothSets_all_nat D r d) 𝒜 h𝒜 U ℱ hℱ

/-- **Arbitrary-Order `C^r` Cell Decomposition Theorem (Sets Only)** for any `r : ℕ`. -/
theorem exists_cellPartition_smooth_nat {D : OMinimalStructure} {n : ℕ} (r : ℕ)
    (𝒜 : Finset (Set (Fin n → ℝ))) (h𝒜 : ∀ A ∈ 𝒜, D.IsDefinable A) :
    ∃ 𝒟 : Finset (Set (Fin n → ℝ)), D.IsSmoothCellPartition r 𝒟 ∧
      ∀ C ∈ 𝒟, ∀ A ∈ 𝒜, C ⊆ A ∨ Disjoint C A :=
  smoothSets_all_nat D r n 𝒜 h𝒜

/-! ### Piecewise `C^r` Open Cell Decomposition and Closure Formulas -/

/-- Every full-dimensional `C^r` cell `M` of type `CellType.allBand d` in `Fin d → ℝ` is open. -/
theorem IsSmoothCell.isOpen_allBand {D : OMinimalStructure} {r d : ℕ} {M : Set (Fin d → ℝ)}
    (hM : D.IsSmoothCell r (CellType.allBand d) M) : IsOpen M :=
  hM.isOpen_of_dim_eq (CellType.dim_allBand d)

private lemma closure_biUnion_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (F : ι → Set α) :
    closure (⋃ i ∈ s, F i) = ⋃ i ∈ s, closure (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
    rw [closure_union, ih]

/-- **Piecewise `C^r` Open Cell Decomposition**: every `D`-definable function `f` on
`A ⊆ Fin d → ℝ` admits a finite pairwise-disjoint collection `𝒲` of full-dimensional `C^r` open
cells `M ⊆ A` on which `f` is `C^r`, such that `A \ ⋃ M ∈ 𝒲, M` has empty interior and
`(⋃ M ∈ 𝒲, closure M) = closure (interior A)`. -/
theorem exists_open_cells_contDiffOn {D : OMinimalStructure} {d : ℕ} (r : ℕ)
    {A : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ} (hf : D.IsDefinableFun A f) :
    ∃ 𝒲 : Finset (Set (Fin d → ℝ)),
      (∀ M ∈ 𝒲, D.IsSmoothCell r (CellType.allBand d) M) ∧
      (∀ M ∈ 𝒲, M ⊆ A) ∧
      (𝒲 : Set (Set (Fin d → ℝ))).PairwiseDisjoint id ∧
      (∀ M ∈ 𝒲, ContDiffOn ℝ (r : WithTop ℕ∞) f M) ∧
      interior (A \ ⋃ M ∈ 𝒲, M) = ∅ ∧
      (⋃ M ∈ 𝒲, closure M) = closure (interior A) := by
  classical
  obtain ⟨𝒟, h𝒟, hcompatA, _, hfun⟩ := exists_cellPartition_smooth_fin_nat (D := D) r {A}
    (fun S hS ↦ (Finset.mem_singleton.mp hS) ▸ hf.definable_domain)
    (fun _ : Fin 1 ↦ A) (fun _ ↦ f) (fun _ ↦ hf)
  let 𝒲 : Finset (Set (Fin d → ℝ)) :=
    𝒟.filter fun C ↦ C ⊆ A ∧ D.IsSmoothCell r (CellType.allBand d) C
  have h𝒲_cell : ∀ M ∈ 𝒲, D.IsSmoothCell r (CellType.allBand d) M := fun M hM ↦
    (Finset.mem_filter.mp hM).2.2
  have h𝒲_sub : ∀ M ∈ 𝒲, M ⊆ A := fun M hM ↦ (Finset.mem_filter.mp hM).2.1
  have h𝒲_disj : (𝒲 : Set (Set (Fin d → ℝ))).PairwiseDisjoint id :=
    h𝒟.2.1.subset (Finset.filter_subset _ _)
  have h𝒲_cd : ∀ M ∈ 𝒲, ContDiffOn ℝ (r : WithTop ℕ∞) f M := fun M hM ↦ by
    have hM𝒟 : M ∈ 𝒟 := (Finset.mem_filter.mp hM).1
    exact (hfun M hM𝒟 (CellType.allBand d) (h𝒲_cell M hM) 0 (h𝒲_sub M hM)).contDiffOn
  have h𝒲_int : interior (A \ ⋃ M ∈ 𝒲, M) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    let 𝒮 : Finset (Set (Fin d → ℝ)) := 𝒟.filter fun C ↦ C ⊆ A ∧ C ∉ 𝒲
    have hnd : ∀ C ∈ 𝒮, interior (closure C) = ∅ := by
      intro C hC
      obtain ⟨hC𝒟, hCA, hCnW⟩ := Finset.mem_filter.mp hC
      obtain ⟨τ, hτ⟩ := h𝒟.1 C hC𝒟
      have hne : τ.dim ≠ d := by
        intro hdim
        have hτeq : τ = CellType.allBand d := CellType.eq_allBand_of_dim_eq τ hdim
        exact hCnW (Finset.mem_filter.mpr ⟨hC𝒟, hCA, hτeq ▸ hτ⟩)
      exact hτ.interior_closure_eq_empty_of_dim_lt (lt_of_le_of_ne τ.dim_le hne)
    obtain ⟨y, hyU, hynot⟩ :=
      IsSmoothCell.exists_mem_sdiff_biUnion_of_interior_closure_empty isOpen_interior ⟨x, hx⟩ 𝒮 hnd
    have hyA : y ∈ A := (interior_subset hyU).1
    have hyNW : y ∉ ⋃ M ∈ 𝒲, M := (interior_subset hyU).2
    have hy_u : y ∈ ⋃ C ∈ 𝒟, C := h𝒟.2.2 ▸ Set.mem_univ y
    obtain ⟨C, hC𝒟, hyC⟩ := Set.mem_iUnion₂.mp hy_u
    have hCA : C ⊆ A := by
      rcases hcompatA C hC𝒟 A (Finset.mem_singleton_self A) with h | hd
      · exact h
      · exact False.elim (Set.disjoint_left.mp hd hyC hyA)
    have hCnW : C ∉ 𝒲 := fun hCW ↦ hyNW (Set.mem_biUnion hCW hyC)
    exact hynot C (Finset.mem_filter.mpr ⟨hC𝒟, hCA, hCnW⟩) hyC
  have h𝒲_cl : (⋃ M ∈ 𝒲, closure M) = closure (interior A) := by
    refine Subset.antisymm ?_ ?_
    · refine Set.iUnion₂_subset fun M hM ↦ closure_mono ?_
      exact interior_maximal (h𝒲_sub M hM) (h𝒲_cell M hM).isOpen_allBand
    · rw [← closure_biUnion_finset]
      refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
      rw [mem_closure_iff]
      intro O hOo hxO
      by_contra hdisj
      have hsub : O ∩ interior A ⊆ A \ ⋃ M ∈ 𝒲, M := fun y ⟨hyO, hyint⟩ ↦
        ⟨interior_subset hyint, fun hyW ↦ hdisj ⟨y, hyO, hyW⟩⟩
      have hx' : x ∈ interior (A \ ⋃ M ∈ 𝒲, M) :=
        interior_maximal hsub (hOo.inter isOpen_interior) ⟨hxO, hx⟩
      rw [h𝒲_int] at hx'
      exact hx'
  exact ⟨𝒲, h𝒲_cell, h𝒲_sub, h𝒲_disj, h𝒲_cd, h𝒲_int, h𝒲_cl⟩

/-- **Regular-Closed Piecewise `C^r` Open Cell Decomposition**: if `A ⊆ Fin d → ℝ` is regular
closed (`closure (interior A) = A`), then the closures of the `C^r` open cells `M ∈ 𝒲` cover
`A` exactly: `(⋃ M ∈ 𝒲, closure M) = A`. -/
theorem exists_open_cells_contDiffOn_of_closure_interior_eq {D : OMinimalStructure} {d : ℕ}
    (r : ℕ) {A : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ} (hf : D.IsDefinableFun A f)
    (hreg : closure (interior A) = A) :
    ∃ 𝒲 : Finset (Set (Fin d → ℝ)),
      (∀ M ∈ 𝒲, D.IsSmoothCell r (CellType.allBand d) M) ∧
      (∀ M ∈ 𝒲, M ⊆ A) ∧
      (𝒲 : Set (Set (Fin d → ℝ))).PairwiseDisjoint id ∧
      (∀ M ∈ 𝒲, ContDiffOn ℝ (r : WithTop ℕ∞) f M) ∧
      interior (A \ ⋃ M ∈ 𝒲, M) = ∅ ∧
      (⋃ M ∈ 𝒲, closure M) = A := by
  obtain ⟨𝒲, h1, h2, h3, h4, h5, h6⟩ := exists_open_cells_contDiffOn r hf
  exact ⟨𝒲, h1, h2, h3, h4, h5, h6.trans hreg⟩

/-- The topological interior of a compact coordinate box `∏ i, [a i, b i]` in `Fin d → ℝ` is
the open coordinate box `∏ i, (a i, b i)`. -/
theorem interior_pi_Icc {d : ℕ} (a b : Fin d → ℝ) :
    interior (Set.pi Set.univ fun i : Fin d ↦ Set.Icc (a i) (b i)) =
      Set.pi Set.univ fun i : Fin d ↦ Set.Ioo (a i) (b i) := by
  rw [interior_pi_set Set.finite_univ]
  simp [interior_Icc]

/-- Every full-dimensional compact coordinate box `∏ i, [a i, b i]` (`a i < b i` for all `i`) is
regular closed: `closure (interior (∏ i, [a i, b i])) = ∏ i, [a i, b i]`. -/
theorem closure_interior_pi_Icc {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i : Fin d, a i < b i) :
    closure (interior (Set.pi Set.univ fun i : Fin d ↦ Set.Icc (a i) (b i))) =
      Set.pi Set.univ fun i : Fin d ↦ Set.Icc (a i) (b i) := by
  rw [interior_pi_Icc, closure_pi_set]
  exact Set.pi_congr rfl fun i _ ↦ closure_Ioo (hab i).ne

/-- **Compact-Box Piecewise `C^r` Open Cell Decomposition**: any `D`-definable function `f` on a
nondegenerate compact coordinate box `B = ∏ i, [a i, b i]` (`∀ i, a i < b i`) is `C^r` on a
finite pairwise-disjoint family `𝒲` of `C^r` open cells `M ⊆ B` whose closures cover `B`. -/
theorem exists_open_cells_contDiffOn_pi_Icc {D : OMinimalStructure} {d : ℕ} (r : ℕ)
    {a b : Fin d → ℝ} (hab : ∀ i : Fin d, a i < b i) {f : (Fin d → ℝ) → ℝ}
    (hf : D.IsDefinableFun (Set.pi Set.univ fun i : Fin d ↦ Set.Icc (a i) (b i)) f) :
    ∃ 𝒲 : Finset (Set (Fin d → ℝ)),
      (∀ M ∈ 𝒲, D.IsSmoothCell r (CellType.allBand d) M) ∧
      (∀ M ∈ 𝒲, M ⊆ Set.pi Set.univ fun i : Fin d ↦ Set.Icc (a i) (b i)) ∧
      (𝒲 : Set (Set (Fin d → ℝ))).PairwiseDisjoint id ∧
      (∀ M ∈ 𝒲, ContDiffOn ℝ (r : WithTop ℕ∞) f M) ∧
      interior ((Set.pi Set.univ fun i : Fin d ↦ Set.Icc (a i) (b i)) \ ⋃ M ∈ 𝒲, M) = ∅ ∧
      (⋃ M ∈ 𝒲, closure M) = Set.pi Set.univ fun i : Fin d ↦ Set.Icc (a i) (b i) :=
  exists_open_cells_contDiffOn_of_closure_interior_eq r hf (closure_interior_pi_Icc hab)

/-! ### Positive and Sharpness Witnesses -/

/-- The coordinate absolute value `x ↦ |x 0|` is definable on `[-1, 1] ⊆ Fin 1 → ℝ` in the
semialgebraic o-minimal structure `Real.semialgebraicOMinimalStructure`. -/
theorem isDefinableFun_abs_Icc :
    semialgebraicOMinimalStructure.IsDefinableFun
      (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) (fun x : Fin 1 → ℝ ↦ |x 0|) :=
  (IsDefinableFun.proj
    (isDefinable_pi_Icc semialgebraicOMinimalStructure (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) 0).abs

/-- `x ↦ |x 0|` is not `C^1` on the interior `(-1, 1)` of `[-1, 1]`, demonstrating that
piecewise decomposition into multiple open cells is genuinely necessary in
`exists_open_cells_contDiffOn_abs_Icc`. -/
theorem not_contDiffOn_one_abs_interior_Icc :
    ¬ ContDiffOn ℝ 1 (fun x : Fin 1 → ℝ ↦ |x 0|)
      (interior (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1)) := by
  intro hcd
  have hmem : (0 : Fin 1 → ℝ) ∈
      interior (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) := by
    rw [interior_pi_Icc]
    intro i _
    simp only [Set.mem_Ioo, Pi.zero_apply]
    norm_num
  have hpd := hasDerivAt_partialDeriv_of_contDiffOn_one isOpen_interior hcd 0 hmem 0
  have heq : (fun t : ℝ ↦ |Function.update (0 : Fin 1 → ℝ) 0 t 0|) = fun t : ℝ ↦ |t| := by
    ext t; simp
  rw [heq, Pi.zero_apply] at hpd
  have hpos : HasDerivWithinAt (fun t : ℝ ↦ |t|) 1 (Set.Ici 0) 0 := by
    refine (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).congr (fun t ht ↦ ?_) (by simp)
    exact abs_of_nonneg ht
  have hneg : HasDerivWithinAt (fun t : ℝ ↦ |t|) (-1) (Set.Iic 0) 0 := by
    refine (hasDerivWithinAt_neg (0 : ℝ) (Set.Iic 0)).congr (fun t ht ↦ ?_) (by simp)
    exact abs_of_nonpos ht
  have h1 : OMinimalStructure.partialDeriv 0 (fun x : Fin 1 → ℝ ↦ |x 0|) 0 = 1 :=
    ((hpd.hasDerivWithinAt (s := Set.Ici 0)).derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hpos.derivWithin (uniqueDiffWithinAt_Ici 0))
  have h2 : OMinimalStructure.partialDeriv 0 (fun x : Fin 1 → ℝ ↦ |x 0|) 0 = -1 :=
    ((hpd.hasDerivWithinAt (s := Set.Iic 0)).derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (hneg.derivWithin (uniqueDiffWithinAt_Iic 0))
  linarith

/-- **Semialgebraic positive witness**: for every `r : ℕ`, `x ↦ |x 0|` on `[-1, 1]` decomposes
into finitely many pairwise-disjoint `C^r` open cells on which `|x 0|` is `C^r` and whose
closures cover `[-1, 1]` exactly. -/
theorem exists_open_cells_contDiffOn_abs_Icc (r : ℕ) :
    ∃ 𝒲 : Finset (Set (Fin 1 → ℝ)),
      (∀ M ∈ 𝒲, semialgebraicOMinimalStructure.IsSmoothCell r (CellType.allBand 1) M) ∧
      (∀ M ∈ 𝒲, M ⊆ Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) ∧
      (𝒲 : Set (Set (Fin 1 → ℝ))).PairwiseDisjoint id ∧
      (∀ M ∈ 𝒲, ContDiffOn ℝ (r : WithTop ℕ∞) (fun x : Fin 1 → ℝ ↦ |x 0|) M) ∧
      interior ((Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) \ ⋃ M ∈ 𝒲, M) = ∅ ∧
      (⋃ M ∈ 𝒲, closure M) = Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1 :=
  exists_open_cells_contDiffOn_pi_Icc r (fun _ ↦ by norm_num : ∀ _ : Fin 1, (-1 : ℝ) < 1)
    isDefinableFun_abs_Icc

/-- Open coordinate intervals `{x : Fin 1 → ℝ | x 0 ∈ Set.Ioo a b}` are definable in every
o-minimal structure `D` on `ℝ`. -/
theorem isDefinable_Ioo_fin_one (D : OMinimalStructure) (a b : ℝ) :
    D.IsDefinable {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo a b} :=
  ((IsDefinable.const_lt_coord D a 0).inter (IsDefinable.coord_lt_const D 0 b)).of_eq
    (by ext x; rfl)

/-- **Sharpness of `closure (interior A) = A` (open non-closed domain)**: although the bounded
open interval `A = {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo (-1) 1}` is nonempty, open, and definable in
every o-minimal structure on `ℝ`, `closure (interior A) ≠ A`, and there exists NO finite family
`𝒲` of subsets of `Fin 1 → ℝ` satisfying `(⋃ M ∈ 𝒲, closure M) = A`. -/
theorem not_exists_finset_biUnion_closure_eq_Ioo :
    closure (interior {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo (-1 : ℝ) 1}) ≠
        {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo (-1 : ℝ) 1} ∧
      ¬ ∃ 𝒲 : Finset (Set (Fin 1 → ℝ)),
        (⋃ M ∈ 𝒲, closure M) = {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo (-1 : ℝ) 1} := by
  let A : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Ioo (-1 : ℝ) 1}
  have hnot_closed : ¬ IsClosed A := by
    intro hcl
    have hmem_cl : (![1] : Fin 1 → ℝ) ∈ closure A := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min ε 1 / 2
      have hδ_pos : 0 < δ := by positivity
      have hδ_lt_eps : δ < ε := by
        dsimp only [δ]; linarith [min_le_left ε 1]
      have hδ_lt_one : δ < 1 := by
        dsimp only [δ]; linarith [min_le_right ε 1]
      refine ⟨![1 - δ], ⟨by dsimp [A]; linarith, by dsimp [A]; linarith⟩, ?_⟩
      rw [dist_pi_lt_iff hε]
      intro i
      fin_cases i
      simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt_eps
    have h1 : (![1] : Fin 1 → ℝ) ∈ A := hcl.closure_eq ▸ hmem_cl
    simp only [A, mem_ofPred_eq, Matrix.cons_val_zero, Set.mem_Ioo] at h1
    linarith [h1.2]
  refine ⟨fun heq ↦ hnot_closed ?_, ?_⟩
  · dsimp only [A]
    rw [← heq]
    exact isClosed_closure
  · rintro ⟨𝒲, h𝒲⟩
    apply hnot_closed
    dsimp only [A]
    rw [← h𝒲, ← closure_biUnion_finset]
    exact isClosed_closure

/-- The compact set `A = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1) 1 ∪ {2}}` is definable in every
o-minimal structure `D` on `ℝ`, compact, and has nonempty interior, yet satisfies
`closure (interior A) ≠ A`. -/
theorem isDefinable_and_isCompact_Icc_union_singleton (D : OMinimalStructure) :
    D.IsDefinable {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∪ {2}} ∧
      IsCompact {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∪ {2}} ∧
      ((0 : Fin 1 → ℝ) ∈ interior {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∪ {2}}) := by
  let A : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∪ {2}}
  have hdef : D.IsDefinable A := by
    have h1 : D.IsDefinable {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1} :=
      ((IsDefinable.const_le_coord D (-1) 0).inter (IsDefinable.coord_le_const D 0 1)).of_eq
        (by ext x; rfl)
    have h2 : D.IsDefinable {x : Fin 1 → ℝ | x 0 = 2} := IsDefinable.coord_eq_const D 0 2
    exact (h1.union h2).of_eq (by ext x; rfl)
  have hcomp : IsCompact A := by
    have himg : A = (fun t : ℝ ↦ (![t] : Fin 1 → ℝ)) '' (Set.Icc (-1 : ℝ) 1 ∪ {2}) := by
      ext x
      refine ⟨fun hx ↦ ⟨x 0, hx, by ext i; fin_cases i; rfl⟩, ?_⟩
      rintro ⟨t, ht, rfl⟩
      exact ht
    rw [himg]
    exact (isCompact_Icc.union isCompact_singleton).image
      (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)
  have hint : (0 : Fin 1 → ℝ) ∈ interior A := by
    have hsub : {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo (-1 : ℝ) 1} ⊆ A := fun x hx ↦
      Or.inl (Set.Ioo_subset_Icc_self hx)
    have hopen : IsOpen {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo (-1 : ℝ) 1} :=
      isOpen_Ioo.preimage (continuous_apply 0)
    exact interior_maximal hsub hopen ⟨by norm_num, by norm_num⟩
  exact ⟨hdef, hcomp, hint⟩

/-- **Sharpness of `closure (interior A) = A` (compact domain with isolated point)**: for the
compact full-dimensional definable set `A = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1) 1 ∪ {2}}`,
`closure (interior A) ≠ A`, and there exists NO finite family `𝒲` of open subsets `M ⊆ A`
(in particular no family of full-dimensional open cells) satisfying `(⋃ M ∈ 𝒲, closure M) = A`. -/
theorem not_exists_open_finset_biUnion_closure_eq_Icc_union_singleton :
    closure (interior {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∪ {2}}) ≠
        {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∪ {2}} ∧
      ¬ ∃ 𝒲 : Finset (Set (Fin 1 → ℝ)),
        (∀ M ∈ 𝒲, IsOpen M) ∧
        (∀ M ∈ 𝒲, M ⊆ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∪ {2}}) ∧
        (⋃ M ∈ 𝒲, closure M) = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∪ {2}} := by
  let A : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∪ {2}}
  have hnot_mem_cl :
      ∀ {M : Set (Fin 1 → ℝ)}, IsOpen M → M ⊆ A → (![2] : Fin 1 → ℝ) ∉ closure M := by
    intro M hMo hMA hcl
    let U : Set (Fin 1 → ℝ) := {x | (3 / 2 : ℝ) < x 0}
    have hUo : IsOpen U := isOpen_Ioi.preimage (continuous_apply 0)
    have h2U : (![2] : Fin 1 → ℝ) ∈ U := by simp [U]; norm_num
    obtain ⟨y, hyU, hyM⟩ := mem_closure_iff.mp hcl U hUo h2U
    have hy2 : y = ![2] := by
      have hyA : y 0 ∈ Set.Icc (-1 : ℝ) 1 ∪ {2} := hMA hyM
      have hy32 : (3 / 2 : ℝ) < y 0 := hyU
      rcases hyA with hIcc | hsing
      · exfalso; linarith [hIcc.2]
      · rw [Set.mem_singleton_iff] at hsing
        ext i; fin_cases i; exact hsing
    have h2M : (![2] : Fin 1 → ℝ) ∈ M := hy2 ▸ hyM
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hMo ![2] h2M
    have hpt : (![2 + r / 2] : Fin 1 → ℝ) ∈ Metric.ball (![2] : Fin 1 → ℝ) r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro i; fin_cases i
      change dist (2 + r / 2 : ℝ) 2 < r
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hptA : (![2 + r / 2] : Fin 1 → ℝ) ∈ A := hMA (hball hpt)
    simp only [A, mem_ofPred_eq, Set.mem_union, Set.mem_Icc, Set.mem_singleton_iff,
      Matrix.cons_val_zero] at hptA
    rcases hptA with ⟨_, hle⟩ | heq
    · linarith
    · linarith
  have h2A : (![2] : Fin 1 → ℝ) ∈ A := Or.inr rfl
  refine ⟨fun heq ↦ hnot_mem_cl isOpen_interior interior_subset (heq ▸ h2A), ?_⟩
  rintro ⟨𝒲, h𝒲o, h𝒲sub, h𝒲cl⟩
  have h2U : (![2] : Fin 1 → ℝ) ∈ ⋃ M ∈ 𝒲, closure M := h𝒲cl ▸ h2A
  obtain ⟨M, hM, h2M⟩ := Set.mem_iUnion₂.mp h2U
  exact hnot_mem_cl (h𝒲o M hM) (h𝒲sub M hM) h2M

end OMinimalStructure

end Real
