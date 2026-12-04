/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.Quasianalytic.Parametrization
public import PaperLib.Analysis.AnalyticOMinimality.Quasianalytic.FiberCutting

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rolin–Speissegger–Wilkie Complement Closure

Proves that existentially definable sets in `Real.restrictedQuasianalyticFamily C` are closed
under complement in every dimension `n : ℕ`, for every generalized quasianalytic class `C` closed
under monomial division at the origin (`Real.HasMonomialDivisionAtOrigin C`):

1. **Finite-sheeted proper local homeomorphism covering (`exists_const_fiber_card_on_connected`)**:
   if `f : unitCube k → ℝ^k` is smooth on an open neighborhood of `Real.unitCube k`, has nowhere
   vanishing Jacobian determinant on an open subset `U ⊆ openUnitCube k`, and satisfies
   `f⁻¹({u}) ∩ unitCube k ⊆ U` for every `u` in a preconnected set `P ⊆ ℝ^k`, then the fiber
   `{x ∈ U | f x = u}` is finite of constant cardinality `m` for all `u ∈ P`.
2. **Existential definability closure helpers**: coordinate preimages, finite intersections and
   unions, preimages/images under quasianalytic maps on open cubes, and the fixed-sheet fiber
   avoidance formula.
3. **Unified `(n, k)` induction (`isExistentialDefinableIn_compl_restrictedQuasianalytic`)**:
   proves complement closure of `IsExistentialDefinableIn (restrictedQuasianalyticFamily C)` for
   all `n : ℕ` by outer strong induction on ambient dimension `n` and inner strong induction on
   parametrization dimension `k`, using `exists_fullRank_or_dim_drop`, facet + zero-locus
   parametrization of the bad projection locus `B`, and the covering lemma over
   `openHalfCube k \ B`.

## Main declarations

* `Real.exists_const_fiber_card_on_connected`: constant finite fiber cardinality for proper local
  diffeomorphisms on connected subsets.
* `Real.IsQuasianalyticClass.compl_closed_restrictedQuasianalytic`: complement closure of
  `FirstOrder.Language.IsExistentialDefinableIn (Real.restrictedQuasianalyticFamily C)`.
* `Real.IsQuasianalyticClass.hasExistentialDefinableElimination_restrictedQuasianalytic`:
  `FirstOrder.Language.HasExistentialDefinableElimination (Real.restrictedQuasianalyticFamily C)`.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language

/-! ### 1. Finite-sheeted proper local homeomorphism covering lemma -/

private lemma exists_local_open_inj_of_det_ne_zero {k : ℕ} {f : (Fin k → ℝ) → (Fin k → ℝ)}
    {W U : Set (Fin k → ℝ)} (hW_open : IsOpen W) (hU_open : IsOpen U) (hUW : U ⊆ W)
    (hf_cd : ContDiffOn ℝ ⊤ f W) {x : Fin k → ℝ} (hx : x ∈ U)
    (hdet : (jacobianMatrix f x).det ≠ 0) :
    ∃ S : Set (Fin k → ℝ), IsOpen S ∧ x ∈ S ∧ S ⊆ U ∧ Set.InjOn f S ∧
      ∀ V, IsOpen V → V ⊆ S → IsOpen (f '' V) := by
  have hf_at : ContDiffAt ℝ ⊤ f x := hf_cd.contDiffAt (hW_open.mem_nhds (hUW hx))
  let A : Matrix (Fin k) (Fin k) ℝ := jacobianMatrix f x
  let eLin : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    LinearEquiv.ofLinearMap A.toLin' A⁻¹.toLin'
      (by
        rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),
          Matrix.toLin'_one])
      (by
        rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet),
          Matrix.toLin'_one])
  let e : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ) := eLin.toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt f (e : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) x := by
    have h1 : HasStrictFDerivAt f (fderiv ℝ f x) x := hf_at.hasStrictFDerivAt_fderiv (by simp)
    have heq : fderiv ℝ f x = (e : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) := by
      ext v i
      rw [fderiv_apply_eq_mulVec h1.differentiableAt v i]
      rfl
    rwa [heq] at h1
  let φ := hstrict.toOpenPartialHomeomorph f
  refine ⟨φ.source ∩ U, φ.open_source.inter hU_open,
    ⟨hstrict.mem_toOpenPartialHomeomorph_source, hx⟩, Set.inter_subset_right,
    fun y₁ hy₁ y₂ hy₂ heq ↦ φ.injOn hy₁.1 hy₂.1 heq, fun V hV_open hVS ↦ ?_⟩
  have hV_sub : V ⊆ φ.source := hVS.trans Set.inter_subset_left
  have himg : f '' V = φ.target ∩ φ.symm ⁻¹' V := by
    ext u
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨y, hyV, rfl⟩
      have hy_src : y ∈ φ.source := hV_sub hyV
      refine ⟨φ.map_source hy_src, ?_⟩
      change φ.symm (φ y) ∈ V
      rwa [φ.left_inv hy_src]
    · rintro ⟨hu_tgt, hsymm⟩
      refine ⟨φ.symm u, hsymm, ?_⟩
      exact φ.right_inv hu_tgt
  rw [himg]
  exact φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hV_open

/-- **Finite-sheeted proper local homeomorphism covering lemma**: if `f : (Fin k → ℝ) → (Fin k → ℝ)`
is smooth on an open neighborhood of `Real.unitCube k`, has nonzero Jacobian determinant on an open
subset `U ⊆ openUnitCube k`, and satisfies `f⁻¹({u}) ∩ Real.unitCube k ⊆ U` on a preconnected set
`P`, then the fiber `{x ∈ U | f x = u}` has constant finite cardinality `m` on `P`. -/
theorem exists_const_fiber_card_on_connected {k : ℕ} {f : (Fin k → ℝ) → (Fin k → ℝ)}
    {W U P : Set (Fin k → ℝ)} (hW_open : IsOpen W) (hW_sub : Real.unitCube k ⊆ W)
    (hf_cd : ContDiffOn ℝ ⊤ f W) (hU_open : IsOpen U) (hU_sub : U ⊆ openUnitCube k)
    (hdet : ∀ x ∈ U, (jacobianMatrix f x).det ≠ 0) (hP_conn : IsPreconnected P)
    (hproper : ∀ u ∈ P, ∀ x ∈ Real.unitCube k, f x = u → x ∈ U) :
    ∃ m : ℕ, ∀ u ∈ P,
      ∃ x : Fin m → (Fin k → ℝ),
        Function.Injective x ∧
        (∀ r, x r ∈ U ∧ f (x r) = u) ∧
        ∀ w ∈ U, f w = u → ∃ r, x r = w := by
  classical
  have hU_cube : U ⊆ Real.unitCube k := hU_sub.trans (openUnitCube_subset_unitCube k)
  have hf_cont_cube : ContinuousOn f (Real.unitCube k) :=
    (hf_cd.continuousOn).mono hW_sub
  have hcomp_cube : IsCompact (Real.unitCube k) := by
    rw [Real.unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  let V : Set (Fin k → ℝ) := {u | ∀ x ∈ Real.unitCube k, f x = u → x ∈ U}
  -- At every u₀ ∈ V, the fiber F(u₀) = {x ∈ U | f x = u₀} is finite and locally constant in size.
  have hlocal : ∀ u₀ ∈ V, ∃ (m : ℕ) (N : Set (Fin k → ℝ)),
      IsOpen N ∧ u₀ ∈ N ∧ N ⊆ V ∧
      ∀ u ∈ N, ∃ x : Fin m → (Fin k → ℝ),
        Function.Injective x ∧
        (∀ r, x r ∈ U ∧ f (x r) = u) ∧
        ∀ w ∈ U, f w = u → ∃ r, x r = w := by
    intro u₀ hu₀
    let F : Set (Fin k → ℝ) := {x ∈ U | f x = u₀}
    have hF_eq : F = {x ∈ Real.unitCube k | f x = u₀} := by
      ext x; simp only [F, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hxU, hfx⟩ ↦ ⟨hU_cube hxU, hfx⟩, fun ⟨hxc, hfx⟩ ↦ ⟨hu₀ x hxc hfx, hfx⟩⟩
    have hF_comp : IsCompact F := by
      rw [hF_eq]
      have hcl : IsClosed {x ∈ Real.unitCube k | f x = u₀} := by
        have h1 : IsClosed (Real.unitCube k ∩ f ⁻¹' {u₀}) :=
          hf_cont_cube.preimage_isClosed_of_isClosed hcomp_cube.isClosed isClosed_singleton
        simpa [Set.inter_def, Set.mem_preimage, Set.mem_singleton_iff] using h1
      exact hcomp_cube.of_isClosed_subset hcl (fun _ hx ↦ hx.1)
    -- Cover F by local-injectivity open sets S x around each x ∈ F.
    have hloc_x : ∀ x : F, ∃ S : Set (Fin k → ℝ), IsOpen S ∧ x.1 ∈ S ∧ S ⊆ U ∧
        Set.InjOn f S ∧ ∀ A, IsOpen A → A ⊆ S → IsOpen (f '' A) := fun x ↦
      exists_local_open_inj_of_det_ne_zero hW_open hU_open (hU_cube.trans hW_sub) hf_cd
        x.2.1 (hdet x.1 x.2.1)
    choose S hS_open hxS hSU hS_inj hS_omap using hloc_x
    have hcov : F ⊆ ⋃ x : F, S x := fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxS ⟨y, hy⟩⟩
    obtain ⟨T, hT_cov⟩ := hF_comp.elim_finite_subcover S hS_open hcov
    have hF_fin : F.Finite := by
      refine (T.image Subtype.val).finite_toSet.subset fun y hy ↦ ?_
      obtain ⟨x, hxT, hySx⟩ := Set.mem_iUnion₂.mp (hT_cov hy)
      have hyx : y = x.1 := hS_inj x hySx (hxS x) (hy.2.trans x.2.2.symm)
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨x, hxT, hyx.symm⟩
    let Fset : Finset (Fin k → ℝ) := hF_fin.toFinset
    let m : ℕ := Fset.card
    let eF : Fin m ≃ {y // y ∈ Fset} := Fset.equivFin.symm
    let x₀ : Fin m → (Fin k → ℝ) := fun r ↦ (eF r).1
    have hx₀_mem : ∀ r, x₀ r ∈ F := fun r ↦ hF_fin.mem_toFinset.mp (eF r).2
    have hx₀_inj : Function.Injective x₀ := fun r₁ r₂ h ↦ eF.injective (Subtype.ext h)
    -- Choose pairwise disjoint open neighborhoods W_r ⊆ S ⟨x₀ r, _⟩ of x₀ r.
    have hW_exists : ∃ Wf : Fin m → Set (Fin k → ℝ),
        (∀ r, IsOpen (Wf r)) ∧ (∀ r, x₀ r ∈ Wf r) ∧
        (∀ r, Wf r ⊆ S ⟨x₀ r, hx₀_mem r⟩) ∧
        Pairwise fun r₁ r₂ ↦ Disjoint (Wf r₁) (Wf r₂) := by
      let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
      by_cases hp : pairs.Nonempty
      · let dmin : ℝ := (pairs.image fun p ↦ dist (x₀ p.1) (x₀ p.2)).min' (hp.image _)
        have hdmin_pos : 0 < dmin := by
          obtain ⟨p, hp_mem, hp_eq⟩ := Finset.mem_image.mp
            (Finset.min'_mem (pairs.image fun p ↦ dist (x₀ p.1) (x₀ p.2)) (hp.image _))
          dsimp only [dmin]
          rw [← hp_eq]
          exact dist_pos.mpr fun h ↦ (Finset.mem_filter.mp hp_mem).2 (hx₀_inj h)
        let δ : ℝ := dmin / 2
        have hδ_pos : 0 < δ := half_pos hdmin_pos
        refine ⟨fun r ↦ S ⟨x₀ r, hx₀_mem r⟩ ∩ Metric.ball (x₀ r) δ,
          fun r ↦ (hS_open _).inter Metric.isOpen_ball,
          fun r ↦ ⟨hxS _, Metric.mem_ball_self hδ_pos⟩,
          fun _ ↦ Set.inter_subset_left, fun r₁ r₂ hne ↦ ?_⟩
        dsimp only
        rw [Set.disjoint_left]
        intro y hy₁ hy₂
        have hd_le : dmin ≤ dist (x₀ r₁) (x₀ r₂) :=
          Finset.min'_le _ _ (Finset.mem_image.mpr
            ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
        have htri := dist_triangle_right (x₀ r₁) (x₀ r₂) y
        have h1 : dist (x₀ r₁) y < δ := by rw [dist_comm]; exact hy₁.2
        have h2 : dist (x₀ r₂) y < δ := by rw [dist_comm]; exact hy₂.2
        dsimp only [δ] at h1 h2
        linarith
      · refine ⟨fun r ↦ S ⟨x₀ r, hx₀_mem r⟩, fun r ↦ hS_open _, fun r ↦ hxS _,
          fun _ ↦ Set.Subset.rfl, fun r₁ r₂ hne ↦ ?_⟩
        exact False.elim (hp ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)
    obtain ⟨Wf, hWf_open, hx₀_Wf, hWf_sub, hWf_disj⟩ := hW_exists
    let Q : Set (Fin k → ℝ) := Real.unitCube k \ ⋃ r : Fin m, Wf r
    have hQ_comp : IsCompact Q := hcomp_cube.diff (isOpen_iUnion hWf_open)
    have hfQ_closed : IsClosed (f '' Q) :=
      (hQ_comp.image_of_continuousOn (hf_cont_cube.mono Set.sdiff_subset)).isClosed
    let N : Set (Fin k → ℝ) := (⋂ r : Fin m, f '' Wf r) \ (f '' Q)
    have hN_open : IsOpen N :=
      (isOpen_iInter_of_finite fun r ↦ hS_omap _ _ (hWf_open r) (hWf_sub r)).sdiff hfQ_closed
    have hu₀_N : u₀ ∈ N := by
      refine ⟨Set.mem_iInter.mpr fun r ↦ ⟨x₀ r, hx₀_Wf r, (hx₀_mem r).2⟩, ?_⟩
      rintro ⟨y, ⟨hy_cube, hy_not⟩, hfy⟩
      have hyF : y ∈ F := by rw [hF_eq]; exact ⟨hy_cube, hfy⟩
      let r := eF.symm ⟨y, hF_fin.mem_toFinset.mpr hyF⟩
      have hxr : x₀ r = y := congrArg Subtype.val (eF.apply_symm_apply _)
      exact hy_not (Set.mem_iUnion.mpr ⟨r, hxr ▸ hx₀_Wf r⟩)
    have hN_sub_V : N ⊆ V := by
      intro u hu y hy_cube hfy
      by_contra hy_notU
      have hy_notW : y ∉ ⋃ r : Fin m, Wf r := by
        rintro ⟨_, ⟨r, rfl⟩, hyr⟩
        exact hy_notU (hSU _ (hWf_sub r hyr))
      exact hu.2 ⟨y, ⟨hy_cube, hy_notW⟩, hfy⟩
    refine ⟨m, N, hN_open, hu₀_N, hN_sub_V, fun u hu ↦ ?_⟩
    have hex : ∀ r : Fin m, ∃ y ∈ Wf r, f y = u := fun r ↦ Set.mem_iInter.mp hu.1 r
    choose y hy_Wf hfy using hex
    refine ⟨y, fun r₁ r₂ heq ↦ ?_, fun r ↦ ⟨hSU _ (hWf_sub r (hy_Wf r)), hfy r⟩,
      fun w hwU hfw ↦ ?_⟩
    · by_contra hne
      exact Set.disjoint_left.mp (hWf_disj hne) (hy_Wf r₁) (heq ▸ hy_Wf r₂)
    · have hw_inW : w ∈ ⋃ r : Fin m, Wf r := by
        by_contra hnot
        exact hu.2 ⟨w, ⟨hU_cube hwU, hnot⟩, hfw⟩
      obtain ⟨r, hwr⟩ := Set.mem_iUnion.mp hw_inW
      exact ⟨r, hS_inj ⟨x₀ r, hx₀_mem r⟩ (hWf_sub r (hy_Wf r)) (hWf_sub r hwr)
        ((hfy r).trans hfw.symm)⟩
  rcases P.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀_P⟩
  · exact ⟨0, fun _ hu ↦ hu.elim⟩
  choose mLoc NLoc hN_open huN hNV hN_fiber using hlocal
  let m₀ : ℕ := mLoc u₀ (hproper u₀ hu₀_P)
  let G₁ : Set (Fin k → ℝ) := ⋃ (u : V) (_ : mLoc u.1 u.2 = m₀), NLoc u.1 u.2
  let G₂ : Set (Fin k → ℝ) := ⋃ (u : V) (_ : mLoc u.1 u.2 ≠ m₀), NLoc u.1 u.2
  have hG₁_open : IsOpen G₁ := isOpen_iUnion fun u ↦ isOpen_iUnion fun _ ↦ hN_open u.1 u.2
  have hG₂_open : IsOpen G₂ := isOpen_iUnion fun u ↦ isOpen_iUnion fun _ ↦ hN_open u.1 u.2
  have hP_sub : P ⊆ G₁ ∪ G₂ := fun u huP ↦ by
    have huV : u ∈ V := hproper u huP
    by_cases hm : mLoc u huV = m₀
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨u, huV⟩, Set.mem_iUnion.mpr ⟨hm, huN u huV⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨u, huV⟩, Set.mem_iUnion.mpr ⟨hm, huN u huV⟩⟩)
  have hG_disj : G₁ ∩ G₂ = ∅ := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hu1, hu2⟩
    obtain ⟨u₁, hm₁, huN₁⟩ := Set.mem_iUnion₂.mp hu1
    obtain ⟨u₂, hm₂, huN₂⟩ := Set.mem_iUnion₂.mp hu2
    obtain ⟨x₁, hx₁_inj, hx₁_mem, hx₁_surj⟩ := hN_fiber u₁.1 u₁.2 u huN₁
    obtain ⟨x₂, hx₂_inj, hx₂_mem, hx₂_surj⟩ := hN_fiber u₂.1 u₂.2 u huN₂
    -- Both x₁ and x₂ biject onto {w ∈ U | f w = u}, forcing mLoc u₁ = mLoc u₂.
    have hmap12 : ∀ r, ∃ s, x₂ s = x₁ r := fun r ↦ hx₂_surj (x₁ r) (hx₁_mem r).1 (hx₁_mem r).2
    have hmap21 : ∀ s, ∃ r, x₁ r = x₂ s := fun s ↦ hx₁_surj (x₂ s) (hx₂_mem s).1 (hx₂_mem s).2
    choose g hg using hmap12
    choose h hh using hmap21
    have hg_inj : Function.Injective g := fun r₁ r₂ heq ↦
      hx₁_inj ((hg r₁).symm.trans ((congrArg x₂ heq).trans (hg r₂)))
    have hh_inj : Function.Injective h := fun s₁ s₂ heq ↦
      hx₂_inj ((hh s₁).symm.trans ((congrArg x₁ heq).trans (hh s₂)))
    have hle1 : mLoc u₁.1 u₁.2 ≤ mLoc u₂.1 u₂.2 := by
      simpa using Fintype.card_le_of_injective g hg_inj
    have hle2 : mLoc u₂.1 u₂.2 ≤ mLoc u₁.1 u₁.2 := by
      simpa using Fintype.card_le_of_injective h hh_inj
    exact hm₂ (le_antisymm hle2 hle1 ▸ hm₁)
  have hu₀_G₁ : u₀ ∈ G₁ :=
    Set.mem_iUnion.mpr ⟨⟨u₀, hproper u₀ hu₀_P⟩, Set.mem_iUnion.mpr ⟨rfl, huN u₀ _⟩⟩
  have hP_sub_G₁ : P ⊆ G₁ := by
    intro u huP
    rcases hP_sub huP with h1 | h2
    · exact h1
    · exfalso
      obtain ⟨w, _, hw12⟩ :=
        hP_conn G₁ G₂ hG₁_open hG₂_open hP_sub ⟨u₀, hu₀_P, hu₀_G₁⟩ ⟨u, huP, h2⟩
      rw [hG_disj] at hw12
      exact hw12
  refine ⟨m₀, fun u huP ↦ ?_⟩
  obtain ⟨u₁, hm₁, huN₁⟩ := Set.mem_iUnion₂.mp (hP_sub_G₁ huP)
  rw [← hm₁]
  exact hN_fiber u₁.1 u₁.2 u huN₁

/-! ### 2. Existential definability closure helpers -/

private lemma isQFDefinableIn_finset_biInter' {F : FunctionFamily} {n : ℕ} {ι : Type*}
    (s : Finset ι) {f : ι → Set (Fin n → ℝ)} (hf : ∀ i ∈ s, IsQFDefinableIn F (f i)) :
    IsQFDefinableIn F (⋂ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsQFDefinableIn.univ.of_eq (by ext; simp)
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.inter h2).of_eq (by ext x; simp)

private lemma isQFDefinableIn_finset_biUnion' {F : FunctionFamily} {n : ℕ} {ι : Type*}
    (s : Finset ι) {f : ι → Set (Fin n → ℝ)} (hf : ∀ i ∈ s, IsQFDefinableIn F (f i)) :
    IsQFDefinableIn F (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsQFDefinableIn.empty.of_eq (by ext; simp)
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.union h2).of_eq (by ext x; simp)

private lemma isExistentialDefinableIn_finset_biInter {F : FunctionFamily} {n : ℕ} {ι : Type*}
    (s : Finset ι) {f : ι → Set (Fin n → ℝ)}
    (hf : ∀ i ∈ s, IsExistentialDefinableIn F (f i)) :
    IsExistentialDefinableIn F (⋂ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsExistentialDefinableIn.univ.of_eq (by ext; simp)
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.inter h2).of_eq (by ext x; simp)

private lemma isExistentialDefinableIn_finset_biUnion' {F : FunctionFamily} {n : ℕ} {ι : Type*}
    (s : Finset ι) {f : ι → Set (Fin n → ℝ)}
    (hf : ∀ i ∈ s, IsExistentialDefinableIn F (f i)) :
    IsExistentialDefinableIn F (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsExistentialDefinableIn.empty.of_eq (by ext; simp)
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.union h2).of_eq (by ext x; simp)

private lemma isExistentialDefinableIn_preimage_coord {F : FunctionFamily} {n m : ℕ}
    {S : Set (Fin n → ℝ)} (σ : Fin n → Fin m) (hS : IsExistentialDefinableIn F S) :
    IsExistentialDefinableIn F {x : Fin m → ℝ | x ∘ σ ∈ S} := by
  rcases hS with ⟨k, A, hA, rfl⟩
  let σ' : Fin (n + k) → Fin (m + k) :=
    Fin.addCases (fun i ↦ Fin.castAdd k (σ i)) (Fin.natAdd m)
  refine ⟨k, _, hA.preimage_coord σ', ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun y ↦ ?_
  have hcomp : Fin.append x y ∘ σ' = Fin.append (x ∘ σ) y := by
    ext j; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j <;> simp [σ']
  rw [hcomp]

private lemma isQFDefinableIn_openUnitCube (F : FunctionFamily) (n : ℕ) :
    IsQFDefinableIn F (openUnitCube n) := by
  refine (isQFDefinableIn_finset_biInter' (Finset.univ : Finset (Fin n)) fun i _ ↦
    (IsQFDefinableIn.ltLocus (IsTermFun.const (-1)) (IsTermFun.proj i)).inter
      (IsQFDefinableIn.ltLocus (IsTermFun.proj i) (IsTermFun.const 1))).of_eq ?_
  ext x; simp [mem_openUnitCube_iff]

private lemma isQFDefinableIn_openHalfCube (F : FunctionFamily) (n : ℕ) :
    IsQFDefinableIn F (openHalfCube n) := by
  refine (isQFDefinableIn_finset_biInter' (Finset.univ : Finset (Fin n)) fun i _ ↦
    (IsQFDefinableIn.ltLocus (IsTermFun.const (-1 / 2)) (IsTermFun.proj i)).inter
      (IsQFDefinableIn.ltLocus (IsTermFun.proj i) (IsTermFun.const (1 / 2)))).of_eq ?_
  ext x; simp [mem_openHalfCube_iff]

private lemma isQFDefinableIn_openHalfCube_diff_singleton (F : FunctionFamily) {n : ℕ}
    (c : Fin n → ℝ) :
    IsQFDefinableIn F (openHalfCube n \ {c}) := by
  have hne : IsQFDefinableIn F (⋃ i ∈ (Finset.univ : Finset (Fin n)),
      {y : Fin n → ℝ | y i ≠ c i}) :=
    isQFDefinableIn_finset_biUnion' Finset.univ fun i _ ↦
      (IsQFDefinableIn.eqLocus (IsTermFun.proj i) (IsTermFun.const (c i))).compl
  refine ((isQFDefinableIn_openHalfCube F n).inter hne).of_eq ?_
  ext y
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_iUnion,
    Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨i, hi⟩ heq; exact hi (congrFun heq i)
  · intro hne'; by_contra hall; push Not at hall; exact hne' (funext hall)

private lemma isExistentialDefinableIn_preimage_qaMap {C : FunctionFamily} {d n : ℕ}
    {Θ : (Fin d → ℝ) → (Fin n → ℝ)} (hΘ : IsQuasianalyticMap C Θ) {S : Set (Fin n → ℝ)}
    (hS : IsExistentialDefinableIn (restrictedQuasianalyticFamily C) S) :
    IsExistentialDefinableIn (restrictedQuasianalyticFamily C)
      {u : Fin d → ℝ | u ∈ openUnitCube d ∧ Θ u ∈ S} := by
  have hOpen : IsQFDefinableIn (restrictedQuasianalyticFamily C)
      {z : Fin (d + n) → ℝ | z ∘ Fin.castAdd n ∈ openUnitCube d} :=
    (isQFDefinableIn_openUnitCube _ d).preimage_coord (Fin.castAdd n)
  have hGraph : IsQFDefinableIn (restrictedQuasianalyticFamily C)
      (⋂ i ∈ (Finset.univ : Finset (Fin n)),
        {z : Fin (d + n) → ℝ | z (Fin.natAdd d i) =
          (Real.unitCube d).indicator (fun u ↦ Θ u i) (z ∘ Fin.castAdd n)}) :=
    isQFDefinableIn_finset_biInter' Finset.univ fun i _ ↦
      IsQFDefinableIn.eqLocus (IsTermFun.proj (Fin.natAdd d i))
        ((IsTermFun.of_mem (indicator_unitCube_mem_restrictedQuasianalyticFamily
          (hΘ.1 i))).comp_coord (Fin.castAdd n))
  have hS_pre : IsExistentialDefinableIn (restrictedQuasianalyticFamily C)
      {z : Fin (d + n) → ℝ | z ∘ Fin.natAdd d ∈ S} :=
    isExistentialDefinableIn_preimage_coord (Fin.natAdd d) hS
  refine (((IsExistentialDefinableIn.of_isQFDefinableIn (hOpen.inter hGraph)).inter
    hS_pre).proj_append (k := n)).of_eq ?_
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ,
    forall_true_left]
  constructor
  · rintro ⟨y, ⟨hu_open, hgr⟩, hyS⟩
    have hcomp_l : Fin.append u y ∘ Fin.castAdd n = u := funext (Fin.append_left u y)
    have hcomp_r : Fin.append u y ∘ Fin.natAdd d = y := funext (Fin.append_right u y)
    rw [hcomp_l] at hu_open
    rw [hcomp_r] at hyS
    have hy_eq : y = Θ u := funext fun i ↦ by
      have hi := hgr i
      rw [Fin.append_right, hcomp_l,
        Set.indicator_of_mem (openUnitCube_subset_unitCube d hu_open)] at hi
      exact hi
    exact ⟨hu_open, hy_eq ▸ hyS⟩
  · rintro ⟨hu_open, hΘu⟩
    refine ⟨Θ u, ⟨?_, fun i ↦ ?_⟩, ?_⟩
    · rwa [show Fin.append u (Θ u) ∘ Fin.castAdd n = u from funext (Fin.append_left u (Θ u))]
    · rw [Fin.append_right,
        show Fin.append u (Θ u) ∘ Fin.castAdd n = u from funext (Fin.append_left u (Θ u)),
        Set.indicator_of_mem (openUnitCube_subset_unitCube d hu_open)]
    · rwa [show Fin.append u (Θ u) ∘ Fin.natAdd d = Θ u from funext (Fin.append_right u (Θ u))]

private lemma isExistentialDefinableIn_image_qaMap {C : FunctionFamily} {d n : ℕ}
    {Θ : (Fin d → ℝ) → (Fin n → ℝ)} (hΘ : IsQuasianalyticMap C Θ) {T : Set (Fin d → ℝ)}
    (hT_sub : T ⊆ openUnitCube d)
    (hT : IsExistentialDefinableIn (restrictedQuasianalyticFamily C) T) :
    IsExistentialDefinableIn (restrictedQuasianalyticFamily C) (Θ '' T) := by
  have hT_pre : IsExistentialDefinableIn (restrictedQuasianalyticFamily C)
      {z : Fin (n + d) → ℝ | z ∘ Fin.natAdd n ∈ T} :=
    isExistentialDefinableIn_preimage_coord (Fin.natAdd n) hT
  have hGraph : IsQFDefinableIn (restrictedQuasianalyticFamily C)
      (⋂ i ∈ (Finset.univ : Finset (Fin n)),
        {z : Fin (n + d) → ℝ | z (Fin.castAdd d i) =
          (Real.unitCube d).indicator (fun u ↦ Θ u i) (z ∘ Fin.natAdd n)}) :=
    isQFDefinableIn_finset_biInter' Finset.univ fun i _ ↦
      IsQFDefinableIn.eqLocus (IsTermFun.proj (Fin.castAdd d i))
        ((IsTermFun.of_mem (indicator_unitCube_mem_restrictedQuasianalyticFamily
          (hΘ.1 i))).comp_coord (Fin.natAdd n))
  refine ((hT_pre.inter (IsExistentialDefinableIn.of_isQFDefinableIn hGraph)).proj_append
    (k := d)).of_eq ?_
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
    Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨u, huT, hgr⟩
    have hcomp_r : Fin.append y u ∘ Fin.natAdd n = u := funext (Fin.append_right y u)
    rw [hcomp_r] at huT
    refine ⟨u, huT, funext fun i ↦ ?_⟩
    have hi := hgr i
    rw [Fin.append_left, hcomp_r,
      Set.indicator_of_mem (openUnitCube_subset_unitCube d (hT_sub huT))] at hi
    exact hi.symm
  · rintro ⟨u, huT, rfl⟩
    refine ⟨u, ?_, fun i ↦ ?_⟩
    · rwa [show Fin.append (Θ u) u ∘ Fin.natAdd n = u from funext (Fin.append_right _ u)]
    · rw [Fin.append_left,
        show Fin.append (Θ u) u ∘ Fin.natAdd n = u from funext (Fin.append_right _ u),
        Set.indicator_of_mem (openUnitCube_subset_unitCube d (hT_sub huT))]

private lemma isExistentialDefinableIn_fiber_avoid {C : FunctionFamily} {n k m : ℕ}
    (I : Fin k ↪ Fin n) {ψ : (Fin k → ℝ) → (Fin n → ℝ)} (hψ : IsQuasianalyticMap C ψ)
    {M : (Fin k → ℝ) → ℝ} (hM : M ∈ C k) {P : Set (Fin k → ℝ)}
    (hP : IsExistentialDefinableIn (restrictedQuasianalyticFamily C) P) :
    IsExistentialDefinableIn (restrictedQuasianalyticFamily C)
      {y : Fin n → ℝ | y ∈ openHalfCube n ∧ y ∘ I ∈ P ∧
        ∃ x : Fin m → Fin k → ℝ,
          Function.Injective x ∧
          ∀ r, x r ∈ openUnitCube k ∧ M (x r) ≠ 0 ∧
            (∀ a : Fin k, ψ (x r) (I a) = y (I a)) ∧ ψ (x r) ≠ y} := by
  let slot (r : Fin m) : Fin k → Fin (n + m * k) :=
    fun j ↦ Fin.natAdd n (finProdFinEquiv (r, j))
  have hOpen_y : IsQFDefinableIn (restrictedQuasianalyticFamily C)
      {z : Fin (n + m * k) → ℝ | z ∘ Fin.castAdd (m * k) ∈ openHalfCube n} :=
    (isQFDefinableIn_openHalfCube _ n).preimage_coord (Fin.castAdd (m * k))
  have hP_pre : IsExistentialDefinableIn (restrictedQuasianalyticFamily C)
      {z : Fin (n + m * k) → ℝ | z ∘ (Fin.castAdd (m * k) ∘ I) ∈ P} :=
    isExistentialDefinableIn_preimage_coord (Fin.castAdd (m * k) ∘ I) hP
  have hInj : IsQFDefinableIn (restrictedQuasianalyticFamily C)
      (⋂ p ∈ (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2),
        ⋃ j ∈ (Finset.univ : Finset (Fin k)),
          {z : Fin (n + m * k) → ℝ | z (slot p.1 j) ≠ z (slot p.2 j)}) :=
    isQFDefinableIn_finset_biInter' _ fun p _ ↦
      isQFDefinableIn_finset_biUnion' Finset.univ fun j _ ↦
        (IsQFDefinableIn.eqLocus (IsTermFun.proj (slot p.1 j))
          (IsTermFun.proj (slot p.2 j))).compl
  have hEach : IsQFDefinableIn (restrictedQuasianalyticFamily C)
      (⋂ r ∈ (Finset.univ : Finset (Fin m)),
        {z : Fin (n + m * k) → ℝ | z ∘ slot r ∈ openUnitCube k} ∩
        {z : Fin (n + m * k) → ℝ |
          (Real.unitCube k).indicator M (z ∘ slot r) ≠ 0} ∩
        (⋂ a ∈ (Finset.univ : Finset (Fin k)),
          {z : Fin (n + m * k) → ℝ |
            (Real.unitCube k).indicator (fun w ↦ ψ w (I a)) (z ∘ slot r) =
              z (Fin.castAdd (m * k) (I a))}) ∩
        (⋃ i ∈ (Finset.univ : Finset (Fin n)),
          {z : Fin (n + m * k) → ℝ |
            (Real.unitCube k).indicator (fun w ↦ ψ w i) (z ∘ slot r) ≠
              z (Fin.castAdd (m * k) i)})) := by
    refine isQFDefinableIn_finset_biInter' Finset.univ fun r _ ↦ ?_
    refine ((((isQFDefinableIn_openUnitCube _ k).preimage_coord (slot r)).inter
      ((IsQFDefinableIn.eqLocus
        ((IsTermFun.of_mem (indicator_unitCube_mem_restrictedQuasianalyticFamily hM)).comp_coord
          (slot r)) IsTermFun.zero).compl)).inter ?_).inter ?_
    · exact isQFDefinableIn_finset_biInter' Finset.univ fun a _ ↦
        IsQFDefinableIn.eqLocus
          ((IsTermFun.of_mem (indicator_unitCube_mem_restrictedQuasianalyticFamily
            (hψ.1 (I a)))).comp_coord (slot r))
          (IsTermFun.proj (Fin.castAdd (m * k) (I a)))
    · exact isQFDefinableIn_finset_biUnion' Finset.univ fun i _ ↦
        (IsQFDefinableIn.eqLocus
          ((IsTermFun.of_mem (indicator_unitCube_mem_restrictedQuasianalyticFamily
            (hψ.1 i))).comp_coord (slot r))
          (IsTermFun.proj (Fin.castAdd (m * k) i))).compl
  have hAll : IsExistentialDefinableIn (restrictedQuasianalyticFamily C)
      ({z : Fin (n + m * k) → ℝ | z ∘ (Fin.castAdd (m * k) ∘ I) ∈ P} ∩
        ({z : Fin (n + m * k) → ℝ | z ∘ Fin.castAdd (m * k) ∈ openHalfCube n} ∩
          ((⋂ p ∈ (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2),
            ⋃ j ∈ (Finset.univ : Finset (Fin k)),
              {z : Fin (n + m * k) → ℝ | z (slot p.1 j) ≠ z (slot p.2 j)}) ∩
          (⋂ r ∈ (Finset.univ : Finset (Fin m)),
            {z : Fin (n + m * k) → ℝ | z ∘ slot r ∈ openUnitCube k} ∩
            {z : Fin (n + m * k) → ℝ |
              (Real.unitCube k).indicator M (z ∘ slot r) ≠ 0} ∩
            (⋂ a ∈ (Finset.univ : Finset (Fin k)),
              {z : Fin (n + m * k) → ℝ |
                (Real.unitCube k).indicator (fun w ↦ ψ w (I a)) (z ∘ slot r) =
                  z (Fin.castAdd (m * k) (I a))}) ∩
            (⋃ i ∈ (Finset.univ : Finset (Fin n)),
              {z : Fin (n + m * k) → ℝ |
                (Real.unitCube k).indicator (fun w ↦ ψ w i) (z ∘ slot r) ≠
                  z (Fin.castAdd (m * k) i)}))))) :=
    hP_pre.inter (IsExistentialDefinableIn.of_isQFDefinableIn (hOpen_y.inter (hInj.inter hEach)))
  refine (hAll.proj_append (k := m * k)).of_eq ?_
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
    Finset.mem_univ, Finset.mem_filter, true_and, forall_true_left, exists_true_left]
  constructor
  · rintro ⟨w, hyP, hyOpen, hinj, heach⟩
    have hcomp_l : Fin.append y w ∘ Fin.castAdd (m * k) = y := funext (Fin.append_left y w)
    have hcomp_I : Fin.append y w ∘ (Fin.castAdd (m * k) ∘ I) = y ∘ I := by
      rw [← Function.comp_assoc, hcomp_l]
    rw [hcomp_l] at hyOpen
    rw [hcomp_I] at hyP
    let x : Fin m → Fin k → ℝ := fun r j ↦ w (finProdFinEquiv (r, j))
    have hslot : ∀ r, Fin.append y w ∘ slot r = x r := fun r ↦ funext fun j ↦ by
      simp [slot, x]
    refine ⟨hyOpen, hyP, x, fun r₁ r₂ heq ↦ ?_, fun r ↦ ?_⟩
    · by_contra hne
      obtain ⟨j, hj⟩ := hinj (r₁, r₂) hne
      simp only [slot, Fin.append_right] at hj
      exact hj (congrFun heq j)
    · obtain ⟨⟨⟨hopen_r, hM_r⟩, hproj_r⟩, ⟨i₀, hne_r⟩⟩ := heach r
      rw [hslot r] at hopen_r hM_r
      rw [Set.indicator_of_mem (openUnitCube_subset_unitCube k hopen_r)] at hM_r
      refine ⟨hopen_r, hM_r, fun a ↦ ?_, fun heq ↦ ?_⟩
      · have ha := hproj_r a
        rw [hslot r, Fin.append_left,
          Set.indicator_of_mem (openUnitCube_subset_unitCube k hopen_r)] at ha
        exact ha
      · rw [hslot r, Fin.append_left,
          Set.indicator_of_mem (openUnitCube_subset_unitCube k hopen_r)] at hne_r
        exact hne_r (congrFun heq i₀)
  · rintro ⟨hyOpen, hyP, x, hx_inj, hx_each⟩
    let w : Fin (m * k) → ℝ := fun idx ↦ x (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
    have hcomp_l : Fin.append y w ∘ Fin.castAdd (m * k) = y := funext (Fin.append_left y w)
    have hcomp_I : Fin.append y w ∘ (Fin.castAdd (m * k) ∘ I) = y ∘ I := by
      rw [← Function.comp_assoc, hcomp_l]
    have hslot : ∀ r, Fin.append y w ∘ slot r = x r := fun r ↦ funext fun j ↦ by
      dsimp only [Function.comp_apply, slot, w]
      rw [Fin.append_right, Equiv.symm_apply_apply]
    refine ⟨w, hcomp_I.symm ▸ hyP, hcomp_l.symm ▸ hyOpen, fun p hp ↦ ?_, fun r ↦ ?_⟩
    · have hne_x : x p.1 ≠ x p.2 := fun h ↦ hp (hx_inj h)
      have hex_j : ∃ j : Fin k, x p.1 j ≠ x p.2 j := by
        by_contra hall; push Not at hall; exact hne_x (funext hall)
      obtain ⟨j, hj⟩ := hex_j
      refine ⟨j, ?_⟩
      change (Fin.append y w ∘ slot p.1) j ≠ (Fin.append y w ∘ slot p.2) j
      rw [hslot p.1, hslot p.2]
      exact hj
    · obtain ⟨hopen_r, hM_r, hproj_r, hne_r⟩ := hx_each r
      have hex_i : ∃ i : Fin n, ψ (x r) i ≠ y i := by
        by_contra hall; push Not at hall; exact hne_r (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex_i
      refine ⟨⟨⟨hslot r ▸ hopen_r, ?_⟩, fun a ↦ ?_⟩, i₀, ?_⟩
      · rw [hslot r, Set.indicator_of_mem (openUnitCube_subset_unitCube k hopen_r)]; exact hM_r
      · rw [hslot r, Fin.append_left,
          Set.indicator_of_mem (openUnitCube_subset_unitCube k hopen_r)]
        exact hproj_r a
      · rw [hslot r, Fin.append_left,
          Set.indicator_of_mem (openUnitCube_subset_unitCube k hopen_r)]
        exact hi₀

/-! ### 3. Facet and complementary-coordinate helper constructions -/

private def facetEmbed {k : ℕ} (hk : 0 < k) (j : Fin k) (s : Bool) :
    (Fin (k - 1) → ℝ) → (Fin k → ℝ) :=
  let hk' : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  fun w i ↦
    (Fin.insertNth (α := fun _ ↦ ℝ) (j.cast hk'.symm) (if s then (1 : ℝ) else -1) w)
      (i.cast hk'.symm)

private lemma isQuasianalyticMap_facetEmbed {C : FunctionFamily} (hC : IsQuasianalyticClass C)
    {k : ℕ} (hk : 0 < k) (j : Fin k) (s : Bool) :
    IsQuasianalyticMap C (facetEmbed hk j s) := by
  let hk' : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  refine ⟨fun i ↦ ?_, fun w hw ↦ Real.mem_unitCube_iff.mpr fun i ↦ ?_⟩
  · dsimp only [facetEmbed]
    by_cases hij : i.cast hk'.symm = j.cast hk'.symm
    · rw [hij]; simp only [Fin.insertNth_apply_same]; exact hC.const (k - 1) _
    · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hij
      rw [← ha]; simp only [Fin.insertNth_apply_succAbove]; exact hC.proj a
  · dsimp only [facetEmbed]
    by_cases hij : i.cast hk'.symm = j.cast hk'.symm
    · rw [hij]; simp only [Fin.insertNth_apply_same]; cases s <;> norm_num
    · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hij
      rw [← ha]; simp only [Fin.insertNth_apply_succAbove]; exact Real.mem_unitCube_iff.mp hw a

private lemma mem_unitCube_diff_openUnitCube_iff {k : ℕ} (hk : 0 < k) {x : Fin k → ℝ} :
    x ∈ Real.unitCube k \ openUnitCube k ↔
      ∃ (j : Fin k) (s : Bool) (w : Fin (k - 1) → ℝ),
        w ∈ Real.unitCube (k - 1) ∧ facetEmbed hk j s w = x := by
  let hk' : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  constructor
  · rintro ⟨hx_cube, hx_not⟩
    have hex : ∃ j : Fin k, x j = 1 ∨ x j = -1 := by
      by_contra hall; push Not at hall
      refine hx_not (mem_openUnitCube_iff.mpr fun j ↦ ?_)
      have hj := Real.mem_unitCube_iff.mp hx_cube j
      exact ⟨lt_of_le_of_ne hj.1 (Ne.symm (hall j).2), lt_of_le_of_ne hj.2 (hall j).1⟩
    obtain ⟨j, hj | hj⟩ := hex
    · refine ⟨j, true, Fin.removeNth (j.cast hk'.symm) (x ∘ Fin.cast hk'),
        Real.mem_unitCube_iff.mpr fun a ↦ Real.mem_unitCube_iff.mp hx_cube _, funext fun i ↦ ?_⟩
      dsimp only [facetEmbed]
      have hval : (if true then (1 : ℝ) else -1) = (x ∘ Fin.cast hk') (j.cast hk'.symm) := by
        simp [hj]
      rw [hval, Fin.insertNth_self_removeNth]; simp
    · refine ⟨j, false, Fin.removeNth (j.cast hk'.symm) (x ∘ Fin.cast hk'),
        Real.mem_unitCube_iff.mpr fun a ↦ Real.mem_unitCube_iff.mp hx_cube _, funext fun i ↦ ?_⟩
      dsimp only [facetEmbed]
      have hval : (if false then (1 : ℝ) else -1) = (x ∘ Fin.cast hk') (j.cast hk'.symm) := by
        simp [hj]
      rw [hval, Fin.insertNth_self_removeNth]; simp
  · rintro ⟨j, s, w, hw, rfl⟩
    refine ⟨Real.mem_unitCube_iff.mpr fun i ↦ ?_, fun hopen ↦ ?_⟩
    · dsimp only [facetEmbed]
      by_cases hij : i.cast hk'.symm = j.cast hk'.symm
      · rw [hij]; simp only [Fin.insertNth_apply_same]; cases s <;> norm_num
      · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hij
        rw [← ha]; simp only [Fin.insertNth_apply_succAbove]; exact Real.mem_unitCube_iff.mp hw a
    · have hj := mem_openUnitCube_iff.mp hopen j
      dsimp only [facetEmbed] at hj
      rw [Fin.insertNth_apply_same] at hj
      cases s <;> simp at hj

private lemma exists_compl_embedding {k n : ℕ} (hkn : k ≤ n) (I : Fin k ↪ Fin n) :
    ∃ e : Fin k ⊕ Fin (n - k) ≃ Fin n, ∀ a : Fin k, e (Sum.inl a) = I a := by
  classical
  let img : Finset (Fin n) := Finset.univ.image I
  let rem : Finset (Fin n) := Finset.univ \ img
  have himg_card : img.card = k := by
    rw [Finset.card_image_of_injective _ I.injective, Finset.card_fin]
  have hrem_card : rem.card = n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, himg_card]
  let eRem : Fin (n - k) ≃ {i : Fin n // i ∈ rem} :=
    (rem.equivFin.trans (finCongr hrem_card)).symm
  let f : Fin k ⊕ Fin (n - k) → Fin n := Sum.elim I fun b ↦ (eRem b).1
  have hf_inj : Function.Injective f := by
    rintro (a₁ | b₁) (a₂ | b₂) heq
    · exact congrArg Sum.inl (I.injective heq)
    · exfalso
      dsimp only [f, Sum.elim_inl, Sum.elim_inr] at heq
      have hmem : (eRem b₂).1 ∈ rem := (eRem b₂).2
      rw [← heq] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨a₁, Finset.mem_univ _, rfl⟩)
    · exfalso
      dsimp only [f, Sum.elim_inl, Sum.elim_inr] at heq
      have hmem : (eRem b₁).1 ∈ rem := (eRem b₁).2
      rw [heq] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨a₂, Finset.mem_univ _, rfl⟩)
    · exact congrArg Sum.inr (eRem.injective (Subtype.ext heq))
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf_inj, ?_⟩
    simp [Nat.add_sub_of_le hkn]
  exact ⟨Equiv.ofBijective f hf_bij, fun a ↦ rfl⟩

/-! ### 4. Unified `(n, k)` induction for complement closure -/

namespace IsQuasianalyticClass

variable {C : FunctionFamily}

/-- **Rolin–Speissegger–Wilkie Complement Closure Theorem**: for every generalized quasianalytic
class `C` closed under monomial division at the origin and every `n : ℕ`, the complement of an
existentially definable subset of `ℝ^n` in `restrictedQuasianalyticFamily C` is existentially
definable. -/
theorem compl_closed_restrictedQuasianalytic (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) :
    ∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn (restrictedQuasianalyticFamily C) S →
        IsExistentialDefinableIn (restrictedQuasianalyticFamily C) Sᶜ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih_n =>
    -- Inner claim: for every k and QA map ψ : unitCube k → unitCube n with
    -- ψ '' openUnitCube k ⊆ openHalfCube n, openHalfCube n \ ψ '' openUnitCube k is existential.
    have hSingle : ∀ (k : ℕ) (ψ : (Fin k → ℝ) → (Fin n → ℝ)),
        IsQuasianalyticMap C ψ →
        ψ '' openUnitCube k ⊆ openHalfCube n →
        IsExistentialDefinableIn (restrictedQuasianalyticFamily C)
          (openHalfCube n \ ψ '' openUnitCube k) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih_k =>
        intro ψ hψ hψ_half
        rcases hC.exists_fullRank_or_dim_drop hdiv hψ with hconst | hdrop | hfull
        · -- Case 1: ψ is constant on openUnitCube k.
          rw [hconst]
          exact IsExistentialDefinableIn.of_isQFDefinableIn
            (isQFDefinableIn_openHalfCube_diff_singleton _ (ψ 0))
        · -- Case 2: dimension drops strictly below k.
          rcases hdrop with ⟨R, d, θ, hd_lt, hθ_map, hEq⟩
          rw [hEq]
          have hdiff : openHalfCube n \ (⋃ r : Fin R, θ r '' openUnitCube (d r)) =
              openHalfCube n ∩ ⋂ r ∈ (Finset.univ : Finset (Fin R)),
                (openHalfCube n \ θ r '' openUnitCube (d r)) := by
            ext y; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
              Finset.mem_univ, forall_true_left]
            constructor
            · rintro ⟨hy, hnot⟩; exact ⟨hy, fun r ↦ ⟨hy, fun h ↦ hnot ⟨r, h⟩⟩⟩
            · rintro ⟨hy, hall⟩; exact ⟨hy, fun ⟨r, hr⟩ ↦ (hall r).2 hr⟩
          rw [hdiff]
          refine (IsExistentialDefinableIn.of_isQFDefinableIn
            (isQFDefinableIn_openHalfCube _ n)).inter
            (isExistentialDefinableIn_finset_biInter Finset.univ fun r _ ↦ ?_)
          refine ih_k (d r) (hd_lt r) (θ r) (hθ_map r) ?_
          exact (Set.subset_iUnion (fun r ↦ θ r '' openUnitCube (d r)) r).trans
            (hEq ▸ hψ_half)
        · -- Case 3: full rank 0 < k ≤ n with nonzero k × k minor M_I = jacobianMinor ψ I id.
          rcases hfull with ⟨hk_pos, hkn, I, x_cube, hx_cube, hM_ne⟩
          let M : (Fin k → ℝ) → ℝ := jacobianMinor ψ I id
          have hM_mem : M ∈ C k := hC.jacobianMinor_mem hψ.1 I id
          let f : (Fin k → ℝ) → (Fin k → ℝ) := fun x a ↦ ψ x (I a)
          have hf_map : IsQuasianalyticMap C f :=
            ⟨fun a ↦ hψ.1 (I a), fun x hx ↦
              Real.mem_unitCube_iff.mpr fun a ↦ Real.mem_unitCube_iff.mp (hψ.2 x hx) (I a)⟩
          let U : Set (Fin k → ℝ) := {x ∈ openUnitCube k | M x ≠ 0}
          let Z : Set (Fin k → ℝ) := {x ∈ openUnitCube k | M x = 0}
          -- Split openUnitCube k = U ∪ Z, so openHalfCube n \ ψ '' openUnitCube k
          -- = (openHalfCube n \ ψ '' U) ∩ (openHalfCube n \ ψ '' Z).
          have hsplit : openHalfCube n \ ψ '' openUnitCube k =
              (openHalfCube n \ ψ '' U) ∩ (openHalfCube n \ ψ '' Z) := by
            ext y; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_image, U, Z,
              Set.mem_ofPred_eq]
            constructor
            · rintro ⟨hy, hnot⟩
              exact ⟨⟨hy, fun ⟨x, ⟨hx, _⟩, hxy⟩ ↦ hnot ⟨x, hx, hxy⟩⟩,
                ⟨hy, fun ⟨x, ⟨hx, _⟩, hxy⟩ ↦ hnot ⟨x, hx, hxy⟩⟩⟩
            · rintro ⟨⟨hy, hnotU⟩, ⟨_, hnotZ⟩⟩
              refine ⟨hy, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
              by_cases h0 : M x = 0
              · exact hnotZ ⟨x, ⟨hx, h0⟩, hxy⟩
              · exact hnotU ⟨x, ⟨hx, h0⟩, hxy⟩
          rw [hsplit]
          -- Part A: openHalfCube n \ ψ '' Z is existential via zero-locus dim drop + ih_k.
          have hComplZ : IsExistentialDefinableIn (restrictedQuasianalyticFamily C)
              (openHalfCube n \ ψ '' Z) := by
            have hZ_qf : IsCompactQF C Z := by
              refine ((IsCompactQF.openUnitCube hC k).inter
                (IsCompactQF.eqLocus hC hM_mem (hC.const k 0))).of_eq ?_
              ext x; simp only [Z, Set.mem_inter_iff, Set.mem_ofPred_eq]
              exact ⟨fun ⟨hx, _, h0⟩ ↦ ⟨hx, h0⟩,
                fun ⟨hx, h0⟩ ↦ ⟨hx, openUnitCube_subset_unitCube k hx, h0⟩⟩
            obtain ⟨Rz, dz, α, hdz_lt, hα_map, hZ_eq⟩ :=
              hC.parametrization_of_isCompactQF_zeroLocus hdiv hZ_qf hM_mem
                ⟨x_cube, hx_cube, hM_ne⟩ (fun _ hx ↦ hx.2)
            have hψZ : ψ '' Z = ⋃ r : Fin Rz, (ψ ∘ α r) '' openUnitCube (dz r) := by
              rw [hZ_eq, Set.image_iUnion]; congr 1; ext r; rw [Set.image_comp]
            rw [hψZ]
            have hdiff : openHalfCube n \ (⋃ r : Fin Rz, (ψ ∘ α r) '' openUnitCube (dz r)) =
                openHalfCube n ∩ ⋂ r ∈ (Finset.univ : Finset (Fin Rz)),
                  (openHalfCube n \ (ψ ∘ α r) '' openUnitCube (dz r)) := by
              ext y; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
                Finset.mem_univ, forall_true_left]
              exact ⟨fun ⟨hy, hnot⟩ ↦ ⟨hy, fun r ↦ ⟨hy, fun h ↦ hnot ⟨r, h⟩⟩⟩,
                fun ⟨hy, hall⟩ ↦ ⟨hy, fun ⟨r, hr⟩ ↦ (hall r).2 hr⟩⟩
            rw [hdiff]
            refine (IsExistentialDefinableIn.of_isQFDefinableIn
              (isQFDefinableIn_openHalfCube _ n)).inter
              (isExistentialDefinableIn_finset_biInter Finset.univ fun r _ ↦ ?_)
            refine ih_k (dz r) (hdz_lt r) (ψ ∘ α r) (hψ.comp hC (hα_map r)) ?_
            have hsub : (ψ ∘ α r) '' openUnitCube (dz r) ⊆ ψ '' Z :=
              hψZ ▸ Set.subset_iUnion (fun r ↦ (ψ ∘ α r) '' openUnitCube (dz r)) r
            exact hsub.trans
              ((Set.image_mono (show Z ⊆ openUnitCube k from fun _ hx ↦ hx.1)).trans hψ_half)
          suffices hComplU : IsExistentialDefinableIn (restrictedQuasianalyticFamily C)
              (openHalfCube n \ ψ '' U) from hComplU.inter hComplZ
          -- Part B: openHalfCube n \ ψ '' U is existential.
          -- Define bad projection locus B := f '' (Real.unitCube k \ U) ∩ openHalfCube k.
          let B : Set (Fin k → ℝ) := f '' (Real.unitCube k \ U) ∩ openHalfCube k
          -- Parametrize B by finitely many QA maps θ_j : openUnitCube (db j) → openHalfCube k
          -- with every db j < k.
          have hB_param : ∃ (Rb : ℕ) (db : Fin Rb → ℕ)
              (θ : ∀ j : Fin Rb, (Fin (db j) → ℝ) → (Fin k → ℝ)),
              (∀ j, db j < k) ∧ (∀ j, IsQuasianalyticMap C (θ j)) ∧
              B = ⋃ j : Fin Rb, θ j '' openUnitCube (db j) := by
            -- Piece B1: zero locus {x ∈ unitCube k | M x = 0 ∧ f x ∈ openHalfCube k}.
            let Zc : Set (Fin k → ℝ) :=
              {x ∈ Real.unitCube k | M x = 0 ∧ f x ∈ openHalfCube k}
            have hZc_qf : IsCompactQF C Zc := by
              refine ((IsCompactQF.eqLocus hC hM_mem (hC.const k 0)).inter
                ((IsCompactQF.openHalfCube hC k).preimage_map hC hf_map)).of_eq ?_
              ext x; simp only [Zc, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
            obtain ⟨R₀, d₀, α₀, hd₀_lt, hα₀_map, hZc_eq⟩ :=
              hC.parametrization_of_isCompactQF_zeroLocus hdiv hZc_qf hM_mem
                ⟨x_cube, hx_cube, hM_ne⟩ (fun _ hx ↦ hx.2.1)
            -- Piece B2: each of the 2k facets with `f (facet w) ∈ openHalfCube k`.
            have hFac : ∀ p : Fin k × Bool,
                ∃ (Rf : ℕ) (df : Fin Rf → ℕ)
                  (β : ∀ r : Fin Rf, (Fin (df r) → ℝ) → (Fin k → ℝ)),
                  (∀ r, df r < k) ∧ (∀ r, IsQuasianalyticMap C (β r)) ∧
                  (f ∘ facetEmbed hk_pos p.1 p.2) ''
                    {w ∈ Real.unitCube (k - 1) |
                      f (facetEmbed hk_pos p.1 p.2 w) ∈ openHalfCube k} =
                    ⋃ r : Fin Rf, β r '' openUnitCube (df r) := by
              intro p
              have hfe := isQuasianalyticMap_facetEmbed hC hk_pos p.1 p.2
              have hAf_qf : IsCompactQF C
                  {w ∈ Real.unitCube (k - 1) |
                    f (facetEmbed hk_pos p.1 p.2 w) ∈ openHalfCube k} :=
                (IsCompactQF.openHalfCube hC k).preimage_map hC (hf_map.comp hC hfe)
              obtain ⟨Rf, df, γf, hdf_le, hγf_map, hAf_eq⟩ :=
                hC.parametrization_of_isCompactQF hdiv hAf_qf
              refine ⟨Rf, df, fun r ↦ f ∘ facetEmbed hk_pos p.1 p.2 ∘ γf r,
                fun r ↦ Nat.lt_of_le_of_lt (hdf_le r) (Nat.sub_lt hk_pos Nat.one_pos),
                fun r ↦ hf_map.comp hC (hfe.comp hC (hγf_map r)), ?_⟩
              rw [hAf_eq, Set.image_iUnion]; congr 1; ext r; simp only [Set.image_comp]
            choose Rf df β hdf_lt hβ_map hFac_eq using hFac
            -- Combine R₀ pieces + ∑ p, Rf p pieces into a single Fin Rb family.
            let ι := Fin R₀ ⊕ Σ p : Fin k × Bool, Fin (Rf p)
            let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
            let db₀ : ι → ℕ := fun idx ↦
              match idx with
              | .inl r => d₀ r
              | .inr ⟨p, r⟩ => df p r
            let θ₀ : ∀ idx : ι, (Fin (db₀ idx) → ℝ) → (Fin k → ℝ) := fun idx ↦
              match idx with
              | .inl r => fun w ↦ f (α₀ r w)
              | .inr ⟨p, r⟩ => β p r
            let db : Fin (Fintype.card ι) → ℕ := fun j ↦ db₀ (eι j)
            let θ : ∀ j : Fin (Fintype.card ι), (Fin (db j) → ℝ) → (Fin k → ℝ) := fun j ↦
              θ₀ (eι j)
            refine ⟨Fintype.card ι, db, θ, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
            · dsimp only [db, db₀]; cases eι j with
              | inl r => exact hd₀_lt r
              | inr pr => exact hdf_lt pr.1 pr.2
            · dsimp only [θ, θ₀, db, db₀]; cases eι j with
              | inl r => exact hf_map.comp hC (hα₀_map r)
              | inr pr => exact hβ_map pr.1 pr.2
            · have hι_eq : B = ⋃ idx : ι, θ₀ idx '' openUnitCube (db₀ idx) := by
                ext u
                simp only [B, Set.mem_inter_iff, Set.mem_image, Set.mem_sdiff, Set.mem_iUnion]
                constructor
                · rintro ⟨⟨x, ⟨hx_cube, hx_notU⟩, rfl⟩, hfx_half⟩
                  by_cases hx_open : x ∈ openUnitCube k
                  · have hMx : M x = 0 := by
                      by_contra hne; exact hx_notU ⟨hx_open, hne⟩
                    have hxZc : x ∈ Zc := ⟨hx_cube, hMx, hfx_half⟩
                    rw [hZc_eq] at hxZc
                    obtain ⟨r, w, hw, rfl⟩ := Set.mem_iUnion.mp hxZc
                    exact ⟨Sum.inl r, w, hw, rfl⟩
                  · obtain ⟨j₀, s₀, w, hw_cube, rfl⟩ :=
                      (mem_unitCube_diff_openUnitCube_iff hk_pos).mp ⟨hx_cube, hx_open⟩
                    have hmem_fac : f (facetEmbed hk_pos j₀ s₀ w) ∈
                        ⋃ r : Fin (Rf (j₀, s₀)), β (j₀, s₀) r '' openUnitCube (df (j₀, s₀) r) := by
                      rw [← hFac_eq (j₀, s₀)]
                      exact ⟨w, ⟨hw_cube, hfx_half⟩, rfl⟩
                    obtain ⟨r, v, hv, hβv⟩ := Set.mem_iUnion.mp hmem_fac
                    exact ⟨Sum.inr ⟨(j₀, s₀), r⟩, v, hv, hβv⟩
                · rintro ⟨idx, w, hw, rfl⟩
                  cases idx with
                  | inl r =>
                    have hxZc : α₀ r w ∈ Zc := by
                      rw [hZc_eq]; exact Set.mem_iUnion.mpr ⟨r, w, hw, rfl⟩
                    exact ⟨⟨_, ⟨hxZc.1, fun hxU ↦ hxU.2 hxZc.2.1⟩, rfl⟩, hxZc.2.2⟩
                  | inr pr =>
                    have hmem : β pr.1 pr.2 w ∈
                        (f ∘ facetEmbed hk_pos pr.1.1 pr.1.2) ''
                          {v ∈ Real.unitCube (k - 1) |
                            f (facetEmbed hk_pos pr.1.1 pr.1.2 v) ∈ openHalfCube k} := by
                      rw [hFac_eq pr.1]; exact Set.mem_iUnion.mpr ⟨pr.2, w, hw, rfl⟩
                    obtain ⟨v, ⟨hv_cube, hfv_half⟩, heq⟩ := hmem
                    have hx_bdry : facetEmbed hk_pos pr.1.1 pr.1.2 v ∈
                        Real.unitCube k \ openUnitCube k :=
                      (mem_unitCube_diff_openUnitCube_iff hk_pos).mpr
                        ⟨pr.1.1, pr.1.2, v, hv_cube, rfl⟩
                    exact ⟨⟨_, ⟨hx_bdry.1, fun hxU ↦ hx_bdry.2 hxU.1⟩, heq⟩,
                      by dsimp only [θ₀]; rw [← heq]; exact hfv_half⟩
              rw [hι_eq]
              ext u
              simp only [Set.mem_iUnion]
              exact ⟨fun ⟨idx, h⟩ ↦ by obtain ⟨j, rfl⟩ := eι.surjective idx; exact ⟨j, h⟩,
                fun ⟨j, h⟩ ↦ ⟨eι j, h⟩⟩
          obtain ⟨Rb, db, θ, hdb_lt, hθ_map, hB_eq⟩ := hB_param
          -- Show V := openHalfCube k \ B is existentially definable.
          let V : Set (Fin k → ℝ) := openHalfCube k \ B
          have hV_ex : IsExistentialDefinableIn (restrictedQuasianalyticFamily C) V := by
            rcases lt_or_eq_of_le hkn with hlt | rfl
            · have hB_ex : IsExistentialDefinableIn (restrictedQuasianalyticFamily C) B :=
                IsQAParametrizable.isExistentialDefinableIn ⟨Rb, db, θ, hθ_map, hB_eq⟩
              exact (IsExistentialDefinableIn.of_isQFDefinableIn
                (isQFDefinableIn_openHalfCube _ k)).inter (ih_n k hlt B hB_ex)
            · rw [show V = openHalfCube k ∩ ⋂ j ∈ (Finset.univ : Finset (Fin Rb)),
                (openHalfCube k \ θ j '' openUnitCube (db j)) from by
                  ext u; simp only [V, hB_eq, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iUnion,
                    Set.mem_iInter, Finset.mem_univ, forall_true_left]
                  exact ⟨fun ⟨hu, hnot⟩ ↦ ⟨hu, fun j ↦ ⟨hu, fun h ↦ hnot ⟨j, h⟩⟩⟩,
                    fun ⟨hu, hall⟩ ↦ ⟨hu, fun ⟨j, hj⟩ ↦ (hall j).2 hj⟩⟩]
              refine (IsExistentialDefinableIn.of_isQFDefinableIn
                (isQFDefinableIn_openHalfCube _ k)).inter
                (isExistentialDefinableIn_finset_biInter Finset.univ fun j _ ↦ ?_)
              refine ih_k (db j) (hdb_lt j) (θ j) (hθ_map j) ?_
              have hsub : θ j '' openUnitCube (db j) ⊆ B :=
                hB_eq ▸ Set.subset_iUnion (fun j ↦ θ j '' openUnitCube (db j)) j
              exact hsub.trans Set.inter_subset_right
          -- Parametrize V = ⋃ a, η a '' openUnitCube (ev a) into connected pieces P_a.
          obtain ⟨Rv, ev, η, hη_map, hV_eq⟩ :=
            (hC.isExistentialDefinableIn_iff_isQAParametrizable_of_subset hdiv
              Set.sdiff_subset).mp hV_ex
          change V = ⋃ r, η r '' openUnitCube (ev r) at hV_eq
          -- Apply the covering lemma to f on U over each connected piece P_a = η a '' openUnitCube.
          obtain ⟨Wf, hWf_open, hWf_sub, hf_cd⟩ := hf_map.smooth hC
          have hU_open : IsOpen U := by
            have hM_cont : ContinuousOn M (openUnitCube k) :=
              (hC.continuousOn_unitCube hM_mem).mono (openUnitCube_subset_unitCube k)
            exact hM_cont.isOpen_inter_preimage (isOpen_openUnitCube k) isOpen_ne
          have hf_det : ∀ x ∈ U, (jacobianMatrix f x).det ≠ 0 := fun x hx ↦ by
            have heq : (jacobianMatrix f x).det = M x := rfl
            rw [heq]; exact hx.2
          have hCov_a : ∀ a : Fin Rv, ∃ m : ℕ, ∀ u ∈ η a '' openUnitCube (ev a),
              ∃ x : Fin m → (Fin k → ℝ), Function.Injective x ∧
                (∀ r, x r ∈ U ∧ f (x r) = u) ∧ ∀ w ∈ U, f w = u → ∃ r, x r = w := by
            intro a
            have hη_cont : ContinuousOn (η a) (openUnitCube (ev a)) :=
              (continuousOn_pi.mpr fun i ↦ hC.continuousOn_unitCube ((hη_map a).1 i)).mono
                (openUnitCube_subset_unitCube (ev a))
            have hPa_conn : IsPreconnected (η a '' openUnitCube (ev a)) :=
              (isConnected_openUnitCube (ev a)).isPreconnected.image _ hη_cont
            refine exists_const_fiber_card_on_connected hWf_open hWf_sub hf_cd hU_open
              (fun _ hx ↦ hx.1) hf_det hPa_conn fun u hu x hx_cube hfx ↦ ?_
            have huV : u ∈ V := hV_eq ▸ Set.mem_iUnion.mpr ⟨a, hu⟩
            by_contra hx_notU
            exact huV.2 ⟨⟨x, ⟨hx_cube, hx_notU⟩, hfx⟩, huV.1⟩
          choose mA hmA using hCov_a
          -- For each a : Fin Rv, the complement piece over P_a is existential via fiber avoidance.
          have hOverV : ∀ a : Fin Rv,
              IsExistentialDefinableIn (restrictedQuasianalyticFamily C)
                {y : Fin n → ℝ | y ∈ openHalfCube n ∧ y ∘ I ∈ η a '' openUnitCube (ev a) ∧
                  y ∉ ψ '' U} := by
            intro a
            have hPa_ex : IsExistentialDefinableIn (restrictedQuasianalyticFamily C)
                (η a '' openUnitCube (ev a)) :=
              IsQAParametrizable.isExistentialDefinableIn
                ⟨1, fun _ ↦ ev a, fun _ ↦ η a, fun _ ↦ hη_map a, by ext u; simp⟩
            refine (isExistentialDefinableIn_fiber_avoid (m := mA a) I hψ hM_mem hPa_ex).of_eq ?_
            ext y
            simp only [Set.mem_ofPred_eq, Set.mem_image]
            refine and_congr_right fun _ ↦ and_congr_right fun hyP ↦ ?_
            obtain ⟨x₀, hx₀_inj, hx₀_mem, hx₀_surj⟩ := hmA a (y ∘ I) hyP
            constructor
            · rintro ⟨x, hx_inj, hx_each⟩ ⟨w, hwU, hwy⟩
              -- x maps Fin (mA a) injectively into the mA a-element fiber; hence w = x r.
              have hfx : ∀ r, ∃ s, x₀ s = x r := fun r ↦
                hx₀_surj (x r) ⟨(hx_each r).1, (hx_each r).2.1⟩ (funext (hx_each r).2.2.1)
              choose g hg using hfx
              have hg_inj : Function.Injective g := fun r₁ r₂ h ↦
                hx_inj ((hg r₁).symm.trans ((congrArg x₀ h).trans (hg r₂)))
              have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
              obtain ⟨s, hsw⟩ := hx₀_surj w hwU (funext fun c ↦ congrFun hwy (I c))
              obtain ⟨r, rfl⟩ := hg_surj s
              exact (hx_each r).2.2.2 ((congrArg ψ ((hg r).symm.trans hsw)).trans hwy)
            · intro hnot
              refine ⟨x₀, hx₀_inj, fun r ↦ ⟨(hx₀_mem r).1.1, (hx₀_mem r).1.2,
                fun c ↦ congrFun (hx₀_mem r).2 c, fun heq ↦ hnot ⟨x₀ r, (hx₀_mem r).1, heq⟩⟩⟩
          -- For each j : Fin Rb, build Θ_j : openUnitCube (db j + (n - k)) → openHalfCube n
          -- and apply outer IH ih_n at dimension db j + (n - k) < n!
          obtain ⟨eCoord, heCoord⟩ := exists_compl_embedding hkn I
          have hψU_ex : IsExistentialDefinableIn (restrictedQuasianalyticFamily C) (ψ '' U) := by
            have hU_ex : IsExistentialDefinableIn (restrictedQuasianalyticFamily C) U :=
              IsExistentialDefinableIn.of_isQFDefinableIn
                (((isQFDefinableIn_openUnitCube _ k).inter
                  ((IsQFDefinableIn.eqLocus
                    (IsTermFun.of_mem (indicator_unitCube_mem_restrictedQuasianalyticFamily hM_mem))
                    IsTermFun.zero).compl)).of_eq (by
                      ext x; simp only [U, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
                      refine and_congr_right fun hx ↦ ?_
                      rw [Set.indicator_of_mem (openUnitCube_subset_unitCube k hx)]))
            exact isExistentialDefinableIn_image_qaMap hψ (fun _ hx ↦ hx.1) hU_ex
          have hOverB : ∀ j : Fin Rb,
              IsExistentialDefinableIn (restrictedQuasianalyticFamily C)
                {y : Fin n → ℝ | y ∈ openHalfCube n ∧ y ∘ I ∈ θ j '' openUnitCube (db j) ∧
                  y ∉ ψ '' U} := by
            intro j
            let dj : ℕ := db j + (n - k)
            have hdj_lt : dj < n := by have := hdb_lt j; omega
            let Θ : (Fin dj → ℝ) → (Fin n → ℝ) := fun z i ↦
              match eCoord.symm i with
              | .inl a => θ j (z ∘ Fin.castAdd (n - k)) a
              | .inr b => (1 / 2 : ℝ) * z (Fin.natAdd (db j) b)
            have hΘ_map : IsQuasianalyticMap C Θ := by
              refine ⟨fun i ↦ ?_, fun z hz ↦ Real.mem_unitCube_iff.mpr fun i ↦ ?_⟩
              · dsimp only [Θ]
                cases eCoord.symm i with
                | inl a =>
                  exact hC.comp ((hθ_map j).1 a)
                    (IsQuasianalyticMap.coord hC (Fin.castAdd (n - k))).1
                    (IsQuasianalyticMap.coord hC (Fin.castAdd (n - k))).2
                | inr b =>
                  exact hC.mul (hC.const dj (1 / 2)) (hC.proj (Fin.natAdd (db j) b))
              · dsimp only [Θ]
                cases eCoord.symm i with
                | inl a =>
                  exact Real.mem_unitCube_iff.mp
                    ((hθ_map j).2 (z ∘ Fin.castAdd (n - k))
                      (Real.mem_unitCube_iff.mpr fun c ↦ Real.mem_unitCube_iff.mp hz _)) a
                | inr b =>
                  have hb := Real.mem_unitCube_iff.mp hz (Fin.natAdd (db j) b)
                  constructor <;> linarith
            let Tj : Set (Fin dj → ℝ) := {z | z ∈ openUnitCube dj ∧ Θ z ∈ ψ '' U}
            have hTj_ex : IsExistentialDefinableIn (restrictedQuasianalyticFamily C) Tj :=
              isExistentialDefinableIn_preimage_qaMap hΘ_map hψU_ex
            have hDiff_ex : IsExistentialDefinableIn (restrictedQuasianalyticFamily C)
                (openUnitCube dj \ Tj) :=
              (IsExistentialDefinableIn.of_isQFDefinableIn
                (isQFDefinableIn_openUnitCube _ dj)).inter (ih_n dj hdj_lt Tj hTj_ex)
            refine (isExistentialDefinableIn_image_qaMap hΘ_map Set.sdiff_subset hDiff_ex).of_eq ?_
            have hθj_half : θ j '' openUnitCube (db j) ⊆ openHalfCube k :=
              (hB_eq ▸ Set.subset_iUnion (fun j ↦ θ j '' openUnitCube (db j)) j).trans
                Set.inter_subset_right
            ext y
            simp only [Set.mem_image, Set.mem_sdiff, Tj, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨z, ⟨hz_open, hnotTj⟩, rfl⟩
              have hw_open : z ∘ Fin.castAdd (n - k) ∈ openUnitCube (db j) :=
                mem_openUnitCube_iff.mpr fun c ↦ mem_openUnitCube_iff.mp hz_open _
              have hθw_half : θ j (z ∘ Fin.castAdd (n - k)) ∈ openHalfCube k :=
                hθj_half ⟨_, hw_open, rfl⟩
              refine ⟨mem_openHalfCube_iff.mpr fun i ↦ ?_,
                ⟨z ∘ Fin.castAdd (n - k), hw_open, funext fun a ↦ ?_⟩,
                fun hmem ↦ hnotTj ⟨hz_open, hmem⟩⟩
              · dsimp only [Θ]
                cases h : eCoord.symm i with
                | inl a => exact mem_openHalfCube_iff.mp hθw_half a
                | inr b =>
                  have hb := mem_openUnitCube_iff.mp hz_open (Fin.natAdd (db j) b)
                  constructor <;> linarith
              · dsimp only [Function.comp_apply, Θ]
                rw [← heCoord a, eCoord.symm_apply_apply]
            · rintro ⟨hy_half, ⟨w, hw_open, hw_eq⟩, hy_notU⟩
              let v : Fin (n - k) → ℝ := fun b ↦ 2 * y (eCoord (Sum.inr b))
              have hv_open : v ∈ openUnitCube (n - k) := mem_openUnitCube_iff.mpr fun b ↦ by
                have hb := mem_openHalfCube_iff.mp hy_half (eCoord (Sum.inr b))
                dsimp only [v]; constructor <;> linarith
              let z : Fin dj → ℝ := Fin.append w v
              have hz_open : z ∈ openUnitCube dj := mem_openUnitCube_iff.mpr fun idx ↦
                Fin.addCases
                  (fun a ↦ by simpa [z] using mem_openUnitCube_iff.mp hw_open a)
                  (fun b ↦ by simpa [z] using mem_openUnitCube_iff.mp hv_open b) idx
              have hΘz : Θ z = y := funext fun i ↦ by
                dsimp only [Θ]
                cases h : eCoord.symm i with
                | inl a =>
                  have hi : i = I a := by
                    rw [← heCoord a, ← h, eCoord.apply_symm_apply]
                  have hzw : z ∘ Fin.castAdd (n - k) = w := funext (Fin.append_left w v)
                  rw [hzw, hi]
                  exact congrFun hw_eq a
                | inr b =>
                  have hi : eCoord (Sum.inr b) = i := by
                    rw [← h, eCoord.apply_symm_apply]
                  simp only [z, Fin.append_right, v, hi]; ring
              exact ⟨z, ⟨hz_open, fun h ↦ hy_notU (hΘz ▸ h.2)⟩, hΘz⟩
          -- Combine all V-pieces and B-pieces to equal openHalfCube n \ ψ '' U!
          have hUnion : openHalfCube n \ ψ '' U =
              (⋃ a ∈ (Finset.univ : Finset (Fin Rv)),
                {y : Fin n → ℝ | y ∈ openHalfCube n ∧ y ∘ I ∈ η a '' openUnitCube (ev a) ∧
                  y ∉ ψ '' U}) ∪
              (⋃ j ∈ (Finset.univ : Finset (Fin Rb)),
                {y : Fin n → ℝ | y ∈ openHalfCube n ∧ y ∘ I ∈ θ j '' openUnitCube (db j) ∧
                  y ∉ ψ '' U}) := by
            ext y
            simp only [Set.mem_sdiff, Set.mem_union, Set.mem_iUnion, Finset.mem_univ,
              exists_true_left, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨hy_half, hy_notU⟩
              have hyI_half : y ∘ I ∈ openHalfCube k :=
                mem_openHalfCube_iff.mpr fun a ↦ mem_openHalfCube_iff.mp hy_half (I a)
              by_cases hyB : y ∘ I ∈ B
              · right
                rw [hB_eq] at hyB
                obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyB
                exact ⟨j, hy_half, hj, hy_notU⟩
              · left
                have hyV : y ∘ I ∈ V := ⟨hyI_half, hyB⟩
                rw [hV_eq] at hyV
                obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hyV
                exact ⟨a, hy_half, ha, hy_notU⟩
            · rintro (⟨_, hy_half, _, hy_notU⟩ | ⟨_, hy_half, _, hy_notU⟩) <;>
                exact ⟨hy_half, hy_notU⟩
          rw [hUnion]
          exact (isExistentialDefinableIn_finset_biUnion' Finset.univ fun a _ ↦ hOverV a).union
            (isExistentialDefinableIn_finset_biUnion' Finset.univ fun j _ ↦ hOverB j)
    -- Now conclude for arbitrary existentially definable S ⊆ ℝ^n!
    intro S hS
    obtain ⟨R, k, ψ, hψ_map, hS_eq⟩ :=
      (hC.isExistentialDefinableIn_iff_isQAParametrizable hdiv).mp hS
    have hCompl_img : IsExistentialDefinableIn (restrictedQuasianalyticFamily C)
        (compactifyPi '' Sᶜ) := by
      rw [compactifyPi_image_compl, hS_eq]
      have hdiff : openHalfCube n \ (⋃ r : Fin R, ψ r '' openUnitCube (k r)) =
          openHalfCube n ∩ ⋂ r ∈ (Finset.univ : Finset (Fin R)),
            (openHalfCube n \ ψ r '' openUnitCube (k r)) := by
        ext y; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
          Finset.mem_univ, forall_true_left]
        exact ⟨fun ⟨hy, hnot⟩ ↦ ⟨hy, fun r ↦ ⟨hy, fun h ↦ hnot ⟨r, h⟩⟩⟩,
          fun ⟨hy, hall⟩ ↦ ⟨hy, fun ⟨r, hr⟩ ↦ (hall r).2 hr⟩⟩
      rw [hdiff]
      refine (IsExistentialDefinableIn.of_isQFDefinableIn
        (isQFDefinableIn_openHalfCube _ n)).inter
        (isExistentialDefinableIn_finset_biInter Finset.univ fun r _ ↦ ?_)
      refine hSingle (k r) (ψ r) (hψ_map r) ?_
      have hsub : ψ r '' openUnitCube (k r) ⊆ compactifyPi '' S :=
        hS_eq ▸ Set.subset_iUnion (fun r ↦ ψ r '' openUnitCube (k r)) r
      exact hsub.trans (fun _ ⟨x, _, hxu⟩ ↦ hxu ▸ compactifyPi_mem_openHalfCube x)
    refine (IsExistentialDefinableIn.preimage_compactifyPi hCompl_img).of_eq ?_
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ compactifyPi_injective n hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- **Existential definable-set elimination** for `restrictedQuasianalyticFamily C`: every
`ℝ`-definable set in `realExpansion (restrictedQuasianalyticFamily C)` is existentially definable.
-/
theorem hasExistentialDefinableElimination_restrictedQuasianalytic (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) :
    HasExistentialDefinableElimination (restrictedQuasianalyticFamily C) :=
  hasExistentialDefinableElimination_iff_compl_closed.mpr
    (hC.compl_closed_restrictedQuasianalytic hdiv)

end IsQuasianalyticClass

end Real
