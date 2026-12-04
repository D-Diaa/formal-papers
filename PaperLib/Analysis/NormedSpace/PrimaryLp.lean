module

public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import PaperLib.Analysis.HarmonicAnalysis.WalshRademacher
public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Reflexive

/-!
# Primary Banach Spaces, $L^p[0, 1]$, and Complemented Hilbert Embeddings

This module develops the theory of primary normed and Banach spaces together with the structural
background on $L^p([0, 1])$ for $1 < p < \infty$ under standard Lean axioms:

1. **Primary normed spaces** (`NormedSpace.IsPrimary`): a normed space `X` over `𝕜` is *primary*
   if for every topological direct-sum decomposition `X = U ⊕ V` into closed submodules `U` and
   `V`, at least one summand is topologically isomorphic to `X`. We provide `_def`, `_iff`,
   isomorphic invariance (`NormedSpace.isPrimary_congr`), and positive and negative witnesses:
   one-dimensional spaces (`NormedSpace.isPrimary_of_finrank_eq_one`), the separable Hilbert
   sequence space `ℓ²(ℕ, 𝕜)` (`NormedSpace.isPrimary_lp_two`), and the non-primary direct sum
   `ℓ¹(ℕ, 𝕜) × C₀(ℕ, 𝕜)` (`NormedSpace.not_isPrimary_lp_one_prod_zeroAtInfty`).
2. **The space `L^p[0, 1]` and Rademacher complemented Hilbert embedding**:
   `MeasureTheory.lpUnitInterval 𝕜 p` is `MeasureTheory.Lp 𝕜 p (volume.restrict (Set.Icc 0 1))`.
   We prove that it is infinite-dimensional for `1 ≤ p ≤ ∞`
   (`MeasureTheory.not_finiteDimensional_lpUnitInterval`) and construct a complemented topological
   embedding of `ℓ²(ℕ, 𝕜)` into `MeasureTheory.lpUnitInterval 𝕜 p` for `1 < p < ∞` via the
   Rademacher functions and scalar Khintchine inequalities (`Kahane.lean`) paired with the
   Hölder-conjugate dual projection.

## Main declarations

- `NormedSpace.IsPrimary`, `NormedSpace.isPrimary_def`, `NormedSpace.isPrimary_iff`,
  `NormedSpace.IsPrimary.of_continuousLinearEquiv`, `NormedSpace.isPrimary_congr`
- `NormedSpace.isPrimary_of_finrank_eq_one`, `NormedSpace.isPrimary_lp_two`,
  `NormedSpace.not_isPrimary_lp_one_prod_zeroAtInfty`
- `MeasureTheory.lpUnitInterval`, `MeasureTheory.lpUnitInterval_def`,
  `MeasureTheory.rademacherScalar`, `MeasureTheory.rademacherScalar_def`,
  `MeasureTheory.memLp_rademacherScalar`, `MeasureTheory.rademacherLp`,
  `MeasureTheory.rademacherLp_def`, `MeasureTheory.linearIndependent_rademacherLp`,
  `MeasureTheory.not_finiteDimensional_lpUnitInterval`, `MeasureTheory.rademacherLpEmbed`,
  `MeasureTheory.rademacherLpEmbed_single_one`, `MeasureTheory.norm_rademacherLpEmbed_bounds`,
  `MeasureTheory.rademacherLpProj`, `MeasureTheory.rademacherLpProj_comp_rademacherLpEmbed`,
  `MeasureTheory.rademacherLpProj_rademacherLpEmbed`,
  `MeasureTheory.closedComplemented_range_rademacherLpEmbed`,
  `MeasureTheory.exists_closedComplemented_equiv_lp_two_lpUnitInterval`
-/

public section

noncomputable section

open Filter Finset MeasureTheory Module Set Submodule Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal lp ZeroAtInfty

/-! ### Section 1: Primary Normed Spaces and Witnesses (under standard Lean axioms) -/

namespace NormedSpace

section Defs

variable (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A normed space `X` over `𝕜` is **primary** if for every topological direct-sum decomposition
`X = U ⊕ V` into closed subspaces `U` and `V`, at least one of `U` or `V` is topologically
linearly equivalent to `X`. -/
def IsPrimary : Prop :=
  ∀ U V : Submodule 𝕜 X, IsClosed (U : Set X) → IsClosed (V : Set X) → U.IsTopCompl V →
    Nonempty (U ≃L[𝕜] X) ∨ Nonempty (V ≃L[𝕜] X)

end Defs

section Basic

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Defining formula for `NormedSpace.IsPrimary`. -/
theorem isPrimary_def :
    IsPrimary 𝕜 X =
      ∀ U V : Submodule 𝕜 X, IsClosed (U : Set X) → IsClosed (V : Set X) → U.IsTopCompl V →
        Nonempty (U ≃L[𝕜] X) ∨ Nonempty (V ≃L[𝕜] X) :=
  (rfl)

/-- Equivalence characterization of `NormedSpace.IsPrimary`. -/
@[simp, grind =]
theorem isPrimary_iff :
    IsPrimary 𝕜 X ↔
      ∀ U V : Submodule 𝕜 X, IsClosed (U : Set X) → IsClosed (V : Set X) → U.IsTopCompl V →
        Nonempty (U ≃L[𝕜] X) ∨ Nonempty (V ≃L[𝕜] X) :=
  Iff.rfl

private theorem isTopCompl_comap {U V : Submodule 𝕜 Y} (e : X ≃L[𝕜] Y)
    (hUV : U.IsTopCompl V) : (U.comap e.toLinearMap).IsTopCompl (V.comap e.toLinearMap) := by
  let U₀ := U.comap e.toLinearMap
  let V₀ := V.comap e.toLinearMap
  have hcompl : IsCompl U₀ V₀ := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro x hx
      rw [Submodule.mem_inf] at hx
      have hdisj : U ⊓ V = ⊥ := hUV.isCompl.disjoint.eq_bot
      have he : e x ∈ (U ⊓ V : Submodule 𝕜 Y) := hx
      rw [hdisj, Submodule.mem_bot] at he
      rw [Submodule.mem_bot]
      exact e.injective (he.trans e.map_zero.symm)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hcod : U ⊔ V = ⊤ := hUV.isCompl.codisjoint.eq_top
      have hx : e x ∈ (U ⊔ V : Submodule 𝕜 Y) := by rw [hcod]; trivial
      rcases Submodule.mem_sup.1 hx with ⟨u, hu, v, hv, huv⟩
      refine Submodule.mem_sup.2 ⟨e.symm u, ?_, e.symm v, ?_, ?_⟩
      · simpa [U₀] using hu
      · simpa [V₀] using hv
      · apply e.injective
        simp [huv]
  rw [hcompl.isTopCompl_iff_projectionOnto]
  let P : X →L[𝕜] U₀ :=
    (e.ofSubmodule' U).symm.toContinuousLinearMap.comp
      ((U.projectionOntoL V hUV).comp e.toContinuousLinearMap)
  have hP : (P : X → U₀) = U₀.projectionOnto V₀ hcompl := by
    ext x
    have hUVx : (U.projectionOntoL V hUV (e x) : Y) +
        (V.projectionOntoL U hUV.symm (e x) : Y) = e x :=
      Submodule.projectionL_add_projectionL_eq_self hUV (e x)
    have hPx : e (P x : X) = (U.projectionOntoL V hUV (e x) : Y) := by
      change e (e.symm (U.projectionOntoL V hUV (e x) : Y)) = _
      rw [e.apply_symm_apply]
    have hsub : x - (P x : X) ∈ V₀ := by
      change e (x - (P x : X)) ∈ V
      rw [map_sub, hPx]
      nth_rw 1 [← hUVx]
      rw [add_sub_cancel_left]
      exact (V.projectionOntoL U hUV.symm (e x)).2
    have hproj : U₀.projectionOnto V₀ hcompl x = P x := by
      have hid : U₀.projectionOnto V₀ hcompl (P x : X) = P x :=
        Submodule.projectionOnto_apply_left hcompl (P x)
      have hker : U₀.projectionOnto V₀ hcompl (x - (P x : X)) = 0 :=
        Submodule.projectionOnto_apply_right hcompl ⟨x - (P x : X), hsub⟩
      have hsum : (P x : X) + (x - (P x : X)) = x := by abel
      calc U₀.projectionOnto V₀ hcompl x
          = U₀.projectionOnto V₀ hcompl ((P x : X) + (x - (P x : X))) := by rw [hsum]
        _ = U₀.projectionOnto V₀ hcompl (P x : X) +
              U₀.projectionOnto V₀ hcompl (x - (P x : X)) := map_add _ _ _
        _ = P x := by rw [hid, hker, add_zero]
    exact congrArg Subtype.val hproj.symm
  rw [← hP]
  exact P.continuous

/-- Primarity is preserved by continuous linear equivalences. -/
theorem IsPrimary.of_continuousLinearEquiv (hX : IsPrimary 𝕜 X) (e : X ≃L[𝕜] Y) :
    IsPrimary 𝕜 Y := by
  intro U V hU hV hUV
  let U₀ := U.comap e.toLinearMap
  let V₀ := V.comap e.toLinearMap
  have hUV₀ : U₀.IsTopCompl V₀ := isTopCompl_comap e hUV
  rcases hX U₀ V₀ (hU.preimage e.continuous) (hV.preimage e.continuous) hUV₀ with ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
  · exact Or.inl ⟨(e.ofSubmodule' U).symm.trans (f.trans e)⟩
  · exact Or.inr ⟨(e.ofSubmodule' V).symm.trans (g.trans e)⟩

/-- Continuous linear equivalences preserve primarity in both directions. -/
theorem isPrimary_congr (e : X ≃L[𝕜] Y) : IsPrimary 𝕜 X ↔ IsPrimary 𝕜 Y :=
  ⟨fun h ↦ h.of_continuousLinearEquiv e, fun h ↦ h.of_continuousLinearEquiv e.symm⟩

/-- Every `1`-dimensional normed space over a complete nontrivially normed field is primary. -/
theorem isPrimary_of_finrank_eq_one [CompleteSpace 𝕜] (hdim : Module.finrank 𝕜 X = 1) :
    IsPrimary 𝕜 X := by
  have : FiniteDimensional 𝕜 X := Module.finite_of_finrank_pos (hdim ▸ zero_lt_one)
  intro U V _ _ hUV
  have hle : Module.finrank 𝕜 U ≤ 1 := hdim ▸ Submodule.finrank_le U
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h0 | h1
  · have hUbot : U = ⊥ := Submodule.finrank_eq_zero.1 h0
    have hVtop : V = ⊤ := by
      have hcod := hUV.isCompl.codisjoint.eq_top
      rwa [hUbot, bot_sup_eq] at hcod
    exact Or.inr ⟨(ContinuousLinearEquiv.ofEq V ⊤ hVtop).trans
      ((Submodule.topEquiv (R := 𝕜) (M := X)).toContinuousLinearEquiv)⟩
  · have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq (h1.trans hdim.symm)
    exact Or.inl ⟨(ContinuousLinearEquiv.ofEq U ⊤ hUtop).trans
      ((Submodule.topEquiv (R := 𝕜) (M := X)).toContinuousLinearEquiv)⟩

end Basic

section HilbertPrimary

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem countable_of_orthonormal_separable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [TopologicalSpace.SeparableSpace H] {w : Set H}
    (hw : Orthonormal 𝕜 ((↑) : w → H)) : Countable w := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have : Countable D := hDc.to_subtype
  have hchoose : ∀ x : w, ∃ d : D, dist (x : H) d < (1 / 2 : ℝ) := fun x ↦ by
    obtain ⟨d, hdD, hdx⟩ := Metric.mem_closure_iff.1 (hDd (x : H)) (1 / 2) (by norm_num)
    exact ⟨⟨d, hdD⟩, hdx⟩
  choose f hf using hchoose
  refine Function.Injective.countable (f := f) fun x y hxy ↦ ?_
  by_contra hne
  have hinner0 : ⟪(x : H), (y : H)⟫_𝕜 = 0 := hw.2 hne
  have hnorm_sq : ‖(x : H) - (y : H)‖ ^ 2 = 2 := by
    have hpyth := norm_sub_sq (𝕜 := 𝕜) (x : H) (y : H)
    rw [hw.1 x, hw.1 y, hinner0, map_zero] at hpyth
    linarith
  have htri : dist (x : H) (y : H) ≤ dist (x : H) (f x) + dist (y : H) (f y) := by
    rw [hxy]
    exact dist_triangle_right (x : H) (y : H) (f y : H)
  have hlt : ‖(x : H) - (y : H)‖ < 1 := by
    rw [← dist_eq_norm]
    calc dist (x : H) (y : H) ≤ dist (x : H) (f x) + dist (y : H) (f y) := htri
      _ < 1 / 2 + 1 / 2 := add_lt_add (hf x) (hf y)
      _ = 1 := by norm_num
  nlinarith [norm_nonneg ((x : H) - (y : H))]

private noncomputable def reindexLpTwo {ι κ : Type*} (e : ι ≃ κ) :
    lp (fun _ : ι ↦ 𝕜) 2 ≃ₗᵢ[𝕜] lp (fun _ : κ ↦ 𝕜) 2 := by
  let fwdMem : ∀ x : lp (fun _ : ι ↦ 𝕜) 2, Memℓp (x ∘ e.symm) 2 := fun x ↦ by
    have hinj : (Set.univ : Set κ).InjOn e.symm := fun _ _ _ _ h ↦ e.symm.injective h
    have hm := Memℓp.indicator_comp (lp.memℓp x) hinj
    rwa [Set.indicator_univ] at hm
  let invMem : ∀ y : lp (fun _ : κ ↦ 𝕜) 2, Memℓp (y ∘ e) 2 := fun y ↦ by
    have hinj : (Set.univ : Set ι).InjOn e := fun _ _ _ _ h ↦ e.injective h
    have hm := Memℓp.indicator_comp (lp.memℓp y) hinj
    rwa [Set.indicator_univ] at hm
  let eqv : lp (fun _ : ι ↦ 𝕜) 2 ≃ₗ[𝕜] lp (fun _ : κ ↦ 𝕜) 2 :=
    { toFun := fun x ↦ ⟨x ∘ e.symm, fwdMem x⟩
      invFun := fun y ↦ ⟨y ∘ e, invMem y⟩
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext k; simp
      map_add' := fun x y ↦ by ext k; rfl
      map_smul' := fun c x ↦ by ext k; rfl }
  refine LinearIsometryEquiv.ofBounds eqv (fun x ↦ ?_) (fun y ↦ ?_)
  · refine lp.norm_le_of_forall_eq_indicator_comp (p := 2)
      (s := Set.univ) (g := e.symm) (fun _ _ _ _ h ↦ e.symm.injective h) fun k ↦ ?_
    rw [Set.indicator_univ]
    rfl
  · refine lp.norm_le_of_forall_eq_indicator_comp (p := 2)
      (s := Set.univ) (g := e) (fun _ _ _ _ h ↦ e.injective h) fun i ↦ ?_
    rw [Set.indicator_univ]
    rfl

private theorem not_finiteDimensional_lp_two :
    ¬ FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := fun _ ↦
  Module.Finite.not_linearIndependent_of_infinite _
    (lp.linearIndependent_single_one (𝕜 := 𝕜) (ι := ℕ) (p := 2))

private theorem equiv_lp_two_of_hilbert_infinite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional 𝕜 H) : Nonempty (H ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis 𝕜 H
  have hw_ortho : Orthonormal 𝕜 ((↑) : w → H) := by simpa [hb] using b.orthonormal
  have hw_cnt : Countable w := countable_of_orthonormal_separable hw_ortho
  have hw_inf : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : FiniteDimensional 𝕜 (lp (fun _ : w ↦ 𝕜) 2) := by
      let : Fintype w := Fintype.ofFinite w
      exact (lpPiLpₗᵢ (fun _ : w ↦ 𝕜) 𝕜 (p := 2)).symm.toLinearEquiv.finiteDimensional
    exact hH (b.repr.toLinearEquiv.symm.finiteDimensional)
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := w) (β := ℕ)
  exact ⟨(b.repr.trans (reindexLpTwo e)).toContinuousLinearEquiv⟩

/-- Every infinite-dimensional separable Hilbert sequence space `ℓ²(ℕ, 𝕜)` over `ℝ` or `ℂ` is
primary. -/
theorem isPrimary_lp_two : IsPrimary 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    lp.separableSpace ENNReal.ofNat_ne_top
  intro U V hU hV hUV
  have : CompleteSpace U := hU.completeSpace_coe
  have : CompleteSpace V := hV.completeSpace_coe
  by_cases hUfin : FiniteDimensional 𝕜 U
  · by_cases hVfin : FiniteDimensional 𝕜 V
    · exfalso
      have hprod : FiniteDimensional 𝕜 (U × V) := inferInstance
      exact not_finiteDimensional_lp_two
        ((U.prodEquivOfIsTopCompl V hUV).toLinearEquiv.finiteDimensional)
    · exact Or.inr (equiv_lp_two_of_hilbert_infinite hVfin)
  · exact Or.inl (equiv_lp_two_of_hilbert_infinite hUfin)

end HilbertPrimary

section ProdNonPrimary

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem not_separableSpace_lp_top :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ 𝕜) ∞) := fun _ ↦ by
  classical
  let indSeq : Set ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞ := fun A ↦
    ⟨fun n ↦ if n ∈ A then (1 : 𝕜) else 0, memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      by_cases hn : n ∈ A <;> simp [hn]⟩⟩
  have hsep : ∀ A B : Set ℕ, A ≠ B → (1 : ℝ) ≤ dist (indSeq A) (indSeq B) := by
    intro A B hne
    have hdiff : ∃ n, (n ∈ A) ≠ (n ∈ B) := by
      by_contra hall
      push Not at hall
      exact hne (Set.ext fun n ↦ iff_of_eq (hall n))
    obtain ⟨n, hn⟩ := hdiff
    rw [dist_eq_norm]
    refine le_trans ?_ (lp.norm_apply_le_norm ENNReal.top_ne_zero (indSeq A - indSeq B) n)
    change (1 : ℝ) ≤ ‖(if n ∈ A then (1 : 𝕜) else 0) - (if n ∈ B then (1 : 𝕜) else 0)‖
    by_cases hA : n ∈ A <;> by_cases hB : n ∈ B
    · exact absurd (by simp [hA, hB]) hn
    · simp [hA, hB]
    · simp [hA, hB]
    · exact absurd (by simp [hA, hB]) hn
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (lp (fun _ : ℕ ↦ 𝕜) ∞)
  have : Countable D := hDc.to_subtype
  have hball : ∀ A : Set ℕ, ∃ d : D, dist (indSeq A) d < (1 / 2 : ℝ) := fun A ↦ by
    obtain ⟨d, hdD, hdA⟩ := Metric.mem_closure_iff.1 (hDd (indSeq A)) (1 / 2) (by norm_num)
    exact ⟨⟨d, hdD⟩, hdA⟩
  choose φ hφ using hball
  have hφ_inj : Function.Injective φ := by
    intro A B hAB
    by_contra hne
    have h1 := hsep A B hne
    have htri : dist (indSeq A) (indSeq B) ≤
        dist (indSeq A) (φ A) + dist (indSeq B) (φ B) := by
      rw [hAB]
      exact dist_triangle_right _ _ _
    linarith [hφ A, hφ B]
  have hcnt : Countable (Set ℕ) := hφ_inj.countable
  obtain ⟨ψ, hψ⟩ := exists_injective_nat (Set ℕ)
  exact Function.cantor_injective ψ hψ

private theorem isEmpty_continuousLinearEquiv_lp_one_prod_c0 :
    IsEmpty (lp (fun _ : ℕ ↦ 𝕜) 1 ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 × C₀(ℕ, 𝕜)) := by
  refine ⟨fun e ↦ ?_⟩
  let j : C₀(ℕ, 𝕜) →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) C₀(ℕ, 𝕜))
  have hj_weak : Tendsto (fun n : ℕ ↦ toWeakSpace 𝕜 _ (j (ZeroAtInftyContinuousMap.single n 1)))
      atTop (𝓝 (toWeakSpace 𝕜 _ 0)) := by
    have hcof : Tendsto (fun n : ℕ ↦ toWeakSpace 𝕜 C₀(ℕ, 𝕜) (ZeroAtInftyContinuousMap.single n 1))
        atTop (𝓝 (toWeakSpace 𝕜 C₀(ℕ, 𝕜) 0)) := by
      simpa only [Nat.cofinite_eq_atTop] using
        (ZeroAtInftyContinuousMap.tendsto_toWeakSpace_single_one_cofinite (𝕜 := 𝕜) (ι := ℕ))
    refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun f ↦ ?_
    have hfc : Tendsto (fun n : ℕ ↦ (f.comp j) (ZeroAtInftyContinuousMap.single n 1))
        atTop (𝓝 ((f.comp j) 0)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hcof (f.comp j)
    simpa [map_zero] using hfc
  have hj_norm : Tendsto (fun n : ℕ ↦ j (ZeroAtInftyContinuousMap.single n 1)) atTop (𝓝 0) :=
    lp.tendsto_of_tendsto_toWeakSpace_one hj_weak
  have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖j (ZeroAtInftyContinuousMap.single n 1)‖)
      atTop (𝓝 0) := by
    simpa using hj_norm.norm
  have hpos : ∀ n : ℕ, (1 : ℝ) ≤ ‖(e : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜]
      lp (fun _ : ℕ ↦ 𝕜) 1 × C₀(ℕ, 𝕜))‖ * ‖j (ZeroAtInftyContinuousMap.single n 1)‖ := fun n ↦ by
    have heq : (e (j (ZeroAtInftyContinuousMap.single n 1))).2 =
        ZeroAtInftyContinuousMap.single n (1 : 𝕜) := by
      simp [j]
    calc (1 : ℝ) = ‖ZeroAtInftyContinuousMap.single n (1 : 𝕜)‖ := by
          simp [ZeroAtInftyContinuousMap.norm_single]
      _ = ‖(e (j (ZeroAtInftyContinuousMap.single n 1))).2‖ := by rw [heq]
      _ ≤ ‖e (j (ZeroAtInftyContinuousMap.single n 1))‖ := le_max_right _ _
      _ ≤ ‖(e : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 × C₀(ℕ, 𝕜))‖ *
            ‖j (ZeroAtInftyContinuousMap.single n 1)‖ :=
          (e : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 × C₀(ℕ, 𝕜)).le_opNorm _
  have hlim0 : Tendsto (fun n : ℕ ↦ ‖(e : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜]
      lp (fun _ : ℕ ↦ 𝕜) 1 × C₀(ℕ, 𝕜))‖ * ‖j (ZeroAtInftyContinuousMap.single n 1)‖)
      atTop (𝓝 0) := by
    simpa using hnorm_tend.const_mul _
  exact absurd (le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 (Eventually.of_forall hpos))
    (by norm_num)

private theorem isEmpty_continuousLinearEquiv_c0_prod_lp_one :
    IsEmpty (C₀(ℕ, 𝕜) ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 × C₀(ℕ, 𝕜)) := by
  refine ⟨fun e ↦ not_separableSpace_lp_top (𝕜 := 𝕜) ?_⟩
  let q : lp (fun _ : ℕ ↦ 𝕜) 1 × C₀(ℕ, 𝕜) →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
    ContinuousLinearMap.fst 𝕜 _ _
  let j : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜) :=
    (ContinuousLinearMap.precomp 𝕜 (q.comp e.toContinuousLinearMap)).comp
      (lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top).toContinuousLinearEquiv.toContinuousLinearMap
  have hbound : ∀ x : lp (fun _ : ℕ ↦ 𝕜) ∞,
      ‖x‖ ≤ ‖(e.symm : lp (fun _ : ℕ ↦ 𝕜) 1 × C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜))‖ * ‖j x‖ := fun x ↦ by
    let φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top x
    have hnorm_φ : ‖φ‖ = ‖x‖ := (lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top).norm_map x
    rw [← hnorm_φ]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have hval : φ u = (j x) (e.symm (u, 0)) := by
      simp [j, φ, q]
    rw [hval]
    calc ‖(j x) (e.symm (u, 0))‖ ≤ ‖j x‖ * ‖e.symm (u, 0)‖ := (j x).le_opNorm _
      _ ≤ ‖j x‖ * (‖(e.symm : lp (fun _ : ℕ ↦ 𝕜) 1 × C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜))‖ *
            ‖(u, (0 : C₀(ℕ, 𝕜)))‖) := by
          gcongr
          exact (e.symm : lp (fun _ : ℕ ↦ 𝕜) 1 × C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜)).le_opNorm _
      _ = ‖(e.symm : lp (fun _ : ℕ ↦ 𝕜) 1 × C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜))‖ * ‖j x‖ * ‖u‖ := by
          simp [Prod.norm_def]; ring
  have hinj : Function.Injective j := fun x y hxy ↦ by
    rw [← sub_eq_zero]
    have h0 := hbound (x - y)
    have hj0 : ‖j (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
    rw [hj0, mul_zero] at h0
    exact norm_le_zero_iff.1 h0
  let K := ‖(e.symm : lp (fun _ : ℕ ↦ 𝕜) 1 × C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜))‖
  have hanti : AntilipschitzWith (Real.toNNReal K) j := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    refine (hbound (x - y)).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (norm_nonneg _)
  have hclosed : IsClosed (Set.range j) := hanti.isClosed_range j.uniformContinuous
  let e_range : lp (fun _ : ℕ ↦ 𝕜) ∞ ≃L[𝕜] j.range := j.equivRange hinj hclosed
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 C₀(ℕ, 𝕜)) := by
    have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
    have := lp.separableSpace (E := fun _ : ℕ ↦ 𝕜) (p := 1) ENNReal.one_ne_top
    exact (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).surjective.denseRange.separableSpace
      (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).continuous
  have : TopologicalSpace.SeparableSpace j.range := inferInstance
  exact e_range.symm.surjective.denseRange.separableSpace e_range.symm.continuous

/-- The product Banach space `ℓ¹(ℕ, 𝕜) × C₀(ℕ, 𝕜)` is not primary. -/
theorem not_isPrimary_lp_one_prod_zeroAtInfty :
    ¬ IsPrimary 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1 × C₀(ℕ, 𝕜)) := by
  intro hprim
  let inl := ContinuousLinearMap.inl 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) C₀(ℕ, 𝕜)
  let fst := ContinuousLinearMap.fst 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) C₀(ℕ, 𝕜)
  have hleft : Function.LeftInverse fst inl := fun x ↦ rfl
  have hUV : inl.range.IsTopCompl fst.ker := inl.isTopCompl_range_ker_of_leftInverse fst hleft
  have hUcl : IsClosed (inl.range : Set (lp (fun _ : ℕ ↦ 𝕜) 1 × C₀(ℕ, 𝕜))) := hUV.isClosed
  have hVcl : IsClosed (fst.ker : Set (lp (fun _ : ℕ ↦ 𝕜) 1 × C₀(ℕ, 𝕜))) := hUV.isClosed'
  rcases hprim inl.range fst.ker hUcl hVcl hUV with ⟨⟨hU⟩⟩ | ⟨⟨hV⟩⟩
  · let eU : lp (fun _ : ℕ ↦ 𝕜) 1 ≃L[𝕜] inl.range :=
      ContinuousLinearEquiv.equivOfInverse
        (inl.codRestrict inl.range fun x ↦ ⟨x, rfl⟩)
        (fst.comp inl.range.subtypeL)
        (fun x ↦ rfl)
        (fun ⟨_, ⟨x, rfl⟩⟩ ↦ rfl)
    exact (isEmpty_continuousLinearEquiv_lp_one_prod_c0 (𝕜 := 𝕜)).false (eU.trans hU)
  · let inr := ContinuousLinearMap.inr 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) C₀(ℕ, 𝕜)
    let snd := ContinuousLinearMap.snd 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) C₀(ℕ, 𝕜)
    let eV : C₀(ℕ, 𝕜) ≃L[𝕜] fst.ker :=
      ContinuousLinearEquiv.equivOfInverse
        (inr.codRestrict fst.ker fun y ↦ rfl)
        (snd.comp fst.ker.subtypeL)
        (fun y ↦ rfl)
        (fun ⟨⟨x, y⟩, hx⟩ ↦ by
          have hx0 : x = 0 := hx
          subst hx0
          rfl)
    exact (isEmpty_continuousLinearEquiv_c0_prod_lp_one (𝕜 := 𝕜)).false (eV.trans hV)

end ProdNonPrimary

end NormedSpace

/-! ### Section 2: `L^p[0, 1]` and Rademacher Complemented Hilbert Embedding -/

namespace MeasureTheory

/-- The Lebesgue `L^p` space on the closed unit interval `[0, 1]`, defined as
`MeasureTheory.Lp 𝕜 p (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))`. -/
abbrev lpUnitInterval (𝕜 : Type*) [NormedAddCommGroup 𝕜] (p : ℝ≥0∞) :=
  ↥(MeasureTheory.Lp 𝕜 p (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))

/-- Defining equation for `MeasureTheory.lpUnitInterval`. -/
theorem lpUnitInterval_def (𝕜 : Type*) [NormedAddCommGroup 𝕜] (p : ℝ≥0∞) :
    lpUnitInterval 𝕜 p =
      ↥(MeasureTheory.Lp 𝕜 p (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :=
  (rfl)

section RademacherEmbedding
open PaperLib.BanachLocalTheory

private theorem unitIntervalVolume_eq_restrict_Icc :
    unitIntervalVolume = MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [unitIntervalVolume_def]
  exact Measure.restrict_congr_set Ioo_ae_eq_Icc

private instance isProbabilityMeasure_restrict_Icc :
    IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [← unitIntervalVolume_eq_restrict_Icc]
  infer_instance

/-- Scalar-valued Rademacher function `t ↦ (rademacherFun (n + 1) t : 𝕜)` on `ℝ`. -/
def rademacherScalar (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (t : ℝ) : 𝕜 :=
  (rademacherFun (n + 1) t : 𝕜)

/-- Defining formula for `MeasureTheory.rademacherScalar`. -/
theorem rademacherScalar_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (t : ℝ) :
    rademacherScalar 𝕜 n t = (rademacherFun (n + 1) t : 𝕜) :=
  (rfl)

private theorem measurable_rademacherScalar {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) :
    Measurable (rademacherScalar 𝕜 n) :=
  RCLike.continuous_ofReal.measurable.comp (measurable_rademacherFun (n + 1))

private theorem norm_rademacherScalar {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (t : ℝ) :
    ‖rademacherScalar 𝕜 n t‖ = 1 := by
  rw [rademacherScalar_def, RCLike.norm_ofReal, abs_rademacherFun]

/-- Every scalar Rademacher function belongs to `MemLp` on `[0, 1]` for every `p : ℝ≥0∞`. -/
theorem memLp_rademacherScalar {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) (n : ℕ) :
    MemLp (rademacherScalar 𝕜 n) p (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine MemLp.of_bound (measurable_rademacherScalar n).aestronglyMeasurable 1 ?_
  filter_upwards with t
  rw [norm_rademacherScalar]

/-- The `n`-th Rademacher function `(r_{n+1})` as an element of `lpUnitInterval 𝕜 p`. -/
def rademacherLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (n : ℕ) : lpUnitInterval 𝕜 p :=
  (memLp_rademacherScalar p n).toLp (rademacherScalar 𝕜 n)

/-- Defining formula for `MeasureTheory.rademacherLp`. -/
theorem rademacherLp_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (n : ℕ) :
    rademacherLp 𝕜 p n = (memLp_rademacherScalar p n).toLp (rademacherScalar 𝕜 n) :=
  (rfl)

section RademacherHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem coeFn_rademacherLp (p : ℝ≥0∞) (n : ℕ) :
    (⇑(rademacherLp 𝕜 p n) : ℝ → 𝕜) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
      rademacherScalar 𝕜 n :=
  (memLp_rademacherScalar p n).coeFn_toLp

private theorem coeFn_sum_rademacherLp {ι : Type*} (p : ℝ≥0∞) (s : Finset ι)
    (c : ι → 𝕜) (idx : ι → ℕ) :
    (⇑(∑ i ∈ s, c i • rademacherLp 𝕜 p (idx i)) : ℝ → 𝕜)
      =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun t ↦ ∑ i ∈ s, c i * rademacherScalar 𝕜 (idx i) t := by
  let μIcc := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  induction s using Finset.cons_induction with
  | empty => exact Lp.coeFn_zero 𝕜 p μIcc
  | cons a t hat ih =>
    rw [Finset.sum_cons]
    have hadd_ae := Lp.coeFn_add (c a • rademacherLp 𝕜 p (idx a))
      (∑ i ∈ t, c i • rademacherLp 𝕜 p (idx i))
    have hsm_ae := Lp.coeFn_smul (c a) (rademacherLp 𝕜 p (idx a))
    filter_upwards [hadd_ae, hsm_ae, coeFn_rademacherLp (𝕜 := 𝕜) p (idx a), ih]
      with x hadd hsm hr htail
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hr, htail, Finset.sum_cons]

private theorem integral_sum_aux {ι : Type*} {μ : Measure ℝ} (s : Finset ι) {f : ι → ℝ → 𝕜}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ t, (∑ i ∈ s, f i t) ∂μ = ∑ i ∈ s, ∫ t, f i t ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have ha := hf a (Finset.mem_cons_self a t)
    have ht_mem : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have ht_sum : Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := by
      clear ha hf hat ih
      induction t using Finset.cons_induction with
      | empty => simp
      | cons b u hbu ihu =>
        simp_rw [Finset.sum_cons]
        exact (ht_mem b (Finset.mem_cons_self b u)).add
          (ihu fun i hi ↦ ht_mem i (Finset.mem_cons_of_mem hi))
    simp_rw [Finset.sum_cons]
    rw [integral_add ha ht_sum, ih ht_mem]

private theorem integral_rademacherFun_mul (n m : ℕ) :
    ∫ t, rademacherFun (n + 1) t * rademacherFun (m + 1) t
      ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) = if n = m then 1 else 0 := by
  rw [← unitIntervalVolume_eq_restrict_Icc]
  have hinner : ⟪rademacherL2 (n + 1), rademacherL2 (m + 1)⟫_ℝ =
      if n + 1 = m + 1 then 1 else 0 :=
    orthonormal_iff_ite.1 orthonormal_rademacherL2 (n + 1) (m + 1)
  rw [L2.inner_def] at hinner
  have hae : (fun t ↦ ⟪rademacherL2 (n + 1) t, rademacherL2 (m + 1) t⟫_ℝ) =ᵐ[unitIntervalVolume]
      (fun t ↦ rademacherFun (n + 1) t * rademacherFun (m + 1) t) := by
    filter_upwards [coeFn_rademacherL2 (n + 1), coeFn_rademacherL2 (m + 1)] with t h1 h2
    simp [h1, h2, mul_comm]
  rw [← integral_congr_ae hae, hinner]
  simp

private theorem integral_rademacherScalar_mul_rademacherLp {p : ℝ≥0∞} (n m : ℕ) :
    ∫ t, rademacherScalar 𝕜 n t * rademacherLp 𝕜 p m t
      ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) = if n = m then 1 else 0 := by
  have hae : (fun t ↦ rademacherScalar 𝕜 n t * rademacherLp 𝕜 p m t)
      =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
      (fun t ↦ ((rademacherFun (n + 1) t * rademacherFun (m + 1) t : ℝ) : 𝕜)) := by
    filter_upwards [coeFn_rademacherLp (𝕜 := 𝕜) p m] with t ht
    rw [ht, rademacherScalar_def, rademacherScalar_def, RCLike.ofReal_mul]
  rw [integral_congr_ae hae, integral_ofReal, integral_rademacherFun_mul]
  split_ifs <;> simp

end RademacherHelpers

/-- The Rademacher sequence `(rademacherLp 𝕜 p n)_{n : ℕ}` is linearly independent in
`lpUnitInterval 𝕜 p` for every `1 ≤ p`. -/
theorem linearIndependent_rademacherLp (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    LinearIndependent 𝕜 (rademacherLp 𝕜 p) := by
  rw [linearIndependent_iff']
  intro s c hsum i hi
  let μIcc := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hint : ∀ m : ℕ, Integrable (fun t ↦ rademacherScalar 𝕜 i t * rademacherLp 𝕜 p m t) μIcc :=
    fun m ↦ by
      have hm_int : Integrable (rademacherLp 𝕜 p m) μIcc := (Lp.memLp _).integrable hp
      refine Integrable.mono' hm_int.norm
        ((measurable_rademacherScalar i).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _)) ?_
      filter_upwards with t
      rw [norm_mul, norm_rademacherScalar, one_mul]
  have hzero : ∫ t, rademacherScalar 𝕜 i t * (∑ m ∈ s, c m • rademacherLp 𝕜 p m) t ∂μIcc = 0 := by
    rw [hsum]
    have hae0 : (fun t ↦ rademacherScalar 𝕜 i t * (0 : lpUnitInterval 𝕜 p) t) =ᵐ[μIcc]
        fun _ ↦ (0 : 𝕜) := by
      filter_upwards [Lp.coeFn_zero 𝕜 p μIcc] with t ht
      rw [ht, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae hae0, integral_zero]
  have heval : ∫ t, rademacherScalar 𝕜 i t * (∑ m ∈ s, c m • rademacherLp 𝕜 p m) t ∂μIcc =
      c i := by
    have hae_sum : (fun t ↦ rademacherScalar 𝕜 i t * (∑ m ∈ s, c m • rademacherLp 𝕜 p m) t)
        =ᵐ[μIcc] fun t ↦ ∑ m ∈ s, c m * (rademacherScalar 𝕜 i t * rademacherLp 𝕜 p m t) := by
      filter_upwards [coeFn_sum_rademacherLp (𝕜 := 𝕜) p s c (fun m ↦ m),
        (eventually_all_finset s).2 fun m _ ↦ coeFn_rademacherLp (𝕜 := 𝕜) p m] with t ht hm
      rw [ht, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hms ↦ ?_
      rw [hm m hms]
      ring
    rw [integral_congr_ae hae_sum, integral_sum_aux s fun m _ ↦ (hint m).const_mul (c m)]
    have hterm : ∀ m ∈ s, ∫ t, c m * (rademacherScalar 𝕜 i t * rademacherLp 𝕜 p m t) ∂μIcc =
        if i = m then c m else 0 := fun m _ ↦ by
      rw [integral_const_mul, integral_rademacherScalar_mul_rademacherLp]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    simp [hi]
  exact heval.symm.trans hzero

/-- For every `1 ≤ p ≤ ∞` and `𝕜 ∈ {ℝ, ℂ}`, `lpUnitInterval 𝕜 p` is infinite-dimensional. -/
theorem not_finiteDimensional_lpUnitInterval (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ¬ FiniteDimensional 𝕜 (lpUnitInterval 𝕜 p) := fun _ ↦
  Module.Finite.not_linearIndependent_of_infinite _ (linearIndependent_rademacherLp 𝕜 hp)

section RademacherKhintchineHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem sum_binary_digits_aux (m a : ℕ) :
    ∑ i ∈ Finset.range m, ((a / 2 ^ i) % 2) * 2 ^ i = a % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 := Nat.div_add_mod (a % (2 ^ m * 2)) (2 ^ m)
    have h2 : a % (2 ^ m * 2) / 2 ^ m = a / 2 ^ m % 2 := Nat.mod_mul_right_div_self a (2 ^ m) 2
    have h3 : a % (2 ^ m * 2) % 2 ^ m = a % 2 ^ m := Nat.mod_mul_right_mod a (2 ^ m) 2
    rw [h2, h3, mul_comm] at h1
    omega

private def dyadicSignMap (N : ℕ) (k : Fin (2 ^ N)) (i : Fin N) : ℤˣ :=
  if (k.1 / 2 ^ (N - 1 - i.1)) % 2 = 0 then 1 else -1

private noncomputable def dyadicSignEquiv (N : ℕ) : Fin (2 ^ N) ≃ (Fin N → ℤˣ) := by
  refine Equiv.ofBijective (dyadicSignMap N) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun k₁ k₂ h12 ↦ ?_, by simp⟩
  ext
  have hmod : ∀ j ∈ Finset.range N, (k₁.1 / 2 ^ j) % 2 = (k₂.1 / 2 ^ j) % 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    let i : Fin N := ⟨N - 1 - j, by omega⟩
    have hi : N - 1 - i.1 = j := by dsimp [i]; omega
    have heq := congrFun h12 i
    dsimp [dyadicSignMap] at heq
    rw [hi] at heq
    have hm1 : (k₁.1 / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hm2 : (k₂.1 / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hne_units : (1 : ℤˣ) ≠ -1 := by decide
    interval_cases (k₁.1 / 2 ^ j) % 2 <;> interval_cases (k₂.1 / 2 ^ j) % 2
    · rfl
    · simp only [↓reduceIte, Nat.one_ne_zero] at heq; exact absurd heq hne_units
    · simp only [↓reduceIte, Nat.one_ne_zero] at heq; exact absurd heq.symm hne_units
    · rfl
  rw [← Nat.mod_eq_of_lt k₁.2, ← sum_binary_digits_aux, ← Nat.mod_eq_of_lt k₂.2,
    ← sum_binary_digits_aux]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hmod j hj]

private theorem dyadicSignEquiv_cast (N : ℕ) (k : Fin (2 ^ N)) (i : Fin N) :
    ((dyadicSignEquiv N k i : ℤ) : ℝ) = (-1 : ℝ) ^ (k.1 / 2 ^ (N - 1 - i.1)) := by
  change ((dyadicSignMap N k i : ℤ) : ℝ) = _
  dsimp [dyadicSignMap]
  rw [← Nat.div_add_mod (k.1 / 2 ^ (N - 1 - i.1)) 2, pow_add, pow_mul]
  have hm : (k.1 / 2 ^ (N - 1 - i.1)) % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases (k.1 / 2 ^ (N - 1 - i.1)) % 2 <;> norm_num

private theorem memLp_finset_sum_aux {ι : Type*} {p : ℝ≥0∞} {μ : Measure ℝ} (s : Finset ι)
    {f : ι → ℝ → 𝕜} (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun t ↦ ∑ i ∈ s, f i t) p μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have ha := hf a (Finset.mem_cons_self a t)
    have ht := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]
    exact ha.add ht

private theorem norm_sum_rademacherLp_fin_eq_rademacherMoment {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hptop : p ≠ ∞) {N : ℕ} (c : Fin N → 𝕜) :
    ‖∑ i : Fin N, c i • rademacherLp 𝕜 p i.1‖ = TauCeti.rademacherMomentKhintchine p.toReal c := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  let g : ℝ → 𝕜 := fun t ↦ ∑ i : Fin N, c i * rademacherScalar 𝕜 i.1 t
  have hg_mem : MemLp g p (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    memLp_finset_sum_aux Finset.univ fun i _ ↦
      by simpa [smul_eq_mul] using (memLp_rademacherScalar (𝕜 := 𝕜) p i.1).const_mul (c i)
  have hsum_toLp : ∑ i : Fin N, c i • rademacherLp 𝕜 p i.1 = hg_mem.toLp g := by
    apply Lp.ext
    exact (coeFn_sum_rademacherLp (𝕜 := 𝕜) p Finset.univ c Fin.val).trans hg_mem.coeFn_toLp.symm
  rw [hsum_toLp, Lp.norm_toLp, hg_mem.eLpNorm_eq_integral_rpow_norm hp0 hptop,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    ← unitIntervalVolume_eq_restrict_Icc]
  let A : ℕ → ℝ := fun k ↦
    if hk : k < 2 ^ N then ‖∑ i : Fin N, dyadicSignEquiv N ⟨k, hk⟩ i • c i‖ ^ p.toReal else 0
  have hstep : ∀ k < 2 ^ N, ∀ t ∈ dyadicIco N k, ‖g t‖ ^ p.toReal = A k := by
    intro k hk t ht
    dsimp [A, g]
    rw [dite_eq_left_of_eq_true (eq_true hk)]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rademacherScalar_def, rademacherFun_on_dyadicIco ht i.2,
      ← dyadicSignEquiv_cast N ⟨k, hk⟩ i]
    rcases Int.units_eq_one_or (dyadicSignEquiv N ⟨k, hk⟩ i) with h1 | hm1
    · simp [h1]
    · simp [hm1]
  rw [integral_dyadicStep_unitIntervalVolume N (fun t ↦ ‖g t‖ ^ p.toReal) A hstep,
    TauCeti.rademacherMoment_def_khintchine]
  congr 1
  have hsum_fin : ∑ k ∈ Finset.range (2 ^ N), A k =
      ∑ k : Fin (2 ^ N), ‖∑ i : Fin N, dyadicSignEquiv N k i • c i‖ ^ p.toReal := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [A]; simp [k.2]
  rw [hsum_fin, (dyadicSignEquiv N).sum_comp (fun ε : Fin N → ℤˣ ↦ ‖∑ i, ε i • c i‖ ^ p.toReal),
    Fintype.expect_eq_sum_div_card]
  simp

private theorem khintchine_finset_rademacherLp {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (s : Finset ℕ) (a : ℕ → 𝕜) :
    khintchineLowerConst p.toReal * √(∑ n ∈ s, ‖a n‖ ^ 2) ≤
        ‖∑ n ∈ s, a n • rademacherLp 𝕜 p n‖ ∧
      ‖∑ n ∈ s, a n • rademacherLp 𝕜 p n‖ ≤
        khintchineUpperConst p.toReal * √(∑ n ∈ s, ‖a n‖ ^ 2) := by
  classical
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
  let N : ℕ := s.sup id + 1
  have hs_sub : ∀ n ∈ s, n < N := fun n hn ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  let c : Fin N → 𝕜 := fun i ↦ if i.1 ∈ s then a i.1 else 0
  have hsub_range : s ⊆ Finset.range N := fun n hn ↦ Finset.mem_range.2 (hs_sub n hn)
  have hsum_eq : ∑ n ∈ s, a n • rademacherLp 𝕜 p n =
      ∑ i : Fin N, c i • rademacherLp 𝕜 p i.1 := by
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ (if n ∈ s then a n else 0) • rademacherLp 𝕜 p n)]
    refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans
      (Finset.sum_subset hsub_range fun n _ hns ↦ by simp [hns])
    simp [hn]
  have hnorm_c : ‖WithLp.toLp 2 c‖ = √(∑ n ∈ s, ‖a n‖ ^ 2) := by
    have hsq : ‖WithLp.toLp 2 c‖ ^ 2 = ∑ n ∈ s, ‖a n‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ 𝕜) (WithLp.toLp 2 c),
        Fin.sum_univ_eq_sum_range (fun n ↦ ‖if n ∈ s then a n else 0‖ ^ 2)]
      symm
      refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans
        (Finset.sum_subset hsub_range fun n _ hns ↦ by simp [hns])
      simp [hn]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [hsum_eq, norm_sum_rademacherLp_fin_eq_rademacherMoment hp hptop c, ← hnorm_c]
  exact ⟨khintchineLowerConst_mul_norm_toLp_two_le_rademacherMoment hp1 c,
    rademacherMoment_le_khintchineUpperConst_mul_norm_toLp_two hp1 c⟩

private theorem summable_rademacherLp_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    Summable (fun n ↦ x n • rademacherLp 𝕜 p n) := by
  have hp : 1 ≤ p := Fact.out
  have hsum_nat : Summable (fun n ↦ ‖x n‖ ^ 2) := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp x)
  rw [summable_iff_vanishing_norm]
  intro ε hε
  let B := khintchineUpperConst p.toReal
  have hB : 0 < B := khintchineUpperConst_pos p.toReal
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hsum_nat ((ε / B) ^ 2) (by positivity)
  refine ⟨s, fun t hst ↦ ?_⟩
  have ht_sq : ∑ n ∈ t, ‖x n‖ ^ 2 < (ε / B) ^ 2 := by
    have hnn : 0 ≤ ∑ n ∈ t, ‖x n‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simpa [Real.norm_of_nonneg hnn] using hs t hst
  have hsqrt_lt : √(∑ n ∈ t, ‖x n‖ ^ 2) < ε / B := by
    rw [← Real.sqrt_sq (div_pos hε hB).le]
    exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ht_sq
  calc ‖∑ n ∈ t, x n • rademacherLp 𝕜 p n‖
      ≤ B * √(∑ n ∈ t, ‖x n‖ ^ 2) := (khintchine_finset_rademacherLp hp hptop t x).2
    _ < B * (ε / B) := mul_lt_mul_of_pos_left hsqrt_lt hB
    _ = ε := mul_div_cancel₀ ε hB.ne'

private theorem norm_tsum_rademacherLp_bounds {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    khintchineLowerConst p.toReal * ‖x‖ ≤ ‖∑' n, x n • rademacherLp 𝕜 p n‖ ∧
      ‖∑' n, x n • rademacherLp 𝕜 p n‖ ≤ khintchineUpperConst p.toReal * ‖x‖ := by
  have hp : 1 ≤ p := Fact.out
  have hsum := (summable_rademacherLp_smul hptop x).hasSum
  have hx_sq : HasSum (fun n ↦ ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
    simpa using lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
  have hlim_norm := hsum.norm
  have hlim_sqrt : Tendsto (fun s : Finset ℕ ↦ √(∑ n ∈ s, ‖x n‖ ^ 2)) atTop (𝓝 ‖x‖) := by
    have ht := (Real.continuous_sqrt.tendsto (‖x‖ ^ 2)).comp hx_sq
    rw [Real.sqrt_sq (norm_nonneg x)] at ht
    exact ht
  exact ⟨le_of_tendsto_of_tendsto
      (hlim_sqrt.const_mul (khintchineLowerConst p.toReal)) hlim_norm
      (Eventually.of_forall fun s ↦ (khintchine_finset_rademacherLp hp hptop s x).1),
    le_of_tendsto_of_tendsto hlim_norm
      (hlim_sqrt.const_mul (khintchineUpperConst p.toReal))
      (Eventually.of_forall fun s ↦ (khintchine_finset_rademacherLp hp hptop s x).2)⟩

end RademacherKhintchineHelpers

/-- **Rademacher synthesis embedding** `ℓ²(ℕ, 𝕜) →L[𝕜] lpUnitInterval 𝕜 p` (`1 ≤ p < ∞`),
mapping `(a_n)_{n ∈ ℕ}` to `∑' n, a_n r_{n+1}`. -/
def rademacherLpEmbed (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞) :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lpUnitInterval 𝕜 p :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' n, x n • rademacherLp 𝕜 p n
      map_add' := fun x y ↦ by
        have hterm : (fun n ↦ (x + y) n • rademacherLp 𝕜 p n) =
            fun n ↦ x n • rademacherLp 𝕜 p n + y n • rademacherLp 𝕜 p n := by
          ext n : 1
          rw [lp.coeFn_add, Pi.add_apply, add_smul]
        rw [hterm]
        exact (summable_rademacherLp_smul hptop x).tsum_add (summable_rademacherLp_smul hptop y)
      map_smul' := fun c x ↦ by
        have hterm : (fun n ↦ (c • x) n • rademacherLp 𝕜 p n) =
            fun n ↦ c • (x n • rademacherLp 𝕜 p n) := by
          ext n : 1
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [RingHom.id_apply, hterm]
        exact (summable_rademacherLp_smul hptop x).tsum_const_smul c }
    (khintchineUpperConst p.toReal)
    fun x ↦ (norm_tsum_rademacherLp_bounds hptop x).2

section RademacherProjHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Evaluating `rademacherLpEmbed` on the `n`-th standard unit vector gives `rademacherLp 𝕜 p n`. -/
@[simp]
theorem rademacherLpEmbed_single_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞) (n : ℕ) :
    rademacherLpEmbed 𝕜 hptop (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n 1) = rademacherLp 𝕜 p n := by
  change ∑' m, (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜)) m • rademacherLp 𝕜 p m =
    rademacherLp 𝕜 p n
  rw [tsum_eq_single n]
  · simp
  · intro m hmn; simp [lp.single_apply, hmn]

/-- Two-sided Khintchine norm equivalence for `rademacherLpEmbed` on `ℓ²(ℕ, 𝕜)`. -/
theorem norm_rademacherLpEmbed_bounds {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    khintchineLowerConst p.toReal * ‖x‖ ≤ ‖rademacherLpEmbed 𝕜 hptop x‖ ∧
      ‖rademacherLpEmbed 𝕜 hptop x‖ ≤ khintchineUpperConst p.toReal * ‖x‖ :=
  norm_tsum_rademacherLp_bounds hptop x

private def rademacherCoeff {p : ℝ≥0∞} (f : lpUnitInterval 𝕜 p) (n : ℕ) : 𝕜 :=
  ∫ t, rademacherScalar 𝕜 n t * f t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))

private theorem sum_sq_rademacherCoeff_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (f : lpUnitInterval 𝕜 p) (s : Finset ℕ) :
    ∑ n ∈ s, ‖rademacherCoeff f n‖ ^ 2 ≤
      (khintchineUpperConst p.conjExponent.toReal * ‖f‖) ^ 2 := by
  let q := p.conjExponent
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  have hq1 : 1 ≤ q := hpq.symm.one_le
  have hqtop : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ p).2 hp).ne
  have : Fact (1 ≤ q) := ⟨hq1⟩
  let μIcc := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  let u : lpUnitInterval 𝕜 q :=
    ∑ n ∈ s, starRingEnd 𝕜 (rademacherCoeff f n) • rademacherLp 𝕜 q n
  have hu_norm : ‖u‖ ≤
      khintchineUpperConst q.toReal * √(∑ n ∈ s, ‖rademacherCoeff f n‖ ^ 2) := by
    simpa [u] using (khintchine_finset_rademacherLp (𝕜 := 𝕜) hq1 hqtop s
      (fun n ↦ starRingEnd 𝕜 (rademacherCoeff f n))).2
  have hint_single : ∀ n : ℕ, Integrable (fun t ↦ rademacherScalar 𝕜 n t * f t) μIcc := fun n ↦ by
    have hf_int : Integrable f μIcc := (Lp.memLp f).integrable hp.le
    refine Integrable.mono' hf_int.norm
      ((measurable_rademacherScalar n).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
    filter_upwards with t
    rw [norm_mul, norm_rademacherScalar, one_mul]
  have hpair : ∫ t, u t * f t ∂μIcc = ((∑ n ∈ s, ‖rademacherCoeff f n‖ ^ 2 : ℝ) : 𝕜) := by
    have hae : (fun t ↦ u t * f t) =ᵐ[μIcc]
        fun t ↦ ∑ n ∈ s, starRingEnd 𝕜 (rademacherCoeff f n) *
          (rademacherScalar 𝕜 n t * f t) := by
      filter_upwards [coeFn_sum_rademacherLp (𝕜 := 𝕜) q s
        (fun n ↦ starRingEnd 𝕜 (rademacherCoeff f n)) (fun n ↦ n)] with t ht
      change (∑ n ∈ s, starRingEnd 𝕜 (rademacherCoeff f n) • rademacherLp 𝕜 q n) t * f t = _
      rw [ht, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [integral_congr_ae hae,
      integral_sum_aux s fun n _ ↦ (hint_single n).const_mul _, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul]
    change starRingEnd 𝕜 (rademacherCoeff f n) * rademacherCoeff f n =
      ((‖rademacherCoeff f n‖ ^ 2 : ℝ) : 𝕜)
    rw [RCLike.conj_mul, RCLike.ofReal_pow]
  have hholder_enorm : ‖∫ t, u t * f t ∂μIcc‖ₑ ≤ eLpNorm u q μIcc * eLpNorm f p μIcc := by
    have : q.HolderConjugate p := hpq.symm
    exact TauCeti.enorm_integral_mul_le
  have hholder : ‖∫ t, u t * f t ∂μIcc‖ ≤ ‖u‖ * ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul, ← toReal_eNorm]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) (Lp.eLpNorm_ne_top f)) hholder_enorm
  set S : ℝ := ∑ n ∈ s, ‖rademacherCoeff f n‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_le : S ≤ (khintchineUpperConst q.toReal * ‖f‖) * √S := by
    have hnorm_pair : ‖∫ t, u t * f t ∂μIcc‖ = S := by
      rw [hpair, RCLike.norm_ofReal, abs_of_nonneg hS_nn]
    calc S = ‖∫ t, u t * f t ∂μIcc‖ := hnorm_pair.symm
      _ ≤ ‖u‖ * ‖f‖ := hholder
      _ ≤ (khintchineUpperConst q.toReal * √S) * ‖f‖ :=
          mul_le_mul_of_nonneg_right hu_norm (norm_nonneg f)
      _ = (khintchineUpperConst q.toReal * ‖f‖) * √S := by ring
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0]; positivity
  · have hsqrt_pos : 0 < √S := Real.sqrt_pos.2 hS_pos
    have hsqrt_le : √S ≤ khintchineUpperConst q.toReal * ‖f‖ := by
      refine le_of_mul_le_mul_right ?_ hsqrt_pos
      rwa [Real.mul_self_sqrt hS_nn]
    calc S = √S ^ 2 := (Real.sq_sqrt hS_nn).symm
      _ ≤ (khintchineUpperConst q.toReal * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ hsqrt_pos.le hsqrt_le 2

private theorem memℓp_rademacherCoeff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (f : lpUnitInterval 𝕜 p) : Memℓp (rademacherCoeff f) 2 :=
  memℓp_gen' (C := (khintchineUpperConst p.conjExponent.toReal * ‖f‖) ^ 2) fun s ↦ by
    simpa using sum_sq_rademacherCoeff_le hp f s

end RademacherProjHelpers

/-- **Rademacher dual coordinate projection** `lpUnitInterval 𝕜 p →L[𝕜] ℓ²(ℕ, 𝕜)` (`1 < p`),
mapping `f ∈ L^p[0, 1]` to `(∫_0^1 r_{n+1}(t) f(t) dt)_{n ∈ ℕ}`. -/
def rademacherLpProj (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) :
    lpUnitInterval 𝕜 p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (⟨rademacherCoeff f, memℓp_rademacherCoeff hp f⟩ :
          lp (fun _ : ℕ ↦ 𝕜) 2)
      map_add' := fun f g ↦ by
        ext n
        change ∫ t, rademacherScalar 𝕜 n t * (f + g : lpUnitInterval 𝕜 p) t
            ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) =
          ∫ t, rademacherScalar 𝕜 n t * f t
              ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) +
            ∫ t, rademacherScalar 𝕜 n t * g t
              ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
        let μIcc := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
        have hint : ∀ h : lpUnitInterval 𝕜 p,
            Integrable (fun t ↦ rademacherScalar 𝕜 n t * h t) μIcc := fun h ↦ by
          have hh_int : Integrable h μIcc := (Lp.memLp h).integrable hp.le
          refine Integrable.mono' hh_int.norm
            ((measurable_rademacherScalar n).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable h)) ?_
          filter_upwards with t
          rw [norm_mul, norm_rademacherScalar, one_mul]
        have hae : (fun t ↦ rademacherScalar 𝕜 n t * (f + g : lpUnitInterval 𝕜 p) t) =ᵐ[μIcc]
            fun t ↦ rademacherScalar 𝕜 n t * f t + rademacherScalar 𝕜 n t * g t := by
          filter_upwards [Lp.coeFn_add f g] with t ht
          rw [ht, Pi.add_apply, mul_add]
        exact (integral_congr_ae hae).trans (integral_add (hint f) (hint g))
      map_smul' := fun c f ↦ by
        ext n
        change ∫ t, rademacherScalar 𝕜 n t * (c • f : lpUnitInterval 𝕜 p) t
            ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) =
          c * ∫ t, rademacherScalar 𝕜 n t * f t
            ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
        let μIcc := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
        have hae : (fun t ↦ rademacherScalar 𝕜 n t * (c • f : lpUnitInterval 𝕜 p) t) =ᵐ[μIcc]
            fun t ↦ c * (rademacherScalar 𝕜 n t * f t) := by
          filter_upwards [Lp.coeFn_smul c f] with t ht
          rw [ht, Pi.smul_apply, smul_eq_mul, mul_left_comm]
        exact (integral_congr_ae hae).trans (integral_const_mul c _) }
    (khintchineUpperConst p.conjExponent.toReal)
    fun f ↦ by
      refine lp.norm_le_of_forall_sum_le (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (mul_nonneg (khintchineUpperConst_pos _).le (norm_nonneg f)) fun s ↦ ?_
      simpa [Real.rpow_two] using sum_sq_rademacherCoeff_le hp f s

section RademacherProjLemmas

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Left-inverse identity: `rademacherLpProj ∘ rademacherLpEmbed = id` on `ℓ²(ℕ, 𝕜)` for
`1 < p < ∞`. -/
@[simp]
theorem rademacherLpProj_comp_rademacherLpEmbed {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hptop : p ≠ ∞) :
    (rademacherLpProj 𝕜 hp).comp (rademacherLpEmbed 𝕜 hptop) =
      ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := by
  have hsingle : ∀ m : ℕ,
      rademacherLpProj 𝕜 hp (rademacherLpEmbed 𝕜 hptop
        (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 m 1)) =
        lp.single (E := fun _ : ℕ ↦ 𝕜) 2 m 1 := fun m ↦ by
    rw [rademacherLpEmbed_single_one]
    ext n
    rw [lp.single_apply, Pi.single_apply]
    change rademacherCoeff (rademacherLp 𝕜 p m) n = if n = m then (1 : 𝕜) else 0
    dsimp [rademacherCoeff]
    exact integral_rademacherScalar_mul_rademacherLp n m
  ext x n
  have hx := lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top x
  let T := (rademacherLpProj 𝕜 hp).comp (rademacherLpEmbed 𝕜 hptop)
  have hTx : HasSum (fun m ↦ T (lp.single 2 m (x m))) (T x) := hx.map T T.continuous
  have hterm : (fun m ↦ T (lp.single 2 m (x m))) = fun m ↦ lp.single 2 m (x m) := by
    ext m : 1
    have hsmul : lp.single (E := fun _ : ℕ ↦ 𝕜) 2 m (x m) = x m • lp.single 2 m 1 := by
      ext k; simp [lp.single_apply, Pi.single_apply]
    rw [hsmul, map_smul]
    change x m • rademacherLpProj 𝕜 hp
      (rademacherLpEmbed 𝕜 hptop (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 m 1)) = _
    rw [hsingle m]
  rw [hterm] at hTx
  exact congrArg (fun z : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ z n) (hTx.unique hx)

/-- Pointwise left-inverse identity for `rademacherLpProj` and `rademacherLpEmbed`. -/
@[simp]
theorem rademacherLpProj_rademacherLpEmbed {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hptop : p ≠ ∞)
    (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    rademacherLpProj 𝕜 hp (rademacherLpEmbed 𝕜 hptop x) = x :=
  DFunLike.congr_fun (rademacherLpProj_comp_rademacherLpEmbed hp hptop) x

/-- For `1 < p < ∞`, the range of `rademacherLpEmbed` is closed and topologically complemented in
`lpUnitInterval 𝕜 p`. -/
theorem closedComplemented_range_rademacherLpEmbed {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hptop : p ≠ ∞) :
    IsClosed ((rademacherLpEmbed 𝕜 (p := p) hptop).range : Set (lpUnitInterval 𝕜 p)) ∧
      (rademacherLpEmbed 𝕜 (p := p) hptop).range.ClosedComplemented := by
  have hleft : Function.LeftInverse (rademacherLpProj 𝕜 hp)
      (rademacherLpEmbed 𝕜 hptop) := rademacherLpProj_rademacherLpEmbed hp hptop
  have htc := (rademacherLpEmbed 𝕜 hptop).isTopCompl_range_ker_of_leftInverse
    (rademacherLpProj 𝕜 hp) hleft
  exact ⟨htc.isClosed, htc.closedComplemented⟩

end RademacherProjLemmas

/-- **Rademacher complemented Hilbert embedding**: for every `1 < p < ∞` and `𝕜 ∈ {ℝ, ℂ}`,
`lpUnitInterval 𝕜 p` contains a closed, topologically complemented subspace topologically linearly
equivalent to `ℓ²(ℕ, 𝕜)`. -/
theorem exists_closedComplemented_equiv_lp_two_lpUnitInterval (𝕜 : Type*) [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hptop : p ≠ ∞) :
    ∃ W : Submodule 𝕜 (lpUnitInterval 𝕜 p),
      IsClosed (W : Set (lpUnitInterval 𝕜 p)) ∧ W.ClosedComplemented ∧
        Nonempty (W ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) := by
  let E := rademacherLpEmbed 𝕜 (p := p) hptop
  let P := rademacherLpProj 𝕜 hp
  obtain ⟨hcl, hcc⟩ := closedComplemented_range_rademacherLpEmbed (𝕜 := 𝕜) hp hptop
  refine ⟨E.range, hcl, hcc, ⟨ContinuousLinearEquiv.equivOfInverse
    (P.comp E.range.subtypeL)
    (E.codRestrict E.range fun x ↦ ⟨x, rfl⟩)
    (fun ⟨_, ⟨x, rfl⟩⟩ ↦ Subtype.ext (congrArg E (rademacherLpProj_rademacherLpEmbed hp hptop x)))
    (fun x ↦ rademacherLpProj_rademacherLpEmbed hp hptop x)⟩⟩

end RademacherEmbedding

end MeasureTheory

end
