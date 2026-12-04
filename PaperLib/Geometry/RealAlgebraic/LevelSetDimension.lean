/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Jacobian
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

import PaperLib.Geometry.RealAlgebraic.Dimension
import TauCeti.Geometry.Manifold.ConstantRank
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Strata

/-!
# Semialgebraic Image and Constant-Rank Level-Set Dimension

This module develops semialgebraic image dimension bounds, Brouwer invariance-of-domain interior
nonemptiness at full ambient dimension, and the constant-rank level-set dimension theorem for
$C^1$ and polynomial maps under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Finite unions and semialgebraic images**
  (`PaperLib.RealAlgebraic.semialgebraicDim_biUnion`,
  `PaperLib.RealAlgebraic.semialgebraicDim_image_le`,
  `PaperLib.RealAlgebraic.semialgebraicDim_image_eval_le`): finite-union supremum law and
  dimension monotonicity $\dim(f(S)) \le \dim(S)$ under semialgebraic and polynomial maps.
- **Full ambient dimension implies nonempty interior**
  (`PaperLib.RealAlgebraic.interior_nonempty_of_semialgebraicDim_eq`): for an arbitrary subset
  $S \subseteq \mathbb{R}^n$, $\dim(S) = n$ forces $\mathrm{int}(S) \ne \emptyset$ via Brouwer's
  invariance of domain (`IsOpen.image_of_continuousOn_of_injOn`).
- **Constant-rank level-set dimension**
  (`PaperLib.RealAlgebraic.semialgebraicDim_preimage_singleton_eq_of_constant_rank`,
  `PaperLib.RealAlgebraic.semialgebraicDim_preimage_singleton_le`,
  `PaperLib.RealAlgebraic.isSemialgebraic_preimage_eval_singleton`,
  `PaperLib.RealAlgebraic.semialgebraicDim_preimage_eval_singleton_eq_of_constant_rank`,
  `PaperLib.RealAlgebraic.semialgebraicDim_preimage_eval_singleton_le`,
  `PaperLib.RealAlgebraic.semialgebraicDim_preimage_eval_singleton_eq_of_surjective`): any nonempty
  level set $f^{-1}(\{v\})$ of a $C^1$ map $f \colon \mathbb{R}^m \to \mathbb{R}^p$ whose
  differential has constant rank $k$ has dimension $m - k$ (and $\le m - k$ without
  nonemptiness), specializing to real polynomial systems with constant Jacobian rank.

## Main results

- `PaperLib.RealAlgebraic.semialgebraicDim_biUnion`,
  `PaperLib.RealAlgebraic.semialgebraicDim_image_le`,
  `PaperLib.RealAlgebraic.semialgebraicDim_image_eval_le`
- `PaperLib.RealAlgebraic.interior_nonempty_of_semialgebraicDim_eq`
- `PaperLib.RealAlgebraic.semialgebraicDim_preimage_singleton_eq_of_constant_rank`,
  `PaperLib.RealAlgebraic.semialgebraicDim_preimage_singleton_le`,
  `PaperLib.RealAlgebraic.isSemialgebraic_preimage_eval_singleton`,
  `PaperLib.RealAlgebraic.semialgebraicDim_preimage_eval_singleton_eq_of_constant_rank`,
  `PaperLib.RealAlgebraic.semialgebraicDim_preimage_eval_singleton_le`,
  `PaperLib.RealAlgebraic.semialgebraicDim_preimage_eval_singleton_eq_of_surjective`

## References

- J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3), Vol. 36, Springer, 1998, doi:10.1007/978-3-662-03718-8.
- L. van den Dries, *Tame Topology and O-minimal Structures*, London Mathematical Society Lecture
  Note Series, Vol. 248, Cambridge University Press, 1998, doi:10.1017/CBO9780511525919.
- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics, Vol. 218,
  Springer, 2012, doi:10.1007/978-1-4419-9982-5.
-/

public section

open MvPolynomial Set TauCeti Topology
open scoped Manifold

namespace PaperLib.RealAlgebraic

/-! ### Semialgebraic image dimension inequalities -/

section ImageDimension

/-- The semialgebraic dimension of a finite union of semialgebraic sets indexed by a `Finset`
equals the supremum of their dimensions. -/
theorem semialgebraicDim_biUnion {n : ℕ} {ι : Type*} (s : Finset ι)
    {u : ι → Set (Fin n → ℝ)} (hu : ∀ i ∈ s, IsSemialgebraic (u i)) :
    semialgebraicDim (⋃ i ∈ s, u i) = s.sup fun i ↦ semialgebraicDim (u i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    exact ((hu a (Finset.mem_insert_self a s)).semialgebraicDim_union (⋃ i ∈ s, u i)).trans
      (congrArg _ (ih fun b hb ↦ hu b (Finset.mem_insert_of_mem hb)))

/-- **Semialgebraic image dimension inequality.** If `f : (Fin n → ℝ) → Fin m → ℝ` is
semialgebraic on `s`, then `semialgebraicDim (f '' s) ≤ semialgebraicDim s`. -/
theorem semialgebraicDim_image_le {n m : ℕ} {s : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin m → ℝ} (hf : IsSemialgebraicOn f s) :
    semialgebraicDim (f '' s) ≤ semialgebraicDim s := by
  rw [image_eq_biUnion_range_setOf_semialgebraicDim_fiber_eq]
  rw [semialgebraicDim_biUnion (Finset.range (n + 1))
    (u := fun d : ℕ ↦ {y : Fin m → ℝ | semialgebraicDim (s ∩ f ⁻¹' {y}) = d})
    fun d _ ↦ hf.setOf_semialgebraicDim_fiber_eq d]
  refine Finset.sup_le fun d _ ↦ le_trans ?_
    (hf.semialgebraicDim_eq_iSup_fiber ▸ le_iSup (fun d : ℕ ↦
      semialgebraicDim {y : Fin m → ℝ | semialgebraicDim (s ∩ f ⁻¹' {y}) = d} + d) d)
  cases semialgebraicDim {y : Fin m → ℝ | semialgebraicDim (s ∩ f ⁻¹' {y}) = d}
      using WithBot.recBotCoe with
  | bot => simp
  | coe a => exact WithBot.coe_le_coe.2 le_self_add

/-- **Polynomial image dimension inequality.** For a semialgebraic set `s ⊆ Fin n → ℝ` and a
polynomial family `p : Fin m → MvPolynomial (Fin n) ℝ`, the image of `s` under `p` has
semialgebraic dimension at most `semialgebraicDim s`. -/
theorem semialgebraicDim_image_eval_le {n m : ℕ} {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) (p : Fin m → MvPolynomial (Fin n) ℝ) :
    semialgebraicDim ((fun x i ↦ MvPolynomial.eval x (p i)) '' s) ≤ semialgebraicDim s :=
  semialgebraicDim_image_le (isSemialgebraicOn_eval p hs)

end ImageDimension

/-! ### Ambient full-dimension interior nonemptiness -/

section AmbientFullDimension

/-- **Full ambient dimension implies nonempty interior.** For an arbitrary subset
`s ⊆ Fin n → ℝ`, if `semialgebraicDim s = n`, then `interior s` is nonempty. -/
theorem interior_nonempty_of_semialgebraicDim_eq {n : ℕ} {s : Set (Fin n → ℝ)}
    (h : semialgebraicDim s = (n : WithBot ℕ∞)) : (interior s).Nonempty := by
  classical
  -- Step 1: Handle the zero-dimensional ambient space `Fin 0 → ℝ`.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hne : s.Nonempty := nonempty_iff_ne_empty.2 fun hemp ↦ by simp [hemp] at h
    obtain ⟨x, hx⟩ := hne
    have huniv : s = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
    exact ⟨x, by simp [huniv]⟩
  -- Step 2: Extract an `n`-dimensional open embedding `f : t → Fin n → ℝ` from `t ⊆ s`.
  have hnot : ¬ semialgebraicDim s ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
    rw [h]
    exact_mod_cast Nat.not_le_of_lt (Nat.pred_lt hn.ne')
  rw [semialgebraicDim_le_iff] at hnot
  push Not at hnot
  obtain ⟨t, hts, ⟨x₀, hx₀⟩, d, f, hf, hd⟩ := hnot
  have : Nonempty t := ⟨⟨x₀, hx₀⟩⟩
  have hdn : d ≤ n := by
    simpa using hf.finrank_le_of_isEmbedding (E := Fin n → ℝ) .subtypeVal
  have hnd : n - 1 < d := by exact_mod_cast hd
  have hdn_eq : d = n := by omega
  subst d
  -- Step 3: Apply Brouwer's invariance of domain to the inverse `U → t` on `U := range f`.
  let U : Set (Fin n → ℝ) := range f
  have hU : IsOpen U := hf.isOpen_range
  let e : t ≃ₜ U := hf.toHomeomorph
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦
    if hy : y ∈ U then (e.symm ⟨y, hy⟩ : Fin n → ℝ) else 0
  have hg_eq (y : Fin n → ℝ) (hy : y ∈ U) : g y = (e.symm ⟨y, hy⟩ : Fin n → ℝ) := by simp [g, hy]
  have hg_cont : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp e.symm.continuous using 1
    ext y i
    exact congrFun (hg_eq y.1 y.2) i
  have hg_inj : InjOn g U := fun y₁ hy₁ y₂ hy₂ h12 ↦ by
    rw [hg_eq y₁ hy₁, hg_eq y₂ hy₂] at h12
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext h12))
  have hg_img : g '' U = t := by
    ext z
    refine ⟨?_, fun hz ↦ ⟨f ⟨z, hz⟩, mem_range_self _, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rw [hg_eq y hy]
      exact (e.symm ⟨y, hy⟩).2
    · rw [hg_eq (f ⟨z, hz⟩) (mem_range_self _)]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)
  have ht_open : IsOpen t :=
    hg_img ▸ hU.image_of_continuousOn_of_injOn (E := Fin n → ℝ) (F := Fin n → ℝ)
      hg_cont hg_inj rfl
  exact ⟨x₀, interior_maximal hts ht_open hx₀⟩

end AmbientFullDimension

/-! ### Constant-rank level-set dimension theorem -/

section ConstantRankLevelSet

private lemma exists_chart_apply_eq_iff_mem_ker {m p k : ℕ}
    {f : (Fin m → ℝ) → Fin p → ℝ} (hf : ContDiff ℝ 1 f)
    (hrank : ∀ y : Fin m → ℝ,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ f y).toLinearMap) = k)
    (x : Fin m → ℝ) :
    ∃ φ : OpenPartialHomeomorph (Fin m → ℝ) (Fin m → ℝ),
      x ∈ φ.source ∧ φ x = 0 ∧
      ∀ y ∈ φ.source, f y = f x ↔ φ y ∈ LinearMap.ker (fderiv ℝ f x).toLinearMap := by
  have hf_md : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin p → ℝ) 1 f univ :=
    contMDiffOn_iff_contDiffOn.2 hf.contDiffOn
  have hmf : ∀ y : Fin m → ℝ,
      TauCeti.mfderivRank 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin p → ℝ) f y = k := fun y ↦ by
    rw [TauCeti.mfderivRank_def, mfderiv_eq_fderiv]
    exact hrank y
  obtain ⟨φ, hxφ, -, hφx, -, -, hker⟩ :=
    hf_md.exists_openPartialHomeomorph_apply_eq_iff_mem_ker isOpen_univ (mem_univ x) le_rfl
      fun y _ ↦ (hmf y).le.trans (hmf x).ge
  refine ⟨φ, hxφ, hφx, fun y hy ↦ ?_⟩
  have h := hker y hy
  rw [mfderiv_eq_fderiv] at h
  exact h

/-- **Constant-rank level-set dimension theorem.** If `f : (Fin m → ℝ) → Fin p → ℝ` is `C¹`
with differential of constant rank `k` everywhere on `Fin m → ℝ`, and `v : Fin p → ℝ` has
nonempty preimage `f ⁻¹' {v}`, then `semialgebraicDim (f ⁻¹' {v}) = ((m - k : ℕ) : WithBot ℕ∞)`. -/
theorem semialgebraicDim_preimage_singleton_eq_of_constant_rank {m p k : ℕ}
    {f : (Fin m → ℝ) → Fin p → ℝ} (hf : ContDiff ℝ 1 f) (v : Fin p → ℝ)
    (hne : (f ⁻¹' {v}).Nonempty)
    (hrank : ∀ y : Fin m → ℝ,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ f y).toLinearMap) = k) :
    semialgebraicDim (f ⁻¹' {v}) = ((m - k : ℕ) : WithBot ℕ∞) := by
  have hker_dim (x : Fin m → ℝ) :
      Module.finrank ℝ (LinearMap.ker (fderiv ℝ f x).toLinearMap) = m - k := by
    have h := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ f x).toLinearMap
    rw [hrank x, Module.finrank_fin_fun] at h
    omega
  refine le_antisymm ?_ ?_
  · -- Step 1: Upper bound by embedding an open chart on `t ⊆ f ⁻¹' {v}` into `ker (fderiv ℝ f x)`.
    rw [semialgebraicDim_le_iff]
    rintro t hts ⟨x, hx_t⟩ d ψ hψ
    obtain ⟨φ, hxφ, -, hker⟩ := exists_chart_apply_eq_iff_mem_ker hf hrank x
    let K := LinearMap.ker (fderiv ℝ f x).toLinearMap
    let W : Set t := (Subtype.val : t → Fin m → ℝ) ⁻¹' φ.source
    have hW_open : IsOpen W := φ.open_source.preimage continuous_subtype_val
    have : Nonempty W := ⟨⟨⟨x, hx_t⟩, hxφ⟩⟩
    have hψW : IsOpenEmbedding (ψ ∘ (Subtype.val : W → t)) :=
      hψ.comp hW_open.isOpenEmbedding_subtypeVal
    let θ : W → K := fun w ↦ ⟨φ w.1.1, (hker w.1.1 w.2).1 ((hts w.1.2).trans (hts hx_t).symm)⟩
    have hφ_emb : IsEmbedding (fun y : φ.source ↦ φ y.1) :=
      IsEmbedding.subtypeVal.comp φ.toHomeomorphSourceTarget.isEmbedding
    have hW_emb : IsEmbedding (fun w : W ↦ (⟨w.1.1, w.2⟩ : φ.source)) :=
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict φ.source _
    have hθ_emb : IsEmbedding θ := (hφ_emb.comp hW_emb).codRestrict K _
    have hle := hψW.finrank_le_of_isEmbedding hθ_emb
    rw [Module.finrank_fin_fun, hker_dim x] at hle
    exact_mod_cast hle
  · -- Step 2: Lower bound via restricting `φ.symm` to the open slice `K ∩ φ.target`.
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨φ, hx₀φ, hφx₀, hker⟩ := exists_chart_apply_eq_iff_mem_ker hf hrank x₀
    let K := LinearMap.ker (fderiv ℝ f x₀).toLinearMap
    let eK : K ≃L[ℝ] (Fin (m - k) → ℝ) :=
      (LinearEquiv.ofFinrankEq K (Fin (m - k) → ℝ)
        (by rw [hker_dim x₀, Module.finrank_fin_fun])).toContinuousLinearEquiv
    let U : Set K := (Subtype.val : K → Fin m → ℝ) ⁻¹' φ.target
    have hU_open : IsOpen U := φ.open_target.preimage continuous_subtype_val
    have h0U : (0 : K) ∈ U := by
      change (0 : Fin m → ℝ) ∈ φ.target
      rw [← hφx₀]
      exact φ.map_source hx₀φ
    have : Nonempty U := ⟨⟨0, h0U⟩⟩
    let g : U → Fin m → ℝ := fun z ↦ φ.symm z.1.1
    have hsymm_emb : IsEmbedding (fun z : φ.target ↦ φ.symm z.1) :=
      IsEmbedding.subtypeVal.comp φ.toHomeomorphSourceTarget.symm.isEmbedding
    have hU_emb : IsEmbedding (fun z : U ↦ (⟨z.1.1, z.2⟩ : φ.target)) :=
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict φ.target _
    have hg_emb : IsEmbedding g := hsymm_emb.comp hU_emb
    have hg_range : range g ⊆ f ⁻¹' {v} := by
      rintro _ ⟨z, rfl⟩
      have hsrc : φ.symm z.1.1 ∈ φ.source := φ.map_target z.2
      have hmem : φ (φ.symm z.1.1) ∈ K := by
        rw [φ.right_inv z.2]
        exact z.1.2
      rw [mem_preimage, mem_singleton_iff, ← (mem_singleton_iff.1 (mem_preimage.1 hx₀)),
        hker _ hsrc]
      exact hmem
    have hf_emb : IsOpenEmbedding (fun z : U ↦ eK z.1) :=
      eK.toHomeomorph.isOpenEmbedding.comp hU_open.isOpenEmbedding_subtypeVal
    exact le_semialgebraicDim hg_emb hg_range hf_emb

/-- **Constant-rank level-set dimension upper bound (`C¹` case).** Without nonemptiness of
`f ⁻¹' {v}`, `semialgebraicDim (f ⁻¹' {v}) ≤ ((m - k : ℕ) : WithBot ℕ∞)`. -/
theorem semialgebraicDim_preimage_singleton_le {m p k : ℕ}
    {f : (Fin m → ℝ) → Fin p → ℝ} (hf : ContDiff ℝ 1 f) (v : Fin p → ℝ)
    (hrank : ∀ y : Fin m → ℝ,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ f y).toLinearMap) = k) :
    semialgebraicDim (f ⁻¹' {v}) ≤ ((m - k : ℕ) : WithBot ℕ∞) := by
  rcases (f ⁻¹' {v}).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · exact (semialgebraicDim_preimage_singleton_eq_of_constant_rank hf v hne hrank).le

/-- Every fiber `(fun x i ↦ MvPolynomial.eval x (P i)) ⁻¹' {v}` of a finite polynomial family is
semialgebraic. -/
theorem isSemialgebraic_preimage_eval_singleton {σ τ R : Type*} [CommRing R] [LinearOrder R]
    [Finite τ] (P : τ → MvPolynomial σ R) (v : τ → R) :
    IsSemialgebraic ((fun x i ↦ MvPolynomial.eval x (P i)) ⁻¹' {v}) := by
  convert IsSemialgebraic.iInter fun i ↦ isSemialgebraic_eval_eq (P i) (C (v i)) using 1
  ext x
  simp [funext_iff]

/-- **Polynomial constant-rank level-set dimension theorem.** If
`P : Fin p → MvPolynomial (Fin m) ℝ` has constant Jacobian rank `k` everywhere on `Fin m → ℝ`,
and `v : Fin p → ℝ` has nonempty preimage, then that preimage has semialgebraic dimension
`((m - k : ℕ) : WithBot ℕ∞)`. -/
theorem semialgebraicDim_preimage_eval_singleton_eq_of_constant_rank {m p k : ℕ}
    (P : Fin p → MvPolynomial (Fin m) ℝ) (v : Fin p → ℝ)
    (hne : ((fun x i ↦ MvPolynomial.eval x (P i)) ⁻¹' {v}).Nonempty)
    (hrank : ∀ y : Fin m → ℝ, (TauCeti.jacobiMatrixAt P y).rank = k) :
    semialgebraicDim ((fun x i ↦ MvPolynomial.eval x (P i)) ⁻¹' {v}) =
      ((m - k : ℕ) : WithBot ℕ∞) := by
  refine semialgebraicDim_preimage_singleton_eq_of_constant_rank
    ((analyticOnNhd_eval_family P).contDiff.of_le le_top) v hne fun y ↦ ?_
  rw [TauCeti.fderiv_eval_family P y]
  exact hrank y

/-- **Polynomial constant-rank level-set dimension upper bound.** Without nonemptiness of the
fiber, `semialgebraicDim ((fun x i ↦ MvPolynomial.eval x (P i)) ⁻¹' {v}) ≤
((m - k : ℕ) : WithBot ℕ∞)`. -/
theorem semialgebraicDim_preimage_eval_singleton_le {m p k : ℕ}
    (P : Fin p → MvPolynomial (Fin m) ℝ) (v : Fin p → ℝ)
    (hrank : ∀ y : Fin m → ℝ, (TauCeti.jacobiMatrixAt P y).rank = k) :
    semialgebraicDim ((fun x i ↦ MvPolynomial.eval x (P i)) ⁻¹' {v}) ≤
      ((m - k : ℕ) : WithBot ℕ∞) := by
  rcases ((fun x i ↦ MvPolynomial.eval x (P i)) ⁻¹' {v}).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · exact (semialgebraicDim_preimage_eval_singleton_eq_of_constant_rank P v hne hrank).le

/-- **Submersive polynomial level-set dimension.** If `P : Fin p → MvPolynomial (Fin m) ℝ` has
everywhere surjective Jacobian and `v : Fin p → ℝ` has nonempty preimage, then the level set has
semialgebraic dimension `((m - p : ℕ) : WithBot ℕ∞)`. -/
theorem semialgebraicDim_preimage_eval_singleton_eq_of_surjective {m p : ℕ}
    (P : Fin p → MvPolynomial (Fin m) ℝ) (v : Fin p → ℝ)
    (hne : ((fun x i ↦ MvPolynomial.eval x (P i)) ⁻¹' {v}).Nonempty)
    (hsurj : ∀ y : Fin m → ℝ, (TauCeti.jacobiMatrixAt P y).mulVec.Surjective) :
    semialgebraicDim ((fun x i ↦ MvPolynomial.eval x (P i)) ⁻¹' {v}) =
      ((m - p : ℕ) : WithBot ℕ∞) :=
  semialgebraicDim_preimage_eval_singleton_eq_of_constant_rank P v hne fun y ↦ by
    simpa using Matrix.mulVec_surjective_iff_rank_eq_card.1 (hsurj y)

end ConstantRankLevelSet

/-! ### Concrete benchmark witnesses -/

section BenchmarkWitnesses

private lemma rank_jacobiMatrixAt_fin_one_eq_one {m : ℕ}
    (P : Fin 1 → MvPolynomial (Fin m) ℝ) (j : Fin m)
    (hj : ∀ y : Fin m → ℝ, MvPolynomial.eval y (pderiv j (P 0)) ≠ 0) (y : Fin m → ℝ) :
    (TauCeti.jacobiMatrixAt P y).rank = 1 := by
  have hsurj : (TauCeti.jacobiMatrixAt P y).mulVec.Surjective :=
    mulVec_surjective_jacobiMatrixAt_iff_exists_eval_pderiv_ne_zero.2 ⟨j, hj y⟩
  simpa using Matrix.mulVec_surjective_iff_rank_eq_card.1 hsurj

-- Curved parabola level-set benchmark: `{x : Fin 2 → ℝ | x 0 + x 1 ^ 2 = 0}` is semialgebraic,
-- has constant Jacobian rank `1` everywhere on `ℝ²`, has semialgebraic dimension `1`, and has
-- empty interior in `ℝ²`.
example :
    let P : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ X 0 + X 1 ^ 2
    let V : Set (Fin 2 → ℝ) := {x | x 0 + x 1 ^ 2 = 0}
    IsSemialgebraic V ∧
      (∀ y : Fin 2 → ℝ, (TauCeti.jacobiMatrixAt P y).rank = 1) ∧
      semialgebraicDim V = (1 : ℕ) ∧
      interior V = ∅ := by
  intro P V
  have hV_eq : V = (fun x i ↦ MvPolynomial.eval x (P i)) ⁻¹' {0} := by
    ext x
    simp [V, P, funext_iff]
  have hsemi : IsSemialgebraic V := hV_eq ▸ isSemialgebraic_preimage_eval_singleton P 0
  have hrank : ∀ y : Fin 2 → ℝ, (TauCeti.jacobiMatrixAt P y).rank = 1 :=
    rank_jacobiMatrixAt_fin_one_eq_one P 0 fun _ ↦ by simp [P]
  have hne : V.Nonempty := ⟨0, by simp [V]⟩
  have hdim : semialgebraicDim V = (1 : ℕ) := by
    rw [hV_eq]
    simpa using semialgebraicDim_preimage_eval_singleton_eq_of_constant_rank P 0 (hV_eq ▸ hne) hrank
  have hint : interior V = ∅ := eq_empty_iff_forall_notMem.2 fun x hx ↦ by
    have h2 : semialgebraicDim (interior V) = ((2 : ℕ) : WithBot ℕ∞) :=
      isOpen_interior.semialgebraicDim_eq ⟨x, hx⟩
    have hle : ((2 : ℕ) : WithBot ℕ∞) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
      rw [← h2, ← hdim]
      exact semialgebraicDim_mono interior_subset
    have : 2 ≤ 1 := by exact_mod_cast hle
    omega
  exact ⟨hsemi, hrank, hdim, hint⟩

-- Coordinate projection dimension-drop benchmark: `{x : Fin 2 → ℝ | x 0 = 0}` has constant
-- Jacobian rank `1` and semialgebraic dimension `1`, projecting onto coordinate `0` drops
-- dimension to `0`, and projecting onto coordinate `1` preserves dimension `1`.
example :
    let L : Set (Fin 2 → ℝ) := {x | x 0 = 0}
    let π₀ : Fin 1 → Fin 2 := fun _ ↦ 0
    let π₁ : Fin 1 → Fin 2 := fun _ ↦ 1
    IsSemialgebraic L ∧
      semialgebraicDim L = (1 : ℕ) ∧
      semialgebraicDim ((fun x : Fin 2 → ℝ ↦ x ∘ π₀) '' L) = (0 : ℕ) ∧
      semialgebraicDim ((fun x : Fin 2 → ℝ ↦ x ∘ π₀) '' L) < semialgebraicDim L ∧
      semialgebraicDim ((fun x : Fin 2 → ℝ ↦ x ∘ π₁) '' L) = (1 : ℕ) := by
  intro L π₀ π₁
  let P : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ X 0
  have hL_eq : L = (fun x i ↦ MvPolynomial.eval x (P i)) ⁻¹' {0} := by
    ext x
    simp [L, P, funext_iff]
  have hsemi : IsSemialgebraic L := hL_eq ▸ isSemialgebraic_preimage_eval_singleton P 0
  have hrank : ∀ y : Fin 2 → ℝ, (TauCeti.jacobiMatrixAt P y).rank = 1 :=
    rank_jacobiMatrixAt_fin_one_eq_one P 0 fun _ ↦ by simp [P]
  have hne : L.Nonempty := ⟨0, by simp [L]⟩
  have hdimL : semialgebraicDim L = (1 : ℕ) := by
    rw [hL_eq]
    simpa using semialgebraicDim_preimage_eval_singleton_eq_of_constant_rank P 0 (hL_eq ▸ hne) hrank
  have himg0 : (fun x : Fin 2 → ℝ ↦ x ∘ π₀) '' L = {(0 : Fin 1 → ℝ)} := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨0, by simp [L], ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      ext _
      exact hx
    · ext i
      exact congrFun (mem_singleton_iff.1 hy).symm i
  have hdim0 : semialgebraicDim ((fun x : Fin 2 → ℝ ↦ x ∘ π₀) '' L) = (0 : ℕ) := by
    rw [himg0, semialgebraicDim_singleton]
    rfl
  have hlt : semialgebraicDim ((fun x : Fin 2 → ℝ ↦ x ∘ π₀) '' L) < semialgebraicDim L := by
    rw [hdim0, hdimL]
    exact_mod_cast Nat.zero_lt_one
  have himg1 : (fun x : Fin 2 → ℝ ↦ x ∘ π₁) '' L = univ := by
    ext y
    refine ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨![0, y 0], by simp [L], ?_⟩⟩
    ext i
    fin_cases i
    rfl
  have hdim1 : semialgebraicDim ((fun x : Fin 2 → ℝ ↦ x ∘ π₁) '' L) = (1 : ℕ) := by
    rw [himg1, semialgebraicDim_univ]
  exact ⟨hsemi, hdimL, hdim0, hlt, hdim1⟩

end BenchmarkWitnesses

end PaperLib.RealAlgebraic
