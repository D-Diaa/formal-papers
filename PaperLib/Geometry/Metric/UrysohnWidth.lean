/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

/-!
# Simplicial $k$-Urysohn Width and One-Complex Realizations

This module formalizes Gromov's simplicial $k$-Urysohn width of pseudometric spaces via continuous
maps to geometric realizations of abstract simplicial complexes of dimension at most $k$, together
with $1$-dimensional simplicial realizations of $\mathbb{R}$ and the circle `AddCircle r`. All
definitions and theorems are proved under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Metric.HasUrysohnWidthLE`: predicate expressing that a pseudometric space $X$ has
  simplicial $k$-Urysohn width at most $w$ ($0 \le w$), witnessed by a continuous map into the
  geometric realization of an at most $k$-dimensional abstract simplicial complex whose fibers are
  bounded with diameter at most $w$.
- `PaperLib.Metric.HasBoundedUrysohnWidth`: predicate expressing that $X$ has simplicial
  $k$-Urysohn width at most $w$ for some $w : \mathbb{R}$.

## Main results

- `PaperLib.Metric.hasUrysohnWidthLE_iff_forall_dist_le`: pointwise fiber-distance
  characterization of `HasUrysohnWidthLE`.
- `PaperLib.Metric.HasUrysohnWidthLE.mono`, `PaperLib.Metric.HasBoundedUrysohnWidth.mono`:
  monotonicity in the simplicial dimension $k$ and width bound $w$.
- `PaperLib.Metric.hasUrysohnWidthLE_zero_of_isBounded`: every metrically bounded pseudometric
  space has $0$-Urysohn width at most `_root_.Metric.diam Set.univ`.
- `PaperLib.Metric.not_hasUrysohnWidthLE_zero_real`,
  `PaperLib.Metric.not_hasBoundedUrysohnWidth_zero_real`: $\mathbb{R}$ does not have bounded
  $0$-Urysohn width.
- `PaperLib.Metric.hasUrysohnWidthLE_one_of_continuous_real`: any continuous map $X \to \mathbb{R}$
  whose fibers have pointwise distance at most $w$ witnesses $1$-Urysohn width at most $w$, via
  the infinite $1$-dimensional path complex on `ℤ`.
- `PaperLib.Metric.hasUrysohnWidthLE_one_of_continuous_addCircle`: any continuous map
  $X \to \mathrm{AddCircle}\, r$ ($0 < r$) whose fibers have pointwise distance at most $w$
  witnesses $1$-Urysohn width at most $w$, via the $3$-cycle complex on `Fin 3`.

## References

* M. Gromov, *Filling Riemannian manifolds*, J. Differential Geom. **18** (1983), 1–147,
  doi:10.4310/jdg/1214509283.
* M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces*, Modern Birkhäuser
  Classics, Birkhäuser, Boston, 2007, doi:10.1007/978-0-8176-4583-0.
* S. Buyalo and V. Schroeder, *Elements of Asymptotic Geometry*, EMS Monographs in Mathematics,
  European Mathematical Society, Zürich, 2007, doi:10.4171/036.
* L. Guth, *Volumes of balls in Riemannian manifolds and Uryson width*, J. Topol. Anal. **9**
  (2017), 195–219, doi:10.1142/S1793525317500029.
* P. Papasoglu, *Uryson width and volume*, Geom. Funct. Anal. **30** (2020), 574–587,
  doi:10.1007/s00039-020-00533-5.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Metric

section UrysohnWidth

universe u

/-- A pseudometric space `X` has **simplicial $k$-Urysohn width at most `w`** (`0 ≤ w`) if there
exist an abstract simplicial complex `K` of dimension at most `k` and a continuous map
`f : X → K.Realization` whose fibers are bounded and have diameter at most `w`. -/
@[expose] def HasUrysohnWidthLE (k : ℕ) (w : ℝ) (X : Type u) [PseudoMetricSpace X] : Prop :=
  0 ≤ w ∧ ∃ (ι : Type u) (K : AbstractSimplicialComplex ι),
    K.dimension ≤ (k : WithBot ℕ∞) ∧
      ∃ f : X → K.Realization, Continuous f ∧
        ∀ y : K.Realization, Bornology.IsBounded (f ⁻¹' {y}) ∧ _root_.Metric.diam (f ⁻¹' {y}) ≤ w

/-- Characterization of `PaperLib.Metric.HasUrysohnWidthLE` by pointwise fiber distance
bounds. -/
theorem hasUrysohnWidthLE_iff_forall_dist_le {k : ℕ} {w : ℝ} {X : Type u}
    [PseudoMetricSpace X] :
    HasUrysohnWidthLE k w X ↔
      0 ≤ w ∧ ∃ (ι : Type u) (K : AbstractSimplicialComplex ι),
        K.dimension ≤ (k : WithBot ℕ∞) ∧
          ∃ f : X → K.Realization, Continuous f ∧
            ∀ x₁ x₂ : X, f x₁ = f x₂ → dist x₁ x₂ ≤ w := by
  rw [HasUrysohnWidthLE]
  refine and_congr_right fun hw ↦ exists_congr fun ι ↦ exists_congr fun K ↦
    and_congr_right fun _ ↦ exists_congr fun f ↦ and_congr_right fun _ ↦
      ⟨fun h x₁ x₂ hx ↦
        (_root_.Metric.dist_le_diam_of_mem (h (f x₁)).left rfl hx.symm).trans (h (f x₁)).right,
       fun h y ↦ ?_⟩
  rcases (f ⁻¹' {y}).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [hemp]
    exact ⟨Bornology.isBounded_empty, by simp [hw]⟩
  · refine ⟨(_root_.Metric.isBounded_closedBall (x := x₀) (r := w)).subset fun x hx ↦ ?_,
        _root_.Metric.diam_le_of_forall_dist_le hw fun x₁ hx₁ x₂ hx₂ ↦
          h x₁ x₂ (hx₁.trans hx₂.symm)⟩
    rw [_root_.Metric.mem_closedBall]
    exact h x x₀ (hx.trans hx₀.symm)

/-- Monotonicity of `PaperLib.Metric.HasUrysohnWidthLE` in the simplicial dimension `k` and width
bound `w`. -/
theorem HasUrysohnWidthLE.mono {k₁ k₂ : ℕ} {w₁ w₂ : ℝ} {X : Type u} [PseudoMetricSpace X]
    (hk : k₁ ≤ k₂) (hw : w₁ ≤ w₂) (h : HasUrysohnWidthLE k₁ w₁ X) :
    HasUrysohnWidthLE k₂ w₂ X := by
  rw [hasUrysohnWidthLE_iff_forall_dist_le] at h ⊢
  obtain ⟨hw₁, ι, K, hdim, f, hf, hdist⟩ := h
  exact ⟨hw₁.trans hw, ι, K, hdim.trans (by exact_mod_cast hk), f, hf,
    fun x₁ x₂ hx ↦ (hdist x₁ x₂ hx).trans hw⟩

/-- A pseudometric space `X` has **bounded simplicial $k$-Urysohn width** if
`HasUrysohnWidthLE k w X` holds for some `w : ℝ`. -/
@[expose] def HasBoundedUrysohnWidth (k : ℕ) (X : Type u) [PseudoMetricSpace X] : Prop :=
  ∃ w : ℝ, HasUrysohnWidthLE k w X

/-- Monotonicity of `PaperLib.Metric.HasBoundedUrysohnWidth` in the simplicial dimension `k`. -/
theorem HasBoundedUrysohnWidth.mono {k₁ k₂ : ℕ} {X : Type u} [PseudoMetricSpace X]
    (hk : k₁ ≤ k₂) (h : HasBoundedUrysohnWidth k₁ X) : HasBoundedUrysohnWidth k₂ X :=
  let ⟨w, hw⟩ := h
  ⟨w, hw.mono hk le_rfl⟩

/-- Every metrically bounded pseudometric space has $0$-Urysohn width at most
`_root_.Metric.diam Set.univ`. -/
theorem hasUrysohnWidthLE_zero_of_isBounded {X : Type u} [PseudoMetricSpace X]
    (hb : Bornology.IsBounded (Set.univ : Set X)) :
    HasUrysohnWidthLE 0 (_root_.Metric.diam (Set.univ : Set X)) X := by
  rw [hasUrysohnWidthLE_iff_forall_dist_le]
  let K : AbstractSimplicialComplex (ULift.{u} Unit) := ⊥
  have hdim : K.dimension ≤ (0 : WithBot ℕ∞) := by
    simpa using AbstractSimplicialComplex.dimension_le_card_sub_one (K := K)
      (V := (Finset.univ : Finset (ULift.{u} Unit))) fun σ _ ↦ Finset.subset_univ σ
  exact ⟨_root_.Metric.diam_nonneg, ULift.{u} Unit, K, hdim,
    fun _ ↦ AbstractSimplicialComplex.vertex K (ULift.up ()), continuous_const,
    fun x₁ x₂ _ ↦ _root_.Metric.dist_le_diam_of_mem hb (Set.mem_univ x₁) (Set.mem_univ x₂)⟩

/-- Negative witness: `ℝ` does not have $0$-Urysohn width at most `w` for any `w : ℝ`. -/
theorem not_hasUrysohnWidthLE_zero_real (w : ℝ) : ¬ HasUrysohnWidthLE 0 w ℝ := by
  rw [hasUrysohnWidthLE_iff_forall_dist_le]
  rintro ⟨hw, ι, K, hdim, f, hf, hdist⟩
  have hle : K ≤ ⊥ := fun σ hσ ↦ by
    have hdim0 : K.toPreAbstractSimplicialComplex.dimension ≤ 0 := by
      rwa [AbstractSimplicialComplex.dimension_toPreAbstractSimplicialComplex]
    obtain ⟨v, hv⟩ := (PreAbstractSimplicialComplex.dimension_le_zero_iff.mp hdim0) σ hσ
    rw [hv]
    exact AbstractSimplicialComplex.singleton_mem ⊥ v
  let _ : TopologicalSpace ι := ⊥
  let _ : DiscreteTopology ι := ⟨rfl⟩
  let g : K.Realization → ι := fun y ↦
    AbstractSimplicialComplex.realizationBotHomeomorph
      (AbstractSimplicialComplex.realizationMap hle y)
  have hg : Continuous g := AbstractSimplicialComplex.realizationBotHomeomorph.continuous.comp
    (AbstractSimplicialComplex.continuous_realizationMap hle)
  have hconst : g (f (w + 1)) = g (f 0) :=
    (isPreconnected_univ.image (g ∘ f) (hg.comp hf).continuousOn).subsingleton
      (Set.mem_image_of_mem _ (Set.mem_univ _)) (Set.mem_image_of_mem _ (Set.mem_univ _))
  have hfeq : f (w + 1) = f 0 :=
    (AbstractSimplicialComplex.realizationBotHomeomorph.injective.comp
      (AbstractSimplicialComplex.realizationMap_injective hle)) hconst
  have hle' := hdist (w + 1) 0 hfeq
  rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)] at hle'
  linarith

/-- Negative witness: `ℝ` does not have bounded $0$-Urysohn width. -/
theorem not_hasBoundedUrysohnWidth_zero_real : ¬ HasBoundedUrysohnWidth 0 ℝ :=
  fun ⟨w, hw⟩ ↦ not_hasUrysohnWidthLE_zero_real w hw

section OneManifoldEmbeddings

private lemma mem_convexHull_pair {ι : Type*} (a b : ι) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • Finsupp.single a (1 : ℝ) + t • Finsupp.single b (1 : ℝ) ∈
      convexHull ℝ ((fun v : ι ↦ Finsupp.single v (1 : ℝ)) '' ({a, b} : Set ι)) := by
  refine (convex_convexHull ℝ _) (subset_convexHull ℝ _ ?_) (subset_convexHull ℝ _ ?_)
    (sub_nonneg.2 ht1) ht0 (by ring)
  · exact ⟨a, Or.inl rfl, rfl⟩
  · exact ⟨b, Or.inr rfl, rfl⟩

private lemma mem_convexHull_finset_pair {ι : Type*} [DecidableEq ι]
    (dec : DecidableEq (ι →₀ ℝ)) (a b : ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • Finsupp.single a (1 : ℝ) + t • Finsupp.single b (1 : ℝ) ∈
      convexHull ℝ ((@Finset.image ι (ι →₀ ℝ) dec (fun v ↦ Finsupp.single v (1 : ℝ))
        ({a, b} : Finset ι) : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) := by
  rw [@Finset.coe_image ι (ι →₀ ℝ) dec, Finset.coe_insert, Finset.coe_singleton]
  exact mem_convexHull_pair a b ht0 ht1

/-- The infinite $1$-dimensional path simplicial complex on `ULift ℤ` with edges `{n, n + 1}`. -/
private noncomputable def pathComplexZ : AbstractSimplicialComplex (ULift.{u} ℤ) where
  faces := {σ : Finset (ULift.{u} ℤ) | σ.Nonempty ∧ ∃ n : ℤ, σ ⊆ {ULift.up n, ULift.up (n + 1)}}
  isRelLowerSet_faces _ hσ := ⟨hσ.left, fun _ hτ hne ↦
    ⟨hne, let ⟨n, hn⟩ := hσ.right; ⟨n, hτ.trans hn⟩⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, v.down, Finset.singleton_subset_iff.2 (by simp)⟩

private lemma dimension_pathComplexZ_le_one :
    (pathComplexZ.{u}).dimension ≤ (1 : WithBot ℕ∞) := by
  rw [AbstractSimplicialComplex.dimension_le_iff]
  rintro σ ⟨-, n, hn⟩
  exact_mod_cast Nat.sub_le_sub_right ((Finset.card_le_card hn).trans Finset.card_le_two) 1

private noncomputable def realToPathFun (t : ℝ) : ULift.{u} ℤ →₀ ℝ :=
  (1 - (t - (⌊t⌋ : ℝ))) • Finsupp.single (ULift.up ⌊t⌋) (1 : ℝ) +
    (t - (⌊t⌋ : ℝ)) • Finsupp.single (ULift.up (⌊t⌋ + 1)) (1 : ℝ)

private lemma realToPathFun_eq_of_mem_Icc {n : ℤ} {t : ℝ}
    (ht : t ∈ Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ)) :
    realToPathFun.{u} t =
      (1 - (t - (n : ℝ))) • Finsupp.single (ULift.up n) (1 : ℝ) +
        (t - (n : ℝ)) • Finsupp.single (ULift.up (n + 1)) (1 : ℝ) := by
  rcases eq_or_lt_of_le ht.right with rfl | hlt
  · simp [realToPathFun]
  · have hfl : ⌊t⌋ = n := Int.floor_eq_iff.2 ⟨ht.left, by simpa using hlt⟩
    simp [realToPathFun, hfl]

private lemma realToPathFun_mem (t : ℝ) :
    realToPathFun.{u} t ∈
      (AbstractSimplicialComplex.standardGeometricComplex pathComplexZ.{u}).space := by
  rw [AbstractSimplicialComplex.mem_realization_iff]
  refine ⟨{ULift.up ⌊t⌋, ULift.up (⌊t⌋ + 1)}, ⟨by simp, ⌊t⌋, Subset.rfl⟩, ?_⟩
  exact mem_convexHull_finset_pair _ _ _ (sub_nonneg.2 (Int.floor_le t))
    (by linarith [Int.lt_floor_add_one t])

/-- Canonical continuous injection from `ℝ` into the $1$-dimensional path complex realization. -/
private noncomputable def realToPathRealization : ℝ → (pathComplexZ.{u}).Realization :=
  fun t ↦ ⟨realToPathFun.{u} t, realToPathFun_mem.{u} t⟩

private lemma continuous_realToPathRealization : Continuous (realToPathRealization.{u}) := by
  have hpiece : ∀ n : ℤ,
      ContinuousOn (realToPathRealization.{u}) (Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ)) :=
    fun n ↦ by
      let σ : TauCeti.SetLike.Face pathComplexZ.{u} :=
        ⟨{ULift.up n, ULift.up (n + 1)}, ⟨by simp, n, Subset.rfl⟩⟩
      let g : Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ) →
          AbstractSimplicialComplex.StandardSimplex σ.val :=
        fun s ↦ ⟨realToPathFun.{u} s.val, by
          rw [realToPathFun_eq_of_mem_Icc.{u} s.property]
          exact mem_convexHull_finset_pair _ (ULift.up n) (ULift.up (n + 1))
            (sub_nonneg.2 s.property.left)
            (by have := s.property.right; push_cast at this; linarith)⟩
      have hg_cont : Continuous g := by
        rw [continuous_induced_rng]
        refine continuous_pi fun v ↦ ?_
        change Continuous fun s : Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ) ↦ (g s).val v
        have heq : (fun s : Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ) ↦ (g s).val v) = fun s ↦
            (1 - (s.val - (n : ℝ))) * Finsupp.single (ULift.up n) (1 : ℝ) v +
              (s.val - (n : ℝ)) * Finsupp.single (ULift.up (n + 1)) (1 : ℝ) v := by
          ext s
          dsimp only [g]
          rw [realToPathFun_eq_of_mem_Icc.{u} s.property]
          simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [heq]
        exact ((continuous_const.sub (continuous_subtype_val.sub continuous_const)).mul
          continuous_const).add ((continuous_subtype_val.sub continuous_const).mul continuous_const)
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((AbstractSimplicialComplex.continuous_faceInclusion pathComplexZ.{u} σ).comp
        hg_cont).congr fun s ↦ Subtype.ext ?_
      rw [Function.comp_apply, AbstractSimplicialComplex.faceInclusion_val]
      rfl
  rw [continuous_iff_continuousAt]
  intro t
  let n : ℤ := ⌊t⌋
  have hU : Set.Icc ((n - 1 : ℤ) : ℝ) ((n + 1 : ℤ) : ℝ) ∈ 𝓝 t :=
    Icc_mem_nhds (by push_cast; linarith [Int.floor_le t])
      (by push_cast; exact Int.lt_floor_add_one t)
  have hunion : Set.Icc ((n - 1 : ℤ) : ℝ) ((n + 1 : ℤ) : ℝ) =
      Set.Icc ((n - 1 : ℤ) : ℝ) (n : ℝ) ∪ Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ) :=
    (Set.Icc_union_Icc_eq_Icc (by push_cast; linarith) (by push_cast; linarith)).symm
  have h1 := hpiece (n - 1)
  rw [show ((n - 1 + 1 : ℤ) : ℝ) = (n : ℝ) by push_cast; ring] at h1
  exact (hunion ▸ h1.union_of_isClosed (hpiece n) isClosed_Icc isClosed_Icc).continuousAt hU

private lemma injective_realToPathRealization :
    Function.Injective (realToPathRealization.{u}) := by
  intro s t hst
  have heval : ∀ u : ℝ,
      (realToPathFun.{u} u).sum (fun (v : ULift.{u} ℤ) c ↦ c * (v.down : ℝ)) = u := fun u ↦ by
    rw [realToPathFun, Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring),
      Finsupp.sum_smul_index' (fun _ ↦ by ring), Finsupp.sum_smul_index' (fun _ ↦ by ring),
      Finsupp.sum_single_index (by ring), Finsupp.sum_single_index (by ring)]
    simp only [Int.cast_add, Int.cast_one]
    ring
  rw [← heval s, ← heval t]
  exact congrArg (fun x ↦ x.val.sum (fun (v : ULift.{u} ℤ) c ↦ c * (v.down : ℝ))) hst

/-- The $3$-cycle $1$-dimensional simplicial complex on `ULift (Fin 3)` (proper nonempty
subsets). -/
private noncomputable def cycleThreeComplex : AbstractSimplicialComplex (ULift.{u} (Fin 3)) where
  faces := {σ : Finset (ULift.{u} (Fin 3)) | σ.Nonempty ∧ σ ≠ Finset.univ}
  isRelLowerSet_faces _ hσ := ⟨hσ.left, fun _ hτ hne ↦ ⟨hne, fun huniv ↦
    hσ.right (Finset.eq_univ_iff_forall.2 fun v ↦ hτ (huniv ▸ Finset.mem_univ v))⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, fun huniv ↦ by
    have := congrArg Finset.card huniv
    simp at this⟩

private lemma dimension_cycleThreeComplex_le_one :
    (cycleThreeComplex.{u}).dimension ≤ (1 : WithBot ℕ∞) := by
  rw [AbstractSimplicialComplex.dimension_le_iff]
  rintro σ ⟨-, hne⟩
  have hlt : σ.card < (Finset.univ : Finset (ULift.{u} (Fin 3))).card :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.2 hne)
  simp only [Finset.card_univ, Fintype.card_ulift, Fintype.card_fin] at hlt
  exact_mod_cast (by omega : σ.card - 1 ≤ 1)

private noncomputable def triWeight (k : Fin 3) (z : AddCircle (3 : ℝ)) : ℝ :=
  max 0 (1 - ‖z - ((k.val : ℝ) : AddCircle (3 : ℝ))‖)

private lemma continuous_triWeight (k : Fin 3) : Continuous (triWeight k) :=
  continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)

private lemma addCircle3_norm_sub_eq {t k : ℝ} (h : |t - k| ≤ 3 / 2) :
    ‖((t : ℝ) : AddCircle (3 : ℝ)) - ((k : ℝ) : AddCircle (3 : ℝ))‖ = |t - k| := by
  rw [← QuotientAddGroup.mk_sub, (AddCircle.norm_coe_eq_abs_iff (3 : ℝ) (by norm_num)).2]
  simpa [abs_of_pos (show (0 : ℝ) < 3 by norm_num)] using h

private lemma addCircle3_norm_sub_ge_one {t k : ℝ} (h1 : 1 ≤ |t - k|) (h2 : |t - k| ≤ 2) :
    1 ≤ ‖((t : ℝ) : AddCircle (3 : ℝ)) - ((k : ℝ) : AddCircle (3 : ℝ))‖ := by
  rw [← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
  set m : ℤ := round ((3 : ℝ)⁻¹ * (t - k))
  rcases le_or_gt m (-1) with hm | hm
  · have : (m : ℝ) * 3 ≤ -3 := by linarith [show (m : ℝ) ≤ -1 by exact_mod_cast hm]
    exact le_abs.2 (Or.inl (by linarith [(abs_le.1 h2).left]))
  · rcases le_or_gt 1 m with hm1 | _
    · have : 3 ≤ (m : ℝ) * 3 := by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm1]
      exact le_abs.2 (Or.inr (by linarith [(abs_le.1 h2).right]))
    · have hm_eq : m = 0 := by omega
      simpa [hm_eq] using h1

private lemma triWeight_eq_on_Icc01 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    triWeight 0 (t : AddCircle (3 : ℝ)) = 1 - t ∧
    triWeight 1 (t : AddCircle (3 : ℝ)) = t ∧
    triWeight 2 (t : AddCircle (3 : ℝ)) = 0 := by
  have h0 : ‖(t : AddCircle (3 : ℝ)) - (((0 : Fin 3).val : ℝ) : AddCircle (3 : ℝ))‖ = t := by
    rw [Fin.val_zero, Nat.cast_zero, addCircle3_norm_sub_eq
      (by rw [sub_zero, abs_of_nonneg ht0]; linarith), sub_zero, abs_of_nonneg ht0]
  have h1 : ‖(t : AddCircle (3 : ℝ)) - (((1 : Fin 3).val : ℝ) : AddCircle (3 : ℝ))‖ = 1 - t := by
    rw [Fin.val_one, Nat.cast_one, addCircle3_norm_sub_eq
      (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht1)]; linarith),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht1)]
  have h2 : 1 ≤ ‖(t : AddCircle (3 : ℝ)) - (((2 : Fin 3).val : ℝ) : AddCircle (3 : ℝ))‖ := by
    refine addCircle3_norm_sub_ge_one ?_ ?_
    · rw [Fin.val_two, Nat.cast_ofNat, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · rw [Fin.val_two, Nat.cast_ofNat, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  exact ⟨by rw [triWeight, h0, max_eq_right (by linarith)],
    by rw [triWeight, h1, max_eq_right (by linarith)]; ring,
    by rw [triWeight]; exact max_eq_left (by linarith)⟩

private lemma triWeight_eq_on_Icc12 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    triWeight 0 (t : AddCircle (3 : ℝ)) = 0 ∧
    triWeight 1 (t : AddCircle (3 : ℝ)) = 2 - t ∧
    triWeight 2 (t : AddCircle (3 : ℝ)) = t - 1 := by
  have h0 : 1 ≤ ‖(t : AddCircle (3 : ℝ)) - (((0 : Fin 3).val : ℝ) : AddCircle (3 : ℝ))‖ := by
    refine addCircle3_norm_sub_ge_one ?_ ?_
    · rw [Fin.val_zero, Nat.cast_zero, sub_zero, abs_of_nonneg (by linarith)]; linarith
    · rw [Fin.val_zero, Nat.cast_zero, sub_zero, abs_of_nonneg (by linarith)]; linarith
  have h1 : ‖(t : AddCircle (3 : ℝ)) - (((1 : Fin 3).val : ℝ) : AddCircle (3 : ℝ))‖ = t - 1 := by
    rw [Fin.val_one, Nat.cast_one, addCircle3_norm_sub_eq
      (by rw [abs_of_nonneg (by linarith)]; linarith), abs_of_nonneg (by linarith)]
  have h2 : ‖(t : AddCircle (3 : ℝ)) - (((2 : Fin 3).val : ℝ) : AddCircle (3 : ℝ))‖ = 2 - t := by
    rw [Fin.val_two, Nat.cast_ofNat, addCircle3_norm_sub_eq
      (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith),
      abs_sub_comm, abs_of_nonneg (by linarith)]
  exact ⟨by rw [triWeight]; exact max_eq_left (by linarith),
    by rw [triWeight, h1, max_eq_right (by linarith)]; ring,
    by rw [triWeight, h2, max_eq_right (by linarith)]; ring⟩

private lemma triWeight_eq_on_Icc23 {t : ℝ} (ht2 : 2 ≤ t) (ht3 : t ≤ 3) :
    triWeight 0 (t : AddCircle (3 : ℝ)) = t - 2 ∧
    triWeight 1 (t : AddCircle (3 : ℝ)) = 0 ∧
    triWeight 2 (t : AddCircle (3 : ℝ)) = 3 - t := by
  have h0 : ‖(t : AddCircle (3 : ℝ)) - (((0 : Fin 3).val : ℝ) : AddCircle (3 : ℝ))‖ = 3 - t := by
    have heq : (t : AddCircle (3 : ℝ)) - (((0 : Fin 3).val : ℝ) : AddCircle (3 : ℝ)) =
        ((t - 3 : ℝ) : AddCircle (3 : ℝ)) := by
      simp only [Fin.val_zero, Nat.cast_zero, QuotientAddGroup.mk_zero, sub_zero]
      rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      exact ⟨1, by ring⟩
    rw [heq, (AddCircle.norm_coe_eq_abs_iff (3 : ℝ) (by norm_num)).2
      (by rw [abs_of_nonpos (by linarith), abs_of_pos (by norm_num)]; linarith),
      abs_of_nonpos (by linarith), neg_sub]
  have h1 : 1 ≤ ‖(t : AddCircle (3 : ℝ)) - (((1 : Fin 3).val : ℝ) : AddCircle (3 : ℝ))‖ := by
    refine addCircle3_norm_sub_ge_one ?_ ?_
    · rw [Fin.val_one, Nat.cast_one, abs_of_nonneg (by linarith)]; linarith
    · rw [Fin.val_one, Nat.cast_one, abs_of_nonneg (by linarith)]; linarith
  have h2 : ‖(t : AddCircle (3 : ℝ)) - (((2 : Fin 3).val : ℝ) : AddCircle (3 : ℝ))‖ = t - 2 := by
    rw [Fin.val_two, Nat.cast_ofNat, addCircle3_norm_sub_eq
      (by rw [abs_of_nonneg (by linarith)]; linarith), abs_of_nonneg (by linarith)]
  exact ⟨by rw [triWeight, h0, max_eq_right (by linarith)]; ring,
    by rw [triWeight]; exact max_eq_left (by linarith),
    by rw [triWeight, h2, max_eq_right (by linarith)]; ring⟩

private noncomputable def cycleThreeFun (z : AddCircle (3 : ℝ)) : ULift.{u} (Fin 3) →₀ ℝ :=
  triWeight 0 z • Finsupp.single (ULift.up (0 : Fin 3)) (1 : ℝ) +
  triWeight 1 z • Finsupp.single (ULift.up (1 : Fin 3)) (1 : ℝ) +
  triWeight 2 z • Finsupp.single (ULift.up (2 : Fin 3)) (1 : ℝ)

private lemma addCircle3_mem_Icc (z : AddCircle (3 : ℝ)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 3, (t : AddCircle (3 : ℝ)) = z := by
  let _ : Fact ((0 : ℝ) < 3) := ⟨by norm_num⟩
  refine ⟨(AddCircle.equivIco (3 : ℝ) 0 z : ℝ), ?_, AddCircle.coe_equivIco⟩
  have h := (AddCircle.equivIco (3 : ℝ) 0 z).property
  exact ⟨h.left, (by linarith [h.right] : (AddCircle.equivIco (3 : ℝ) 0 z : ℝ) ≤ 3)⟩

private lemma cycleThreeFun_mem_edge (dec : DecidableEq (ULift.{u} (Fin 3) →₀ ℝ))
    (i : Fin 3) {t : ℝ} (ht : t ∈ Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1)) :
    cycleThreeFun.{u} (t : AddCircle (3 : ℝ)) ∈
      convexHull ℝ ((@Finset.image (ULift.{u} (Fin 3)) (ULift.{u} (Fin 3) →₀ ℝ) dec
        (fun v ↦ Finsupp.single v (1 : ℝ)) {ULift.up i, ULift.up (i + 1)} :
          Finset (ULift.{u} (Fin 3) →₀ ℝ)) : Set (ULift.{u} (Fin 3) →₀ ℝ)) := by
  fin_cases i
  · simp only [Nat.cast_zero, zero_add] at ht
    obtain ⟨w0, w1, w2⟩ := triWeight_eq_on_Icc01 ht.left ht.right
    have hfun : cycleThreeFun.{u} (t : AddCircle (3 : ℝ)) =
        (1 - t) • Finsupp.single (ULift.up (0 : Fin 3)) (1 : ℝ) +
          t • Finsupp.single (ULift.up (1 : Fin 3)) (1 : ℝ) := by
      ext ⟨k⟩; fin_cases k <;> simp [cycleThreeFun, w0, w1, w2]
    rw [hfun]
    exact mem_convexHull_finset_pair dec (ULift.up (0 : Fin 3)) (ULift.up (0 + 1 : Fin 3))
      ht.left ht.right
  · simp only [Nat.cast_one] at ht
    obtain ⟨w0, w1, w2⟩ := triWeight_eq_on_Icc12 ht.left (by linarith [ht.right])
    have hfun : cycleThreeFun.{u} (t : AddCircle (3 : ℝ)) =
        (1 - (t - 1)) • Finsupp.single (ULift.up (1 : Fin 3)) (1 : ℝ) +
          (t - 1) • Finsupp.single (ULift.up (2 : Fin 3)) (1 : ℝ) := by
      ext ⟨k⟩; fin_cases k <;> simp [cycleThreeFun, w0, w1, w2]; ring
    rw [hfun]
    exact mem_convexHull_finset_pair dec (ULift.up (1 : Fin 3)) (ULift.up (1 + 1 : Fin 3))
      (by linarith [ht.left]) (by linarith [ht.right])
  · simp only [Nat.cast_ofNat] at ht
    obtain ⟨w0, w1, w2⟩ := triWeight_eq_on_Icc23 ht.left (by linarith [ht.right])
    have hfun : cycleThreeFun.{u} (t : AddCircle (3 : ℝ)) =
        (1 - (t - 2)) • Finsupp.single (ULift.up (2 : Fin 3)) (1 : ℝ) +
          (t - 2) • Finsupp.single (ULift.up (0 : Fin 3)) (1 : ℝ) := by
      ext ⟨k⟩; fin_cases k <;> simp [cycleThreeFun, w0, w1, w2]; ring
    rw [hfun]
    exact mem_convexHull_finset_pair dec (ULift.up (2 : Fin 3)) (ULift.up (2 + 1 : Fin 3))
      (t := t - 2) (by linarith [ht.left]) (by linarith [ht.right])

private lemma cycleThreeFun_mem (z : AddCircle (3 : ℝ)) :
    cycleThreeFun.{u} z ∈
      (AbstractSimplicialComplex.standardGeometricComplex cycleThreeComplex.{u}).space := by
  rw [AbstractSimplicialComplex.mem_realization_iff]
  obtain ⟨t, ht, rfl⟩ := addCircle3_mem_Icc z
  have hface : ∀ i : Fin 3, ({ULift.up i, ULift.up (i + 1)} : Finset (ULift.{u} (Fin 3))) ∈
      cycleThreeComplex.{u} := fun i ↦ ⟨by simp, fun huniv ↦ by
    have hcard := congrArg Finset.card huniv
    simp only [Finset.card_univ, Fintype.card_ulift, Fintype.card_fin] at hcard
    exact absurd hcard (Nat.ne_of_lt (Nat.lt_of_le_of_lt Finset.card_le_two (by decide)))⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · exact ⟨_, hface 0, cycleThreeFun_mem_edge _ 0 ⟨by simpa using ht.left, by simpa using ht1⟩⟩
  · rcases le_or_gt t 2 with ht2 | ht2
    · exact ⟨_, hface 1,
        cycleThreeFun_mem_edge _ 1 ⟨by simpa using ht1.le, by norm_num; exact ht2⟩⟩
    · exact ⟨_, hface 2,
        cycleThreeFun_mem_edge _ 2 ⟨by simpa using ht2.le, by norm_num; exact ht.right⟩⟩

/-- Canonical continuous injection from `AddCircle 3` to the $3$-cycle complex realization. -/
private noncomputable def addCircle3ToCycleThree :
    AddCircle (3 : ℝ) → (cycleThreeComplex.{u}).Realization :=
  fun z ↦ ⟨cycleThreeFun.{u} z, cycleThreeFun_mem.{u} z⟩

private lemma continuous_addCircle3ToCycleThree :
    Continuous (addCircle3ToCycleThree.{u}) := by
  let A (i : Fin 3) : Set (AddCircle (3 : ℝ)) :=
    ((↑) : ℝ → AddCircle (3 : ℝ)) '' Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1)
  have hcoe_cont : Continuous ((↑) : ℝ → AddCircle (3 : ℝ)) := by fun_prop
  have hA_closed : ∀ i : Fin 3, IsClosed (A i) := fun i ↦
    (isCompact_Icc.image hcoe_cont).isClosed
  have hA_univ : A 0 ∪ (A 1 ∪ A 2) = Set.univ := by
    ext z; simp only [mem_union, mem_univ, iff_true]
    obtain ⟨t, ht, rfl⟩ := addCircle3_mem_Icc z
    rcases le_or_gt t 1 with ht1 | ht1
    · exact Or.inl ⟨t, ⟨by simpa using ht.left, by simpa using ht1⟩, rfl⟩
    · rcases le_or_gt t 2 with ht2 | ht2
      · exact Or.inr (Or.inl ⟨t, ⟨by simpa using ht1.le, by norm_num; exact ht2⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨t, ⟨by simpa using ht2.le, by norm_num; exact ht.right⟩, rfl⟩)
  have hA_cont : ∀ i : Fin 3, ContinuousOn (addCircle3ToCycleThree.{u}) (A i) := fun i ↦ by
    let σ : TauCeti.SetLike.Face cycleThreeComplex.{u} :=
      ⟨{ULift.up i, ULift.up (i + 1)}, ⟨by simp, fun huniv ↦ by
        have hcard := congrArg Finset.card huniv
        simp only [Finset.card_univ, Fintype.card_ulift, Fintype.card_fin] at hcard
        exact absurd hcard (Nat.ne_of_lt (Nat.lt_of_le_of_lt Finset.card_le_two (by decide)))⟩⟩
    let g : A i → AbstractSimplicialComplex.StandardSimplex σ.val := fun z ↦
      ⟨cycleThreeFun.{u} z.val, let ⟨t, ht, htz⟩ := z.property; htz ▸ cycleThreeFun_mem_edge _ i ht⟩
    have hg_cont : Continuous g := by
      rw [continuous_induced_rng]
      refine continuous_pi fun v ↦ ?_
      dsimp only [g, cycleThreeFun, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      exact (((continuous_triWeight 0).comp continuous_subtype_val).mul continuous_const).add
        (((continuous_triWeight 1).comp continuous_subtype_val).mul continuous_const) |>.add
        (((continuous_triWeight 2).comp continuous_subtype_val).mul continuous_const)
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((AbstractSimplicialComplex.continuous_faceInclusion cycleThreeComplex.{u} σ).comp
      hg_cont).congr fun z ↦ Subtype.ext ?_
    rw [Function.comp_apply, AbstractSimplicialComplex.faceInclusion_val]
    rfl
  rw [← continuousOn_univ, ← hA_univ]
  exact (hA_cont 0).union_of_isClosed ((hA_cont 1).union_of_isClosed (hA_cont 2)
    (hA_closed 1) (hA_closed 2)) (hA_closed 0) ((hA_closed 1).union (hA_closed 2))

private lemma injective_addCircle3ToCycleThree :
    Function.Injective (addCircle3ToCycleThree.{u}) := by
  intro z₁ z₂ hz
  have hwt : ∀ k : Fin 3, triWeight k z₁ = triWeight k z₂ := fun k ↦ by
    have heval := congrArg (fun x : (cycleThreeComplex.{u}).Realization ↦ x.val (ULift.up k)) hz
    fin_cases k <;> simpa [addCircle3ToCycleThree, cycleThreeFun] using heval
  obtain ⟨t₁, ht₁, rfl⟩ := addCircle3_mem_Icc z₁
  obtain ⟨t₂, ht₂, rfl⟩ := addCircle3_mem_Icc z₂
  rcases le_or_gt t₁ 1 with h1₁ | h1₁
  · rcases le_or_gt t₂ 1 with h1₂ | h1₂
    · obtain ⟨_, a1, _⟩ := triWeight_eq_on_Icc01 ht₁.left h1₁
      obtain ⟨_, b1, _⟩ := triWeight_eq_on_Icc01 ht₂.left h1₂
      rw [show t₁ = t₂ by linarith [hwt 1]]
    · rcases le_or_gt t₂ 2 with h2₂ | h2₂
      · obtain ⟨a0, a1, a2⟩ := triWeight_eq_on_Icc01 ht₁.left h1₁
        obtain ⟨b0, b1, b2⟩ := triWeight_eq_on_Icc12 h1₂.le h2₂
        rw [show t₁ = 1 by linarith [hwt 0, hwt 1, hwt 2],
          show t₂ = 1 by linarith [hwt 0, hwt 1, hwt 2]]
      · obtain ⟨a0, a1, a2⟩ := triWeight_eq_on_Icc01 ht₁.left h1₁
        obtain ⟨b0, b1, b2⟩ := triWeight_eq_on_Icc23 h2₂.le ht₂.right
        rw [show t₁ = 0 by linarith [hwt 0, hwt 1, hwt 2],
          show t₂ = 3 by linarith [hwt 0, hwt 1, hwt 2],
          eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        exact ⟨-1, by norm_num⟩
  · rcases le_or_gt t₁ 2 with h2₁ | h2₁
    · rcases le_or_gt t₂ 1 with h1₂ | h1₂
      · obtain ⟨a0, a1, a2⟩ := triWeight_eq_on_Icc12 h1₁.le h2₁
        obtain ⟨b0, b1, b2⟩ := triWeight_eq_on_Icc01 ht₂.left h1₂
        rw [show t₁ = 1 by linarith [hwt 0, hwt 1, hwt 2],
          show t₂ = 1 by linarith [hwt 0, hwt 1, hwt 2]]
      · rcases le_or_gt t₂ 2 with h2₂ | h2₂
        · obtain ⟨_, _, a2⟩ := triWeight_eq_on_Icc12 h1₁.le h2₁
          obtain ⟨_, _, b2⟩ := triWeight_eq_on_Icc12 h1₂.le h2₂
          rw [show t₁ = t₂ by linarith [hwt 2]]
        · obtain ⟨a0, a1, a2⟩ := triWeight_eq_on_Icc12 h1₁.le h2₁
          obtain ⟨b0, b1, b2⟩ := triWeight_eq_on_Icc23 h2₂.le ht₂.right
          rw [show t₁ = 2 by linarith [hwt 0, hwt 1, hwt 2],
            show t₂ = 2 by linarith [hwt 0, hwt 1, hwt 2]]
    · rcases le_or_gt t₂ 1 with h1₂ | h1₂
      · obtain ⟨a0, a1, a2⟩ := triWeight_eq_on_Icc23 h2₁.le ht₁.right
        obtain ⟨b0, b1, b2⟩ := triWeight_eq_on_Icc01 ht₂.left h1₂
        rw [show t₁ = 3 by linarith [hwt 0, hwt 1, hwt 2],
          show t₂ = 0 by linarith [hwt 0, hwt 1, hwt 2],
          QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        exact ⟨-1, by norm_num⟩
      · rcases le_or_gt t₂ 2 with h2₂ | h2₂
        · obtain ⟨a0, a1, a2⟩ := triWeight_eq_on_Icc23 h2₁.le ht₁.right
          obtain ⟨b0, b1, b2⟩ := triWeight_eq_on_Icc12 h1₂.le h2₂
          rw [show t₁ = 2 by linarith [hwt 0, hwt 1, hwt 2],
            show t₂ = 2 by linarith [hwt 0, hwt 1, hwt 2]]
        · obtain ⟨a0, _, _⟩ := triWeight_eq_on_Icc23 h2₁.le ht₁.right
          obtain ⟨b0, _, _⟩ := triWeight_eq_on_Icc23 h2₂.le ht₂.right
          rw [show t₁ = t₂ by linarith [hwt 0]]

end OneManifoldEmbeddings

/-- Any continuous map `f : X → ℝ` with bounded fibers of pointwise distance at most `w` (`0 ≤ w`)
witnesses simplicial $1$-Urysohn width at most `w` for `X`. -/
theorem hasUrysohnWidthLE_one_of_continuous_real {X : Type u} [PseudoMetricSpace X] {w : ℝ}
    (hw : 0 ≤ w) {f : X → ℝ} (hf : Continuous f)
    (hdist : ∀ x₁ x₂ : X, f x₁ = f x₂ → dist x₁ x₂ ≤ w) :
    HasUrysohnWidthLE 1 w X := by
  rw [hasUrysohnWidthLE_iff_forall_dist_le]
  exact ⟨hw, ULift.{u} ℤ, pathComplexZ.{u}, dimension_pathComplexZ_le_one.{u},
    realToPathRealization.{u} ∘ f, continuous_realToPathRealization.{u}.comp hf,
    fun x₁ x₂ hx ↦ hdist x₁ x₂ (injective_realToPathRealization.{u} hx)⟩

/-- Any continuous map `f : X → AddCircle r` (`0 < r`) with bounded fibers of pointwise distance
at most `w` (`0 ≤ w`) witnesses simplicial $1$-Urysohn width at most `w` for `X`. -/
theorem hasUrysohnWidthLE_one_of_continuous_addCircle {X : Type u} [PseudoMetricSpace X]
    {r w : ℝ} (hr : 0 < r) (hw : 0 ≤ w) {f : X → AddCircle r} (hf : Continuous f)
    (hdist : ∀ x₁ x₂ : X, f x₁ = f x₂ → dist x₁ x₂ ≤ w) :
    HasUrysohnWidthLE 1 w X := by
  rw [hasUrysohnWidthLE_iff_forall_dist_le]
  let e := AddCircle.equivAddCircle r (3 : ℝ) hr.ne' (by norm_num)
  have he_cont : Continuous e := AddCircle.continuous_equivAddCircle r (3 : ℝ) hr.ne' (by norm_num)
  exact ⟨hw, ULift.{u} (Fin 3), cycleThreeComplex.{u}, dimension_cycleThreeComplex_le_one.{u},
    addCircle3ToCycleThree.{u} ∘ e ∘ f,
    continuous_addCircle3ToCycleThree.{u}.comp (he_cont.comp hf),
    fun x₁ x₂ hx ↦ hdist x₁ x₂ (e.injective (injective_addCircle3ToCycleThree.{u} hx))⟩

end UrysohnWidth

end PaperLib.Metric
