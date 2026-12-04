/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Stability.CurveVectorBundle
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic

import PaperLib.AlgebraicGeometry.BrillNoetherModuli.CurveDetDegree
import PaperLib.AlgebraicGeometry.ModuliCurveK3.BundleExactness
import PaperLib.AlgebraicGeometry.RiemannRoch.Curve.Cohomology
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback

/-!
# Griffiths Line Bundles of Locally Split Filtrations and Heights on Curves

This module develops the Griffiths line bundle associated to a locally split decreasing filtration
of finite locally free sheaves of fixed rank on a scheme `X`, establishes its graded determinant
formula, direct-sum multiplicativity, pullback functoriality, and vanishing criteria, evaluates the
resulting Griffiths height on regular proper curves in terms of `LineBundleClass.eulerDegree` and
`FixedRank.vectorBundleDegree`, and constructs non-degenerate positive, negative, and zero-height
filtration witnesses on the projective line `ℙ¹_k`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `AlgebraicGeometry.FixedRank.castRank`: transports a fixed-rank bundle along an equality of
  ranks `r = s` without changing the underlying finite locally free sheaf.
* `AlgebraicGeometry.LocallySplitFiltration`: locally split decreasing filtration
  `F⁰ ⊇ F¹ ⊇ ⋯ ⊇ F^n ⊇ F^{n+1} = 0` of length `n` on `X` with graded quotients `gr^r`.
* `AlgebraicGeometry.griffithsLineBundle`: the Griffiths line bundle
  `L_F = ⨂_{i=1}^n det(F^i)` in `LineBundleClass X`.
* `AlgebraicGeometry.LocallySplitFiltration.directSum`,
  `AlgebraicGeometry.LocallySplitFiltration.pullback`: direct sum and scheme-pullback operations
  on locally split filtrations.
* `AlgebraicGeometry.griffithsHeight`: the Griffiths height `h_k(F) = deg_k(L_F) ∈ ℤ` on a scheme
  over a field `k`.
* `AlgebraicGeometry.projectiveLineTwistingFiltration`: the splitting filtration
  `𝒪(a) ⊞ 𝒪(b) ⊇ 𝒪(b) ⊇ 0` of length `1` on `ℙ¹_k`.

## Main results

* `AlgebraicGeometry.lineBundleClass_determinant_step_last`,
  `AlgebraicGeometry.lineBundleClass_determinant_step_castSucc`,
  `AlgebraicGeometry.lineBundleClass_determinant_step_eq_prod_graded`: recursive and closed-form
  determinant formulas for filtration steps in terms of graded quotients.
* `AlgebraicGeometry.griffithsLineBundle_eq_prod_graded_pow`: weighted graded determinant
  formula `L_F = ⨂_{r=0}^n det(gr^r)^r`.
* `AlgebraicGeometry.prodGradedZPow_eq_det_zpow_mul_griffithsLineBundle`: shifted Hodge-weight
  determinant identity `⨂_{r=0}^n det(gr^r)^{a - r} = det(F⁰)^a ⊗ L_F⁻¹`.
* `AlgebraicGeometry.griffithsLineBundle_directSum`,
  `AlgebraicGeometry.griffithsLineBundle_pullback`, `AlgebraicGeometry.griffithsLineBundle_zero`,
  `AlgebraicGeometry.griffithsLineBundle_eq_one_of_step_one_zero`,
  `AlgebraicGeometry.griffithsLineBundle_eq_one_of_gradedRk_eq_zero`: direct-sum multiplicativity,
  pullback functoriality, and vanishing criteria for `griffithsLineBundle`.
* `AlgebraicGeometry.griffithsHeight_eq_sum_step`,
  `AlgebraicGeometry.griffithsHeight_eq_sum_graded`, `AlgebraicGeometry.griffithsHeight_directSum`,
  `AlgebraicGeometry.griffithsHeight_zero`,
  `AlgebraicGeometry.eulerDegree_determinant_eq_vectorBundleDegree`,
  `AlgebraicGeometry.griffithsHeight_eq_sum_step_vectorBundleDegree`,
  `AlgebraicGeometry.griffithsHeight_eq_sum_graded_vectorBundleDegree`: Euler-degree and
  vector-bundle-degree formulas for `griffithsHeight` on regular proper curves.
* `AlgebraicGeometry.griffithsHeight_projectiveLineTwistingFiltration`,
  `AlgebraicGeometry.griffithsHeight_projectiveLineTwistingFiltration_pos`,
  `AlgebraicGeometry.griffithsHeight_projectiveLineTwistingFiltration_neg`,
  `AlgebraicGeometry.griffithsHeight_projectiveLineTwistingFiltration_zero`,
  `AlgebraicGeometry.exists_griffithsHeight_witnesses`: computation `h_k(𝒪(a) ⊞ 𝒪(b) ⊇ 𝒪(b)) = b`
  and non-degenerate positive, negative, and zero-height witnesses on `ℙ¹_k`.

## References

* P. A. Griffiths, *Periods of integrals on algebraic manifolds, III (Some global
  differential-geometric properties of the period mapping)*, Publ. Math. Inst. Hautes Études Sci.
  **38** (1970), 125–180, `doi:10.1007/bf02684654`.
* W. Schmid, *Variation of Hodge structure: the singularities of the period mapping*, Invent. Math.
  **22** (1973), 211–319, `doi:10.1007/bf01389674`.
* J. Carlson, S. Müller-Stach, and C. Peters, *Period Mappings and Period Domains*, 2nd ed.,
  Cambridge Studies in Advanced Mathematics **168**, Cambridge University Press, 2017,
  `doi:10.1017/9781316995846`.
* C. Voisin, *Hodge Theory and Complex Algebraic Geometry, I*, Cambridge Studies in Advanced
  Mathematics **76**, Cambridge University Press, 2002, `doi:10.1017/cbo9780511615344`.

## Tags

algebraic geometry, Hodge filtration, Griffiths line bundle, Griffiths height, vector bundle,
determinant line bundle, projective line
-/

public section

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open CategoryTheory Limits MonoidalCategory Opposite

namespace AlgebraicGeometry

universe u

noncomputable section

/-! ### Section 1: Rank Casting and Locally Split Filtrations -/

section FiltrationDefs

/-- Transport a fixed-rank finite locally free sheaf along a rank equality `r = s`. -/
@[expose] def FixedRank.castRank {X : Scheme.{u}} {r s : ℕ} (h : r = s) (E : FixedRank X r) :
    FixedRank X s :=
  ⟨E.obj, (isConstantRank_iff E.obj s).mpr fun x ↦ (E.rank_apply x).trans h⟩

/-- Definitional unfolding of `FixedRank.castRank`. -/
theorem FixedRank.castRank_def {X : Scheme.{u}} {r s : ℕ} (h : r = s) (E : FixedRank X r) :
    FixedRank.castRank h E =
      ⟨E.obj, (isConstantRank_iff E.obj s).mpr fun x ↦ (E.rank_apply x).trans h⟩ := by
  rfl

/-- The underlying finite locally free sheaf of `FixedRank.castRank h E` equals `E.obj`. -/
theorem FixedRank.castRank_obj {X : Scheme.{u}} {r s : ℕ} (h : r = s) (E : FixedRank X r) :
    (FixedRank.castRank h E).obj = E.obj := by
  rfl

/-- The underlying `𝒪_X`-module of `FixedRank.castRank h E` equals `E.obj.obj`. -/
@[simp]
theorem FixedRank.castRank_obj_obj {X : Scheme.{u}} {r s : ℕ} (h : r = s) (E : FixedRank X r) :
    (FixedRank.castRank h E).obj.obj = E.obj.obj := by
  rfl

/-- Casting rank does not change the determinant line-bundle class in `LineBundleClass X`. -/
theorem lineBundleClass_determinant_castRank {X : Scheme.{u}} {r s : ℕ} (h : r = s)
    (E : FixedRank X r) :
    LineBundleClass.mk ((determinant X s).obj (FixedRank.castRank h E)) =
      LineBundleClass.mk ((determinant X r).obj E) := by
  subst h; rfl

/-- A locally split decreasing filtration `E = F⁰ ⊇ F¹ ⊇ ⋯ ⊇ F^n ⊇ F^{n+1} = 0` of length `n`
by fixed-rank finite locally free subbundles on a scheme `X`, with locally free graded quotients
`gr^r E = F^r / F^{r+1}` fitting into short exact sequences `0 → F^{r+1} → F^r → gr^r E → 0`. -/
structure LocallySplitFiltration (X : Scheme.{u}) (n : ℕ) where
  /-- Rank of the `i`-th filtration step `F^i` (`0 ≤ i ≤ n + 1`). -/
  rk : Fin (n + 2) → ℕ
  /-- Rank of the `r`-th graded piece `gr^r` (`0 ≤ r ≤ n`). -/
  gradedRk : Fin (n + 1) → ℕ
  /-- The terminal filtration step `F^{n+1}` has rank zero. -/
  rk_last : rk (Fin.last (n + 1)) = 0
  /-- Ranks add across each step `rk(F^r) = rk(F^{r+1}) + rk(gr^r)`. -/
  rk_step : ∀ r : Fin (n + 1), rk r.castSucc = rk r.succ + gradedRk r
  /-- Filtration subbundles `F^i` (`0 ≤ i ≤ n + 1`). -/
  step : ∀ i : Fin (n + 2), FixedRank X (rk i)
  /-- Graded quotient bundles `gr^r` (`0 ≤ r ≤ n`). -/
  graded : ∀ r : Fin (n + 1), FixedRank X (gradedRk r)
  /-- Inclusion morphisms `F^{r+1} ⟶ F^r`. -/
  incl : ∀ r : Fin (n + 1), (step r.succ).obj.obj ⟶ (step r.castSucc).obj.obj
  /-- Quotient morphisms `F^r ⟶ gr^r`. -/
  proj : ∀ r : Fin (n + 1), (step r.castSucc).obj.obj ⟶ (graded r).obj.obj
  /-- Composition `F^{r+1} ⟶ F^r ⟶ gr^r` vanishes. -/
  comp_zero : ∀ r : Fin (n + 1), incl r ≫ proj r = 0
  /-- Each step `0 → F^{r+1} → F^r → gr^r → 0` is short exact in `X.Modules`. -/
  shortExact : ∀ r : Fin (n + 1), (ShortComplex.mk (incl r) (proj r) (comp_zero r)).ShortExact

/-- The determinant of any rank-`0` fixed-rank vector bundle is trivial in `LineBundleClass X`. -/
private theorem lineBundleClass_determinant_eq_one_of_rank_zero {X : Scheme.{u}} {r : ℕ}
    (hr : r = 0) (E : FixedRank X r) :
    LineBundleClass.mk ((determinant X r).obj E) = 1 := by
  rw [← lineBundleClass_determinant_castRank hr E]
  exact LineBundleClass.mk_eq_one_iff.mpr
    ⟨(SheafOfModules.isInvertible X).ι.mapIso ((determinantZeroIso X).app _) ≪≫
      InvertibleSheaf.trivialObjIsoUnit X⟩

/-- The determinant of the terminal step `F^{n+1}` is trivial in `LineBundleClass X`. -/
@[simp]
theorem lineBundleClass_determinant_step_last {X : Scheme.{u}} {n : ℕ}
    (F : LocallySplitFiltration X n) :
    LineBundleClass.mk ((determinant X _).obj (F.step (Fin.last (n + 1)))) = 1 :=
  lineBundleClass_determinant_eq_one_of_rank_zero F.rk_last (F.step (Fin.last (n + 1)))

/-- Determinant multiplicativity along each step `0 → F^{r+1} → F^r → gr^r → 0` of a locally
split filtration. -/
@[simp]
theorem lineBundleClass_determinant_step_castSucc {X : Scheme.{u}} {n : ℕ}
    (F : LocallySplitFiltration X n) (r : Fin (n + 1)) :
    LineBundleClass.mk ((determinant X _).obj (F.step r.castSucc)) =
      LineBundleClass.mk ((determinant X _).obj (F.step r.succ)) *
        LineBundleClass.mk ((determinant X _).obj (F.graded r)) := by
  have he := determinantShortExactIso
    (E₂ := FixedRank.castRank (F.rk_step r) (F.step r.castSucc)) (F.shortExact r)
  rw [← lineBundleClass_determinant_castRank (F.rk_step r) (F.step r.castSucc)]
  rw [← LineBundleClass.mk_tensorProduct, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso he.symm⟩

end FiltrationDefs

/-! ### Section 2: Griffiths Line Bundle and Graded Determinant Formulas -/

section GriffithsLineBundle

/-- The Griffiths line bundle `L_F = ⨂_{i=1}^n det(F^i)` of a locally split filtration `F`,
as an element of `LineBundleClass X`. -/
def griffithsLineBundle (X : Scheme.{u}) {n : ℕ} (F : LocallySplitFiltration X n) :
    LineBundleClass X :=
  ∏ i : Fin n, LineBundleClass.mk ((determinant X _).obj (F.step ⟨i.val + 1, by omega⟩))

/-- Definitional unfolding of `griffithsLineBundle`. -/
theorem griffithsLineBundle_def (X : Scheme.{u}) {n : ℕ} (F : LocallySplitFiltration X n) :
    griffithsLineBundle X F =
      ∏ i : Fin n, LineBundleClass.mk ((determinant X _).obj (F.step ⟨i.val + 1, by omega⟩)) := by
  rfl

/-- Inductive downward form of `lineBundleClass_determinant_step_eq_prod_graded` parametrized by
`d = n + 1 - k`. -/
private theorem lineBundleClass_determinant_step_eq_prod_graded_aux {X : Scheme.{u}} {n : ℕ}
    (F : LocallySplitFiltration X n) :
    ∀ (d : ℕ) (k : Fin (n + 2)), k.val + d = n + 1 →
      LineBundleClass.mk ((determinant X _).obj (F.step k)) =
        ∏ r : Fin (n + 1),
          if k.val ≤ r.val then LineBundleClass.mk ((determinant X _).obj (F.graded r)) else 1
  | 0, k, hk => by
    have hlast : k = Fin.last (n + 1) := Fin.ext (by simp; omega)
    subst hlast
    rw [lineBundleClass_determinant_step_last]
    exact (Finset.prod_eq_one fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by simp at h; omega).symm
  | d + 1, k, hk => by
    let r₀ : Fin (n + 1) := ⟨k.val, by omega⟩
    have hcast : r₀.castSucc = k := Fin.ext rfl
    have ih := lineBundleClass_determinant_step_eq_prod_graded_aux F d r₀.succ
      (by simp [r₀]; omega)
    -- Step 1: peel off the `r₀`-th graded piece via determinant multiplicativity at step `r₀`.
    have hstep : LineBundleClass.mk ((determinant X _).obj (F.step k)) =
        LineBundleClass.mk ((determinant X _).obj (F.graded r₀)) *
          LineBundleClass.mk ((determinant X _).obj (F.step r₀.succ)) := by
      rw [← hcast, lineBundleClass_determinant_step_castSucc, mul_comm]
    -- Step 2: isolate factor `r₀` in the graded product and align remaining factors (`r ≠ r₀`).
    have hrest :
        (∏ r ∈ Finset.univ.erase r₀,
          if r₀.succ.val ≤ r.val then
            LineBundleClass.mk ((determinant X _).obj (F.graded r))
          else 1) =
          ∏ r ∈ Finset.univ.erase r₀,
            if k.val ≤ r.val then
              LineBundleClass.mk ((determinant X _).obj (F.graded r))
            else 1 := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hne : r.val ≠ k.val := fun heq ↦
        (Finset.mem_erase.mp hr).1 (Fin.ext (by simpa [r₀] using heq))
      have hr0 : r₀.succ.val = k.val + 1 := rfl
      rw [hr0]
      by_cases hkr : k.val ≤ r.val
      · simp [hkr, show k.val + 1 ≤ r.val by omega]
      · simp [hkr, show ¬ k.val + 1 ≤ r.val by omega]
    have hlhs :
        (∏ r : Fin (n + 1),
          if r₀.succ.val ≤ r.val then
            LineBundleClass.mk ((determinant X _).obj (F.graded r))
          else 1) =
          ∏ r ∈ Finset.univ.erase r₀,
            if r₀.succ.val ≤ r.val then
              LineBundleClass.mk ((determinant X _).obj (F.graded r))
            else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
        ite_eq_right_iff.mpr (fun h ↦ by simp [r₀] at h), one_mul]
    have hrhs :
        (∏ r : Fin (n + 1),
          if k.val ≤ r.val then
            LineBundleClass.mk ((determinant X _).obj (F.graded r))
          else 1) =
          LineBundleClass.mk ((determinant X _).obj (F.graded r₀)) *
            ∏ r ∈ Finset.univ.erase r₀,
              if k.val ≤ r.val then
                LineBundleClass.mk ((determinant X _).obj (F.graded r))
              else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [r₀]) h)]
    rw [hstep, ih, hlhs, hrest, ← hrhs]

/-- Determinant of `F^k` expressed as the product of determinants of graded quotients `gr^r` with
`k ≤ r`. -/
theorem lineBundleClass_determinant_step_eq_prod_graded {X : Scheme.{u}} {n : ℕ}
    (F : LocallySplitFiltration X n) (k : Fin (n + 2)) :
    LineBundleClass.mk ((determinant X _).obj (F.step k)) =
      ∏ r : Fin (n + 1),
        if k.val ≤ r.val then LineBundleClass.mk ((determinant X _).obj (F.graded r)) else 1 :=
  lineBundleClass_determinant_step_eq_prod_graded_aux F (n + 1 - k.val) k (by omega)

/-- **Graded determinant formula**: the Griffiths line bundle equals the weighted tensor product
`⨂_{r=0}^n det(gr^r E)^{\otimes r}`. -/
theorem griffithsLineBundle_eq_prod_graded_pow (X : Scheme.{u}) {n : ℕ}
    (F : LocallySplitFiltration X n) :
    griffithsLineBundle X F =
      ∏ r : Fin (n + 1),
        (LineBundleClass.mk ((determinant X _).obj (F.graded r))) ^ (r : ℕ) := by
  rw [griffithsLineBundle_def]
  simp_rw [lineBundleClass_determinant_step_eq_prod_graded F]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have hcard :
      (Finset.univ.filter fun i : Fin n ↦ i.val + 1 ≤ r.val).card =
        (Finset.range r.val).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_)
      (fun i₁ _ i₂ _ h ↦ Fin.ext h) (fun j hj ↦ ?_)
    · rw [Finset.mem_filter] at hi
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_range] at hj
      exact ⟨⟨j, Nat.lt_of_lt_of_le hj (Nat.lt_succ_iff.mp r.isLt)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_le_of_lt hj⟩, rfl⟩
  rw [hcard, Finset.card_range]

/-- Shifted Hodge-type determinant identity corresponding to Poincaré duality weights `a - r`:
`⨂_{r=0}^n det(gr^r E)^{\otimes (a - r)} = det(F⁰ E)^{\otimes a} ⊗ L_F⁻¹`. -/
theorem prodGradedZPow_eq_det_zpow_mul_griffithsLineBundle (X : Scheme.{u}) {n : ℕ}
    (F : LocallySplitFiltration X n) (a : ℤ) :
    (∏ r : Fin (n + 1),
      (LineBundleClass.mk ((determinant X _).obj (F.graded r))) ^ (a - (r : ℤ))) =
        (LineBundleClass.mk ((determinant X _).obj (F.step 0))) ^ a *
          (griffithsLineBundle X F)⁻¹ := by
  have h0 :
      LineBundleClass.mk ((determinant X _).obj (F.step 0)) =
        ∏ r : Fin (n + 1), LineBundleClass.mk ((determinant X _).obj (F.graded r)) := by
    rw [lineBundleClass_determinant_step_eq_prod_graded F 0]
    refine Finset.prod_congr rfl fun r _ ↦ ite_eq_left_iff.mpr fun h' ↦ absurd (Nat.zero_le _) h'
  simp_rw [sub_eq_add_neg, zpow_add, zpow_neg, zpow_natCast]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_zpow, ← h0,
    ← griffithsLineBundle_eq_prod_graded_pow]

/-- Determinant of a binary biproduct of fixed-rank bundles in `LineBundleClass X`. -/
@[simp]
theorem lineBundleClass_determinant_biprod {X : Scheme.{u}} {r₁ r₂ : ℕ} (E₁ : FixedRank X r₁)
    (E₂ : FixedRank X r₂) :
    LineBundleClass.mk
        ((determinant X (r₁ + r₂)).obj (FiniteLocallyFreeSheaf.FixedRank.biprod E₁ E₂)) =
      LineBundleClass.mk ((determinant X r₁).obj E₁) *
        LineBundleClass.mk ((determinant X r₂).obj E₂) := by
  have : PreservesBinaryBiproducts (Scheme.Modules.isFiniteLocallyFree X).ι :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  let e := FiniteLocallyFreeSheaf.FixedRank.biprodObjIso E₁ E₂
  have hw : (Limits.biprod.inl ≫ e.inv) ≫ (e.hom ≫ Limits.biprod.snd) = 0 := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, Limits.biprod.inl_snd]
  let S₀ := ShortComplex.mk (Limits.biprod.inl : E₁.obj.obj ⟶ E₁.obj.obj ⊞ E₂.obj.obj)
    (Limits.biprod.snd : E₁.obj.obj ⊞ E₂.obj.obj ⟶ E₂.obj.obj) Limits.biprod.inl_snd
  have hSE : (ShortComplex.mk (Limits.biprod.inl ≫ e.inv) (e.hom ≫ Limits.biprod.snd)
      hw).ShortExact := by
    refine ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := S₀) (Iso.refl _) e.symm (Iso.refl _)
        (by dsimp [S₀]; rfl)
        (by dsimp [S₀]; rw [Iso.inv_hom_id_assoc, Category.comp_id]))
      (ShortComplex.Splitting.ofHasBinaryBiproduct E₁.obj.obj E₂.obj.obj).shortExact
  rw [← LineBundleClass.mk_tensorProduct, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso (determinantShortExactIso hSE).symm⟩

/-- Direct sum `F₁ ⊕ F₂` of two locally split filtrations of the same length `n`. -/
@[expose] def LocallySplitFiltration.directSum {X : Scheme.{u}} {n : ℕ}
    (F₁ F₂ : LocallySplitFiltration X n) : LocallySplitFiltration X n where
  rk i := F₁.rk i + F₂.rk i
  gradedRk r := F₁.gradedRk r + F₂.gradedRk r
  rk_last := by simp [F₁.rk_last, F₂.rk_last]
  rk_step r := by have := F₁.rk_step r; have := F₂.rk_step r; omega
  step i := FiniteLocallyFreeSheaf.FixedRank.biprod (F₁.step i) (F₂.step i)
  graded r := FiniteLocallyFreeSheaf.FixedRank.biprod (F₁.graded r) (F₂.graded r)
  incl r :=
    have : PreservesBinaryBiproducts (Scheme.Modules.isFiniteLocallyFree X).ι :=
      preservesBinaryBiproducts_of_preservesBinaryProducts _
    (FiniteLocallyFreeSheaf.FixedRank.biprodObjIso (F₁.step r.succ) (F₂.step r.succ)).hom ≫
      Limits.biprod.map (F₁.incl r) (F₂.incl r) ≫
      (FiniteLocallyFreeSheaf.FixedRank.biprodObjIso
        (F₁.step r.castSucc) (F₂.step r.castSucc)).inv
  proj r :=
    have : PreservesBinaryBiproducts (Scheme.Modules.isFiniteLocallyFree X).ι :=
      preservesBinaryBiproducts_of_preservesBinaryProducts _
    (FiniteLocallyFreeSheaf.FixedRank.biprodObjIso
        (F₁.step r.castSucc) (F₂.step r.castSucc)).hom ≫
      Limits.biprod.map (F₁.proj r) (F₂.proj r) ≫
      (FiniteLocallyFreeSheaf.FixedRank.biprodObjIso (F₁.graded r) (F₂.graded r)).inv
  comp_zero r := by
    have : PreservesBinaryBiproducts (Scheme.Modules.isFiniteLocallyFree X).ι :=
      preservesBinaryBiproducts_of_preservesBinaryProducts _
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (Limits.biprod.map (F₁.incl r) (F₂.incl r))]
    have hmap : Limits.biprod.map (F₁.incl r) (F₂.incl r) ≫
        Limits.biprod.map (F₁.proj r) (F₂.proj r) = 0 := by
      apply Limits.biprod.hom_ext'
      · simp only [Limits.biprod.inl_map_assoc, Limits.biprod.inl_map, Limits.comp_zero]
        rw [← Category.assoc, F₁.comp_zero, Limits.zero_comp]
      · simp only [Limits.biprod.inr_map_assoc, Limits.biprod.inr_map, Limits.comp_zero]
        rw [← Category.assoc, F₂.comp_zero, Limits.zero_comp]
    rw [hmap, Limits.zero_comp, Limits.comp_zero]
  shortExact r := by
    have : PreservesBinaryBiproducts (Scheme.Modules.isFiniteLocallyFree X).ι :=
      preservesBinaryBiproducts_of_preservesBinaryProducts _
    let S₁ := ShortComplex.mk (F₁.incl r) (F₁.proj r) (F₁.comp_zero r)
    let S₂ := ShortComplex.mk (F₂.incl r) (F₂.proj r) (F₂.comp_zero r)
    have hB : (S₁.biprod S₂).ShortExact :=
      ShortComplex.ShortExact.biprod (F₁.shortExact r) (F₂.shortExact r)
    let e₁ := FiniteLocallyFreeSheaf.FixedRank.biprodObjIso (F₁.step r.succ) (F₂.step r.succ)
    let e₂ := FiniteLocallyFreeSheaf.FixedRank.biprodObjIso
      (F₁.step r.castSucc) (F₂.step r.castSucc)
    let e₃ := FiniteLocallyFreeSheaf.FixedRank.biprodObjIso (F₁.graded r) (F₂.graded r)
    exact ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk e₁.symm e₂.symm e₃.symm
        (by
          change e₁.inv ≫ e₁.hom ≫ Limits.biprod.map (F₁.incl r) (F₂.incl r) ≫ e₂.inv =
            (S₁.biprod S₂).f ≫ e₂.inv
          rw [Iso.inv_hom_id_assoc]
          rfl)
        (by
          change e₂.inv ≫ e₂.hom ≫ Limits.biprod.map (F₁.proj r) (F₂.proj r) ≫ e₃.inv =
            (S₁.biprod S₂).g ≫ e₃.inv
          rw [Iso.inv_hom_id_assoc]
          rfl)) hB

/-- Rank function of `F₁.directSum F₂`. -/
@[simp]
theorem LocallySplitFiltration.directSum_rk {X : Scheme.{u}} {n : ℕ}
    (F₁ F₂ : LocallySplitFiltration X n) (i : Fin (n + 2)) :
    (F₁.directSum F₂).rk i = F₁.rk i + F₂.rk i := by
  rfl

/-- Graded rank function of `F₁.directSum F₂`. -/
@[simp]
theorem LocallySplitFiltration.directSum_gradedRk {X : Scheme.{u}} {n : ℕ}
    (F₁ F₂ : LocallySplitFiltration X n) (r : Fin (n + 1)) :
    (F₁.directSum F₂).gradedRk r = F₁.gradedRk r + F₂.gradedRk r := by
  rfl

/-- Step bundles of `F₁.directSum F₂`. -/
@[simp]
theorem LocallySplitFiltration.directSum_step {X : Scheme.{u}} {n : ℕ}
    (F₁ F₂ : LocallySplitFiltration X n) (i : Fin (n + 2)) :
    (F₁.directSum F₂).step i =
      FixedRank.castRank (F₁.directSum_rk F₂ i).symm
        (FiniteLocallyFreeSheaf.FixedRank.biprod (F₁.step i) (F₂.step i)) := by
  rfl

/-- Graded pieces of `F₁.directSum F₂`. -/
@[simp]
theorem LocallySplitFiltration.directSum_graded {X : Scheme.{u}} {n : ℕ}
    (F₁ F₂ : LocallySplitFiltration X n) (r : Fin (n + 1)) :
    (F₁.directSum F₂).graded r =
      FixedRank.castRank (F₁.directSum_gradedRk F₂ r).symm
        (FiniteLocallyFreeSheaf.FixedRank.biprod (F₁.graded r) (F₂.graded r)) := by
  rfl

/-- Inclusion morphisms of `F₁.directSum F₂` on underlying `𝒪_X`-modules. -/
theorem LocallySplitFiltration.directSum_incl {X : Scheme.{u}} {n : ℕ}
    (F₁ F₂ : LocallySplitFiltration X n) (r : Fin (n + 1)) :
    have : PreservesBinaryBiproducts (Scheme.Modules.isFiniteLocallyFree X).ι :=
      preservesBinaryBiproducts_of_preservesBinaryProducts _
    (F₁.directSum F₂).incl r =
      eqToHom (by simp) ≫
        (FiniteLocallyFreeSheaf.FixedRank.biprodObjIso (F₁.step r.succ) (F₂.step r.succ)).hom ≫
        Limits.biprod.map (F₁.incl r) (F₂.incl r) ≫
        (FiniteLocallyFreeSheaf.FixedRank.biprodObjIso
          (F₁.step r.castSucc) (F₂.step r.castSucc)).inv ≫
        eqToHom (by simp) := by
  rfl

/-- Quotient morphisms of `F₁.directSum F₂` on underlying `𝒪_X`-modules. -/
theorem LocallySplitFiltration.directSum_proj {X : Scheme.{u}} {n : ℕ}
    (F₁ F₂ : LocallySplitFiltration X n) (r : Fin (n + 1)) :
    have : PreservesBinaryBiproducts (Scheme.Modules.isFiniteLocallyFree X).ι :=
      preservesBinaryBiproducts_of_preservesBinaryProducts _
    (F₁.directSum F₂).proj r =
      eqToHom (by simp) ≫
        (FiniteLocallyFreeSheaf.FixedRank.biprodObjIso
          (F₁.step r.castSucc) (F₂.step r.castSucc)).hom ≫
        Limits.biprod.map (F₁.proj r) (F₂.proj r) ≫
        (FiniteLocallyFreeSheaf.FixedRank.biprodObjIso (F₁.graded r) (F₂.graded r)).inv ≫
        eqToHom (by simp) := by
  rfl

/-- **Direct-sum multiplicativity** of the Griffiths line bundle:
`L_{F₁ ⊕ F₂} = L_{F₁} ⊗ L_{F₂}`. -/
theorem griffithsLineBundle_directSum (X : Scheme.{u}) {n : ℕ}
    (F₁ F₂ : LocallySplitFiltration X n) :
    griffithsLineBundle X (F₁.directSum F₂) =
      griffithsLineBundle X F₁ * griffithsLineBundle X F₂ := by
  simp only [griffithsLineBundle_def, LocallySplitFiltration.directSum_step,
    lineBundleClass_determinant_castRank, lineBundleClass_determinant_biprod,
    Finset.prod_mul_distrib]

/-- Pullback `f^* F` of a locally split filtration along a morphism of schemes `f : X ⟶ Y`. -/
@[expose] def LocallySplitFiltration.pullback {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (F : LocallySplitFiltration Y n) : LocallySplitFiltration X n where
  rk := F.rk
  gradedRk := F.gradedRk
  rk_last := F.rk_last
  rk_step := F.rk_step
  step i := (FiniteLocallyFreeSheaf.FixedRank.pullback f).obj (F.step i)
  graded r := (FiniteLocallyFreeSheaf.FixedRank.pullback f).obj (F.graded r)
  incl r :=
    eqToHom (by rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
        FiniteLocallyFreeSheaf.pullback_obj_obj]) ≫
      (Scheme.Modules.pullback f).map (F.incl r) ≫
      eqToHom (by rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
        FiniteLocallyFreeSheaf.pullback_obj_obj])
  proj r :=
    eqToHom (by rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
        FiniteLocallyFreeSheaf.pullback_obj_obj]) ≫
      (Scheme.Modules.pullback f).map (F.proj r) ≫
      eqToHom (by rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
        FiniteLocallyFreeSheaf.pullback_obj_obj])
  comp_zero r := by
    simp only [Category.assoc]
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Functor.map_comp_assoc,
      F.comp_zero, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
  shortExact r := by
    have hP := shortExact_pullback_of_finiteLocallyFree f (F.graded r).obj (F.shortExact r)
    exact ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk
        (eqToIso ((congrArg (·.obj)
          (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj f _)).trans
          (FiniteLocallyFreeSheaf.pullback_obj_obj f _)).symm)
        (eqToIso ((congrArg (·.obj)
          (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj f _)).trans
          (FiniteLocallyFreeSheaf.pullback_obj_obj f _)).symm)
        (eqToIso ((congrArg (·.obj)
          (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj f _)).trans
          (FiniteLocallyFreeSheaf.pullback_obj_obj f _)).symm)
        (by simp) (by simp)) hP

/-- Rank function of `F.pullback f`. -/
@[simp]
theorem LocallySplitFiltration.pullback_rk {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (F : LocallySplitFiltration Y n) (i : Fin (n + 2)) :
    (F.pullback f).rk i = F.rk i := by
  rfl

/-- Graded rank function of `F.pullback f`. -/
@[simp]
theorem LocallySplitFiltration.pullback_gradedRk {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (F : LocallySplitFiltration Y n) (r : Fin (n + 1)) :
    (F.pullback f).gradedRk r = F.gradedRk r := by
  rfl

/-- Step bundles of `F.pullback f`. -/
@[simp]
theorem LocallySplitFiltration.pullback_step {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (F : LocallySplitFiltration Y n) (i : Fin (n + 2)) :
    (F.pullback f).step i =
      FixedRank.castRank (F.pullback_rk f i).symm
        ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj (F.step i)) := by
  rfl

/-- Graded pieces of `F.pullback f`. -/
@[simp]
theorem LocallySplitFiltration.pullback_graded {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (F : LocallySplitFiltration Y n) (r : Fin (n + 1)) :
    (F.pullback f).graded r =
      FixedRank.castRank (F.pullback_gradedRk f r).symm
        ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj (F.graded r)) := by
  rfl

/-- Inclusion morphisms of `F.pullback f`. -/
theorem LocallySplitFiltration.pullback_incl {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (F : LocallySplitFiltration Y n) (r : Fin (n + 1)) :
    (F.pullback f).incl r =
      eqToHom (by simp) ≫ (Scheme.Modules.pullback f).map (F.incl r) ≫ eqToHom (by simp) := by
  rfl

/-- Quotient morphisms of `F.pullback f`. -/
theorem LocallySplitFiltration.pullback_proj {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (F : LocallySplitFiltration Y n) (r : Fin (n + 1)) :
    (F.pullback f).proj r =
      eqToHom (by simp) ≫ (Scheme.Modules.pullback f).map (F.proj r) ≫ eqToHom (by simp) := by
  rfl

/-- **Functoriality of the Griffiths line bundle**: `L_{f^* F} = f^* L_F` in `LineBundleClass X`. -/
theorem griffithsLineBundle_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (F : LocallySplitFiltration Y n) :
    griffithsLineBundle X (F.pullback f) =
      LineBundleClass.pullback f (griffithsLineBundle Y F) := by
  rw [griffithsLineBundle_def, griffithsLineBundle_def]
  rw [← LineBundleClass.pullbackHom_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk,
    LocallySplitFiltration.pullback_step, lineBundleClass_determinant_castRank,
    eq_comm, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso
    ((FiniteLocallyFreeSheaf.pullbackDeterminantIso f _).app (F.step ⟨i.val + 1, by omega⟩))⟩

/-- Any length-`0` filtration `F⁰ ⊇ 0` has trivial Griffiths line bundle. -/
@[simp]
theorem griffithsLineBundle_zero (X : Scheme.{u}) (F : LocallySplitFiltration X 0) :
    griffithsLineBundle X F = 1 := by
  simp [griffithsLineBundle_def]

/-- Rank-zero propagation: if `F¹` has rank zero, every subsequent step `F^k` (`1 ≤ k ≤ n + 1`)
also has rank zero. -/
private theorem locallySplitFiltration_rk_eq_zero_of_step_one {X : Scheme.{u}} {n : ℕ}
    (hn : 1 ≤ n) (F : LocallySplitFiltration X n) (h : F.rk ⟨1, by omega⟩ = 0) :
    ∀ k : ℕ, 1 ≤ k → (hk2 : k < n + 2) → F.rk ⟨k, hk2⟩ = 0
  | 0, hk1, _ => by omega
  | k + 1, hk1, hk2 => by
    rcases eq_or_lt_of_le hk1 with heq | hlt
    · have hk0 : k = 0 := by omega
      subst hk0
      exact h
    · have hprev := locallySplitFiltration_rk_eq_zero_of_step_one hn F h k (by omega) (by omega)
      have hstep := F.rk_step ⟨k, by omega⟩
      change F.rk ⟨k, by omega⟩ = F.rk ⟨k + 1, hk2⟩ + F.gradedRk ⟨k, by omega⟩ at hstep
      omega

/-- If `F¹` has rank zero, then `griffithsLineBundle X F = 1`. -/
theorem griffithsLineBundle_eq_one_of_step_one_zero (X : Scheme.{u}) {n : ℕ} (hn : 1 ≤ n)
    (F : LocallySplitFiltration X n) (h : F.rk ⟨1, by omega⟩ = 0) :
    griffithsLineBundle X F = 1 := by
  rw [griffithsLineBundle_def]
  exact Finset.prod_eq_one fun i _ ↦
    lineBundleClass_determinant_eq_one_of_rank_zero
      (locallySplitFiltration_rk_eq_zero_of_step_one hn F h (i.val + 1) (by omega) (by omega)) _

/-- If all graded pieces `gr^r` for `r ≥ 1` have rank zero, then `griffithsLineBundle X F = 1`. -/
theorem griffithsLineBundle_eq_one_of_gradedRk_eq_zero (X : Scheme.{u}) {n : ℕ}
    (F : LocallySplitFiltration X n) (h : ∀ r : Fin (n + 1), 1 ≤ r.val → F.gradedRk r = 0) :
    griffithsLineBundle X F = 1 := by
  rw [griffithsLineBundle_eq_prod_graded_pow]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  by_cases hr : r.val = 0
  · simp [Fin.val_eq_zero_iff.mp hr]
  · rw [lineBundleClass_determinant_eq_one_of_rank_zero (h r (by omega)) _, one_pow]

end GriffithsLineBundle

/-! ### Section 3: Griffiths Height on Regular Proper Curves -/

section CurveHeight

/-- The Griffiths height `h_k(F) = deg_k(L_F) ∈ ℤ` of a locally split filtration on a scheme `C`
over a field `k`. -/
def griffithsHeight (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))] {n : ℕ}
    (F : LocallySplitFiltration C n) : ℤ :=
  LineBundleClass.eulerDegree k (griffithsLineBundle C F)

/-- Definitional unfolding of `griffithsHeight`. -/
theorem griffithsHeight_def (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))] {n : ℕ}
    (F : LocallySplitFiltration C n) :
    griffithsHeight k F = LineBundleClass.eulerDegree k (griffithsLineBundle C F) := by
  rfl

section RegularProperCurve

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]

/-- On a regular proper curve `C` over `k`, `LineBundleClass.eulerDegree` sends finite products in
`LineBundleClass C` to finite sums in `ℤ`. -/
private theorem eulerDegree_prod {ι : Type*} (s : Finset ι) (f : ι → LineBundleClass C) :
    LineBundleClass.eulerDegree k (∏ i ∈ s, f i) =
      ∑ i ∈ s, LineBundleClass.eulerDegree k (f i) := by
  have h := LineBundleClass.eulerDegreeAddHom_apply k (Additive.ofMul (∏ i ∈ s, f i))
  rw [toMul_ofMul] at h
  rw [← h, ofMul_prod, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LineBundleClass.eulerDegreeAddHom_apply, toMul_ofMul]

/-- On a regular proper curve `C` over `k`, the Griffiths height equals the sum of the Euler
degrees of `det(F^i)` for `1 ≤ i ≤ n`. -/
theorem griffithsHeight_eq_sum_step {n : ℕ} (F : LocallySplitFiltration C n) :
    griffithsHeight k F =
      ∑ i : Fin n, LineBundleClass.eulerDegree k
        (LineBundleClass.mk ((determinant C _).obj (F.step ⟨i.val + 1, by omega⟩))) := by
  rw [griffithsHeight_def, griffithsLineBundle_def, eulerDegree_prod]

/-- On a regular proper curve `C` over `k`, the Griffiths height equals the weighted sum
`∑_{r=0}^n r · deg_k(det(gr^r))`. -/
theorem griffithsHeight_eq_sum_graded {n : ℕ} (F : LocallySplitFiltration C n) :
    griffithsHeight k F =
      ∑ r : Fin (n + 1), (r : ℤ) * LineBundleClass.eulerDegree k
        (LineBundleClass.mk ((determinant C _).obj (F.graded r))) := by
  rw [griffithsHeight_def, griffithsLineBundle_eq_prod_graded_pow, eulerDegree_prod]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpow := LineBundleClass.eulerDegreeAddHom_apply k (Additive.ofMul
    ((LineBundleClass.mk ((determinant C _).obj (F.graded r))) ^ (r : ℕ)))
  rw [toMul_ofMul] at hpow
  rw [← hpow, ofMul_pow, map_nsmul, LineBundleClass.eulerDegreeAddHom_apply, toMul_ofMul,
    nsmul_eq_mul]

/-- Additivity of the Griffiths height under direct sums of filtrations on a regular proper
curve. -/
theorem griffithsHeight_directSum {n : ℕ} (F₁ F₂ : LocallySplitFiltration C n) :
    griffithsHeight k (F₁.directSum F₂) = griffithsHeight k F₁ + griffithsHeight k F₂ := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  rw [griffithsHeight_def, griffithsHeight_def, griffithsHeight_def, griffithsLineBundle_directSum]
  exact LineBundleClass.eulerDegree_mul k (Scheme.IsCurveOver.coheight_le_one (k := k)) _ _

omit [C.IsCurveOver k]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))] in
/-- Any length-`0` filtration on a curve has Griffiths height zero. -/
@[simp]
theorem griffithsHeight_zero (F : LocallySplitFiltration C 0) : griffithsHeight k F = 0 := by
  rw [griffithsHeight_def, griffithsLineBundle_zero, LineBundleClass.eulerDegree_one]

/-- On a regular proper curve `C` over `k`, the Euler degree of `det(E)` equals
`FixedRank.vectorBundleDegree k E`. -/
theorem eulerDegree_determinant_eq_vectorBundleDegree {r : ℕ} (E : FixedRank C r) :
    LineBundleClass.eulerDegree k (LineBundleClass.mk ((determinant C r).obj E)) =
      FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree k E := by
  rw [LineBundleClass.eulerDegree_mk, vectorBundleDegree_eq_eulerDegree_determinant]

/-- Griffiths height expressed as the sum of vector-bundle degrees of the steps `F^i` (`1 ≤ i ≤ n`)
on a regular proper curve. -/
theorem griffithsHeight_eq_sum_step_vectorBundleDegree {n : ℕ} (F : LocallySplitFiltration C n) :
    griffithsHeight k F =
      ∑ i : Fin n,
        FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree k (F.step ⟨i.val + 1, by omega⟩) := by
  rw [griffithsHeight_eq_sum_step]
  refine Finset.sum_congr rfl fun i _ ↦ eulerDegree_determinant_eq_vectorBundleDegree k _

/-- Griffiths height expressed as the weighted sum `∑_{r=0}^n r · deg_k(gr^r)` of vector-bundle
degrees of the graded pieces on a regular proper curve. -/
theorem griffithsHeight_eq_sum_graded_vectorBundleDegree {n : ℕ}
    (F : LocallySplitFiltration C n) :
    griffithsHeight k F =
      ∑ r : Fin (n + 1),
        (r : ℤ) * FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree k (F.graded r) := by
  rw [griffithsHeight_eq_sum_graded]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [eulerDegree_determinant_eq_vectorBundleDegree k]

end RegularProperCurve

end CurveHeight

/-! ### Section 4: Nontrivial Witnesses on the Projective Line `ℙ¹_k` -/

section ProjectiveLineWitnesses

/-- The rank-zero free bundle `𝒪_X^0` is a zero object in `X.Modules`. -/
private lemma isZero_free_zero (X : Scheme.{u}) :
    IsZero (FiniteLocallyFreeSheaf.FixedRank.free X 0).obj.obj := by
  rw [Limits.IsZero.iff_id_eq_zero, FiniteLocallyFreeSheaf.FixedRank.free_obj,
    FiniteLocallyFreeSheaf.free_obj]
  refine Cofan.IsColimit.hom_ext
    (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) (ULift.{u} (Fin 0))) _ _ fun i ↦ ?_
  exact Fin.elim0 i.down

/-- Splitting filtration `𝒪(a) ⊞ 𝒪(b) ⊇ 𝒪(b) ⊇ 0` of length `1` on `ℙ¹_k`. -/
@[expose] def projectiveLineTwistingFiltration (k : Type u) [Field k] (a b : ℤ) :
    LocallySplitFiltration (projectiveLine k) 1 where
  rk i := 2 - i.val
  gradedRk _ := 1
  rk_last := rfl
  rk_step r := by fin_cases r <;> rfl
  step i := match i with
    | ⟨0, _⟩ =>
      FiniteLocallyFreeSheaf.FixedRank.biprodLine
        (projectiveLine.twistingInvertibleSheaf k a)
        (projectiveLine.twistingInvertibleSheaf k b)
    | ⟨1, _⟩ =>
      (InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj
        (projectiveLine.twistingInvertibleSheaf k b)
    | ⟨2, _⟩ => FiniteLocallyFreeSheaf.FixedRank.free (projectiveLine k) 0
  graded r := match r with
    | ⟨0, _⟩ =>
      (InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj
        (projectiveLine.twistingInvertibleSheaf k a)
    | ⟨1, _⟩ =>
      (InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj
        (projectiveLine.twistingInvertibleSheaf k b)
  incl r :=
    have : PreservesBinaryBiproducts
        (Scheme.Modules.isFiniteLocallyFree (projectiveLine k)).ι :=
      preservesBinaryBiproducts_of_preservesBinaryProducts _
    match r with
    | ⟨0, _⟩ =>
      Limits.biprod.inr ≫
        (FiniteLocallyFreeSheaf.FixedRank.biprodObjIso
          ((InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj
            (projectiveLine.twistingInvertibleSheaf k a))
          ((InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj
            (projectiveLine.twistingInvertibleSheaf k b))).inv
    | ⟨1, _⟩ => 0
  proj r :=
    have : PreservesBinaryBiproducts
        (Scheme.Modules.isFiniteLocallyFree (projectiveLine k)).ι :=
      preservesBinaryBiproducts_of_preservesBinaryProducts _
    match r with
    | ⟨0, _⟩ =>
      (FiniteLocallyFreeSheaf.FixedRank.biprodObjIso
          ((InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj
            (projectiveLine.twistingInvertibleSheaf k a))
          ((InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj
            (projectiveLine.twistingInvertibleSheaf k b))).hom ≫
        Limits.biprod.fst
    | ⟨1, _⟩ => 𝟙 _
  comp_zero
    | ⟨0, _⟩ => by
      have : PreservesBinaryBiproducts
          (Scheme.Modules.isFiniteLocallyFree (projectiveLine k)).ι :=
        preservesBinaryBiproducts_of_preservesBinaryProducts _
      change (Limits.biprod.inr ≫ (FiniteLocallyFreeSheaf.FixedRank.biprodObjIso _ _).inv) ≫
          (FiniteLocallyFreeSheaf.FixedRank.biprodObjIso _ _).hom ≫ Limits.biprod.fst = 0
      rw [Category.assoc, Iso.inv_hom_id_assoc, Limits.biprod.inr_fst]
    | ⟨1, _⟩ => Limits.zero_comp
  shortExact
    | ⟨0, _⟩ => by
      have : PreservesBinaryBiproducts
          (Scheme.Modules.isFiniteLocallyFree (projectiveLine k)).ι :=
        preservesBinaryBiproducts_of_preservesBinaryProducts _
      let Ea := (InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj
        (projectiveLine.twistingInvertibleSheaf k a)
      let Eb := (InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj
        (projectiveLine.twistingInvertibleSheaf k b)
      let e := FiniteLocallyFreeSheaf.FixedRank.biprodObjIso Ea Eb
      refine ShortComplex.Splitting.shortExact
        { r := e.hom ≫ Limits.biprod.snd
          s := Limits.biprod.inl ≫ e.inv
          f_r := by
            change (Limits.biprod.inr ≫ e.inv) ≫ e.hom ≫ Limits.biprod.snd = 𝟙 Eb.obj.obj
            rw [Category.assoc, Iso.inv_hom_id_assoc, Limits.biprod.inr_snd]
          s_g := by
            change (Limits.biprod.inl ≫ e.inv) ≫ e.hom ≫ Limits.biprod.fst = 𝟙 Ea.obj.obj
            rw [Category.assoc, Iso.inv_hom_id_assoc, Limits.biprod.inl_fst]
          id := by
            change (e.hom ≫ Limits.biprod.snd) ≫ (Limits.biprod.inr ≫ e.inv) +
              (e.hom ≫ Limits.biprod.fst) ≫ (Limits.biprod.inl ≫ e.inv) =
                𝟙 (Ea.biprod Eb).obj.obj
            rw [Category.assoc e.hom _ (Limits.biprod.inr ≫ e.inv),
              Category.assoc e.hom _ (Limits.biprod.inl ≫ e.inv),
              ← Category.assoc Limits.biprod.snd Limits.biprod.inr,
              ← Category.assoc Limits.biprod.fst Limits.biprod.inl,
              ← Preadditive.comp_add, ← Preadditive.add_comp,
              add_comm (Limits.biprod.snd ≫ Limits.biprod.inr),
              Limits.biprod.total, Category.id_comp, Iso.hom_inv_id] }
    | ⟨1, _⟩ => by
      have hZ : IsZero (FiniteLocallyFreeSheaf.FixedRank.free (projectiveLine k) 0).obj.obj :=
        isZero_free_zero (projectiveLine k)
      exact ShortComplex.Splitting.shortExact
        { r := 0
          s := 𝟙 _
          f_r := hZ.eq_of_src _ _
          s_g := Category.id_comp _
          id := by rw [Limits.zero_comp, Category.id_comp, zero_add]; rfl }

/-- Rank function of `projectiveLineTwistingFiltration k a b`. -/
@[simp]
theorem projectiveLineTwistingFiltration_rk (k : Type u) [Field k] (a b : ℤ) (i : Fin 3) :
    (projectiveLineTwistingFiltration k a b).rk i = 2 - i.val := by
  rfl

/-- Graded rank function of `projectiveLineTwistingFiltration k a b`. -/
@[simp]
theorem projectiveLineTwistingFiltration_gradedRk (k : Type u) [Field k] (a b : ℤ) (r : Fin 2) :
    (projectiveLineTwistingFiltration k a b).gradedRk r = 1 := by
  rfl

/-- Initial step `F⁰ = 𝒪(a) ⊞ 𝒪(b)` of `projectiveLineTwistingFiltration k a b`. -/
@[simp]
theorem projectiveLineTwistingFiltration_step_zero (k : Type u) [Field k] (a b : ℤ) :
    (projectiveLineTwistingFiltration k a b).step 0 =
      FixedRank.castRank (projectiveLineTwistingFiltration_rk k a b 0).symm
        (FiniteLocallyFreeSheaf.FixedRank.biprodLine
          (projectiveLine.twistingInvertibleSheaf k a)
          (projectiveLine.twistingInvertibleSheaf k b)) := by
  rfl

/-- Middle step `F¹ = 𝒪(b)` of `projectiveLineTwistingFiltration k a b`. -/
@[simp]
theorem projectiveLineTwistingFiltration_step_one (k : Type u) [Field k] (a b : ℤ) :
    (projectiveLineTwistingFiltration k a b).step 1 =
      FixedRank.castRank (projectiveLineTwistingFiltration_rk k a b 1).symm
        ((InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj
          (projectiveLine.twistingInvertibleSheaf k b)) := by
  rfl

/-- Terminal step `F² = 0` of `projectiveLineTwistingFiltration k a b`. -/
@[simp]
theorem projectiveLineTwistingFiltration_step_two (k : Type u) [Field k] (a b : ℤ) :
    (projectiveLineTwistingFiltration k a b).step 2 =
      FixedRank.castRank (projectiveLineTwistingFiltration_rk k a b 2).symm
        (FiniteLocallyFreeSheaf.FixedRank.free (projectiveLine k) 0) := by
  rfl

/-- Zeroth graded piece `gr⁰ = 𝒪(a)` of `projectiveLineTwistingFiltration k a b`. -/
@[simp]
theorem projectiveLineTwistingFiltration_graded_zero (k : Type u) [Field k] (a b : ℤ) :
    (projectiveLineTwistingFiltration k a b).graded 0 =
      FixedRank.castRank (projectiveLineTwistingFiltration_gradedRk k a b 0).symm
        ((InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj
          (projectiveLine.twistingInvertibleSheaf k a)) := by
  rfl

/-- First graded piece `gr¹ = 𝒪(b)` of `projectiveLineTwistingFiltration k a b`. -/
@[simp]
theorem projectiveLineTwistingFiltration_graded_one (k : Type u) [Field k] (a b : ℤ) :
    (projectiveLineTwistingFiltration k a b).graded 1 =
      FixedRank.castRank (projectiveLineTwistingFiltration_gradedRk k a b 1).symm
        ((InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj
          (projectiveLine.twistingInvertibleSheaf k b)) := by
  rfl

/-- **Griffiths height of `𝒪(a) ⊞ 𝒪(b) ⊇ 𝒪(b) ⊇ 0` on `ℙ¹_k`**: equals `b`. -/
@[simp]
theorem griffithsHeight_projectiveLineTwistingFiltration (k : Type u) [Field k] (a b : ℤ) :
    griffithsHeight k (projectiveLineTwistingFiltration k a b) = b := by
  have : ∀ y : CodimensionOnePoint (projectiveLine k),
      IsDiscreteValuationRing ((projectiveLine k).presheaf.stalk (y : projectiveLine k)) :=
    fun y ↦ inferInstance
  rw [griffithsHeight_eq_sum_step_vectorBundleDegree, Fin.sum_univ_one]
  change FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree k
      ((projectiveLineTwistingFiltration k a b).step 1) = b
  rw [← eulerDegree_determinant_eq_vectorBundleDegree k,
    projectiveLineTwistingFiltration_step_one,
    lineBundleClass_determinant_castRank,
    eulerDegree_determinant_eq_vectorBundleDegree k]
  simp

/-- Positive-height witness on `ℙ¹_k`: `𝒪(0) ⊞ 𝒪(1) ⊇ 𝒪(1) ⊇ 0` has Griffiths height `1 > 0`. -/
theorem griffithsHeight_projectiveLineTwistingFiltration_pos (k : Type u) [Field k] :
    griffithsHeight k (projectiveLineTwistingFiltration k 0 1) = 1 ∧
      0 < griffithsHeight k (projectiveLineTwistingFiltration k 0 1) := by
  simp

/-- Negative-height non-polarized witness on `ℙ¹_k`: `𝒪(1) ⊞ 𝒪(-1) ⊇ 𝒪(-1) ⊇ 0` has Griffiths
height `-1 < 0`. -/
theorem griffithsHeight_projectiveLineTwistingFiltration_neg (k : Type u) [Field k] :
    griffithsHeight k (projectiveLineTwistingFiltration k 1 (-1)) = -1 ∧
      griffithsHeight k (projectiveLineTwistingFiltration k 1 (-1)) < 0 := by
  simp

/-- Zero-height witness on `ℙ¹_k`: `𝒪(0) ⊞ 𝒪(0) ⊇ 𝒪(0) ⊇ 0` has Griffiths height `0`. -/
theorem griffithsHeight_projectiveLineTwistingFiltration_zero (k : Type u) [Field k] :
    griffithsHeight k (projectiveLineTwistingFiltration k 0 0) = 0 := by
  simp

/-- Combined authentic witnesses on `ℙ¹_k`: `ℙ¹_k` is nontrivial and supports locally split
filtrations with strictly positive, strictly negative, and zero Griffiths heights. -/
theorem exists_griffithsHeight_witnesses (k : Type u) [Field k] :
    Nontrivial (projectiveLine k) ∧
      (∃ F : LocallySplitFiltration (projectiveLine k) 1, 0 < griffithsHeight k F) ∧
      (∃ F : LocallySplitFiltration (projectiveLine k) 1, griffithsHeight k F < 0) ∧
      (∃ F : LocallySplitFiltration (projectiveLine k) 1, griffithsHeight k F = 0) := by
  have hnt : Nontrivial (projectiveLine k) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hdim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := projectiveLine k) k
    have hle : topologicalKrullDim (projectiveLine k) ≤ 0 := by
      rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
      refine iSup_le fun x ↦ ?_
      rw [Order.coheight_eq_zero.mpr fun y _ ↦ (hsub.elim y x).le]
      rfl
    rw [hdim] at hle
    exact absurd hle (by decide)
  exact ⟨hnt,
    ⟨projectiveLineTwistingFiltration k 0 1,
      (griffithsHeight_projectiveLineTwistingFiltration_pos k).2⟩,
    ⟨projectiveLineTwistingFiltration k 1 (-1),
      (griffithsHeight_projectiveLineTwistingFiltration_neg k).2⟩,
    ⟨projectiveLineTwistingFiltration k 0 0,
      griffithsHeight_projectiveLineTwistingFiltration_zero k⟩⟩

end ProjectiveLineWitnesses

end

end AlgebraicGeometry
