module

public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Compact Convex State Spaces, Affine Functionals, and Evaluation Duals

Foundational theory for compact convex state spaces `K ⊆ X` in real topological vector spaces,
their Banach spaces of continuous affine functionals `A(K)`, positive effect cones with interior
order unit, and evaluation state embeddings into the dual slice.

## Main definitions

* `PaperLib.Optimization.StateSpace`: nonempty compact convex subsets of a real topological vector
  space, together with `PaperLib.Optimization.StateSpace.combo`,
  `PaperLib.Optimization.StateSpace.singleton`,
  `PaperLib.Optimization.StateSpace.convexHullFinset`, and
  `PaperLib.Optimization.StateSpace.stdSimplex`.
* `PaperLib.Optimization.AffineFun`: Banach space `A(K)` of continuous restrictions of affine
  functionals `X →ᵃ[ℝ] ℝ` equipped with the supremum norm from `C(K, ℝ)`, order unit
  `PaperLib.Optimization.AffineFun.unitEffect`, and positive effect cone
  `PaperLib.Optimization.AffineFun.posEffectCone`.
* `PaperLib.Optimization.StateSpace.evalState` and
  `PaperLib.Optimization.StateSpace.stateDualSlice`: canonical evaluation embedding `K → A(K)^*`
  and the normalized positive dual slice.
* `PaperLib.Optimization.StateSpace.IsAffineOn`,
  `PaperLib.Optimization.StateSpace.affineLift`, and
  `PaperLib.Optimization.StateSpace.affineLiftCLM`: intrinsic affinity on `K` and canonical linear
  lifts on `A(K)^*`.

## Main results

* `PaperLib.Optimization.AffineFun.instCompleteSpace` and
  `PaperLib.Optimization.AffineFun.instFiniteDimensional`: completeness and finite-dimensionality
  of `A(K)`.
* `PaperLib.Optimization.AffineFun.unitEffect_mem_interior_posEffectCone`,
  `PaperLib.Optimization.AffineFun.isSalient_posEffectCone`, and
  `PaperLib.Optimization.AffineFun.isRegular_posEffectCone`: order-unit and cone-regularity
  properties of `A_+(K)`.
* `PaperLib.Optimization.StateSpace.range_evalState_eq_stateDualSlice`,
  `PaperLib.Optimization.StateSpace.evalState_injective`, and
  `PaperLib.Optimization.StateSpace.span_range_evalState_eq_top`: state-dual representation,
  injectivity, and spanning density of evaluation states.
* `PaperLib.Optimization.StateSpace.IsAffineOn.exists_affineMap`,
  `PaperLib.Optimization.StateSpace.IsAffineOn.continuous`,
  `PaperLib.Optimization.StateSpace.affineLift_evalState`,
  `PaperLib.Optimization.StateSpace.affineLift_unique`, and
  `PaperLib.Optimization.StateSpace.exists_posEffect_basis_sum_eq_unitEffect`: affine extension,
  automatic continuity, universal linear lifting, and positive resolutions of the identity.

## References

* E. M. Alfsen, *Compact Convex Sets and Boundary Integrals*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete, Vol. 57, Springer, 1971. DOI: `10.1007/978-3-642-65009-3`.
* R. R. Phelps, *Lectures on Choquet's Theorem*, 2nd ed., Lecture Notes in Mathematics, Vol. 1757,
  Springer, 2001. DOI: `10.1007/b76887`.
* B. Simon, *Convexity: An Analytic Viewpoint*, Cambridge Tracts in Mathematics, Vol. 187,
  Cambridge University Press, 2011. DOI: `10.1017/cbo9780511910135`.
* I. Namioka and R. R. Phelps, *Tensor products of compact convex sets*, Pacific J. Math. **31**
  (1969), 469–480. DOI: `10.2140/pjm.1969.31.469`.
* J. Barrett and M. Leifer, *The de Finetti theorem for test spaces*, New J. Phys. **11** (2009),
  033024. DOI: `10.1088/1367-2630/11/3/033024`.
-/

public section
namespace PaperLib.Optimization
/-! ### Compact convex state spaces -/
/-- A nonempty, compact, convex subset of a real topological vector space `X`. -/
@[ext] structure StateSpace (X : Type*) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] where
  /-- Underlying subset of `X`. -/
  carrier : Set X
  /-- Nonemptiness witness for the carrier. -/
  nonempty' : carrier.Nonempty
  /-- Compactness witness for the carrier. -/
  isCompact' : IsCompact carrier
  /-- Convexity witness for the carrier. -/
  convex' : Convex ℝ carrier
namespace StateSpace
section StateSpaceAPI
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- Set-like membership interface for `PaperLib.Optimization.StateSpace`. -/
instance instSetLike : SetLike (StateSpace X) X where
  coe K := K.carrier; coe_injective _ _ h := StateSpace.ext h

/-- Partial order on `PaperLib.Optimization.StateSpace` induced by subset inclusion. -/
instance instPartialOrder : PartialOrder (StateSpace X) := .ofSetLike (StateSpace X)

lemma coe_def (K : StateSpace X) : (K : Set X) = K.carrier := rfl

@[simp, grind =] lemma mem_mk {s : Set X} {hne hc hconv} {x : X} :
    x ∈ (⟨s, hne, hc, hconv⟩ : StateSpace X) ↔ x ∈ s := .rfl

@[simp, grind =] lemma coe_mk {s : Set X} {hne hc hconv} :
    ((⟨s, hne, hc, hconv⟩ : StateSpace X) : Set X) = s := rfl

/-- A state space is nonempty. -/
protected theorem nonempty (K : StateSpace X) : (K : Set X).Nonempty := K.nonempty'

/-- A state space is compact. -/
protected theorem isCompact (K : StateSpace X) : IsCompact (K : Set X) := K.isCompact'

/-- A state space is convex over `ℝ`. -/
protected theorem convex (K : StateSpace X) : Convex ℝ (K : Set X) := K.convex'

/-- A state space in a Hausdorff ambient space is closed. -/
protected theorem isClosed [T2Space X] (K : StateSpace X) : IsClosed (K : Set X) :=
  K.isCompact.isClosed

/-- Nonnegative convex combination of two points of `K` as an element of `K`. -/
@[expose] def combo (K : StateSpace X) (x y : K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : K := ⟨a • x.1 + b • y.1, K.convex x.2 y.2 ha hb hab⟩

@[simp, grind =] lemma coe_combo (K : StateSpace X) (x y : K) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : (K.combo x y ha hb hab : X) = a • x.1 + b • y.1 := rfl
end StateSpaceAPI
end StateSpace

/-! ### Continuous affine functionals and extension theorem -/

section AffineExtensionPrivate
variable {X V : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup V] [Module ℝ V]

private lemma smul_sub_add_smul_sub {M : Type*} [AddCommGroup M] [Module ℝ M]
    (t₁ t₂ : ℝ) (htpos : 0 < t₁ + t₂) (y₁ z₁ y₂ z₂ : M) :
    t₁ • (y₁ - z₁) + t₂ • (y₂ - z₂) = (t₁ + t₂) •
      (((t₁ / (t₁ + t₂)) • y₁ + (t₂ / (t₁ + t₂)) • y₂) -
        ((t₁ / (t₁ + t₂)) • z₁ + (t₂ / (t₁ + t₂)) • z₂)) := by
  simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ t₁ htpos.ne',
    mul_div_cancel₀ t₂ htpos.ne']; abel

open scoped Pointwise in
private lemma vectorSpan_eq_nonneg_smul_vsub (K : StateSpace X) :
    (vectorSpan ℝ (K : Set X) : Set X) =
      {v : X | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ K, ∃ z ∈ K, v = t • (y - z)} := by
  let S : Set X := {v : X | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ K, ∃ z ∈ K, v = t • (y - z)}
  have hS_sub : (vectorSpan ℝ (K : Set X) : Set X) ⊆ S := by
    rw [vectorSpan_def]
    let M : Submodule ℝ X :=
      { carrier := S
        zero_mem' := let ⟨x₀, hx₀⟩ := K.nonempty; ⟨0, le_rfl, x₀, hx₀, x₀, hx₀, by simp⟩
        add_mem' := by
          rintro _ _ ⟨t₁, ht₁, y₁, hy₁, z₁, hz₁, rfl⟩ ⟨t₂, ht₂, y₂, hy₂, z₂, hz₂, rfl⟩
          rcases eq_or_lt_of_le (add_nonneg ht₁ ht₂) with ht0 | htpos
          · obtain ⟨x₀, hx₀⟩ := K.nonempty
            exact ⟨0, le_rfl, x₀, hx₀, x₀, hx₀, by
              simp [show t₁ = 0 by linarith, show t₂ = 0 by linarith]⟩
          · have ha : 0 ≤ t₁ / (t₁ + t₂) := div_nonneg ht₁ htpos.le
            have hb : 0 ≤ t₂ / (t₁ + t₂) := div_nonneg ht₂ htpos.le
            have hab : t₁ / (t₁ + t₂) + t₂ / (t₁ + t₂) = 1 := by rw [← add_div, div_self htpos.ne']
            exact ⟨t₁ + t₂, htpos.le, _, K.convex hy₁ hy₂ ha hb hab, _, K.convex hz₁ hz₂ ha hb hab,
              smul_sub_add_smul_sub t₁ t₂ htpos y₁ z₁ y₂ z₂⟩
        smul_mem' := by
          rintro c _ ⟨t, ht, y, hy, z, hz, rfl⟩
          rcases le_total 0 c with hc | hc
          · exact ⟨c * t, mul_nonneg hc ht, y, hy, z, hz, by rw [smul_smul]⟩
          · refine ⟨(-c) * t, mul_nonneg (neg_nonneg.mpr hc) ht, z, hz, y, hy, ?_⟩
            rw [smul_smul, ← neg_sub y z, smul_neg, ← neg_smul, neg_mul, neg_neg] }
    change (Submodule.span ℝ ((K : Set X) -ᵥ (K : Set X)) : Set X) ⊆ (M : Set X)
    exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr fun _ ⟨y, hy, z, hz, h⟩ ↦
      h ▸ ⟨1, zero_le_one, y, hy, z, hz, (one_smul ℝ (y - z)).symm⟩)
  exact Set.Subset.antisymm hS_sub fun _ ⟨t, _, y, hy, z, hz, h⟩ ↦
    h ▸ Submodule.smul_mem _ t (vsub_mem_vectorSpan ℝ hy hz)

private lemma exists_affineMap_of_lineMap (K : StateSpace X) (f : K → V)
    (hf : ∀ (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1),
      f ⟨AffineMap.lineMap x.1 y.1 t, K.convex.lineMap_mem x.2 y.2 ht⟩ =
        AffineMap.lineMap (f x) (f y) t) : ∃ F : X →ᵃ[ℝ] V, ∀ x : K, F x.1 = f x := by
  classical
  have hcombo : ∀ (x y : K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      f (K.combo x y ha hb hab) = a • f x + b • f y := fun x y a b ha hb hab ↦ by
    have hbm : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have hpt : K.combo x y ha hb hab =
        ⟨AffineMap.lineMap x.1 y.1 b, K.convex.lineMap_mem x.2 y.2 hbm⟩ := by
      ext; simp [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
    rw [hpt, hf x y hbm, AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
  have hwelldef : ∀ {t₁ t₂ : ℝ} {y₁ z₁ y₂ z₂ : K}, 0 ≤ t₁ → 0 ≤ t₂ →
      t₁ • (y₁.1 - z₁.1) = t₂ • (y₂.1 - z₂.1) → t₁ • (f y₁ - f z₁) = t₂ • (f y₂ - f z₂) := by
    intro t₁ t₂ y₁ z₁ y₂ z₂ ht₁ ht₂ heq
    rcases eq_or_lt_of_le (add_nonneg ht₁ ht₂) with ht0 | htpos
    · simp [show t₁ = 0 by linarith, show t₂ = 0 by linarith]
    · have ha : 0 ≤ t₁ / (t₁ + t₂) := div_nonneg ht₁ htpos.le
      have hb : 0 ≤ t₂ / (t₁ + t₂) := div_nonneg ht₂ htpos.le
      have hab : t₁ / (t₁ + t₂) + t₂ / (t₁ + t₂) = 1 := by rw [← add_div, div_self htpos.ne']
      have hcomb_eq : K.combo y₁ z₂ ha hb hab = K.combo z₁ y₂ ha hb hab := by
        ext; simp only [StateSpace.coe_combo]
        have hvec : t₁ • y₁.1 + t₂ • z₂.1 = t₂ • y₂.1 + t₁ • z₁.1 := by
          rw [smul_sub, smul_sub, sub_eq_sub_iff_add_eq_add] at heq; simpa [add_comm] using heq
        have hinv := congrArg ((t₁ + t₂)⁻¹ • ·) hvec
        simp only [smul_add, smul_smul, ← div_eq_inv_mul] at hinv
        simpa [add_comm ((t₂ / (t₁ + t₂)) • y₂.1) ((t₁ / (t₁ + t₂)) • z₁.1)] using hinv
      have hfa : (t₁ / (t₁ + t₂)) • f y₁ + (t₂ / (t₁ + t₂)) • f z₂ =
          (t₁ / (t₁ + t₂)) • f z₁ + (t₂ / (t₁ + t₂)) • f y₂ := by
        have hfc := congrArg f hcomb_eq; rw [hcombo, hcombo] at hfc; exact hfc
      have hmul := congrArg ((t₁ + t₂) • ·) hfa
      simp only [smul_add, smul_smul, mul_div_cancel₀ t₁ htpos.ne',
        mul_div_cancel₀ t₂ htpos.ne'] at hmul
      rw [smul_sub, smul_sub, sub_eq_sub_iff_add_eq_add]
      simpa only [add_comm (t₂ • f y₂) (t₁ • f z₁)] using hmul
  let D : Submodule ℝ X := (affineSpan ℝ (K : Set X)).direction
  have hD_eq : (D : Set X) = {v : X | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ K, ∃ z ∈ K, v = t • (y - z)} := by
    rw [show D = vectorSpan ℝ (K : Set X) from direction_affineSpan ℝ (K : Set X)]
    exact vectorSpan_eq_nonneg_smul_vsub K
  have hmemD : ∀ v : D, ∃ t : ℝ, 0 ≤ t ∧ ∃ y z : K, v.1 = t • (y.1 - z.1) := fun v ↦ by
    have hv := v.2; rw [← SetLike.mem_coe, hD_eq] at hv
    obtain ⟨t, ht, y, hy, z, hz, hv⟩ := hv; exact ⟨t, ht, ⟨y, hy⟩, ⟨z, hz⟩, hv⟩
  let L₀ : D → V := fun v ↦
    let h := hmemD v; h.choose • (f h.choose_spec.2.choose - f h.choose_spec.2.choose_spec.choose)
  have hL₀_spec : ∀ (v : D) {t : ℝ} (ht : 0 ≤ t) {y z : K}, v.1 = t • (y.1 - z.1) →
      L₀ v = t • (f y - f z) := fun v t ht y z hv ↦ hwelldef (hmemD v).choose_spec.1 ht
    ((hmemD v).choose_spec.2.choose_spec.choose_spec.symm.trans hv)
  let L : D →ₗ[ℝ] V :=
    { toFun := L₀
      map_add' := fun v₁ v₂ ↦ by
        obtain ⟨t₁, ht₁, y₁, z₁, hv₁⟩ := hmemD v₁; obtain ⟨t₂, ht₂, y₂, z₂, hv₂⟩ := hmemD v₂
        rw [hL₀_spec v₁ ht₁ hv₁, hL₀_spec v₂ ht₂ hv₂]
        rcases eq_or_lt_of_le (add_nonneg ht₁ ht₂) with ht0 | htpos
        · simp [show t₁ = 0 by linarith, show t₂ = 0 by linarith,
            hL₀_spec (v₁ + v₂) le_rfl (y := y₁) (z := z₁)
              (by simp [hv₁, hv₂, show t₁ = 0 by linarith, show t₂ = 0 by linarith])]
        · have ha : 0 ≤ t₁ / (t₁ + t₂) := div_nonneg ht₁ htpos.le
          have hb : 0 ≤ t₂ / (t₁ + t₂) := div_nonneg ht₂ htpos.le
          have hab : t₁ / (t₁ + t₂) + t₂ / (t₁ + t₂) = 1 := by rw [← add_div, div_self htpos.ne']
          have hv12 : (v₁ + v₂).1 = (t₁ + t₂) •
              ((K.combo y₁ y₂ ha hb hab).1 - (K.combo z₁ z₂ ha hb hab).1) := by
            rw [Submodule.coe_add, hv₁, hv₂]; exact smul_sub_add_smul_sub t₁ t₂ htpos _ _ _ _
          rw [hL₀_spec (v₁ + v₂) htpos.le hv12, hcombo, hcombo]
          exact (smul_sub_add_smul_sub t₁ t₂ htpos (f y₁) (f z₁) (f y₂) (f z₂)).symm
      map_smul' := fun c v ↦ by
        obtain ⟨t, ht, y, z, hv⟩ := hmemD v; rw [hL₀_spec v ht hv, RingHom.id_apply]
        rcases le_total 0 c with hc | hc
        · rw [hL₀_spec (c • v) (mul_nonneg hc ht) (by rw [SetLike.val_smul, hv, smul_smul]),
            smul_smul]
        · have hcv : (c • v).1 = ((-c) * t) • (z.1 - y.1) := by
            rw [SetLike.val_smul, hv, smul_smul, ← neg_sub y.1 z.1, smul_neg, ← neg_smul,
              neg_mul, neg_neg]
          rw [hL₀_spec (c • v) (mul_nonneg (neg_nonneg.mpr hc) ht) hcv, smul_smul,
            ← neg_sub (f y) (f z), smul_neg, ← neg_smul, neg_mul, neg_neg] }
  obtain ⟨D', hcompl⟩ := Submodule.exists_isCompl D
  let L_ext : X →ₗ[ℝ] V := L.comp (D.projectionOnto D' hcompl)
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  refine ⟨AffineMap.mk' (fun x ↦ L_ext (x - x₀) + f ⟨x₀, hx₀⟩) L_ext x₀ (fun x ↦ by
    simp [vsub_eq_sub, vadd_eq_add]), fun x ↦ ?_⟩
  have hxD : x.1 - x₀ ∈ D := by
    rw [← SetLike.mem_coe, hD_eq]; exact ⟨1, zero_le_one, x.1, x.2, x₀, hx₀, by simp⟩
  simp only [AffineMap.coe_mk']
  rw [show L_ext (x.1 - x₀) = L₀ ⟨x.1 - x₀, hxD⟩ from
      congrArg L (D.projectionOnto_apply_of_mem_left hcompl hxD),
    hL₀_spec ⟨x.1 - x₀, hxD⟩ zero_le_one (y := x) (z := ⟨x₀, hx₀⟩) (by simp), one_smul]; abel
end AffineExtensionPrivate

section AffineFunBasic
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- The space `A(K)` of continuous real-valued functions on a compact convex state space `K`
that agree on `K` with an affine functional `X →ᵃ[ℝ] ℝ`. -/
@[ext] structure AffineFun (K : StateSpace X) where
  /-- Underlying continuous function on `K`. -/
  toContinuousMap : C(K, ℝ)
  /-- Extension witness as an affine functional on `X`. -/
  exists_affine : ∃ f : X →ᵃ[ℝ] ℝ, ∀ x : K, toContinuousMap x = f x.1

namespace AffineFun
variable {K : StateSpace X}

instance instFunLike : FunLike (AffineFun K) K ℝ where
  coe a := a.toContinuousMap; coe_injective _ _ h := AffineFun.ext (DFunLike.coe_injective h)

@[simp, grind =] lemma toContinuousMap_apply (a : AffineFun K) (x : K) :
    a.toContinuousMap x = a x := rfl

/-- Injectivity of `AffineFun.toContinuousMap`. -/
theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : AffineFun K → C(K, ℝ)) := fun _ _ h ↦ AffineFun.ext h

/-- Pointwise extensionality for `AffineFun K`. -/
theorem ext_apply {a b : AffineFun K} (h : ∀ x : K, a x = b x) : a = b := DFunLike.ext a b h

/-- Every `a : AffineFun K` is continuous on `K`. -/
protected theorem continuous (a : AffineFun K) : Continuous a := a.toContinuousMap.continuous

/-- Every `a : AffineFun K` preserves `AffineMap.lineMap` on `K` for `t ∈ [0, 1]`. -/
theorem map_lineMap (a : AffineFun K) (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    a ⟨AffineMap.lineMap x.1 y.1 t, K.convex.lineMap_mem x.2 y.2 ht⟩ =
      AffineMap.lineMap (a x) (a y) t := by
  obtain ⟨f, hf⟩ := a.exists_affine; simp only [← toContinuousMap_apply, hf]
  exact f.apply_lineMap x.1 y.1 t

/-- Every `a : AffineFun K` preserves nonnegative convex combinations in `K`. -/
theorem map_combo (a : AffineFun K) (x y : K) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c + d = 1) : a (K.combo x y hc hd hcd) = c * a x + d * a y := by
  obtain ⟨f, hf⟩ := a.exists_affine; simp only [← toContinuousMap_apply, hf, StateSpace.coe_combo]
  have hc' : (1 : ℝ) - d = c := by linarith
  have h1 : AffineMap.lineMap x.1 y.1 d = c • x.1 + d • y.1 := by
    rw [AffineMap.lineMap_apply_module, hc']
  have h2 := f.apply_lineMap x.1 y.1 d
  rw [h1, AffineMap.lineMap_apply_module, hc'] at h2; simpa [smul_eq_mul] using h2

instance instZero : Zero (AffineFun K) := ⟨⟨0, ⟨0, fun _ ↦ rfl⟩⟩⟩

instance instAdd : Add (AffineFun K) := ⟨fun a b ↦ ⟨a.toContinuousMap + b.toContinuousMap,
  let ⟨f, hf⟩ := a.exists_affine; let ⟨g, hg⟩ := b.exists_affine
  ⟨f + g, fun x ↦ by simp [hf x, hg x]⟩⟩⟩

instance instNeg : Neg (AffineFun K) := ⟨fun a ↦ ⟨-a.toContinuousMap,
  let ⟨f, hf⟩ := a.exists_affine; ⟨-f, fun x ↦ by simp [hf x]⟩⟩⟩

instance instSub : Sub (AffineFun K) := ⟨fun a b ↦ ⟨a.toContinuousMap - b.toContinuousMap,
  let ⟨f, hf⟩ := a.exists_affine; let ⟨g, hg⟩ := b.exists_affine
  ⟨f - g, fun x ↦ by simp [hf x, hg x]⟩⟩⟩

instance instNSMul : SMul ℕ (AffineFun K) := ⟨fun n a ↦ ⟨n • a.toContinuousMap,
  let ⟨f, hf⟩ := a.exists_affine; ⟨(n : ℝ) • f, fun x ↦ by simp [hf x]⟩⟩⟩

instance instZSMul : SMul ℤ (AffineFun K) := ⟨fun n a ↦ ⟨n • a.toContinuousMap,
  let ⟨f, hf⟩ := a.exists_affine; ⟨(n : ℝ) • f, fun x ↦ by simp [hf x]⟩⟩⟩

instance instSMulReal : SMul ℝ (AffineFun K) := ⟨fun r a ↦ ⟨r • a.toContinuousMap,
  let ⟨f, hf⟩ := a.exists_affine; ⟨r • f, fun x ↦ by simp [hf x]⟩⟩⟩

@[simp, grind =] lemma zero_apply (x : K) : (0 : AffineFun K) x = 0 := rfl

@[simp, grind =] lemma add_apply (a b : AffineFun K) (x : K) : (a + b) x = a x + b x := rfl

@[simp, grind =] lemma neg_apply (a : AffineFun K) (x : K) : (-a) x = -a x := rfl

@[simp, grind =] lemma sub_apply (a b : AffineFun K) (x : K) : (a - b) x = a x - b x := rfl

@[simp, grind =] lemma smul_apply (r : ℝ) (a : AffineFun K) (x : K) : (r • a) x = r * a x := rfl

@[simp] lemma toContinuousMap_zero : (0 : AffineFun K).toContinuousMap = 0 := rfl

@[simp] lemma toContinuousMap_add (a b : AffineFun K) :
    (a + b).toContinuousMap = a.toContinuousMap + b.toContinuousMap := rfl

@[simp] lemma toContinuousMap_neg (a : AffineFun K) :
    (-a).toContinuousMap = -a.toContinuousMap := rfl

@[simp] lemma toContinuousMap_sub (a b : AffineFun K) :
    (a - b).toContinuousMap = a.toContinuousMap - b.toContinuousMap := rfl

@[simp] lemma toContinuousMap_smul (r : ℝ) (a : AffineFun K) :
    (r • a).toContinuousMap = r • a.toContinuousMap := rfl

/-- Additive commutative group structure on `AffineFun K`. -/
instance instAddCommGroup : AddCommGroup (AffineFun K) :=
  toContinuousMap_injective.addCommGroup toContinuousMap rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Forgetful additive homomorphism from `AffineFun K` to `C(K, ℝ)`. -/
@[expose] def toContinuousMapAddHom (K : StateSpace X) : AffineFun K →+ C(K, ℝ) where
  toFun := toContinuousMap; map_zero' := rfl; map_add' _ _ := rfl

/-- Real vector space structure on `AffineFun K`. -/
instance instModuleReal : Module ℝ (AffineFun K) :=
  toContinuousMap_injective.module ℝ (toContinuousMapAddHom K) fun _ _ ↦ rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → AffineFun K) (x : K) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ ha ih => simp [ha, ih]

/-- Supremum-normed additive commutative group structure on `AffineFun K` from `C(K, ℝ)`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (AffineFun K) :=
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact'
  NormedAddCommGroup.induced (AffineFun K) C(K, ℝ) (toContinuousMapAddHom K)
    toContinuousMap_injective

/-- Real normed space structure on `AffineFun K`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (AffineFun K) where
  norm_smul_le r a := by
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact'
    exact norm_smul_le r a.toContinuousMap

lemma norm_def (a : AffineFun K) :
    ‖a‖ = let _ : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact'
      ‖a.toContinuousMap‖ := rfl

/-- Pointwise evaluation is bounded by the supremum norm on `AffineFun K`. -/
theorem norm_apply_le (a : AffineFun K) (x : K) : |a x| ≤ ‖a‖ :=
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact'
  ContinuousMap.norm_coe_le_norm a.toContinuousMap x

/-- Guarded characterization of supremum norm bounds on `AffineFun K`. -/
theorem norm_le_iff {a : AffineFun K} {C : ℝ} (hC : 0 ≤ C) : ‖a‖ ≤ C ↔ ∀ x : K, |a x| ≤ C := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact'
  exact ContinuousMap.norm_le a.toContinuousMap hC

/-- `AffineFun K` is a Banach space under the supremum norm. -/
noncomputable instance instCompleteSpace : CompleteSpace (AffineFun K) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact'
  let toBCF : AffineFun K → BoundedContinuousFunction K ℝ :=
    fun a ↦ BoundedContinuousFunction.mkOfCompact a.toContinuousMap
  refine (completeSpace_iff_isComplete_range (Isometry.of_dist_eq fun a b ↦
    BoundedContinuousFunction.dist_mkOfCompact a.toContinuousMap
      b.toContinuousMap).isUniformInducing).mpr ?_
  have hrange : Set.range toBCF = ⋂ (x : K) (y : K) (t : Set.Icc (0 : ℝ) 1),
      {f : BoundedContinuousFunction K ℝ | f ⟨AffineMap.lineMap x.1 y.1 t.1,
        K.convex.lineMap_mem x.2 y.2 t.2⟩ = AffineMap.lineMap (f x) (f y) t.1} := by
    ext f; simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨a, ha⟩ x y t ↦ ?_, fun hf ↦ ?_⟩
    · have ha' : ∀ z : K, f z = a z := fun z ↦ by
        simpa [toBCF] using (congrArg (fun g : BoundedContinuousFunction K ℝ ↦ g z) ha).symm
      rw [ha', ha', ha']; exact a.map_lineMap x y t.2
    · obtain ⟨g, hg⟩ := exists_affineMap_of_lineMap K f fun x y {_} ht ↦ hf x y ⟨_, ht⟩
      exact ⟨⟨f.toContinuousMap, ⟨g, fun x ↦ (hg x).symm⟩⟩, by ext x; rfl⟩
  refine IsClosed.isComplete (hrange ▸ isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
    isClosed_iInter fun t ↦ isClosed_eq (continuous_eval_const _) ?_)
  simp only [AffineMap.lineMap_apply_module, smul_eq_mul]; fun_prop

/-- Restrict an affine functional `f : X →ᵃ[ℝ] ℝ` that is continuous on `K` to `AffineFun K`. -/
@[expose] def ofAffineMap (K : StateSpace X) (f : X →ᵃ[ℝ] ℝ) (hf : Continuous fun x : K ↦ f x.1) :
    AffineFun K where
  toContinuousMap := ⟨fun x ↦ f x.1, hf⟩; exists_affine := ⟨f, fun _ ↦ rfl⟩

lemma ofAffineMap_def (K : StateSpace X) (f : X →ᵃ[ℝ] ℝ) (hf : Continuous fun x : K ↦ f x.1) :
    (ofAffineMap K f hf).toContinuousMap = ⟨fun x ↦ f x.1, hf⟩ := rfl

@[simp, grind =] lemma ofAffineMap_apply (K : StateSpace X) (f : X →ᵃ[ℝ] ℝ)
    (hf : Continuous fun x : K ↦ f x.1) (x : K) : ofAffineMap K f hf x = f x.1 := rfl

/-- Restrict a continuous linear functional `f : StrongDual ℝ X` to `AffineFun K`. -/
@[expose] def ofContinuousLinearMap (K : StateSpace X) (f : StrongDual ℝ X) : AffineFun K :=
  ofAffineMap K f.toLinearMap.toAffineMap (f.continuous.comp continuous_subtype_val)

@[simp, grind =] lemma ofContinuousLinearMap_apply (K : StateSpace X) (f : StrongDual ℝ X)
    (x : K) : ofContinuousLinearMap K f x = f x.1 := rfl
section FiniteDim
variable [FiniteDimensional ℝ X] [T2Space X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
/-- Every affine functional `X →ᵃ[ℝ] ℝ` on a finite-dimensional Hausdorff TVS is continuous. -/
theorem continuous_affineMap_of_finiteDimensional (f : X →ᵃ[ℝ] ℝ) : Continuous f := by
  rw [show (f : X → ℝ) = fun x ↦ f.linear x + f 0 from funext fun x ↦ by
    simpa [vadd_eq_add] using f.map_vadd 0 x]
  exact f.linear.continuous_of_finiteDimensional.add continuous_const

/-- Restrict any affine functional `X →ᵃ[ℝ] ℝ` to `AffineFun K` in finite dimension. -/
@[expose] noncomputable def restrictLinearMap (K : StateSpace X) :
    (X →ᵃ[ℝ] ℝ) →ₗ[ℝ] AffineFun K where
  toFun f := ofAffineMap K f
    ((continuous_affineMap_of_finiteDimensional f).comp continuous_subtype_val)
  map_add' _ _ := ext_apply fun _ ↦ rfl; map_smul' _ _ := ext_apply fun _ ↦ rfl

@[simp] lemma restrictLinearMap_apply (K : StateSpace X) (f : X →ᵃ[ℝ] ℝ) (x : K) :
    restrictLinearMap K f x = f x.1 := rfl

/-- Surjectivity of `AffineFun.restrictLinearMap K` in finite dimension. -/
theorem restrictLinearMap_surjective (K : StateSpace X) :
    Function.Surjective (restrictLinearMap K) := fun a ↦
  let ⟨f, hf⟩ := a.exists_affine; ⟨f, ext_apply fun x ↦ (hf x).symm⟩

/-- `AffineFun K` is finite-dimensional when `X` is finite-dimensional Hausdorff. -/
instance instFiniteDimensional : FiniteDimensional ℝ (AffineFun K) :=
  Module.Finite.of_surjective (restrictLinearMap K) (restrictLinearMap_surjective K)
end FiniteDim
/-! ### Order unit and positive effect cone -/
/-- The constant unit affine functional `1` on `K`. -/
@[expose] def unitEffect (K : StateSpace X) : AffineFun K where
  toContinuousMap := ContinuousMap.const K (1 : ℝ)
  exists_affine := ⟨AffineMap.const ℝ X 1, fun _ ↦ rfl⟩

lemma unitEffect_def (K : StateSpace X) :
    (unitEffect K).toContinuousMap = ContinuousMap.const K (1 : ℝ) := rfl

@[simp, grind =] lemma unitEffect_apply (K : StateSpace X) (x : K) : unitEffect K x = 1 := rfl

@[simp] theorem norm_unitEffect (K : StateSpace X) : ‖unitEffect K‖ = 1 :=
  le_antisymm ((norm_le_iff zero_le_one).mpr fun x ↦ by simp) <|
    let ⟨x₀, hx₀⟩ := K.nonempty; by simpa using norm_apply_le (unitEffect K) ⟨x₀, hx₀⟩

/-- `AffineFun.unitEffect K` is nonzero. -/
theorem unitEffect_ne_zero (K : StateSpace X) : unitEffect K ≠ 0 := fun h ↦ by
  obtain ⟨x₀, hx₀⟩ := K.nonempty; have h1 : unitEffect K ⟨x₀, hx₀⟩ = 0 := by rw [h]; rfl
  simp at h1

/-- `AffineFun K` is nontrivial for every state space `K`. -/
instance instNontrivial : Nontrivial (AffineFun K) := ⟨⟨unitEffect K, 0, unitEffect_ne_zero K⟩⟩

/-- In finite dimension, `0 < Module.finrank ℝ (AffineFun K)`. -/
theorem finrank_pos [FiniteDimensional ℝ X] [T2Space X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] (K : StateSpace X) : 0 < Module.finrank ℝ (AffineFun K) :=
  Module.finrank_pos

/-- The proper cone `A_+(K)` of pointwise nonnegative continuous affine functionals on `K`. -/
@[expose] def posEffectCone (K : StateSpace X) : ProperCone ℝ (AffineFun K) where
  carrier := {a : AffineFun K | ∀ x : K, 0 ≤ a x}
  add_mem' ha hb x := add_nonneg (ha x) (hb x); zero_mem' _ := le_rfl
  smul_mem' c _ ha x := mul_nonneg c.2 (ha x)
  isClosed' := by
    rw [show {a : AffineFun K | ∀ x : K, 0 ≤ a x} = ⋂ x : K, {a : AffineFun K | 0 ≤ a x} by
      ext a; simp]
    exact isClosed_iInter fun x ↦ isClosed_Ici.preimage <| continuous_iff_continuousAt.mpr fun a ↦
      Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {b} hdist ↦
        (Real.dist_eq _ _ ▸ (norm_apply_le (b - a) x).trans_eq
          (dist_eq_norm b a).symm).trans_lt hdist⟩

lemma posEffectCone_def (K : StateSpace X) :
    (posEffectCone K : Set (AffineFun K)) = {a | ∀ x : K, 0 ≤ a x} := rfl

@[grind =] lemma mem_posEffectCone_iff {a : AffineFun K} :
    a ∈ posEffectCone K ↔ ∀ x : K, 0 ≤ a x := .rfl

/-- `AffineFun.unitEffect K` lies in `AffineFun.posEffectCone K`. -/
theorem unitEffect_mem_posEffectCone (K : StateSpace X) : unitEffect K ∈ posEffectCone K :=
  fun _ ↦ zero_le_one

/-- Characterization of `interior (posEffectCone K)` as strictly positive functionals on `K`. -/
theorem mem_interior_posEffectCone_iff {a : AffineFun K} :
    a ∈ interior (posEffectCone K : Set (AffineFun K)) ↔ ∀ x : K, 0 < a x := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact'
  let _ : Nonempty K := K.nonempty.to_subtype
  refine ⟨fun ha x ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
    have hx := (hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        norm_unitEffect, mul_one, Real.norm_of_nonneg (by positivity)]; linarith) :
      a - (r / 2) • unitEffect K ∈ posEffectCone K) x
    simp only [sub_apply, smul_apply, unitEffect_apply, mul_one] at hx; linarith
  · obtain ⟨x₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      a.continuous.continuousOn
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds a (hpos x₀)) fun b hb x ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hb
    have hax : a x₀ ≤ a x := hmin (Set.mem_univ x)
    have hba : -(a x₀) < b x - a x := (abs_lt.mp ((norm_apply_le (b - a) x).trans_lt hb)).1
    linarith

/-- `AffineFun.unitEffect K` lies in the topological interior of `AffineFun.posEffectCone K`. -/
theorem unitEffect_mem_interior_posEffectCone (K : StateSpace X) :
    unitEffect K ∈ interior (posEffectCone K : Set (AffineFun K)) :=
  mem_interior_posEffectCone_iff.mpr fun _ ↦ zero_lt_one

/-- `AffineFun.posEffectCone K` is salient (`a ∈ C ∧ -a ∈ C → a = 0`). -/
theorem isSalient_posEffectCone (K : StateSpace X) : (posEffectCone K).IsSalient := fun a ha hna ↦
  ext_apply fun x ↦ le_antisymm (by simpa using hna x) (ha x)

/-- `AffineFun.posEffectCone K` is solid (`(interior C).Nonempty`). -/
theorem isSolid_posEffectCone (K : StateSpace X) : (posEffectCone K).IsSolid :=
  ⟨unitEffect K, unitEffect_mem_interior_posEffectCone K⟩

/-- `AffineFun.posEffectCone K` is regular (both salient and solid). -/
theorem isRegular_posEffectCone (K : StateSpace X) : (posEffectCone K).IsRegular :=
  ⟨isSalient_posEffectCone K, isSolid_posEffectCone K⟩

end AffineFun
end AffineFunBasic

/-! ### Affine functions on state spaces, extension, and evaluation states -/

namespace StateSpace
section EvalAndAffineOn
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- Evaluation functional `a ↦ a x` in `StrongDual ℝ (AffineFun K)` for `x : K`. -/
@[expose] noncomputable def evalState (K : StateSpace X) (x : K) : StrongDual ℝ (AffineFun K) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ a x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun a ↦ by simpa [Real.norm_eq_abs, one_mul] using AffineFun.norm_apply_le a x

lemma evalState_def (K : StateSpace X) (x : K) (a : AffineFun K) : evalState K x a = a x := rfl

@[simp, grind =] lemma evalState_apply (K : StateSpace X) (x : K) (a : AffineFun K) :
    evalState K x a = a x := rfl

@[simp] theorem norm_evalState (K : StateSpace X) (x : K) : ‖evalState K x‖ = 1 :=
  le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) <| by
    simpa [Real.norm_eq_abs] using
      ContinuousLinearMap.le_opNorm (evalState K x) (AffineFun.unitEffect K)

/-- `StateSpace.evalState K` preserves `AffineMap.lineMap` along segments `t ∈ [0, 1]`. -/
theorem evalState_lineMap (K : StateSpace X) (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    evalState K ⟨AffineMap.lineMap x.1 y.1 t, K.convex.lineMap_mem x.2 y.2 ht⟩ =
      AffineMap.lineMap (evalState K x) (evalState K y) t := by
  ext a; simp only [evalState_apply, AffineMap.lineMap_apply_module, add_apply, smul_apply,
    smul_eq_mul]
  simpa only [AffineMap.lineMap_apply_module, smul_eq_mul] using a.map_lineMap x y ht

/-- `StateSpace.evalState K` is injective when continuous linear forms separate points of `X`. -/
theorem evalState_injective [SeparatingDual ℝ X] (K : StateSpace X) :
    Function.Injective (evalState K) := by
  intro x y hxy; by_contra hne
  obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) (fun h ↦ hne (Subtype.ext h))
  exact hf (by simpa using congrArg (fun φ : StrongDual ℝ (AffineFun K) ↦
    φ (AffineFun.ofContinuousLinearMap K f)) hxy)

/-- `StateSpace.evalState K` is injective when `X` is a finite-dimensional Hausdorff real TVS. -/
theorem evalState_injective_of_finiteDimensional [FiniteDimensional ℝ X] [T2Space X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] (K : StateSpace X) :
    Function.Injective (evalState K) := by
  let _ : SeparatingDual ℝ X := ⟨fun v hv ↦ by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℝ hv
    exact ⟨⟨f, f.continuous_of_finiteDimensional⟩, hf⟩⟩
  exact evalState_injective K

/-- Normalized positive dual slice `{φ | (∀ a ∈ posEffectCone K, 0 ≤ φ a) ∧ φ (unitEffect K)
= 1}` in `(AffineFun K)^*`. -/
@[expose] def stateDualSlice (K : StateSpace X) : Set (StrongDual ℝ (AffineFun K)) :=
  {φ | (∀ a ∈ AffineFun.posEffectCone K, 0 ≤ φ a) ∧ φ (AffineFun.unitEffect K) = 1}

lemma stateDualSlice_def (K : StateSpace X) :
    stateDualSlice K =
      {φ | (∀ a ∈ AffineFun.posEffectCone K, 0 ≤ φ a) ∧ φ (AffineFun.unitEffect K) = 1} := rfl

@[grind =] lemma mem_stateDualSlice_iff {K : StateSpace X}
    {φ : StrongDual ℝ (AffineFun K)} :
    φ ∈ stateDualSlice K ↔
      (∀ a ∈ AffineFun.posEffectCone K, 0 ≤ φ a) ∧ φ (AffineFun.unitEffect K) = 1 := .rfl

/-- **State-dual representation**: the image of `StateSpace.evalState K` equals
`StateSpace.stateDualSlice K` (via `geometric_hahn_banach_point_closed` in `WeakDual`). -/
theorem range_evalState_eq_stateDualSlice (K : StateSpace X) :
    Set.range (evalState K) = stateDualSlice K := by
  refine Set.Subset.antisymm (fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨fun a ha ↦ ha x, rfl⟩) fun φ hφ ↦ ?_
  by_contra hnot
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact'
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ (AffineFun K)) := WeakBilin.locallyConvexSpace
  let w : K → WeakDual ℝ (AffineFun K) := fun x ↦ StrongDual.toWeakDual (evalState K x)
  have hclosed : IsClosed (Set.range w) :=
    (isCompact_range (WeakDual.continuous_of_continuous_eval fun a ↦ a.continuous)).isClosed
  have hconv : Convex ℝ (Set.range w) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
    refine ⟨K.combo x y ha hb hab, ?_⟩; apply DFunLike.ext; intro f
    change evalState K (K.combo x y ha hb hab) f = (a • evalState K x + b • evalState K y) f
    simpa using f.map_combo x y ha hb hab
  obtain ⟨Φ, u, hΦφ, hΦw⟩ := geometric_hahn_banach_point_closed hconv hclosed
    (show StrongDual.toWeakDual φ ∉ Set.range w from
      fun ⟨x, hx⟩ ↦ hnot ⟨x, StrongDual.toWeakDual.injective hx⟩)
  obtain ⟨a, rfl⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ (AffineFun K)) Φ
  have hnonneg : 0 ≤ φ (a - u • AffineFun.unitEffect K) := hφ.1 _ <|
    AffineFun.mem_posEffectCone_iff.mpr fun x ↦ by
      have hx : u < a x := hΦw (w x) ⟨x, rfl⟩
      simp only [AffineFun.sub_apply, AffineFun.smul_apply, AffineFun.unitEffect_apply, mul_one]
      linarith
  rw [map_sub, map_smul, smul_eq_mul, hφ.2, mul_one] at hnonneg
  exact absurd (hΦφ : φ a < u) (not_lt.mpr (sub_nonneg.mp hnonneg))

/-- Predicate stating that `f : K → V` preserves `AffineMap.lineMap` along `t ∈ [0, 1]`. -/
@[expose] def IsAffineOn (K : StateSpace X) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : K → V) : Prop :=
  ∀ (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1),
    f ⟨AffineMap.lineMap x.1 y.1 t, K.convex.lineMap_mem x.2 y.2 ht⟩ =
      AffineMap.lineMap (f x) (f y) t

lemma isAffineOn_def (K : StateSpace X) {V : Type*} [AddCommGroup V] [Module ℝ V] (f : K → V) :
    IsAffineOn K f = (∀ (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1),
      f ⟨AffineMap.lineMap x.1 y.1 t, K.convex.lineMap_mem x.2 y.2 ht⟩ =
        AffineMap.lineMap (f x) (f y) t) := rfl

@[grind =] lemma isAffineOn_iff {K : StateSpace X} {V : Type*} [AddCommGroup V]
    [Module ℝ V] {f : K → V} :
    IsAffineOn K f ↔ ∀ (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1),
      f ⟨AffineMap.lineMap x.1 y.1 t, K.convex.lineMap_mem x.2 y.2 ht⟩ =
        AffineMap.lineMap (f x) (f y) t := .rfl

/-- `StateSpace.evalState K` is affine on `K`. -/
theorem isAffineOn_evalState (K : StateSpace X) : IsAffineOn K (evalState K) :=
  fun x y {_} ht ↦ evalState_lineMap K x y ht

/-- Every `f : K → V` satisfying `StateSpace.IsAffineOn K f` extends to `F : X →ᵃ[ℝ] V`. -/
theorem IsAffineOn.exists_affineMap {K : StateSpace X} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : K → V} (hf : IsAffineOn K f) : ∃ F : X →ᵃ[ℝ] V, ∀ x : K, F x.1 = f x :=
  exists_affineMap_of_lineMap K f hf
section FiniteDimMaps
variable [FiniteDimensional ℝ X] [T2Space X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
/-- In a finite-dimensional Hausdorff TVS `X`, every `f : K → V` satisfying
`StateSpace.IsAffineOn K f` into a real TVS `V` is continuous. -/
theorem IsAffineOn.continuous {K : StateSpace X} {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {f : K → V} (hf : IsAffineOn K f) : Continuous f := by
  obtain ⟨F, hF⟩ := hf.exists_affineMap
  have hFc : Continuous F := by
    rw [show (F : X → V) = fun x ↦ F.linear x + F 0 from funext fun x ↦ by
      simpa [vadd_eq_add] using F.map_vadd 0 x]
    exact F.linear.continuous_of_finiteDimensional.add continuous_const
  rw [show f = F ∘ Subtype.val from (funext hF).symm]; exact hFc.comp continuous_subtype_val

/-- Continuity of the state evaluation embedding `StateSpace.evalState K` in finite dimension. -/
theorem continuous_evalState (K : StateSpace X) : Continuous (evalState K) :=
  (isAffineOn_evalState K).continuous

/-- In finite dimension, `Submodule.span ℝ (Set.range (StateSpace.evalState K)) = ⊤`. -/
theorem span_range_evalState_eq_top (K : StateSpace X) :
    Submodule.span ℝ (Set.range (evalState K)) = ⊤ := by
  by_contra hne
  let S : Submodule ℝ (StrongDual ℝ (AffineFun K)) := Submodule.span ℝ (Set.range (evalState K))
  obtain ⟨S', hcompl⟩ := Submodule.exists_isCompl S
  have hS'_ne : S' ≠ ⊥ := fun hbot ↦ hne (by rw [← hcompl.sup_eq_top, hbot, sup_bot_eq])
  obtain ⟨φ₀, hφ₀S', hφ₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS'_ne
  let q : StrongDual ℝ (AffineFun K) →ₗ[ℝ] StrongDual ℝ (AffineFun K) :=
    S'.projection S hcompl.symm
  obtain ⟨g₀, hg₀⟩ := Module.Projective.exists_dual_ne_zero ℝ
    ((S'.projection_apply_of_mem_left hcompl.symm hφ₀S').symm ▸ hφ₀ne)
  let L : StrongDual ℝ (AffineFun K) →ₗ[ℝ] ℝ := g₀.comp q
  have hLS : ∀ x : K, L (evalState K x) = 0 := fun x ↦ by
    have hqx : q (evalState K x) = 0 :=
      S'.projection_apply_of_mem_right hcompl.symm (Submodule.subset_span ⟨x, rfl⟩)
    simp [L, hqx]
  let toDual : StrongDual ℝ (AffineFun K) ≃ₗ[ℝ] Module.Dual ℝ (AffineFun K) :=
    LinearEquiv.ofBijective (ContinuousLinearMap.coeLM ℝ) ⟨ContinuousLinearMap.coe_injective,
      fun l ↦ ⟨⟨l, l.continuous_of_finiteDimensional⟩, rfl⟩⟩
  let a : AffineFun K := (Module.evalEquiv ℝ (AffineFun K)).symm (L.comp toDual.symm.toLinearMap)
  have ha_apply : ∀ ψ : StrongDual ℝ (AffineFun K), ψ a = L ψ := fun ψ ↦ by
    change (Module.evalEquiv ℝ (AffineFun K) a) (toDual ψ) = L ψ
    rw [LinearEquiv.apply_symm_apply]; simp [toDual]
  have ha_zero : a = 0 := AffineFun.ext_apply fun x ↦ by
    rw [← evalState_apply K x a, ha_apply (evalState K x), hLS x, AffineFun.zero_apply]
  exact hg₀ (by change L φ₀ = 0; rw [← ha_apply φ₀, ha_zero, map_zero])

/-- Canonical linear lift of an affine map `f : K → V` to `StrongDual ℝ (AffineFun K) →ₗ[ℝ] V`. -/
@[expose] noncomputable def affineLift (K : StateSpace X) {V : Type*} [AddCommGroup V]
    [Module ℝ V] (f : K → V) (_hf : IsAffineOn K f) : StrongDual ℝ (AffineFun K) →ₗ[ℝ] V :=
  (Module.Basis.ofSpan (span_range_evalState_eq_top K).ge).constr ℝ fun i ↦
    f ((Module.Basis.ofSpan_subset (span_range_evalState_eq_top K).ge
      (Set.mem_range_self i)).choose)

/-- `StateSpace.affineLift K f hf` recovers `f` on evaluation states `StateSpace.evalState K x`. -/
theorem affineLift_evalState (K : StateSpace X) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : K → V) (hf : IsAffineOn K f) (x : K) : affineLift K f hf (evalState K x) = f x := by
  classical
  let b := Module.Basis.ofSpan (span_range_evalState_eq_top K).ge
  let pick := fun i ↦
    (Module.Basis.ofSpan_subset (span_range_evalState_eq_top K).ge (Set.mem_range_self i)).choose
  have hpick : ∀ i, evalState K (pick i) = b i := fun i ↦
    (Module.Basis.ofSpan_subset (span_range_evalState_eq_top K).ge
      (Set.mem_range_self i)).choose_spec
  let c := b.repr (evalState K x)
  have hsum_eval : (∑ i ∈ c.support, c i • evalState K (pick i)) = evalState K x := by
    conv_rhs => rw [← b.linearCombination_repr (evalState K x)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hpick i]
  have hsum_one : ∑ i ∈ c.support, c i = 1 := by
    simpa only [map_sum, sum_apply, smul_apply, evalState_apply, AffineFun.unitEffect_apply,
      smul_eq_mul, mul_one] using
      congrArg (fun φ : StrongDual ℝ (AffineFun K) ↦ φ (AffineFun.unitEffect K)) hsum_eval
  have hsum_x : c.support.affineCombination ℝ (fun i ↦ (pick i).1) c = x.1 := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum_one, ← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun ℓ ↦ ?_
    have ha := congrArg (fun φ : StrongDual ℝ (AffineFun K) ↦
      φ (AffineFun.ofContinuousLinearMap K ⟨ℓ, ℓ.continuous_of_finiteDimensional⟩)) hsum_eval
    simp only [sum_apply, smul_apply, evalState_apply, AffineFun.ofContinuousLinearMap_apply,
      ContinuousLinearMap.coe_mk', smul_eq_mul] at ha
    rw [map_sub, map_sum]; simp only [map_smul, smul_eq_mul]; linarith
  obtain ⟨F, hF⟩ := hf.exists_affineMap
  have hF_eval := congrArg F hsum_x
  rw [Finset.map_affineCombination _ _ _ hsum_one,
    Finset.affineCombination_eq_linear_combination _ _ _ hsum_one] at hF_eval
  have hfx : f x = ∑ i ∈ c.support, c i • f (pick i) := by
    rw [← hF x, ← hF_eval]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Function.comp_apply, hF]
  rw [hfx]; conv_lhs => rw [← hsum_eval, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hpick i]; dsimp [affineLift]; rw [Module.Basis.constr_basis]

/-- Uniqueness of `StateSpace.affineLift`: any linear map `StrongDual ℝ (AffineFun K) →ₗ[ℝ] V`
agreeing with `f` on `StateSpace.evalState K` equals `StateSpace.affineLift K f hf`. -/
theorem affineLift_unique (K : StateSpace X) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : K → V) (hf : IsAffineOn K f) {g : StrongDual ℝ (AffineFun K) →ₗ[ℝ] V}
    (hg : ∀ x : K, g (evalState K x) = f x) : g = affineLift K f hf :=
  LinearMap.ext_on (span_range_evalState_eq_top K) fun _ ⟨x, hx⟩ ↦
    hx ▸ (hg x).trans (affineLift_evalState K f hf x).symm

/-- Continuous linear lift of an affine map `f : K → V` into a normed real vector space `V`. -/
@[expose] noncomputable def affineLiftCLM (K : StateSpace X) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : K → V) (hf : IsAffineOn K f) : StrongDual ℝ (AffineFun K) →L[ℝ] V where
  toLinearMap := affineLift K f hf; cont := (affineLift K f hf).continuous_of_finiteDimensional

@[simp] lemma coe_affineLiftCLM (K : StateSpace X) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : K → V) (hf : IsAffineOn K f) :
    (affineLiftCLM K f hf : StrongDual ℝ (AffineFun K) →ₗ[ℝ] V) = affineLift K f hf := rfl

@[simp] lemma affineLiftCLM_evalState (K : StateSpace X) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : K → V) (hf : IsAffineOn K f) (x : K) :
    affineLiftCLM K f hf (evalState K x) = f x := affineLift_evalState K f hf x
end FiniteDimMaps
end EvalAndAffineOn

/-! ### Positive spanning basis (resolution of the identity) -/

section PositiveBasis
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [FiniteDimensional ℝ X] [T2Space X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]

/-- **Resolution of the identity**: for every compact convex state space `K` in a finite-dimensional
Hausdorff real TVS, `0 < finrank ℝ (AffineFun K)` and there exists a basis of `AffineFun K`
consisting of strictly positive effects summing to `AffineFun.unitEffect K`. -/
theorem exists_posEffect_basis_sum_eq_unitEffect (K : StateSpace X) :
    0 < Module.finrank ℝ (AffineFun K) ∧
      ∃ b : Module.Basis (Fin (Module.finrank ℝ (AffineFun K))) ℝ (AffineFun K),
        (∀ i x, 0 < b i x) ∧ (∀ i, b i ∈ AffineFun.posEffectCone K) ∧
          ∑ i, b i = AffineFun.unitEffect K := by
  classical
  let d : ℕ := Module.finrank ℝ (AffineFun K)
  have hd : 0 < d := AffineFun.finrank_pos K
  have hu_ind : LinearIndepOn ℝ id ({AffineFun.unitEffect K} : Set (AffineFun K)) := by
    rw [linearIndepOn_singleton_iff]; exact AffineFun.unitEffect_ne_zero K
  let b₀ := Module.Basis.extend hu_ind
  have _ : Finite (hu_ind.extend (Set.subset_univ _)) := b₀.linearIndependent.finite
  let _ : Fintype (hu_ind.extend (Set.subset_univ _)) := Fintype.ofFinite _
  let eq_fin : _ ≃ Fin d := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀).symm
  let j₀ : Fin d := eq_fin ⟨AffineFun.unitEffect K,
    hu_ind.subset_extend (Set.subset_univ _) (Set.mem_singleton (AffineFun.unitEffect K))⟩
  let z₀ : Fin d := ⟨0, hd⟩
  let e : Module.Basis (Fin d) ℝ (AffineFun K) := (b₀.reindex eq_fin).reindex (Equiv.swap j₀ z₀)
  have he0 : e z₀ = AffineFun.unitEffect K := by
    dsimp [e, j₀, b₀]; rw [Module.Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_right,
      Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.extend_apply_self]
  let t : ℝ := 1 / (2 * (d : ℝ))
  have ht_pos : 0 < t := by positivity
  let M : ℝ := 1 + ∑ i : Fin d, ‖e i‖
  have hM_pos : 0 < M := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ norm_nonneg (e i)]
  let r : ℝ := t / (2 * M)
  have hr_pos : 0 < r := by positivity
  let rest : Finset (Fin d) := Finset.univ.erase z₀
  have hrest_card : (rest.card : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_fin, Nat.cast_sub hd,
      Nat.cast_one]
  let bFun : Fin d → AffineFun K := fun i ↦
    if i = z₀ then (1 - ((d : ℝ) - 1) * t) • AffineFun.unitEffect K - r • ∑ j ∈ rest, e j
    else t • AffineFun.unitEffect K + r • e i
  have hbFun_z0 : bFun z₀ = (1 - ((d : ℝ) - 1) * t) • AffineFun.unitEffect K -
      r • ∑ j ∈ rest, e j := by dsimp only [bFun]; simp
  have hbFun_ne : ∀ {i : Fin d}, i ≠ z₀ → bFun i = t • AffineFun.unitEffect K + r • e i :=
    fun hi ↦ by dsimp only [bFun]; simp [hi]
  have hb_sum : ∑ i : Fin d, bFun i = AffineFun.unitEffect K := by
    rw [← Finset.add_sum_erase Finset.univ bFun (Finset.mem_univ z₀)]
    have hrest_sum : ∑ i ∈ rest, bFun i =
        ((d : ℝ) - 1) • (t • AffineFun.unitEffect K) + r • ∑ i ∈ rest, e i := by
      rw [Finset.sum_congr rfl fun i hi ↦ hbFun_ne (Finset.mem_erase.mp hi).1,
        Finset.sum_add_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hrest_card,
        ← Finset.smul_sum]
    rw [hbFun_z0, hrest_sum, smul_smul, sub_add_add_cancel, ← add_smul]; simp
  have hcoord_u : ∀ k : Fin d, e.coord k (AffineFun.unitEffect K) = if k = z₀ then 1 else 0 :=
    fun k ↦ by
      rw [← he0, Module.Basis.coord_apply, e.repr_self, Finsupp.single_apply]; simp only [eq_comm]
  have hcoord_bFun : ∀ i k : Fin d, e.coord k (bFun i) =
      if i = z₀ then (if k = z₀ then 1 - ((d : ℝ) - 1) * t else -r)
      else (if k = z₀ then t else if k = i then r else 0) := fun i k ↦ by
    by_cases hi : i = z₀
    · subst hi; rw [hbFun_z0]; simp only [↓reduceIte, map_sub, map_smul, map_sum, hcoord_u,
        Module.Basis.coord_apply, e.repr_self, Finsupp.single_apply, smul_eq_mul,
        Finset.sum_ite_eq' rest k (fun _ ↦ (1 : ℝ))]
      by_cases hk : k = z₀ <;> simp [rest, hk]
    · rw [hbFun_ne hi]; simp only [hi, ↓reduceIte, map_add, map_smul, hcoord_u,
        Module.Basis.coord_apply, e.repr_self, Finsupp.single_apply, smul_eq_mul]
      by_cases hk : k = z₀ <;> simp [hk, hi, eq_comm]
  have hb_ind : LinearIndependent ℝ bFun := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : ∀ k : Fin d, e.coord k (∑ i : Fin d, c i • bFun i) = 0 := fun k ↦ by rw [hc, map_zero]
    have hc_eq : ∀ k : Fin d, c k = c z₀ := fun k ↦ by
      by_cases hk : k = z₀
      · subst hk; rfl
      · have hrep := h0 k; rw [map_sum] at hrep; simp only [map_smul, smul_eq_mul] at hrep
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀),
          ← Finset.add_sum_erase rest _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)] at hrep
        have hother : ∑ i ∈ rest.erase k, c i * e.coord k (bFun i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [hcoord_bFun i k]; simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, hk,
              (Finset.mem_erase.mp hi).1.symm]
        rw [hother, add_zero, hcoord_bFun z₀ k, hcoord_bFun k k] at hrep
        have hk' : ¬k = z₀ := hk; simp only [↓reduceIte, hk'] at hrep
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : r * (c k - c z₀) = 0)).resolve_left
          hr_pos.ne')
    have hrep0 := h0 z₀; rw [map_sum] at hrep0; simp only [map_smul, smul_eq_mul] at hrep0
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀)] at hrep0
    have hrest0 : ∑ i ∈ rest, c i * e.coord z₀ (bFun i) = c z₀ * (((d : ℝ) - 1) * t) := by
      have hcongr : ∑ i ∈ rest, c i * e.coord z₀ (bFun i) = ∑ _i ∈ rest, c z₀ * t :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [hc_eq i, hcoord_bFun i z₀]; simp [(Finset.mem_erase.mp hi).1]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hrest_card]; ring
    rw [hrest0, hcoord_bFun z₀ z₀] at hrep0; simp only [↓reduceIte] at hrep0
    have hcz0 : c z₀ = 0 := by linarith
    exact fun i ↦ (hc_eq i).trans hcz0
  let b : Module.Basis (Fin d) ℝ (AffineFun K) :=
    basisOfLinearIndependentOfCardEqFinrank' bFun hb_ind (Fintype.card_fin d)
  have hrM : r * M = t / 2 := by dsimp [r]; field_simp
  have hsum_abs : ∀ x : K, |∑ j ∈ rest, e j x| < M := fun x ↦
    (Finset.abs_sum_le_sum_abs _ _).trans_lt <| (Finset.sum_le_sum fun j _ ↦
      AffineFun.norm_apply_le (e j) x).trans_lt <|
        (Finset.sum_le_univ_sum_of_nonneg fun j ↦ norm_nonneg _).trans_lt (lt_one_add _)
  have hb_pos : ∀ i x, 0 < b i x := fun i x ↦ by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']
    by_cases hi : i = z₀
    · subst hi; rw [hbFun_z0]; simp only [AffineFun.sub_apply, AffineFun.smul_apply,
        AffineFun.unitEffect_apply, mul_one, AffineFun.sum_apply]
      have hr_bound : r * (∑ j ∈ rest, e j x) ≤ t / 2 :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) hr_pos.le).trans
          ((mul_le_mul_of_nonneg_left (hsum_abs x).le hr_pos.le).trans_eq hrM)
      have hdt : ((d : ℝ) - 1) * t < 1 / 2 := by
        dsimp [t]; rw [mul_one_div, div_lt_div_iff₀ (by positivity) two_pos]; linarith
      have ht_le : t ≤ 1 / 2 := by
        dsimp [t]; have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        exact div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
      linarith
    · rw [hbFun_ne hi]; simp only [AffineFun.add_apply, AffineFun.smul_apply,
        AffineFun.unitEffect_apply, mul_one]
      have he_bound : |e i x| < M := (AffineFun.norm_apply_le (e i) x).trans_lt <|
        (Finset.single_le_sum (fun j _ ↦ norm_nonneg (e j)) (Finset.mem_univ i)).trans_lt
          (lt_one_add _)
      have h1 : r * |e i x| ≤ r * M := mul_le_mul_of_nonneg_left he_bound.le hr_pos.le
      have h3 : r * (-|e i x|) ≤ r * e i x :=
        mul_le_mul_of_nonneg_left (neg_abs_le (e i x)) hr_pos.le
      linarith
  exact ⟨hd, b, hb_pos, fun i ↦ AffineFun.mem_posEffectCone_iff.mpr fun x ↦ (hb_pos i x).le,
    by simpa [b] using hb_sum⟩
end PositiveBasis
/-! ### Canonical constructors and benchmark witnesses -/
section Constructors
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- Singleton state space `{x}` inside `X`. -/
@[expose] def singleton (x : X) : StateSpace X where
  carrier := {x}; nonempty' := Set.singleton_nonempty x
  isCompact' := isCompact_singleton; convex' := convex_singleton x

lemma singleton_def (x : X) : (singleton x : Set X) = {x} := rfl

@[simp, grind =] lemma mem_singleton_iff {x y : X} : y ∈ singleton x ↔ y = x := .rfl

/-- `AffineFun (singleton x)` is 1-dimensional over `ℝ`. -/
theorem finrank_affineFun_singleton (x : X) :
    Module.finrank ℝ (AffineFun (singleton x)) = 1 := by
  have hev : (AffineFun (singleton x)) ≃ₗ[ℝ] ℝ :=
    { toFun := fun a ↦ a ⟨x, mem_singleton_iff.mpr rfl⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ c • AffineFun.unitEffect (singleton x)
      left_inv := fun a ↦ AffineFun.ext_apply fun ⟨y, hy⟩ ↦ by obtain rfl : y = x := hy; simp
      right_inv := fun c ↦ by simp }
  rw [hev.finrank_eq, Module.finrank_self]

/-- Convex hull of a nonempty finite subset `s : Finset X` as a `StateSpace X`. -/
@[expose] def convexHullFinset [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (s : Finset X) (hs : s.Nonempty) : StateSpace X where
  carrier := convexHull ℝ (s : Set X); nonempty' := let ⟨x, hx⟩ := hs; ⟨x, subset_convexHull ℝ _ hx⟩
  isCompact' := s.finite_toSet.isCompact_convexHull ℝ; convex' := convex_convexHull ℝ (s : Set X)

lemma convexHullFinset_def [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (s : Finset X) (hs : s.Nonempty) :
    (convexHullFinset s hs : Set X) = convexHull ℝ (s : Set X) := rfl

@[simp, grind =] lemma mem_convexHullFinset_iff [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    {s : Finset X} {hs : s.Nonempty} {x : X} :
    x ∈ convexHullFinset s hs ↔ x ∈ convexHull ℝ (s : Set X) := .rfl

/-- Every generator in `s` belongs to `StateSpace.convexHullFinset s hs`. -/
theorem mem_convexHullFinset_of_mem [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    {s : Finset X} {hs : s.Nonempty} {x : X} (hx : x ∈ s) : x ∈ convexHullFinset s hs :=
  subset_convexHull ℝ (s : Set X) hx

/-- The standard `(n - 1)`-simplex `{x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}` (`n ≠ 0`). -/
@[expose] def stdSimplex (n : ℕ) [NeZero n] : StateSpace (Fin n → ℝ) where
  carrier := {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
  nonempty' := by
    classical
    refine ⟨Pi.single 0 1, fun i ↦ ?_, by simp⟩; rcases eq_or_ne i 0 with rfl | hi <;> simp [*]
  isCompact' := by
    have hsub : {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} ⊆
        Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 := fun x hx i _ ↦
      ⟨hx.1 i, hx.2 ▸ Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)⟩
    have hclosed : IsClosed {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
      rw [show {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} =
        (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i}) ∩ {x : Fin n → ℝ | ∑ i, x i = 1} by ext; simp]
      exact (isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub
  convex' := fun x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab ↦
    ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx1, hy1, mul_one, hab]⟩

lemma stdSimplex_def (n : ℕ) [NeZero n] :
    (stdSimplex n : Set (Fin n → ℝ)) = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := rfl

@[grind =] lemma mem_stdSimplex_iff {n : ℕ} [NeZero n] {x : Fin n → ℝ} :
    x ∈ stdSimplex n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := .rfl

/-- Standard basis vertex `Pi.single i 1` belongs to `StateSpace.stdSimplex n`. -/
theorem pi_single_mem_stdSimplex (n : ℕ) [NeZero n] (i : Fin n) :
    Pi.single i (1 : ℝ) ∈ stdSimplex n := by
  classical
  refine ⟨fun j ↦ ?_, by simp⟩; rcases eq_or_ne j i with rfl | hj <;> simp [*]

/-- The `i`-th coordinate affine functional `x ↦ x i` on `StateSpace.stdSimplex n`. -/
@[expose] def stdSimplexCoord (n : ℕ) [NeZero n] (i : Fin n) : AffineFun (stdSimplex n) :=
  AffineFun.ofAffineMap (stdSimplex n) (LinearMap.proj i).toAffineMap
    ((continuous_apply i).comp continuous_subtype_val)

@[simp, grind =] lemma stdSimplexCoord_apply {n : ℕ} [NeZero n] (i : Fin n)
    (x : stdSimplex n) : stdSimplexCoord n i x = x.1 i := rfl

/-- Each coordinate effect `stdSimplexCoord n i` belongs to `AffineFun.posEffectCone`. -/
theorem stdSimplexCoord_mem_posEffectCone (n : ℕ) [NeZero n] (i : Fin n) :
    stdSimplexCoord n i ∈ AffineFun.posEffectCone (stdSimplex n) := fun x ↦ x.2.1 i

/-- The coordinate effects on `StateSpace.stdSimplex n` form a resolution of `unitEffect`. -/
theorem sum_stdSimplexCoord_eq_unitEffect (n : ℕ) [NeZero n] :
    ∑ i : Fin n, stdSimplexCoord n i = AffineFun.unitEffect (stdSimplex n) :=
  AffineFun.ext_apply fun x ↦ by rw [AffineFun.sum_apply]; simpa [stdSimplexCoord_apply] using x.2.2

/-- `AffineFun (stdSimplex n)` has dimension `n` over `ℝ`. -/
theorem finrank_affineFun_stdSimplex (n : ℕ) [NeZero n] :
    Module.finrank ℝ (AffineFun (stdSimplex n)) = n := by
  have hb_ind : LinearIndependent ℝ (stdSimplexCoord n) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hi := congrArg (fun a : AffineFun (stdSimplex n) ↦
      a ⟨Pi.single i 1, pi_single_mem_stdSimplex n i⟩) hc
    rw [AffineFun.sum_apply] at hi
    classical
    simpa [Pi.single_apply] using hi
  have hb_span : ⊤ ≤ Submodule.span ℝ (Set.range (stdSimplexCoord n)) := fun a _ ↦ by
    have ha : a = ∑ i : Fin n, a ⟨Pi.single i 1, pi_single_mem_stdSimplex n i⟩ •
        stdSimplexCoord n i := by
      refine AffineFun.ext_apply fun x ↦ ?_
      rw [AffineFun.sum_apply]; obtain ⟨f, hf⟩ := a.exists_affine
      have hx_comb : Finset.univ.affineCombination ℝ (fun i : Fin n ↦ Pi.single i (1 : ℝ)) x.1 =
          x.1 := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ x.2.2]; ext j
        classical
        simp [Finset.sum_apply, Pi.single_apply]
      rw [← AffineFun.toContinuousMap_apply, hf x, ← hx_comb,
        Finset.map_affineCombination _ _ _ x.2.2,
        Finset.affineCombination_eq_linear_combination _ _ _ x.2.2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [AffineFun.smul_apply, stdSimplexCoord_apply, Function.comp_apply, smul_eq_mul]
      rw [← AffineFun.toContinuousMap_apply, hf ⟨Pi.single i 1, pi_single_mem_stdSimplex n i⟩,
        mul_comm]
    rw [ha]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hb_ind hb_span), Fintype.card_fin]

/-- Boundary sharpness witness: `stdSimplexCoord 2 0` lies in `posEffectCone (stdSimplex 2)`
but not in its interior, whereas `unitEffect` lies in the interior. -/
theorem stdSimplexCoord_two_notMem_interior :
    stdSimplexCoord 2 0 ∉
      interior (AffineFun.posEffectCone (stdSimplex 2) : Set (AffineFun (stdSimplex 2))) := by
  rw [AffineFun.mem_interior_posEffectCone_iff]; push Not
  exact ⟨⟨Pi.single 1 1, pi_single_mem_stdSimplex 2 1⟩, by simp⟩

/-- Negative benchmark on `StateSpace.IsAffineOn`: `x ↦ (x 0)^2` on `stdSimplex 2` is not
affine. -/
theorem not_isAffineOn_stdSimplex_two_sq :
    ¬ IsAffineOn (stdSimplex 2) (fun x : stdSimplex 2 ↦ (x.1 0) ^ 2) := fun h ↦ by
  have hmid := h ⟨Pi.single 0 1, pi_single_mem_stdSimplex 2 0⟩
    ⟨Pi.single 1 1, pi_single_mem_stdSimplex 2 1⟩ (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmid
  norm_num [Pi.single_apply] at hmid

/-- Negative benchmark on `StateSpace.stateDualSlice`: negating an evaluation state exits
`stateDualSlice (stdSimplex 2)`. -/
theorem neg_evalState_notMem_stateDualSlice_stdSimplex :
    -(evalState (stdSimplex 2) ⟨Pi.single 0 1, pi_single_mem_stdSimplex 2 0⟩) ∉
      stateDualSlice (stdSimplex 2) := fun h ↦ by
  have h1 := h.2; simp only [neg_apply, evalState_apply, AffineFun.unitEffect_apply] at h1
  norm_num at h1

/-- Negative benchmark on `StateSpace.stateDualSlice`: scaling an evaluation state by `2`
fails unit normalization in `stateDualSlice (stdSimplex 2)`. -/
theorem two_smul_evalState_notMem_stateDualSlice_stdSimplex :
    (2 : ℝ) • evalState (stdSimplex 2) ⟨Pi.single 0 1, pi_single_mem_stdSimplex 2 0⟩ ∉
      stateDualSlice (stdSimplex 2) := fun h ↦ by
  have h1 := h.2
  simp only [smul_apply, evalState_apply, AffineFun.unitEffect_apply, smul_eq_mul] at h1
  norm_num at h1

/-- Negative benchmark on convexity: `{Pi.single 0 1, Pi.single 1 1}` in `Fin 2 → ℝ` is compact
and nonempty but not convex. -/
theorem not_convex_two_vertices :
    ¬ Convex ℝ ({Pi.single (0 : Fin 2) (1 : ℝ), Pi.single 1 1} : Set (Fin 2 → ℝ)) := fun h ↦ by
  have hmid := h (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rcases hmid with h0 | h1
  · have := congrArg (fun f : Fin 2 → ℝ ↦ f 0) h0; norm_num [Pi.single_apply] at this
  · have := congrArg (fun f : Fin 2 → ℝ ↦ f 0) h1; norm_num [Pi.single_apply] at this
end Constructors
end StateSpace
end PaperLib.Optimization
