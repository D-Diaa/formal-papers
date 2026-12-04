/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import PaperLib.KnotTheory.Reidemeister.PLAmbientIsotopy
public import PaperLib.KnotTheory.Reidemeister.PolygonalLink

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Lipschitz
import PaperLib.Topology.PL.Algebra

/-!
# Oriented Boundary Maps and Link PL Isotopy Equivalence Relations

This module defines oriented boundary mapping (`MapsBoundaryOriented`) for simple polygons via
continuous strictly increasing periodic lifts `φ : ℝ → ℝ`, together with four piecewise-linear
isotopy relations on `KnotTheory.PolygonalLink ℝ P m`:
* `PLAmbientIsotopic` (ordered compactly supported jointly PL ambient isotopy),
* `PLAmbientIsotopicUnordered` (unordered jointly PL ambient isotopy up to component permutation),
* `SlicePLAmbientIsotopic` (ordered slicewise PL ambient isotopy),
* `SmallStepPLIsoEquiv` (ordered finite chains of small-step PL homeomorphisms).

It establishes that all four relations are equivalence relations on finite-dimensional real normed
affine spaces, and proves the bidirectional equivalence between `SlicePLAmbientIsotopic` and
`SmallStepPLIsoEquiv`.

## References

* G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Stud. Math. 5 (2003), Chapter 1.
* R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*, Springer GTM 57 (1977), Chapter I.
* J. F. P. Hudson, *Piecewise Linear Topology*, W. A. Benjamin (1969), Chapter 6.
-/

public section

open Set Function Filter Topology Metric Module TauCeti KnotTheory
open scoped NNReal unitInterval

namespace PaperLib.KnotTheory

section LinkIsotopyRelations

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {P : Type*} [MetricSpace P] [NormedAddTorsor V P]

/-- A map `f : P → P` maps the **oriented boundary** of simple polygon `p` onto that of `q` if
there exists a continuous strictly increasing lift `φ : ℝ → ℝ` with `φ(t + n_p) = φ(t) + n_q`
intertwining the boundary parametrizations. -/
def MapsBoundaryOriented (f : P → P) (p q : SimplePolygon ℝ P) : Prop :=
  ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧
    (∀ t : ℝ, φ (t + (p.numVertices : ℝ)) = φ t + (q.numVertices : ℝ)) ∧
    (∀ t : ℝ, f (p.toPolygon.boundaryParam t) = q.toPolygon.boundaryParam (φ t))

/-- Definitional characterization of `MapsBoundaryOriented`. -/
theorem mapsBoundaryOriented_iff (f : P → P) (p q : SimplePolygon ℝ P) :
    MapsBoundaryOriented f p q ↔
      ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧
        (∀ t : ℝ, φ (t + (p.numVertices : ℝ)) = φ t + (q.numVertices : ℝ)) ∧
        (∀ t : ℝ, f (p.toPolygon.boundaryParam t) = q.toPolygon.boundaryParam (φ t)) :=
  Iff.rfl

namespace MapsBoundaryOriented

/-- Reflexivity of `MapsBoundaryOriented` for `id`. -/
theorem refl (p : SimplePolygon ℝ P) : MapsBoundaryOriented id p p :=
  ⟨id, continuous_id, strictMono_id, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Transitivity of `MapsBoundaryOriented` under function composition. -/
theorem trans {f g : P → P} {p q r : SimplePolygon ℝ P}
    (hf : MapsBoundaryOriented f p q) (hg : MapsBoundaryOriented g q r) :
    MapsBoundaryOriented (g ∘ f) p r := by
  rcases hf with ⟨φ, hφc, hφm, hφper, hφeq⟩
  rcases hg with ⟨ψ, hψc, hψm, hψper, hψeq⟩
  refine ⟨ψ ∘ φ, hψc.comp hφc, hψm.comp hφm, fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [Function.comp_apply, hφper t, hψper]
  · simp only [Function.comp_apply, hφeq t, hψeq]

/-- Congruence of `MapsBoundaryOriented` on `p.toPolygon.boundary ℝ`. -/
theorem of_eqOn {f g : P → P} {p q : SimplePolygon ℝ P}
    (hfg : EqOn f g (p.toPolygon.boundary ℝ)) (h : MapsBoundaryOriented f p q) :
    MapsBoundaryOriented g p q := by
  rcases h with ⟨φ, hφc, hφm, hφper, hφeq⟩
  refine ⟨φ, hφc, hφm, hφper, fun t ↦ ?_⟩
  have := p.neZero
  have hmem : p.toPolygon.boundaryParam t ∈ p.toPolygon.boundary ℝ := by
    rw [← Polygon.range_boundaryParam]
    exact mem_range_self t
  exact (hfg hmem).symm.trans (hφeq t)

/-- Cyclic vertex rotation preserves oriented boundary parameterization under `id`. -/
theorem rotate_left (p : SimplePolygon ℝ P) : MapsBoundaryOriented id p.rotate p := by
  have := p.neZero
  refine ⟨fun t ↦ t + 1, continuous_id.add continuous_const, strictMono_id.add_const 1,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · change t + (p.numVertices : ℝ) + 1 = t + 1 + (p.numVertices : ℝ)
    ring
  · simp only [id_eq, SimplePolygon.rotate_toPolygon]
    exact Polygon.boundaryParam_rotate p.toPolygon t

/-- Inverse cyclic vertex rotation preserves oriented boundary parameterization under `id`. -/
theorem rotate_right (p : SimplePolygon ℝ P) : MapsBoundaryOriented id p p.rotate := by
  have := p.neZero
  refine ⟨fun t ↦ t - 1, continuous_id.sub continuous_const, strictMono_id.add_const (-1),
    fun t ↦ ?_, fun t ↦ ?_⟩
  · change t + (p.numVertices : ℝ) - 1 = t - 1 + (p.numVertices : ℝ)
    ring
  · simp only [id_eq, SimplePolygon.rotate_toPolygon]
    have h := Polygon.boundaryParam_rotate p.toPolygon (t - 1)
    simp only [sub_add_cancel] at h
    exact h.symm

private lemma periodic_lift_surjective {φ : ℝ → ℝ} (hφc : Continuous φ)
    {n₁ n₂ : ℕ} (hn₂ : 0 < n₂)
    (hper : ∀ t : ℝ, φ (t + (n₁ : ℝ)) = φ t + (n₂ : ℝ)) :
    Function.Surjective φ := by
  have hstep : ∀ k : ℕ, ∀ t : ℝ, φ (t + (k : ℝ) * (n₁ : ℝ)) = φ t + (k : ℝ) * (n₂ : ℝ) := by
    intro k t
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [show t + ((k : ℝ) + 1) * (n₁ : ℝ) = (t + (k : ℝ) * (n₁ : ℝ)) + (n₁ : ℝ) by ring,
        hper, ih]
      ring
  have hstep_neg : ∀ k : ℕ, ∀ t : ℝ, φ (t - (k : ℝ) * (n₁ : ℝ)) = φ t - (k : ℝ) * (n₂ : ℝ) := by
    intro k t
    have h := hstep k (t - (k : ℝ) * (n₁ : ℝ))
    rw [sub_add_cancel] at h
    linarith
  intro y
  have hn₂pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt ((y - φ 0) / (n₂ : ℝ))
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt ((φ 0 - y) / (n₂ : ℝ))
  have hup : y ≤ φ ((k₁ : ℝ) * (n₁ : ℝ)) := by
    have hk := (div_lt_iff₀ hn₂pos).mp hk₁
    have hs := hstep k₁ 0
    rw [zero_add] at hs
    linarith
  have hlo : φ (-(k₂ : ℝ) * (n₁ : ℝ)) ≤ y := by
    have hk := (div_lt_iff₀ hn₂pos).mp hk₂
    have hs := hstep_neg k₂ 0
    rw [zero_sub] at hs
    rw [neg_mul]
    linarith
  have hle_ab : -(k₂ : ℝ) * (n₁ : ℝ) ≤ (k₁ : ℝ) * (n₁ : ℝ) := by
    have hn₁nn : (0 : ℝ) ≤ (n₁ : ℝ) := Nat.cast_nonneg n₁
    have : -(k₂ : ℝ) ≤ (k₁ : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) k₁, Nat.cast_nonneg (α := ℝ) k₂]
    nlinarith
  rcases intermediate_value_Icc hle_ab hφc.continuousOn ⟨hlo, hup⟩ with ⟨t, _, ht⟩
  exact ⟨t, ht⟩

/-- Inversion of `MapsBoundaryOriented` for a homeomorphism `f : P ≃ₜ P`. -/
theorem symm {f : P ≃ₜ P} {p q : SimplePolygon ℝ P}
    (h : MapsBoundaryOriented f p q) : MapsBoundaryOriented f.symm q p := by
  rcases h with ⟨φ, hφc, hφm, hφper, hφeq⟩
  have hq_pos : 0 < q.numVertices := Nat.pos_of_ne_zero q.neZero.out
  have hsurj : Function.Surjective φ := periodic_lift_surjective hφc hq_pos hφper
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective φ hφm hsurj
  have he_apply : ∀ t, e t = φ t := fun _ ↦ rfl
  have hψc : Continuous (e.symm : ℝ → ℝ) := e.toHomeomorph.symm.continuous
  have hψm : StrictMono (e.symm : ℝ → ℝ) := e.symm.strictMono
  refine ⟨e.symm, hψc, hψm, fun s ↦ ?_, fun s ↦ ?_⟩
  · apply hφm.injective
    have hs1 : φ (e.symm (s + (q.numVertices : ℝ))) = s + (q.numVertices : ℝ) :=
      e.apply_symm_apply _
    have hs2 : φ (e.symm s + (p.numVertices : ℝ)) = s + (q.numVertices : ℝ) := by
      rw [hφper, ← he_apply, e.apply_symm_apply]
    exact hs1.trans hs2.symm
  · have hs : q.toPolygon.boundaryParam s = f (p.toPolygon.boundaryParam (e.symm s)) := by
      rw [hφeq (e.symm s), ← he_apply, e.apply_symm_apply]
    rw [hs, Homeomorph.symm_apply_apply]

/-- Oriented boundary mapping implies geometric boundary image equality `f '' ∂p = ∂q`. -/
theorem image_boundary {f : P → P} {p q : SimplePolygon ℝ P}
    (h : MapsBoundaryOriented f p q) :
    f '' (p.toPolygon.boundary ℝ) = q.toPolygon.boundary ℝ := by
  rcases h with ⟨φ, hφc, _, hφper, hφeq⟩
  have hq_pos : 0 < q.numVertices := Nat.pos_of_ne_zero q.neZero.out
  have hsurj : Function.Surjective φ := periodic_lift_surjective hφc hq_pos hφper
  have := p.neZero
  have := q.neZero
  rw [← Polygon.range_boundaryParam p.toPolygon,
    ← Polygon.range_boundaryParam q.toPolygon]
  ext y
  simp only [mem_image, mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨φ t, (hφeq t).symm⟩
  · rintro ⟨s, rfl⟩
    rcases hsurj s with ⟨t, rfl⟩
    exact ⟨t, hφeq t⟩

end MapsBoundaryOriented

private noncomputable def translatePLAmbientIsotopy (v₀ : V) (Φ : PLAmbientIsotopy V) :
    PLAmbientIsotopy V where
  toAmbientIsotopy :=
    { toContinuousMap :=
        { toFun := fun p ↦ Φ.toAmbientIsotopy.toContinuousMap (p.1, p.2 - v₀) + v₀
          continuous_toFun :=
            (Φ.toAmbientIsotopy.toContinuousMap.continuous.comp
              (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add continuous_const }
      isHomeomorph_total' := by
        let H : (I × V) ≃ₜ (I × V) :=
          { toFun := fun p ↦ (p.1, Φ.toAmbientIsotopy.toContinuousMap (p.1, p.2 - v₀) + v₀)
            invFun := fun p ↦
              (p.1, Φ.toAmbientIsotopy.symm.toContinuousMap (p.1, p.2 - v₀) + v₀)
            left_inv := fun ⟨t, x⟩ ↦ by
              ext
              · rfl
              · dsimp only
                rw [add_sub_cancel_right, Φ.toAmbientIsotopy.symm_apply_apply_slice, sub_add_cancel]
            right_inv := fun ⟨t, y⟩ ↦ by
              ext
              · rfl
              · dsimp only
                rw [add_sub_cancel_right, Φ.toAmbientIsotopy.apply_symm_apply_slice, sub_add_cancel]
            continuous_toFun := continuous_fst.prodMk
              ((Φ.toAmbientIsotopy.toContinuousMap.continuous.comp
                (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add
                continuous_const)
            continuous_invFun := continuous_fst.prodMk
              ((Φ.toAmbientIsotopy.symm.toContinuousMap.continuous.comp
                (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add
                continuous_const) }
        exact Homeomorph.isHomeomorph H
      map_zero_left' x := by simp [Φ.toAmbientIsotopy.map_zero_left] }
  isPLOn_toFun := by
    let T₁ : (ℝ × V) →ᴬ[ℝ] (ℝ × V) :=
      (ContinuousLinearMap.id ℝ (ℝ × V)).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (ℝ × V) (0, -v₀)
    let T₂ : V →ᴬ[ℝ] V :=
      (ContinuousLinearMap.id ℝ V).toContinuousAffineMap + ContinuousAffineMap.const ℝ V v₀
    have hT₁ : IsPLOn T₁ (Icc (0 : ℝ) 1 ×ˢ univ) :=
      (isPiecewiseAffineOn_continuousAffineMap T₁ _).isPLOn
    have hsub₁ : (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) ⊆ T₁ ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ) := by
      rintro ⟨t, x⟩ ⟨ht, _⟩
      exact ⟨by simpa [T₁] using ht, trivial⟩
    have h1 : IsPLOn
        (fun p : ℝ × V ↦ Φ.toAmbientIsotopy.toContinuousMap
          (Set.projIcc 0 1 zero_le_one (T₁ p).1, (T₁ p).2))
        (Icc (0 : ℝ) 1 ×ˢ univ) :=
      Φ.isPLOn_toFun.comp hT₁ hsub₁
    have h2 : IsPLOn T₂ univ := (isPiecewiseAffineOn_continuousAffineMap T₂ univ).isPLOn
    refine (h2.comp h1 (subset_univ _)).congr ?_
    rintro ⟨t, x⟩ _
    simp [T₁, T₂, sub_eq_add_neg]
  hasCompactSupport := by
    rcases Φ.hasCompactSupport with ⟨K, hK, hout⟩
    refine ⟨(fun w ↦ w + v₀) '' K, hK.image (continuous_id.add continuous_const), fun t x hx ↦ ?_⟩
    have hxK : x - v₀ ∉ K := fun hm ↦ hx ⟨x - v₀, hm, sub_add_cancel x v₀⟩
    simp [hout t (x - v₀) hxK]

private lemma translatePLAmbientIsotopy_final (v₀ : V) (Φ : PLAmbientIsotopy V) (x : V) :
    (translatePLAmbientIsotopy v₀ Φ).toAmbientIsotopy.final x =
      Φ.toAmbientIsotopy.final (x - v₀) + v₀ := by
  rw [TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.final_apply]
  rfl

private noncomputable def translateSlicePLAmbientIsotopy (v₀ : V)
    (Φ : SlicePLAmbientIsotopy V) : SlicePLAmbientIsotopy V :=
  let iso : TauCeti.AmbientIsotopy V :=
    { toContinuousMap :=
        { toFun := fun p ↦ Φ.toAmbientIsotopy.toContinuousMap (p.1, p.2 - v₀) + v₀
          continuous_toFun :=
            (Φ.toAmbientIsotopy.toContinuousMap.continuous.comp
              (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add continuous_const }
      isHomeomorph_total' := by
        let H : (I × V) ≃ₜ (I × V) :=
          { toFun := fun p ↦ (p.1, Φ.toAmbientIsotopy.toContinuousMap (p.1, p.2 - v₀) + v₀)
            invFun := fun p ↦
              (p.1, Φ.toAmbientIsotopy.symm.toContinuousMap (p.1, p.2 - v₀) + v₀)
            left_inv := fun ⟨t, x⟩ ↦ by
              ext
              · rfl
              · dsimp only
                rw [add_sub_cancel_right, Φ.toAmbientIsotopy.symm_apply_apply_slice, sub_add_cancel]
            right_inv := fun ⟨t, y⟩ ↦ by
              ext
              · rfl
              · dsimp only
                rw [add_sub_cancel_right, Φ.toAmbientIsotopy.apply_symm_apply_slice, sub_add_cancel]
            continuous_toFun := continuous_fst.prodMk
              ((Φ.toAmbientIsotopy.toContinuousMap.continuous.comp
                (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add
                continuous_const)
            continuous_invFun := continuous_fst.prodMk
              ((Φ.toAmbientIsotopy.symm.toContinuousMap.continuous.comp
                (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add
                continuous_const) }
        exact Homeomorph.isHomeomorph H
      map_zero_left' x := by simp [Φ.toAmbientIsotopy.map_zero_left] }
  { toAmbientIsotopy := iso
    isPLOn_slice := fun t ↦ by
      let T₁ : V →ᴬ[ℝ] V :=
        (ContinuousLinearMap.id ℝ V).toContinuousAffineMap + ContinuousAffineMap.const ℝ V (-v₀)
      let T₂ : V →ᴬ[ℝ] V :=
        (ContinuousLinearMap.id ℝ V).toContinuousAffineMap + ContinuousAffineMap.const ℝ V v₀
      have hT₁ : IsPLOn T₁ univ := (isPiecewiseAffineOn_continuousAffineMap T₁ univ).isPLOn
      have h1 : IsPLOn (fun x : V ↦ Φ.toAmbientIsotopy.homeomorph t (T₁ x)) univ :=
        (Φ.isPLOn_slice t).comp hT₁ (subset_univ _)
      have h2 : IsPLOn T₂ univ := (isPiecewiseAffineOn_continuousAffineMap T₂ univ).isPLOn
      refine (h2.comp h1 (subset_univ _)).congr fun x _ ↦ ?_
      rw [TauCeti.AmbientIsotopy.homeomorph_apply]
      change Φ.toAmbientIsotopy.toContinuousMap (t, x - v₀) + v₀ = _
      simp [T₁, T₂, TauCeti.AmbientIsotopy.homeomorph_apply, sub_eq_add_neg]
    hasCompactSupport := by
      rcases Φ.hasCompactSupport with ⟨K, hK, hout⟩
      refine ⟨(fun w ↦ w + v₀) '' K, hK.image (continuous_id.add continuous_const), fun t x hx ↦ ?_⟩
      have hxK : x - v₀ ∉ K := fun hm ↦ hx ⟨x - v₀, hm, sub_add_cancel x v₀⟩
      change Φ.toAmbientIsotopy.toContinuousMap (t, x - v₀) + v₀ = x
      simp [hout t (x - v₀) hxK]
    incrementalLip := fun t₀ ε hε ↦ by
      rcases Φ.incrementalLip t₀ ε hε with ⟨δ, hδpos, hδ⟩
      refine ⟨δ, hδpos, fun t ht ↦ LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
      have hL := hδ t ht
      have hhom : ∀ (s : I) (x : V),
          iso.homeomorph s x = Φ.toAmbientIsotopy.homeomorph s (x - v₀) + v₀ := fun s x ↦ by
        rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.homeomorph_apply]
        rfl
      have hsymm0 : ∀ y : V,
          (iso.homeomorph t₀).symm y = (Φ.toAmbientIsotopy.homeomorph t₀).symm (y - v₀) + v₀ :=
        fun y ↦ by
          apply (iso.homeomorph t₀).injective
          rw [Homeomorph.apply_symm_apply, hhom, add_sub_cancel_right, Homeomorph.apply_symm_apply,
            sub_add_cancel]
      have hcomp : ∀ y : V,
          iso.homeomorph t ((iso.homeomorph t₀).symm y) - y =
            Φ.toAmbientIsotopy.homeomorph t ((Φ.toAmbientIsotopy.homeomorph t₀).symm (y - v₀)) -
              (y - v₀) := fun y ↦ by
        rw [hhom, hsymm0, add_sub_cancel_right]
        abel
      rw [dist_eq_norm, dist_eq_norm, hcomp y₁, hcomp y₂]
      simpa [dist_eq_norm, show (y₁ - v₀) - (y₂ - v₀) = y₁ - y₂ by abel] using
        hL.dist_le_mul (y₁ - v₀) (y₂ - v₀) }

private lemma translateSlicePLAmbientIsotopy_final (v₀ : V)
    (Φ : SlicePLAmbientIsotopy V) (x : V) :
    (translateSlicePLAmbientIsotopy v₀ Φ).toAmbientIsotopy.final x =
      Φ.toAmbientIsotopy.final (x - v₀) + v₀ := by
  rw [TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.final_apply]
  rfl

/-- Ordered **PL ambient isotopy** on `m`-component polygonal links in `P`. -/
def PLAmbientIsotopic {m : ℕ} (K J : PolygonalLink ℝ P m) : Prop :=
  ∃ (o : P) (Φ : PLAmbientIsotopy V), ∀ i : Fin m,
    MapsBoundaryOriented (fun x : P ↦ Φ.toAmbientIsotopy.final (x -ᵥ o) +ᵥ o)
      (K.component i) (J.component i)

/-- Definitional characterization of `PLAmbientIsotopic`. -/
theorem plAmbientIsotopic_iff {m : ℕ} (K J : PolygonalLink ℝ P m) :
    PLAmbientIsotopic K J ↔
      ∃ (o : P) (Φ : PLAmbientIsotopy V), ∀ i : Fin m,
        MapsBoundaryOriented (fun x : P ↦ Φ.toAmbientIsotopy.final (x -ᵥ o) +ᵥ o)
          (K.component i) (J.component i) :=
  Iff.rfl

/-- Unordered **PL ambient isotopy** (up to component permutation) on `m`-component polygonal
links in `P`. -/
def PLAmbientIsotopicUnordered {m : ℕ} (K J : PolygonalLink ℝ P m) : Prop :=
  ∃ (τ : Equiv.Perm (Fin m)) (o : P) (Φ : PLAmbientIsotopy V), ∀ i : Fin m,
    MapsBoundaryOriented (fun x : P ↦ Φ.toAmbientIsotopy.final (x -ᵥ o) +ᵥ o)
      (K.component i) (J.component (τ i))

/-- Definitional characterization of `PLAmbientIsotopicUnordered`. -/
theorem plAmbientIsotopicUnordered_iff {m : ℕ} (K J : PolygonalLink ℝ P m) :
    PLAmbientIsotopicUnordered K J ↔
      ∃ (τ : Equiv.Perm (Fin m)) (o : P) (Φ : PLAmbientIsotopy V), ∀ i : Fin m,
        MapsBoundaryOriented (fun x : P ↦ Φ.toAmbientIsotopy.final (x -ᵥ o) +ᵥ o)
          (K.component i) (J.component (τ i)) :=
  Iff.rfl

/-- Ordered **slicewise PL ambient isotopy** on `m`-component polygonal links in `P`. -/
def SlicePLAmbientIsotopic {m : ℕ} (K J : PolygonalLink ℝ P m) : Prop :=
  ∃ (o : P) (Φ : SlicePLAmbientIsotopy V), ∀ i : Fin m,
    MapsBoundaryOriented (fun x : P ↦ Φ.toAmbientIsotopy.final (x -ᵥ o) +ᵥ o)
      (K.component i) (J.component i)

/-- Definitional characterization of `SlicePLAmbientIsotopic`. -/
theorem slicePLAmbientIsotopic_iff {m : ℕ} (K J : PolygonalLink ℝ P m) :
    SlicePLAmbientIsotopic K J ↔
      ∃ (o : P) (Φ : SlicePLAmbientIsotopy V), ∀ i : Fin m,
        MapsBoundaryOriented (fun x : P ↦ Φ.toAmbientIsotopy.final (x -ᵥ o) +ᵥ o)
          (K.component i) (J.component i) :=
  Iff.rfl

/-- Ordered **small-step PL equivalence** on `m`-component polygonal links in `P`. -/
def SmallStepPLIsoEquiv {m : ℕ} (K J : PolygonalLink ℝ P m) : Prop :=
  ∃ (o : P) (gs : List (SmallStepPLHomeo V)), ∀ i : Fin m,
    MapsBoundaryOriented
      (fun x : P ↦
        (gs.foldl (fun acc (g : SmallStepPLHomeo V) ↦ g.toFun ∘ acc) id) (x -ᵥ o) +ᵥ o)
      (K.component i) (J.component i)

/-- Definitional characterization of `SmallStepPLIsoEquiv`. -/
theorem smallStepPLIsoEquiv_iff {m : ℕ} (K J : PolygonalLink ℝ P m) :
    SmallStepPLIsoEquiv K J ↔
      ∃ (o : P) (gs : List (SmallStepPLHomeo V)), ∀ i : Fin m,
        MapsBoundaryOriented
          (fun x : P ↦
            (gs.foldl (fun acc (g : SmallStepPLHomeo V) ↦ g.toFun ∘ acc) id) (x -ᵥ o) +ᵥ o)
          (K.component i) (J.component i) :=
  Iff.rfl

private lemma mapsBoundaryOriented_vadd_symm (o : P) (Φ : TauCeti.AmbientIsotopy V)
    (Φ' : TauCeti.AmbientIsotopy V)
    (hinv : ∀ y : V, Φ'.final y = Φ.finalHomeomorph.symm y)
    {p q : SimplePolygon ℝ P}
    (h : MapsBoundaryOriented (fun x : P ↦ Φ.final (x -ᵥ o) +ᵥ o) p q) :
    MapsBoundaryOriented (fun y : P ↦ Φ'.final (y -ᵥ o) +ᵥ o) q p := by
  let H : P ≃ₜ P :=
    (IsometryEquiv.vaddConst o).symm.toHomeomorph.trans
      (Φ.finalHomeomorph.trans (IsometryEquiv.vaddConst o).toHomeomorph)
  have hH : (H : P → P) = fun x : P ↦ Φ.final (x -ᵥ o) +ᵥ o := by
    ext x; simp [H, TauCeti.AmbientIsotopy.finalHomeomorph_apply]
  have hHsymm : (H.symm : P → P) = fun y : P ↦ Φ'.final (y -ᵥ o) +ᵥ o := by
    ext y
    rw [H.symm_apply_eq, hH]; dsimp only
    rw [vadd_vsub, hinv, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      Homeomorph.apply_symm_apply, vsub_vadd]
  have h' : MapsBoundaryOriented H p q := by rw [hH]; exact h
  rw [← hHsymm]
  exact h'.symm

/-- `PLAmbientIsotopic` is an equivalence relation on `PolygonalLink ℝ P m` for finite-dimensional
`V`. -/
theorem PLAmbientIsotopic.equivalence [FiniteDimensional ℝ V] (m : ℕ) :
    Equivalence (PLAmbientIsotopic (V := V) (P := P) (m := m)) where
  refl K := ⟨Classical.arbitrary P, PLAmbientIsotopy.refl V, fun i ↦ by
    have heq :
        (fun x : P ↦ (PLAmbientIsotopy.refl V).toAmbientIsotopy.final
          (x -ᵥ Classical.arbitrary P) +ᵥ Classical.arbitrary P) = id := by
      ext x; simp
    rw [heq]
    exact MapsBoundaryOriented.refl (K.component i)⟩
  symm {K J} h := by
    rcases h with ⟨o, Φ, hΦ⟩
    refine ⟨o, Φ.symm, fun i ↦ mapsBoundaryOriented_vadd_symm o Φ.toAmbientIsotopy
      Φ.symm.toAmbientIsotopy
      (fun y ↦ PLAmbientIsotopy.symm_toAmbientIsotopy_final Φ y) (hΦ i)⟩
  trans {K L J} h₁ h₂ := by
    rcases h₁ with ⟨o₁, Φ₁, hΦ₁⟩
    rcases h₂ with ⟨o₂, Φ₂, hΦ₂⟩
    let Φ₂' := translatePLAmbientIsotopy (o₂ -ᵥ o₁) Φ₂
    refine ⟨o₁, Φ₁.trans Φ₂', fun i ↦ ?_⟩
    have hcomp :
        (fun x : P ↦ (Φ₁.trans Φ₂').toAmbientIsotopy.final (x -ᵥ o₁) +ᵥ o₁) =
        (fun y : P ↦ Φ₂.toAmbientIsotopy.final (y -ᵥ o₂) +ᵥ o₂) ∘
          (fun x : P ↦ Φ₁.toAmbientIsotopy.final (x -ᵥ o₁) +ᵥ o₁) := by
      ext x
      simp only [Function.comp_apply, PLAmbientIsotopy.trans_final_apply,
        translatePLAmbientIsotopy_final, Φ₂']
      have hv : ∀ v : V, (v +ᵥ o₁) -ᵥ o₂ = v - (o₂ -ᵥ o₁) := fun v ↦ by
        rw [vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev o₂ o₁, ← sub_eq_add_neg]
      rw [hv, add_vadd, vsub_vadd]
    rw [hcomp]
    exact (hΦ₁ i).trans (hΦ₂ i)

/-- `PLAmbientIsotopicUnordered` is an equivalence relation on `PolygonalLink ℝ P m`. -/
theorem PLAmbientIsotopicUnordered.equivalence [FiniteDimensional ℝ V] (m : ℕ) :
    Equivalence (PLAmbientIsotopicUnordered (V := V) (P := P) (m := m)) where
  refl K := ⟨Equiv.refl (Fin m), Classical.arbitrary P, PLAmbientIsotopy.refl V, fun i ↦ by
    have heq :
        (fun x : P ↦ (PLAmbientIsotopy.refl V).toAmbientIsotopy.final
          (x -ᵥ Classical.arbitrary P) +ᵥ Classical.arbitrary P) = id := by
      ext x; simp
    rw [heq]
    exact MapsBoundaryOriented.refl (K.component i)⟩
  symm {K J} h := by
    rcases h with ⟨τ, o, Φ, hΦ⟩
    refine ⟨τ.symm, o, Φ.symm, fun j ↦ mapsBoundaryOriented_vadd_symm o Φ.toAmbientIsotopy
      Φ.symm.toAmbientIsotopy
      (fun y ↦ PLAmbientIsotopy.symm_toAmbientIsotopy_final Φ y)
      (by simpa [Equiv.apply_symm_apply] using hΦ (τ.symm j))⟩
  trans {K L J} h₁ h₂ := by
    rcases h₁ with ⟨τ₁, o₁, Φ₁, hΦ₁⟩
    rcases h₂ with ⟨τ₂, o₂, Φ₂, hΦ₂⟩
    let Φ₂' := translatePLAmbientIsotopy (o₂ -ᵥ o₁) Φ₂
    refine ⟨τ₁.trans τ₂, o₁, Φ₁.trans Φ₂', fun i ↦ ?_⟩
    have hcomp :
        (fun x : P ↦ (Φ₁.trans Φ₂').toAmbientIsotopy.final (x -ᵥ o₁) +ᵥ o₁) =
        (fun y : P ↦ Φ₂.toAmbientIsotopy.final (y -ᵥ o₂) +ᵥ o₂) ∘
          (fun x : P ↦ Φ₁.toAmbientIsotopy.final (x -ᵥ o₁) +ᵥ o₁) := by
      ext x
      simp only [Function.comp_apply, PLAmbientIsotopy.trans_final_apply,
        translatePLAmbientIsotopy_final, Φ₂']
      have hv : ∀ v : V, (v +ᵥ o₁) -ᵥ o₂ = v - (o₂ -ᵥ o₁) := fun v ↦ by
        rw [vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev o₂ o₁, ← sub_eq_add_neg]
      rw [hv, add_vadd, vsub_vadd]
    rw [hcomp]
    exact (hΦ₁ i).trans (hΦ₂ (τ₁ i))

/-- `SlicePLAmbientIsotopic` is an equivalence relation on `PolygonalLink ℝ P m`. -/
theorem SlicePLAmbientIsotopic.equivalence [FiniteDimensional ℝ V] (m : ℕ) :
    Equivalence (SlicePLAmbientIsotopic (V := V) (P := P) (m := m)) where
  refl K := ⟨Classical.arbitrary P, SlicePLAmbientIsotopy.refl V, fun i ↦ by
    have heq :
        (fun x : P ↦ (SlicePLAmbientIsotopy.refl V).toAmbientIsotopy.final
          (x -ᵥ Classical.arbitrary P) +ᵥ Classical.arbitrary P) = id := by
      ext x
      rw [SlicePLAmbientIsotopy.refl_final_apply, vsub_vadd]
      rfl
    rw [heq]
    exact MapsBoundaryOriented.refl (K.component i)⟩
  symm {K J} h := by
    rcases h with ⟨o, Φ, hΦ⟩
    refine ⟨o, Φ.symm, fun i ↦ mapsBoundaryOriented_vadd_symm o Φ.toAmbientIsotopy
      Φ.symm.toAmbientIsotopy
      (fun y ↦ SlicePLAmbientIsotopy.symm_final_apply Φ y) (hΦ i)⟩
  trans {K L J} h₁ h₂ := by
    rcases h₁ with ⟨o₁, Φ₁, hΦ₁⟩
    rcases h₂ with ⟨o₂, Φ₂, hΦ₂⟩
    let Φ₂' := translateSlicePLAmbientIsotopy (o₂ -ᵥ o₁) Φ₂
    refine ⟨o₁, Φ₁.trans Φ₂', fun i ↦ ?_⟩
    have hcomp :
        (fun x : P ↦ (Φ₁.trans Φ₂').toAmbientIsotopy.final (x -ᵥ o₁) +ᵥ o₁) =
        (fun y : P ↦ Φ₂.toAmbientIsotopy.final (y -ᵥ o₂) +ᵥ o₂) ∘
          (fun x : P ↦ Φ₁.toAmbientIsotopy.final (x -ᵥ o₁) +ᵥ o₁) := by
      ext x
      simp only [Function.comp_apply, SlicePLAmbientIsotopy.trans_final_apply,
        translateSlicePLAmbientIsotopy_final, Φ₂']
      have hv : ∀ v : V, (v +ᵥ o₁) -ᵥ o₂ = v - (o₂ -ᵥ o₁) := fun v ↦ by
        rw [vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev o₂ o₁, ← sub_eq_add_neg]
      rw [hv, add_vadd, vsub_vadd]
    rw [hcomp]
    exact (hΦ₁ i).trans (hΦ₂ i)

/-- Every `SmallStepPLHomeo` is the final homeomorphism of its straight-line
`SlicePLAmbientIsotopy`. -/
noncomputable def SmallStepPLHomeo.toSlicePLAmbientIsotopy [FiniteDimensional ℝ V]
    (h : SmallStepPLHomeo V) : SlicePLAmbientIsotopy V :=
  let iso : TauCeti.AmbientIsotopy V :=
    { toContinuousMap :=
        { toFun := fun p ↦ (1 - (p.1 : ℝ)) • p.2 + (p.1 : ℝ) • h p.2
          continuous_toFun :=
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              continuous_snd).add
              ((continuous_subtype_val.comp continuous_fst).smul
                (h.lipschitzWith.continuous.comp continuous_snd)) }
      isHomeomorph_total' := by
        let Hfun : I × V → I × V := fun p ↦ (p.1, (1 - (p.1 : ℝ)) • p.2 + (p.1 : ℝ) • h p.2)
        have hcont : Continuous Hfun :=
          continuous_fst.prodMk
            (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              continuous_snd).add
              ((continuous_subtype_val.comp continuous_fst).smul
                (h.lipschitzWith.continuous.comp continuous_snd)))
        have hc : (0 : ℝ) < 1 - (h.lipBound : ℝ) := sub_pos.mpr h.lipBound_lt_one
        let invLip : ℝ≥0 := ⟨(1 - (h.lipBound : ℝ))⁻¹, inv_nonneg.mpr hc.le⟩
        have hslice_hom : ∀ t : I, ∃ gt : V ≃ₜ V,
            (∀ x, gt x = (1 - (t : ℝ)) • x + (t : ℝ) • h x) ∧
            LipschitzWith invLip gt.symm := by
          intro t
          let ft : V → V := fun x ↦ (1 - (t : ℝ)) • x + (t : ℝ) • h x
          have hsubLip : LipschitzWith h.lipBound (fun x ↦ ft x - x) := by
            refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
            have heq : (ft x₁ - x₁) - (ft x₂ - x₂) =
                (t : ℝ) • ((h x₁ - x₁) - (h x₂ - x₂)) := by
              dsimp [ft]; rw [smul_sub]; module
            rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg t.2.1]
            calc (t : ℝ) * ‖(h x₁ - x₁) - (h x₂ - x₂)‖
                ≤ 1 * ((h.lipBound : ℝ) * dist x₁ x₂) := by
                  gcongr
                  · exact t.2.2
                  · simpa [dist_eq_norm] using h.lipschitzWith_sub.dist_le_mul x₁ x₂
              _ = (h.lipBound : ℝ) * dist x₁ x₂ := one_mul _
          let s : SmallStepPLHomeo V :=
            { toFun := ft
              isPLOn_toFun := by
                have hsmul1 : IsPLOn (fun x : V ↦ (1 - (t : ℝ)) • x) univ :=
                  ((1 - (t : ℝ)) • ContinuousLinearMap.id ℝ V).isPLOn _
                have hsmul2 : IsPLOn (fun x : V ↦ (t : ℝ) • h x) univ := by
                  have hlin : IsPLOn (fun y : V ↦ (t : ℝ) • y) univ :=
                    ((t : ℝ) • ContinuousLinearMap.id ℝ V).isPLOn _
                  exact hlin.comp h.isPLOn_toFun (subset_univ _)
                exact hsmul1.add hsmul2
              hasCompactSupport := by
                rcases h.hasCompactSupport with ⟨K, hK, hout⟩
                refine ⟨K, hK, fun x hx ↦ ?_⟩
                dsimp [ft]; rw [hout x hx, ← add_smul, sub_add_cancel, one_smul]
              lipBound := h.lipBound
              lipBound_lt_one := h.lipBound_lt_one
              lipschitzWith_sub := hsubLip }
          refine ⟨s.toHomeomorph, fun x ↦ by rw [s.toHomeomorph_apply], ?_⟩
          refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
          rw [dist_eq_norm]
          have hinvLip : (invLip : ℝ) = (1 - (h.lipBound : ℝ))⁻¹ := rfl
          rw [hinvLip]
          set x₁ := s.toHomeomorph.symm y₁
          set x₂ := s.toHomeomorph.symm y₂
          have hbd := s.one_sub_lipBound_mul_le x₁ x₂
          rw [← s.toHomeomorph_apply x₁, ← s.toHomeomorph_apply x₂,
            Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at hbd
          rw [← le_div_iff₀' hc, div_eq_mul_inv, mul_comm] at hbd
          simpa [dist_eq_norm] using hbd
        choose gt hgt hgt_lip using hslice_hom
        have hinv_cont : Continuous (fun p : I × V ↦ (p.1, (gt p.1).symm p.2)) := by
          refine continuous_fst.prodMk (continuous_iff_continuousAt.mpr fun ⟨t₀, y₀⟩ ↦ ?_)
          rw [Metric.continuousAt_iff]
          intro ε hε
          let L : ℝ := (1 - (h.lipBound : ℝ))⁻¹
          have hLpos : 0 < L := inv_pos.mpr hc
          have hinvLip : (invLip : ℝ) = L := rfl
          rcases h.hasCompactSupport with ⟨K, hK, hout⟩
          rcases hK.isBounded.subset_closedBall (0 : V) with ⟨R₀, hR₀⟩
          let R : ℝ := max R₀ 1
          have hKR : K ⊆ closedBall (0 : V) R :=
            hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
          have hbdd : ∃ M : ℝ, 0 < M ∧ ∀ x : V, ‖h x - x‖ ≤ M := by
            have hcpt : IsCompact ((fun x : V ↦ ‖h x - x‖) '' closedBall (0 : V) R) :=
              (isCompact_closedBall 0 R).image
                ((h.lipschitzWith.continuous.sub continuous_id).norm)
            rcases hcpt.bddAbove with ⟨M₀, hM₀⟩
            refine ⟨max M₀ 1, by positivity, fun x ↦ ?_⟩
            by_cases hx : x ∈ closedBall (0 : V) R
            · exact (hM₀ (mem_image_of_mem _ hx)).trans (le_max_left _ _)
            · have hxK : x ∉ K := fun hm ↦ hx (hKR hm)
              have hfx : h x = x := hout x hxK
              rw [hfx, sub_self, norm_zero]
              positivity
          rcases hbdd with ⟨M, hMpos, hM⟩
          let δ : ℝ := min (ε / (2 * L)) (ε / (2 * L * M))
          have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
          refine ⟨δ, hδpos, fun ⟨t, y⟩ hdist ↦ ?_⟩
          have hdt : dist t t₀ < δ := (le_max_left _ _).trans_lt hdist
          have hdy : dist y y₀ < δ := (le_max_right _ _).trans_lt hdist
          have hdt' : dist t t₀ < ε / (2 * L * M) := hdt.trans_le (min_le_right _ _)
          have hdy' : dist y y₀ < ε / (2 * L) := hdy.trans_le (min_le_left _ _)
          set x₀ := (gt t₀).symm y₀
          have hstep1 : dist ((gt t).symm y) ((gt t).symm y₀) ≤ L * dist y y₀ :=
            hinvLip ▸ (hgt_lip t).dist_le_mul y y₀
          have hstep2 : dist ((gt t).symm y₀) x₀ ≤ L * dist (gt t x₀) (gt t₀ x₀) := by
            have h1 := (hgt_lip t).dist_le_mul y₀ (gt t x₀)
            rw [hinvLip] at h1
            simpa [x₀, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply, dist_comm] using h1
          have hstep3 : dist (gt t x₀) (gt t₀ x₀) ≤ dist t t₀ * M := by
            rw [hgt t x₀, hgt t₀ x₀, dist_eq_norm]
            have heq : ((1 - (t : ℝ)) • x₀ + (t : ℝ) • h x₀) -
                ((1 - (t₀ : ℝ)) • x₀ + (t₀ : ℝ) • h x₀) =
                ((t : ℝ) - (t₀ : ℝ)) • (h x₀ - x₀) := by module
            rw [heq, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, ← Subtype.dist_eq]
            exact mul_le_mul_of_nonneg_left (hM x₀) dist_nonneg
          have hstep23 : dist ((gt t).symm y₀) x₀ ≤ L * (dist t t₀ * M) :=
            hstep2.trans (mul_le_mul_of_nonneg_left hstep3 hLpos.le)
          have h1 : L * dist y y₀ < ε / 2 := by
            calc L * dist y y₀ < L * (ε / (2 * L)) := by gcongr
              _ = ε / 2 := by field_simp
          have h2 : L * (dist t t₀ * M) < ε / 2 := by
            calc L * (dist t t₀ * M) < L * ((ε / (2 * L * M)) * M) := by gcongr
              _ = ε / 2 := by field_simp
          calc dist ((gt t).symm y) x₀
              ≤ dist ((gt t).symm y) ((gt t).symm y₀) + dist ((gt t).symm y₀) x₀ :=
                dist_triangle _ _ _
            _ ≤ L * dist y y₀ + L * (dist t t₀ * M) := add_le_add hstep1 hstep23
            _ < ε / 2 + ε / 2 := add_lt_add h1 h2
            _ = ε := add_halves ε
        let H : (I × V) ≃ₜ (I × V) :=
          { toFun := Hfun
            invFun := fun p ↦ (p.1, (gt p.1).symm p.2)
            left_inv := fun ⟨t, x⟩ ↦ by
              ext; · rfl
              · dsimp [Hfun]; rw [← hgt t x, Homeomorph.symm_apply_apply]
            right_inv := fun ⟨t, y⟩ ↦ by
              ext; · rfl
              · dsimp [Hfun]; rw [← hgt t _, Homeomorph.apply_symm_apply]
            continuous_toFun := hcont
            continuous_invFun := hinv_cont }
        exact Homeomorph.isHomeomorph H
      map_zero_left' x := by simp }
  { toAmbientIsotopy := iso
    isPLOn_slice := fun t ↦ by
      have hsmul1 : IsPLOn (fun x : V ↦ (1 - (t : ℝ)) • x) univ :=
        ((1 - (t : ℝ)) • ContinuousLinearMap.id ℝ V).isPLOn _
      have hsmul2 : IsPLOn (fun x : V ↦ (t : ℝ) • h x) univ := by
        have hlin : IsPLOn (fun y : V ↦ (t : ℝ) • y) univ :=
          ((t : ℝ) • ContinuousLinearMap.id ℝ V).isPLOn _
        exact hlin.comp h.isPLOn_toFun (subset_univ _)
      refine (hsmul1.add hsmul2).congr fun x _ ↦ ?_
      rw [TauCeti.AmbientIsotopy.homeomorph_apply]
      rfl
    hasCompactSupport := by
      rcases h.hasCompactSupport with ⟨K, hK, hout⟩
      refine ⟨K, hK, fun t x hx ↦ ?_⟩
      change (1 - (t : ℝ)) • x + (t : ℝ) • h x = x
      have hfx : h x = x := hout x hx
      rw [hfx, ← add_smul, sub_add_cancel, one_smul]
    incrementalLip := fun t₀ ε hε ↦ by
      have hc : (0 : ℝ) < 1 - (h.lipBound : ℝ) := sub_pos.mpr h.lipBound_lt_one
      let L : ℝ := (h.lipBound : ℝ) / (1 - (h.lipBound : ℝ))
      have hLnn : 0 ≤ L := by positivity
      refine ⟨(ε : ℝ) / (L + 1), by positivity, fun t ht ↦ ?_⟩
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      set x₁ := (iso.homeomorph t₀).symm y₁
      set x₂ := (iso.homeomorph t₀).symm y₂
      have hy₁ : (1 - (t₀ : ℝ)) • x₁ + (t₀ : ℝ) • h x₁ = y₁ := by
        have := (iso.homeomorph t₀).apply_symm_apply y₁
        rwa [TauCeti.AmbientIsotopy.homeomorph_apply] at this
      have hy₂ : (1 - (t₀ : ℝ)) • x₂ + (t₀ : ℝ) • h x₂ = y₂ := by
        have := (iso.homeomorph t₀).apply_symm_apply y₂
        rwa [TauCeti.AmbientIsotopy.homeomorph_apply] at this
      have hx : dist x₁ x₂ ≤ (1 - (h.lipBound : ℝ))⁻¹ * dist y₁ y₂ := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : ‖(h x₁ - x₁) - (h x₂ - x₂)‖ ≤ (h.lipBound : ℝ) * ‖x₁ - x₂‖ := by
          simpa [dist_eq_norm] using h.lipschitzWith_sub.dist_le_mul x₁ x₂
        have heq : y₁ - y₂ = (x₁ - x₂) + (t₀ : ℝ) • ((h x₁ - x₁) - (h x₂ - x₂)) := by
          rw [← hy₁, ← hy₂, smul_sub]; module
        have ht1 : ‖(t₀ : ℝ) • ((h x₁ - x₁) - (h x₂ - x₂))‖ ≤ (h.lipBound : ℝ) * ‖x₁ - x₂‖ := by
          rw [norm_smul, Real.norm_of_nonneg t₀.2.1]
          calc (t₀ : ℝ) * ‖(h x₁ - x₁) - (h x₂ - x₂)‖
              ≤ 1 * ((h.lipBound : ℝ) * ‖x₁ - x₂‖) := by gcongr; exact t₀.2.2
            _ = (h.lipBound : ℝ) * ‖x₁ - x₂‖ := one_mul _
        have htri : (1 - (h.lipBound : ℝ)) * ‖x₁ - x₂‖ ≤ ‖y₁ - y₂‖ := by
          have htri' : ‖x₁ - x₂‖ ≤ ‖y₁ - y₂‖ + ‖(t₀ : ℝ) • ((h x₁ - x₁) - (h x₂ - x₂))‖ := by
            have : x₁ - x₂ = (y₁ - y₂) - (t₀ : ℝ) • ((h x₁ - x₁) - (h x₂ - x₂)) := by
              rw [heq]; abel
            calc ‖x₁ - x₂‖ = ‖(y₁ - y₂) - (t₀ : ℝ) • ((h x₁ - x₁) - (h x₂ - x₂))‖ := by rw [this]
              _ ≤ ‖y₁ - y₂‖ + ‖(t₀ : ℝ) • ((h x₁ - x₁) - (h x₂ - x₂))‖ := norm_sub_le _ _
          linarith
        rw [← le_div_iff₀' hc, div_eq_mul_inv, mul_comm] at htri
        exact htri
      have hdiff1 : iso.homeomorph t x₁ - y₁ = ((t : ℝ) - (t₀ : ℝ)) • (h x₁ - x₁) := by
        rw [TauCeti.AmbientIsotopy.homeomorph_apply]
        change ((1 - (t : ℝ)) • x₁ + (t : ℝ) • h x₁) - y₁ = _
        rw [← hy₁, smul_sub]; module
      have hdiff2 : iso.homeomorph t x₂ - y₂ = ((t : ℝ) - (t₀ : ℝ)) • (h x₂ - x₂) := by
        rw [TauCeti.AmbientIsotopy.homeomorph_apply]
        change ((1 - (t : ℝ)) • x₂ + (t : ℝ) • h x₂) - y₂ = _
        rw [← hy₂, smul_sub]; module
      rw [dist_eq_norm, hdiff1, hdiff2, ← smul_sub, norm_smul, Real.norm_eq_abs, ← Real.dist_eq,
        ← Subtype.dist_eq]
      have hsub : ‖(h x₁ - x₁) - (h x₂ - x₂)‖ ≤ (h.lipBound : ℝ) * dist x₁ x₂ := by
        simpa [dist_eq_norm] using h.lipschitzWith_sub.dist_le_mul x₁ x₂
      have hdt : dist t t₀ < (ε : ℝ) / (L + 1) := ht
      calc dist t t₀ * ‖(h x₁ - x₁) - (h x₂ - x₂)‖
          ≤ dist t t₀ * ((h.lipBound : ℝ) * ((1 - (h.lipBound : ℝ))⁻¹ * dist y₁ y₂)) := by
            gcongr
            exact hsub.trans (mul_le_mul_of_nonneg_left hx (NNReal.coe_nonneg _))
        _ = dist t t₀ * L * dist y₁ y₂ := by simp only [L, div_eq_mul_inv]; ring
        _ ≤ (ε : ℝ) * dist y₁ y₂ := by
            gcongr
            have hL1 : dist t t₀ * L ≤ dist t t₀ * (L + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg
            have hL2 : dist t t₀ * (L + 1) ≤ (ε : ℝ) := by
              have hpos : (0 : ℝ) < L + 1 := by positivity
              exact (le_div_iff₀ hpos).mp hdt.le
            exact hL1.trans hL2 }

/-- Evaluation of `h.toSlicePLAmbientIsotopy` at `(t, x)`. -/
@[grind =]
theorem SmallStepPLHomeo.toSlicePLAmbientIsotopy_apply [FiniteDimensional ℝ V]
    (h : SmallStepPLHomeo V) (t : I) (x : V) :
    h.toSlicePLAmbientIsotopy (t, x) = (1 - (t : ℝ)) • x + (t : ℝ) • h x :=
  (rfl)

/-- Final homeomorphism of `h.toSlicePLAmbientIsotopy` equals `h`. -/
@[grind =]
theorem SmallStepPLHomeo.toSlicePLAmbientIsotopy_final [FiniteDimensional ℝ V]
    (h : SmallStepPLHomeo V) (x : V) :
    h.toSlicePLAmbientIsotopy.toAmbientIsotopy.final x = h x := by
  rw [TauCeti.AmbientIsotopy.final_apply]
  change (1 - (1 : ℝ)) • x + (1 : ℝ) • h x = h x
  simp

/-- `SlicePLAmbientIsotopic` implies `SmallStepPLIsoEquiv`. -/
theorem SlicePLAmbientIsotopic.smallStepPLIsoEquiv [FiniteDimensional ℝ V] {m : ℕ}
    {K J : PolygonalLink ℝ P m} (h : SlicePLAmbientIsotopic K J) :
    SmallStepPLIsoEquiv K J := by
  rcases h with ⟨o, Φ, hΦ⟩
  rcases Φ.exists_smallStepPLHomeo_chain with ⟨gs, hgs⟩
  refine ⟨o, gs, fun i ↦ ?_⟩
  rw [hgs]
  exact hΦ i

/-- `SmallStepPLIsoEquiv` implies `SlicePLAmbientIsotopic`. -/
theorem SmallStepPLIsoEquiv.slicePLAmbientIsotopic [FiniteDimensional ℝ V] {m : ℕ}
    {K J : PolygonalLink ℝ P m} (h : SmallStepPLIsoEquiv K J) :
    SlicePLAmbientIsotopic K J := by
  rcases h with ⟨o, gs, hgs⟩
  have hchain : ∀ gs : List (SmallStepPLHomeo V),
      ∃ Φ : SlicePLAmbientIsotopy V,
        Φ.toAmbientIsotopy.final =
          gs.foldl (fun acc (g : SmallStepPLHomeo V) ↦ g.toFun ∘ acc) id := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
      refine ⟨SlicePLAmbientIsotopy.refl V, ?_⟩
      ext x
      exact SlicePLAmbientIsotopy.refl_final_apply x
    | append_singleton gs g ih =>
      rcases ih with ⟨Φ, hΦ⟩
      refine ⟨Φ.trans g.toSlicePLAmbientIsotopy, ?_⟩
      ext x
      rw [SlicePLAmbientIsotopy.trans_final_apply,
        SmallStepPLHomeo.toSlicePLAmbientIsotopy_final, hΦ, List.foldl_append]
      rfl
  rcases hchain gs with ⟨Φ, hΦ⟩
  refine ⟨o, Φ, fun i ↦ ?_⟩
  have hfeq :
      (fun x : P ↦ Φ.toAmbientIsotopy.final (x -ᵥ o) +ᵥ o) =
      (fun x : P ↦
        (gs.foldl (fun acc (g : SmallStepPLHomeo V) ↦ g.toFun ∘ acc) id) (x -ᵥ o) +ᵥ o) := by
    ext x
    rw [hΦ]
  rw [hfeq]
  exact hgs i

/-- `SmallStepPLIsoEquiv` is an equivalence relation on `PolygonalLink ℝ P m`. -/
theorem SmallStepPLIsoEquiv.equivalence [FiniteDimensional ℝ V] (m : ℕ) :
    Equivalence (SmallStepPLIsoEquiv (V := V) (P := P) (m := m)) where
  refl K := (SlicePLAmbientIsotopic.equivalence m).refl K |>.smallStepPLIsoEquiv
  symm h :=
    ((SlicePLAmbientIsotopic.equivalence m).symm h.slicePLAmbientIsotopic).smallStepPLIsoEquiv
  trans h₁ h₂ :=
    ((SlicePLAmbientIsotopic.equivalence m).trans
      h₁.slicePLAmbientIsotopic h₂.slicePLAmbientIsotopic).smallStepPLIsoEquiv

end LinkIsotopyRelations

end PaperLib.KnotTheory
