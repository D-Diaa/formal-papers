/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Fourier--Motzkin Coordinate Projection and Finite Linear Systems for Convex Polyhedra

This module develops coordinate projection and finite linear-system constructors for
`TauCeti.IsConvexPolyhedron` in real topological vector spaces `E : Type*` (`[AddCommGroup E]
[Module ℝ E] [TopologicalSpace E]`):

1. **Single-variable Fourier--Motzkin elimination** (`TauCeti.IsConvexPolyhedron.exists_fst` and
   `TauCeti.IsConvexPolyhedron.exists_snd`): eliminating a real coordinate `t : ℝ` from a convex
   polyhedron `P ⊆ ℝ × E` (or `P ⊆ E × ℝ`) preserves the `TauCeti.IsConvexPolyhedron` property.
   Splitting each defining continuous affine functional `g i (t, x) = a i * t + h i x` according to
   the sign of `a i` (`a i > 0`, `a i < 0`, `a i = 0`) replaces the existential quantifier `∃ t` by
   the finite system of zero-coefficient inequalities `h k x ≤ 0` and cross-multiplied pair
   inequalities `a i * h j x - a j * h i x ≤ 0` (`a i > 0`, `a j < 0`).
2. **Multi-variable coordinate projection** (`TauCeti.IsConvexPolyhedron.exists_pi` and
   `TauCeti.IsConvexPolyhedron.exists_pi_right`): iterating single-variable elimination by
   induction on `d : ℕ` shows that projecting a convex polyhedron in `(Fin d → ℝ) × E` or
   `E × (Fin d → ℝ)` onto `E` yields a convex polyhedron.
3. **Continuous linear equivalence invariance and finite linear systems**
   (`TauCeti.IsConvexPolyhedron.image_of_continuousLinearEquiv`,
   `Convex.isConvexPolyhedron_setOf_eq`, `Convex.isConvexPolyhedron_setOf_forall_eq`,
   `Convex.isConvexPolyhedron_setOf_dotProduct_le`,
   `Convex.isConvexPolyhedron_setOf_dotProduct_eq`,
   `Convex.isConvexPolyhedron_setOf_mulVec_le`,
   `Convex.isConvexPolyhedron_setOf_mulVec_eq`, and the concrete non-vacuity witness
   `Convex.exists_polyhedralProjection_witness`).

## Main declarations

* `TauCeti.IsConvexPolyhedron.exists_fst`: Fourier--Motzkin projection of a convex polyhedron in
  `ℝ × E` onto `E`.
* `TauCeti.IsConvexPolyhedron.exists_snd`: Fourier--Motzkin projection of a convex polyhedron in
  `E × ℝ` onto `E`.
* `TauCeti.IsConvexPolyhedron.exists_pi`: multi-variable coordinate projection of a convex
  polyhedron in `(Fin d → ℝ) × E` onto `E`.
* `TauCeti.IsConvexPolyhedron.exists_pi_right`: multi-variable coordinate projection of a convex
  polyhedron in `E × (Fin d → ℝ)` onto `E`.
* `TauCeti.IsConvexPolyhedron.image_of_continuousLinearEquiv`: invariance of convex polyhedra
  under continuous linear equivalences.
* `Convex.isConvexPolyhedron_setOf_eq`, `Convex.isConvexPolyhedron_setOf_forall_eq`: single
  and finite systems of continuous affine equations cut out convex polyhedra.
* `Convex.isConvexPolyhedron_setOf_dotProduct_le`,
  `Convex.isConvexPolyhedron_setOf_dotProduct_eq`: dot-product half-spaces and hyperplanes on
  `ι → ℝ` are convex polyhedra.
* `Convex.isConvexPolyhedron_setOf_mulVec_le`,
  `Convex.isConvexPolyhedron_setOf_mulVec_eq`: finite matrix inequality systems `{x | A *ᵥ x ≤ b}`
  and equality systems `{x | A *ᵥ x = b}` on `ι → ℝ` are convex polyhedra.
* `Convex.exists_polyhedralProjection_witness`: concrete non-vacuity witness on `Fin 2 → ℝ`.
-/

public section

open Matrix Set TauCeti
open scoped BigOperators

namespace TauCeti.IsConvexPolyhedron

section FourierMotzkin

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- Decomposition of a continuous affine functional `g : (ℝ × E) →ᴬ[ℝ] ℝ` along the first
coordinate: `g (t, x) = g.toAffineMap.linear (1, 0) * t + g (0, x)`. -/
private lemma continuousAffineMap_prod_apply (g : (ℝ × E) →ᴬ[ℝ] ℝ) (t : ℝ) (x : E) :
    g (t, x) = g.toAffineMap.linear (1, 0) * t + g (0, x) := by
  have hsub : (t, x) -ᵥ (0, x) = t • ((1 : ℝ), (0 : E)) := by
    ext <;> simp
  have hdiff := g.toAffineMap.linear_apply_vsub (t, x) (0, x)
  rw [hsub, map_smul, smul_eq_mul, mul_comm, vsub_eq_sub] at hdiff
  exact eq_add_of_sub_eq hdiff.symm

/-- Core one-dimensional Fourier--Motzkin real-interval lemma: for a finite family of affine
functions `t ↦ a i * t + b i` on `ℝ`, there exists `t : ℝ` satisfying `∀ i, a i * t + b i ≤ 0`
if and only if `b k ≤ 0` whenever `a k = 0` and `a i * b j - a j * b i ≤ 0` whenever `a i > 0`
and `a j < 0`. -/
private lemma exists_real_forall_mul_add_le_zero {n : ℕ} (a b : Fin n → ℝ) :
    (∃ t : ℝ, ∀ i : Fin n, a i * t + b i ≤ 0) ↔
      (∀ k : {k : Fin n // a k = 0}, b k.1 ≤ 0) ∧
        (∀ p : {i : Fin n // 0 < a i} × {j : Fin n // a j < 0},
          a p.1.1 * b p.2.1 - a p.2.1 * b p.1.1 ≤ 0) := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun k ↦ ?_, fun p ↦ ?_⟩
    · have hk := ht k.1
      rw [k.2, zero_mul, zero_add] at hk
      exact hk
    · have hi := ht p.1.1
      have hj := ht p.2.1
      have h1 : (-a p.2.1) * (a p.1.1 * t + b p.1.1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr p.2.2.le) hi
      have h2 : a p.1.1 * (a p.2.1 * t + b p.2.1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos p.1.2.le hj
      linarith
  · rintro ⟨h₀, hpair⟩
    let L : Finset ℝ :=
      Finset.univ.image (fun j : {j : Fin n // a j < 0} ↦ (-b j.1) / a j.1)
    let U : Finset ℝ :=
      Finset.univ.image (fun i : {i : Fin n // 0 < a i} ↦ (-b i.1) / a i.1)
    have hLU : ∀ l ∈ L, ∀ u ∈ U, l ≤ u := by
      intro l hl u hu
      rcases Finset.mem_image.mp hl with ⟨j, -, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨i, -, rfl⟩
      have hneg : 0 < -a j.1 := neg_pos.mpr j.2
      have hpos : 0 < a i.1 := i.2
      have hrew : (-b j.1) / a j.1 = b j.1 / (-a j.1) := by
        rw [div_neg, neg_div]
      rw [hrew, div_le_div_iff₀ hneg hpos]
      have hp := hpair (i, j)
      linarith
    have hex : ∃ t : ℝ, (∀ l ∈ L, l ≤ t) ∧ (∀ u ∈ U, t ≤ u) := by
      by_cases hL : L.Nonempty
      · refine ⟨L.max' hL, fun l hl ↦ Finset.le_max' L l hl, fun u hu ↦ ?_⟩
        exact (Finset.max'_le_iff L hL).mpr fun l hl ↦ hLU l hl u hu
      · by_cases hU : U.Nonempty
        · refine ⟨U.min' hU, fun l hl ↦ False.elim (hL ⟨l, hl⟩), fun u hu ↦ Finset.min'_le U u hu⟩
        · exact ⟨0, fun l hl ↦ False.elim (hL ⟨l, hl⟩), fun u hu ↦ False.elim (hU ⟨u, hu⟩)⟩
    rcases hex with ⟨t, htL, htU⟩
    refine ⟨t, fun i ↦ ?_⟩
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · have hl : (-b i) / a i ∈ L :=
        Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
      have hle : (-b i) / a i ≤ t := htL _ hl
      have hmul : a i * t ≤ a i * ((-b i) / a i) :=
        mul_le_mul_of_nonpos_left hle hi.le
      rw [mul_div_cancel₀ _ hi.ne] at hmul
      linarith
    · have hk : b i ≤ 0 := h₀ ⟨i, hi⟩
      rw [hi, zero_mul, zero_add]
      exact hk
    · have hu : (-b i) / a i ∈ U :=
        Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
      have hle : t ≤ (-b i) / a i := htU _ hu
      have hmul : a i * t ≤ a i * ((-b i) / a i) :=
        mul_le_mul_of_nonneg_left hle hi.le
      rw [mul_div_cancel₀ _ hi.ne'] at hmul
      linarith

/-- **Fourier--Motzkin elimination (first coordinate).** If `P ⊆ ℝ × E` is a convex polyhedron in
the product of `ℝ` with a real topological vector space `E`, then its coordinate projection
`{x : E | ∃ t : ℝ, (t, x) ∈ P}` is a convex polyhedron in `E`. -/
theorem exists_fst {P : Set (ℝ × E)} (hP : IsConvexPolyhedron P) :
    IsConvexPolyhedron {x : E | ∃ t : ℝ, (t, x) ∈ P} := by
  obtain ⟨n, g, rfl⟩ := isConvexPolyhedron_iff.mp hP
  let a : Fin n → ℝ := fun i ↦ (g i).toAffineMap.linear (1, 0)
  let h : Fin n → (E →ᴬ[ℝ] ℝ) := fun i ↦
    (g i).comp (ContinuousLinearMap.inr ℝ ℝ E).toContinuousAffineMap
  let I0 : Type := {k : Fin n // a k = 0}
  let Ipos : Type := {i : Fin n // 0 < a i}
  let Ineg : Type := {j : Fin n // a j < 0}
  let G : I0 ⊕ (Ipos × Ineg) → (E →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun k ↦ h k.1) (fun p ↦ a p.1.1 • h p.2.1 - a p.2.1 • h p.1.1)
  have hset : {x : E | ∃ t : ℝ, (t, x) ∈ {p : ℝ × E | ∀ i, g i p ≤ 0}} =
      {x : E | ∀ z, G z x ≤ 0} := by
    ext x
    simp only [mem_ofPred_eq]
    have hsplit : (∃ t : ℝ, ∀ i : Fin n, g i (t, x) ≤ 0) ↔
        ∃ t : ℝ, ∀ i : Fin n, a i * t + h i x ≤ 0 := by
      refine exists_congr fun t ↦ forall_congr' fun i ↦ ?_
      have happly : h i x = g i (0, x) := rfl
      rw [happly, ← continuousAffineMap_prod_apply]
    rw [hsplit, exists_real_forall_mul_add_le_zero, Sum.forall]
    simp [G, I0, Ipos, Ineg, smul_eq_mul, Subtype.forall]
  rw [hset]
  exact isConvexPolyhedron_setOf_forall G

/-- **Fourier--Motzkin elimination (second coordinate).** If `P ⊆ E × ℝ` is a convex polyhedron,
then its coordinate projection `{x : E | ∃ t : ℝ, (x, t) ∈ P}` is a convex polyhedron in `E`. -/
theorem exists_snd {P : Set (E × ℝ)} (hP : IsConvexPolyhedron P) :
    IsConvexPolyhedron {x : E | ∃ t : ℝ, (x, t) ∈ P} := by
  let swap : (ℝ × E) →ᴬ[ℝ] (E × ℝ) :=
    (ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ ℝ E)
      (ContinuousLinearMap.fst ℝ ℝ E)).toContinuousAffineMap
  have hset : {x : E | ∃ t : ℝ, (x, t) ∈ P} = {x : E | ∃ t : ℝ, (t, x) ∈ swap ⁻¹' P} := by
    ext x
    simp [swap]
  rw [hset]
  exact (hP.preimage swap).exists_fst

/-- Continuous affine embedding `(t, (v, x)) ↦ (Fin.cons t v, x)` used in the inductive
multi-variable Fourier--Motzkin projection step. -/
private def consProdAffineMap (d : ℕ) :
    (ℝ × ((Fin d → ℝ) × E)) →ᴬ[ℝ] ((Fin (d + 1) → ℝ) × E) :=
  let fstProd : ℝ × ((Fin d → ℝ) × E) →L[ℝ] (Fin (d + 1) → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      Fin.cases (ContinuousLinearMap.fst ℝ ℝ ((Fin d → ℝ) × E))
        (fun j ↦ (ContinuousLinearMap.proj j).comp
          ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) E).comp
            (ContinuousLinearMap.snd ℝ ℝ ((Fin d → ℝ) × E)))) i
  let sndProd : ℝ × ((Fin d → ℝ) × E) →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) E).comp
      (ContinuousLinearMap.snd ℝ ℝ ((Fin d → ℝ) × E))
  (fstProd.prod sndProd).toContinuousAffineMap

private lemma consProdAffineMap_apply (d : ℕ) (t : ℝ) (v : Fin d → ℝ) (x : E) :
    (consProdAffineMap (E := E) d) (t, (v, x)) = (Fin.cons t v, x) := by
  ext i
  · cases i using Fin.cases <;> simp [consProdAffineMap]
  · simp [consProdAffineMap]

/-- **Multi-variable Fourier--Motzkin coordinate projection (left factor).** Projecting a convex
polyhedron `P ⊆ (Fin d → ℝ) × E` onto `E` yields a convex polyhedron in `E`. -/
theorem exists_pi :
    ∀ {d : ℕ} {P : Set ((Fin d → ℝ) × E)},
      IsConvexPolyhedron P → IsConvexPolyhedron {x : E | ∃ u : Fin d → ℝ, (u, x) ∈ P}
  | 0, P, hP => by
    let emb : E →ᴬ[ℝ] ((Fin 0 → ℝ) × E) :=
      (ContinuousLinearMap.inr ℝ (Fin 0 → ℝ) E).toContinuousAffineMap
    have hset : {x : E | ∃ u : Fin 0 → ℝ, (u, x) ∈ P} = emb ⁻¹' P := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, emb, ContinuousLinearMap.coe_toContinuousAffineMap,
        ContinuousLinearMap.inr_apply]
      constructor
      · rintro ⟨u, hu⟩
        have hu0 : u = 0 := Subsingleton.elim u 0
        rwa [hu0] at hu
      · intro hx
        exact ⟨0, hx⟩
    rw [hset]
    exact hP.preimage emb
  | d + 1, P, hP => by
    have h1 : IsConvexPolyhedron (consProdAffineMap (E := E) d ⁻¹' P) :=
      hP.preimage (consProdAffineMap (E := E) d)
    have h2 : IsConvexPolyhedron
        {q : (Fin d → ℝ) × E | ∃ t : ℝ, (t, q) ∈ consProdAffineMap (E := E) d ⁻¹' P} :=
      h1.exists_fst
    have h3 : IsConvexPolyhedron
        {x : E | ∃ v : Fin d → ℝ, v ∈ {v' : Fin d → ℝ |
          (v', x) ∈ {q : (Fin d → ℝ) × E |
            ∃ t : ℝ, (t, q) ∈ consProdAffineMap (E := E) d ⁻¹' P}}} :=
      exists_pi (d := d) h2
    have hset : {x : E | ∃ u : Fin (d + 1) → ℝ, (u, x) ∈ P} =
        {x : E | ∃ v : Fin d → ℝ, v ∈ {v' : Fin d → ℝ |
          (v', x) ∈ {q : (Fin d → ℝ) × E |
            ∃ t : ℝ, (t, q) ∈ consProdAffineMap (E := E) d ⁻¹' P}}} := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, consProdAffineMap_apply]
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨Fin.tail u, u 0, ?_⟩
        simpa [Fin.cons_self_tail] using hu
      · rintro ⟨v, t, htv⟩
        exact ⟨Fin.cons t v, htv⟩
    rw [hset]
    exact h3

/-- **Multi-variable Fourier--Motzkin coordinate projection (right factor).** Projecting a convex
polyhedron `P ⊆ E × (Fin d → ℝ)` onto `E` yields a convex polyhedron in `E`. -/
theorem exists_pi_right {d : ℕ} {P : Set (E × (Fin d → ℝ))}
    (hP : IsConvexPolyhedron P) :
    IsConvexPolyhedron {x : E | ∃ u : Fin d → ℝ, (x, u) ∈ P} := by
  let swap : ((Fin d → ℝ) × E) →ᴬ[ℝ] (E × (Fin d → ℝ)) :=
    (ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ (Fin d → ℝ) E)
      (ContinuousLinearMap.fst ℝ (Fin d → ℝ) E)).toContinuousAffineMap
  have hset : {x : E | ∃ u : Fin d → ℝ, (x, u) ∈ P} =
      {x : E | ∃ u : Fin d → ℝ, (u, x) ∈ swap ⁻¹' P} := by
    ext x
    simp [swap]
  rw [hset]
  exact (hP.preimage swap).exists_pi

/-- The image of a convex polyhedron under a continuous linear equivalence is a convex
polyhedron. -/
theorem image_of_continuousLinearEquiv {P : Set E} (hP : IsConvexPolyhedron P)
    (e : E ≃L[ℝ] F) : IsConvexPolyhedron (e '' P) := by
  have hset : e '' P = e.symm.toContinuousLinearMap.toContinuousAffineMap ⁻¹' P := by
    ext y
    simp only [mem_image, mem_preimage, ContinuousLinearMap.coe_toContinuousAffineMap,
      ContinuousLinearEquiv.coe_coe]
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨e.symm y, hy, by simp⟩⟩
  rw [hset]
  exact hP.preimage e.symm.toContinuousLinearMap.toContinuousAffineMap

end FourierMotzkin

end TauCeti.IsConvexPolyhedron

namespace Convex

section LinearSystems

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A single continuous affine equation `{x : E | g x = 0}` cuts out a convex polyhedron. -/
theorem isConvexPolyhedron_setOf_eq (g : E →ᴬ[ℝ] ℝ) :
    IsConvexPolyhedron {x : E | g x = 0} := by
  have hset : {x : E | g x = 0} = {x : E | g x ≤ 0} ∩ {x : E | (-g) x ≤ 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, ContinuousAffineMap.neg_apply, neg_nonpos]
    exact le_antisymm_iff
  rw [hset]
  exact (isConvexPolyhedron_setOf_le g).inter (isConvexPolyhedron_setOf_le (-g))

/-- A finite family of continuous affine equations `{x : E | ∀ i, g i x = 0}` cuts out a convex
polyhedron. -/
theorem isConvexPolyhedron_setOf_forall_eq {ι : Type*} [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ)) :
    IsConvexPolyhedron {x : E | ∀ i, g i x = 0} := by
  have hset : {x : E | ∀ i, g i x = 0} =
      {x : E | ∀ i, g i x ≤ 0} ∩ {x : E | ∀ i, (-g i) x ≤ 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, ContinuousAffineMap.neg_apply, neg_nonpos]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).le, fun i ↦ (h i).ge⟩,
      fun ⟨h1, h2⟩ i ↦ le_antisymm (h1 i) (h2 i)⟩
  rw [hset]
  exact (isConvexPolyhedron_setOf_forall g).inter (isConvexPolyhedron_setOf_forall fun i ↦ -g i)

/-- Continuous affine functional `x ↦ a ⬝ᵥ x - β` on `ι → ℝ` for `[Fintype ι]`. -/
private def dotProductSubAffine {ι : Type*} [Fintype ι] (a : ι → ℝ) (β : ℝ) :
    (ι → ℝ) →ᴬ[ℝ] ℝ :=
  (∑ i : ι, a i • ContinuousLinearMap.proj i).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (ι → ℝ) β

private lemma dotProductSubAffine_apply {ι : Type*} [Fintype ι] (a : ι → ℝ) (β : ℝ) (x : ι → ℝ) :
    dotProductSubAffine a β x = a ⬝ᵥ x - β := by
  simp [dotProductSubAffine, dotProduct]

/-- A closed half-space `{x : ι → ℝ | a ⬝ᵥ x ≤ β}` defined by a dot product on `ι → ℝ` is a
convex polyhedron. -/
theorem isConvexPolyhedron_setOf_dotProduct_le {ι : Type*} [Fintype ι] (a : ι → ℝ) (β : ℝ) :
    IsConvexPolyhedron {x : ι → ℝ | a ⬝ᵥ x ≤ β} := by
  have hset : {x : ι → ℝ | a ⬝ᵥ x ≤ β} = {x : ι → ℝ | dotProductSubAffine a β x ≤ 0} := by
    ext x
    simp [dotProductSubAffine_apply]
  rw [hset]
  exact isConvexPolyhedron_setOf_le (dotProductSubAffine a β)

/-- A hyperplane `{x : ι → ℝ | a ⬝ᵥ x = β}` defined by a dot product on `ι → ℝ` is a convex
polyhedron. -/
theorem isConvexPolyhedron_setOf_dotProduct_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) (β : ℝ) :
    IsConvexPolyhedron {x : ι → ℝ | a ⬝ᵥ x = β} := by
  have hset : {x : ι → ℝ | a ⬝ᵥ x = β} = {x : ι → ℝ | dotProductSubAffine a β x = 0} := by
    ext x
    simp [dotProductSubAffine_apply, sub_eq_zero]
  rw [hset]
  exact isConvexPolyhedron_setOf_eq (dotProductSubAffine a β)

/-- A finite system of linear inequalities `{x : ι → ℝ | A *ᵥ x ≤ b}` cuts out a convex
polyhedron in `ι → ℝ`. -/
theorem isConvexPolyhedron_setOf_mulVec_le {ι κ : Type*} [Fintype ι] [Finite κ]
    (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    IsConvexPolyhedron {x : ι → ℝ | A *ᵥ x ≤ b} := by
  let g : κ → ((ι → ℝ) →ᴬ[ℝ] ℝ) := fun k ↦ dotProductSubAffine (A k) (b k)
  have hset : {x : ι → ℝ | A *ᵥ x ≤ b} = {x : ι → ℝ | ∀ k, g k x ≤ 0} := by
    ext x
    simp [g, Pi.le_def, dotProductSubAffine_apply, mulVec]
  rw [hset]
  exact isConvexPolyhedron_setOf_forall g

/-- A finite system of linear equations `{x : ι → ℝ | A *ᵥ x = b}` cuts out a convex polyhedron
in `ι → ℝ`. -/
theorem isConvexPolyhedron_setOf_mulVec_eq {ι κ : Type*} [Fintype ι] [Finite κ]
    (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    IsConvexPolyhedron {x : ι → ℝ | A *ᵥ x = b} := by
  let g : κ → ((ι → ℝ) →ᴬ[ℝ] ℝ) := fun k ↦ dotProductSubAffine (A k) (b k)
  have hset : {x : ι → ℝ | A *ᵥ x = b} = {x : ι → ℝ | ∀ k, g k x = 0} := by
    ext x
    simp [g, funext_iff, dotProductSubAffine_apply, mulVec, sub_eq_zero]
  rw [hset]
  exact isConvexPolyhedron_setOf_forall_eq g

/-- Defining affine functionals for the concrete witness polyhedron
`{(t, x) ∈ ℝ × (Fin 2 → ℝ) | 0 ≤ t ∧ t ≤ 1 ∧ x 0 + t ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ x 0}`. -/
private def witnessConstraint : Fin 5 → ((ℝ × (Fin 2 → ℝ)) →ᴬ[ℝ] ℝ) :=
  let c0 : (ℝ × (Fin 2 → ℝ)) →ᴬ[ℝ] ℝ :=
    -(ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).toContinuousAffineMap
  let c1 : (ℝ × (Fin 2 → ℝ)) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (ℝ × (Fin 2 → ℝ)) 1
  let c2 : (ℝ × (Fin 2 → ℝ)) →ᴬ[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (0 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))).toContinuousAffineMap +
      (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (ℝ × (Fin 2 → ℝ)) 2
  let c3 : (ℝ × (Fin 2 → ℝ)) →ᴬ[ℝ] ℝ :=
    -((ContinuousLinearMap.proj (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))).toContinuousAffineMap
  let c4 : (ℝ × (Fin 2 → ℝ)) →ᴬ[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))).toContinuousAffineMap -
      ((ContinuousLinearMap.proj (0 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))).toContinuousAffineMap
  ![c0, c1, c2, c3, c4]

private lemma forall_witnessConstraint_le_zero_iff (t : ℝ) (x : Fin 2 → ℝ) :
    (∀ i : Fin 5, witnessConstraint i (t, x) ≤ 0) ↔
      0 ≤ t ∧ t ≤ 1 ∧ x 0 + t ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ x 0 := by
  simp [witnessConstraint, Fin.forall_fin_succ]

/-- Concrete non-vacuity witness for Fourier--Motzkin polyhedral projection: projecting the
tilted polyhedron `{(t, x) ∈ ℝ × (Fin 2 → ℝ) | 0 ≤ t ∧ t ≤ 1 ∧ x 0 + t ≤ 2 ∧ 0 ≤ x 1 ∧
x 1 ≤ x 0}` along the first coordinate yields the non-degenerate two-dimensional polyhedron
`{x : Fin 2 → ℝ | x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ x 0}`, which contains `![2, 1]`. -/
theorem exists_polyhedralProjection_witness :
    ∃ P : Set (ℝ × (Fin 2 → ℝ)),
      IsConvexPolyhedron P ∧
      IsConvexPolyhedron {x : Fin 2 → ℝ | ∃ t : ℝ, (t, x) ∈ P} ∧
      {x : Fin 2 → ℝ | ∃ t : ℝ, (t, x) ∈ P} =
        {x : Fin 2 → ℝ | x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ x 0} ∧
      (![2, 1] : Fin 2 → ℝ) ∈ {x : Fin 2 → ℝ | ∃ t : ℝ, (t, x) ∈ P} := by
  let P : Set (ℝ × (Fin 2 → ℝ)) := {p | ∀ i, witnessConstraint i p ≤ 0}
  have hP : IsConvexPolyhedron P := isConvexPolyhedron_setOf_forall witnessConstraint
  have hproj : {x : Fin 2 → ℝ | ∃ t : ℝ, (t, x) ∈ P} =
      {x : Fin 2 → ℝ | x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ x 0} := by
    ext x
    simp only [P, mem_ofPred_eq, forall_witnessConstraint_le_zero_iff]
    constructor
    · rintro ⟨t, ht0, _, hxt, hx1, hx10⟩
      exact ⟨by linarith, hx1, hx10⟩
    · rintro ⟨hx0, hx1, hx10⟩
      exact ⟨0, le_rfl, zero_le_one, by linarith, hx1, hx10⟩
  refine ⟨P, hP, hP.exists_fst, hproj, ?_⟩
  rw [hproj]
  simp

end LinearSystems

end Convex
