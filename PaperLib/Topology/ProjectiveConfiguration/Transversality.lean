/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.ProjectiveConfiguration.Defs
public import PaperLib.Topology.ProjectiveConfiguration.Covering

import PaperLib.Meta.Megatheorem
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stratified Wall-Crossing Approximation and Cerf Completeness in Dimension Two

When `W` is a three-dimensional real normed vector space (`Module.finrank ℝ W = 3`) and `I` is a
finite indexing set, the open linear configuration manifold `LinearConfigurationSpace ℝ W I` carries
smooth codimension-one determinantal triple-incidence hypersurfaces `det(α i, α j, α k) = 0` whose
codimension-two intersections consist solely of transverse double crossings (`|T₁ ∩ T₂| ≤ 1`) and
smooth codimension-two quadruple-incidence submanifolds (`dim span(α i, α j, α k, α l) = 2`), while
all higher incidence strata have codimension at least three.

In this module:
- `Topology.exists_wallCrossingPath_homotopic` and
  `Topology.exists_lifted_wallCrossingPath_of_projectivePath` are proved under standard Lean axioms
  via polygonal approximation in `LinearConfigurationSpace ℝ W I` and multivariate polynomial
  nonvanishing (cubic discriminants and `6 × 6` Sylvester resultants).
- `Topology.wallCrossingHomotopic_of_toPath_homotopic` records the `2`-parameter Cerf wall-crossing
  completeness pillar (Cerf 1970; Manturov–Nikonov 2015, Theorem 1), together with its projective
  braid corollaries.
-/

public section

namespace Topology

open PaperLib.Topology
open scoped LinearAlgebra.Projectivization

noncomputable section

section CastHelpers

/-- Transporting a `WallCrossingPath α₀ α₁` along an equality of right endpoints `h₁ : α₁ = α₁'`. -/
def WallCrossingPath.castRight {W I : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {α₀ α₁ α₁' : LinearConfigurationSpace ℝ W I}
    (p : WallCrossingPath α₀ α₁) (h₁ : α₁ = α₁') : WallCrossingPath α₀ α₁' :=
  h₁ ▸ p

@[simp]
theorem WallCrossingPath.toPath_castRight {W I : Type*}
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {α₀ α₁ α₁' : LinearConfigurationSpace ℝ W I}
    (p : WallCrossingPath α₀ α₁) (h₁ : α₁ = α₁') :
    (p.castRight h₁).toPath = p.toPath.cast rfl h₁.symm := by
  subst h₁
  rfl

private theorem pathHomotopic_castRight {X : Type*} [TopologicalSpace X] {x y y' : X}
    {p q : Path x y} (h : p.Homotopic q) (hy : y = y') :
    (p.cast rfl hy.symm).Homotopic (q.cast rfl hy.symm) := by
  subst hy
  simpa using h

end CastHelpers

section WallCrossingApproximation

/-! ### 1. Multivariate polynomial nonvanishing on open boxes -/

private lemma exists_mem_box_eval_ne_zero_fin :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℝ), P ≠ 0 →
      ∀ (x₀ : Fin n → ℝ) {r : ℝ}, 0 < r →
        ∃ x : Fin n → ℝ, (∀ i, |x i - x₀ i| < r) ∧ MvPolynomial.eval x P ≠ 0
  | 0, P, hP, x₀, _, _ => by
      refine ⟨x₀, fun i ↦ Fin.elim0 i, fun hev ↦ hP ?_⟩
      have h1 : P = MvPolynomial.C (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0) P) := by
        simpa using ((MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).symm_apply_apply P).symm
      have h2 : MvPolynomial.eval x₀ P = MvPolynomial.isEmptyRingEquiv ℝ (Fin 0) P := by
        conv_lhs => rw [h1]
        simp
      rw [h1, ← h2, hev, map_zero]
  | n + 1, P, hP, x₀, r, hr => by
      let Q : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n P
      have hQ : Q ≠ 0 := fun h0 ↦
        hP ((MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [Q] using h0))
      have hk : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
      rcases exists_mem_box_eval_ne_zero_fin (Q.coeff Q.natDegree) hk (fun i ↦ x₀ i.succ) hr with
        ⟨y, hybox, hyev⟩
      let q : Polynomial ℝ := Q.map (MvPolynomial.eval y)
      have hq : q ≠ 0 := fun hq0 ↦ by
        have : q.coeff Q.natDegree = 0 := by simp [hq0]
        rw [Polynomial.coeff_map] at this
        exact hyev this
      have hdiff : (Set.Ioo (x₀ 0 - r) (x₀ 0 + r) \ (q.roots.toFinset : Set ℝ)).Nonempty :=
        ((Set.Ioo_infinite (by linarith)).sdiff (Finset.finite_toSet _)).nonempty
      rcases hdiff with ⟨t, htIoo, htnotroot⟩
      refine ⟨Fin.cons t y, Fin.cases
        (by simpa using abs_lt.mpr ⟨by linarith [htIoo.1], by linarith [htIoo.2]⟩)
        (fun j ↦ by simpa using hybox j), ?_⟩
      rw [MvPolynomial.eval_eq_eval_mv_eval']
      intro h0
      exact htnotroot (by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq]; exact h0)

private lemma exists_mem_box_eval_ne_zero {σ : Type*} [Finite σ]
    (P : MvPolynomial σ ℝ) (hP : P ≠ 0) (x₀ : σ → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ x : σ → ℝ, (∀ s, |x s - x₀ s| < r) ∧ MvPolynomial.eval x P ≠ 0 := by
  let _ : Fintype σ := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  have hP' : MvPolynomial.rename e P ≠ 0 := fun h0 ↦
    hP ((MvPolynomial.renameEquiv ℝ e).injective (by simpa using h0))
  rcases exists_mem_box_eval_ne_zero_fin _ hP' (x₀ ∘ e.symm) hr with ⟨y, hybox, hyev⟩
  exact ⟨y ∘ e, fun s ↦ by simpa using hybox (e s), by simpa [MvPolynomial.eval_rename] using hyev⟩

/-! ### 2. `3 × 3` determinants, cubic discriminants, and `6 × 6` Sylvester resultants -/

private def det3 {R : Type*} [CommRing R] (u v w : Fin 3 → R) : R :=
  u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - v 0 * u 1 * w 2 +
    v 0 * u 2 * w 1 + w 0 * u 1 * v 2 - w 0 * u 2 * v 1

private lemma map_det3 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (u v w : Fin 3 → R) :
    f (det3 u v w) = det3 (fun r ↦ f (u r)) (fun r ↦ f (v r)) (fun r ↦ f (w r)) := by
  simp [det3]

private lemma det3_perm_12 {R : Type*} [CommRing R] (u v w : Fin 3 → R) :
    det3 v u w = -det3 u v w := by simp [det3]; ring

private lemma det3_perm_23 {R : Type*} [CommRing R] (u v w : Fin 3 → R) :
    det3 u w v = -det3 u v w := by simp [det3]; ring

private lemma basis_det_eq_det3 {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis (Fin 3) ℝ W) (x y z : W) :
    b.det ![x, y, z] = det3 (b.repr x) (b.repr y) (b.repr z) := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, det3]
  ring

private lemma basis_det_ne_zero_iff_linearIndependent {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis (Fin 3) ℝ W) (v : Fin 3 → W) :
    b.det v ≠ 0 ↔ LinearIndependent ℝ v := by
  constructor
  · intro hdet
    by_contra hdep
    exact hdet (b.det.map_linearDependent v hdep)
  · intro hli
    have hfin : Module.finrank ℝ W = 3 := by simpa using Module.finrank_eq_card_basis b
    let b' := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfin])
    have hb' : (b' : Fin 3 → W) = v := funext fun i ↦ by simp [b']
    rw [← hb']
    exact (b.isUnit_det b').ne_zero

private def c0 {R I : Type*} [CommRing R] (u : I → Fin 3 → R) (i j k : I) : R :=
  det3 (u i) (u j) (u k)

private def c1 {R I : Type*} [CommRing R] (u w : I → Fin 3 → R) (i j k : I) : R :=
  det3 (w i) (u j) (u k) + det3 (u i) (w j) (u k) + det3 (u i) (u j) (w k)

private def c2 {R I : Type*} [CommRing R] (u w : I → Fin 3 → R) (i j k : I) : R :=
  det3 (w i) (w j) (u k) + det3 (w i) (u j) (w k) + det3 (u i) (w j) (w k)

private def c3 {R I : Type*} [CommRing R] (w : I → Fin 3 → R) (i j k : I) : R :=
  det3 (w i) (w j) (w k)

private lemma det3_line_eq {R I : Type*} [CommRing R] (u w : I → Fin 3 → R)
    (i j k : I) (t : R) :
    det3 (fun r ↦ u i r + t * w i r) (fun r ↦ u j r + t * w j r) (fun r ↦ u k r + t * w k r) =
      c0 u i j k + c1 u w i j k * t + c2 u w i j k * t ^ 2 + c3 w i j k * t ^ 3 := by
  simp only [det3, c0, c1, c2, c3]; ring

private def cubicDisc {R : Type*} [CommRing R] (a3 a2 a1 a0 : R) : R :=
  18 * a3 * a2 * a1 * a0 - 4 * a2 ^ 3 * a0 + a2 ^ 2 * a1 ^ 2 -
    4 * a3 * a1 ^ 3 - 27 * a3 ^ 2 * a0 ^ 2

private lemma map_cubicDisc {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a3 a2 a1 a0 : R) :
    f (cubicDisc a3 a2 a1 a0) = cubicDisc (f a3) (f a2) (f a1) (f a0) := by
  simp [cubicDisc, map_ofNat]

private lemma cubicDisc_eq_zero_of_double_root {a3 a2 a1 a0 r : ℝ}
    (h0 : a0 + a1 * r + a2 * r ^ 2 + a3 * r ^ 3 = 0)
    (h1 : a1 + 2 * a2 * r + 3 * a3 * r ^ 2 = 0) :
    cubicDisc a3 a2 a1 a0 = 0 := by
  have ha1 : a1 = -(2 * a2 * r + 3 * a3 * r ^ 2) := by linarith
  have ha0 : a0 = 2 * a3 * r ^ 3 + a2 * r ^ 2 := by linear_combination h0 - r * h1
  rw [ha0, ha1, cubicDisc]; ring

private def sylvMatrix {R : Type*} [CommRing R] (a3 a2 a1 a0 b3 b2 b1 b0 : R) :
    Matrix (Fin 6) (Fin 6) R :=
  ![![a3, a2, a1, a0, 0, 0], ![0, a3, a2, a1, a0, 0], ![0, 0, a3, a2, a1, a0],
    ![b3, b2, b1, b0, 0, 0], ![0, b3, b2, b1, b0, 0], ![0, 0, b3, b2, b1, b0]]

private def sylvRes {R : Type*} [CommRing R] (a3 a2 a1 a0 b3 b2 b1 b0 : R) : R :=
  (sylvMatrix a3 a2 a1 a0 b3 b2 b1 b0).det

private lemma map_sylvRes {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a3 a2 a1 a0 b3 b2 b1 b0 : R) :
    f (sylvRes a3 a2 a1 a0 b3 b2 b1 b0) =
      sylvRes (f a3) (f a2) (f a1) (f a0) (f b3) (f b2) (f b1) (f b0) := by
  unfold sylvRes; rw [RingHom.map_det]; congr 1; ext i j
  change f (sylvMatrix a3 a2 a1 a0 b3 b2 b1 b0 i j) = _
  fin_cases i <;> fin_cases j <;> simp [sylvMatrix]

private lemma sylvRes_eq_zero_of_common_root {a3 a2 a1 a0 b3 b2 b1 b0 r : ℝ}
    (ha : a0 + a1 * r + a2 * r ^ 2 + a3 * r ^ 3 = 0)
    (hb : b0 + b1 * r + b2 * r ^ 2 + b3 * r ^ 3 = 0) :
    sylvRes a3 a2 a1 a0 b3 b2 b1 b0 = 0 := by
  rw [sylvRes, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨![r ^ 5, r ^ 4, r ^ 3, r ^ 2, r, 1], fun h0 ↦ by simpa using congr_fun h0 5, ?_⟩
  ext i; fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, sylvMatrix, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Pi.zero_apply, Fin.isValue] <;>
    first | linear_combination r ^ 2 * ha | linear_combination r * ha | linear_combination ha
          | linear_combination r ^ 2 * hb | linear_combination r * hb | linear_combination hb

private lemma sylvRes_const_right {R : Type*} [CommRing R] (a3 a2 a1 a0 b0 : R) :
    sylvRes a3 a2 a1 a0 0 0 0 b0 = a3 ^ 3 * b0 ^ 3 := by
  unfold sylvRes
  have hup : (sylvMatrix a3 a2 a1 a0 0 0 0 b0).IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [sylvMatrix]
  rw [Matrix.det_of_isUpperTriangular hup, Fin.prod_univ_six]
  simp [sylvMatrix]; ring

private lemma exists_det3_ne_zero_of_pair {a b : Fin 3 → ℝ}
    (hab : LinearIndependent ℝ ![a, b]) :
    ∃ c : Fin 3 → ℝ, det3 a b c ≠ 0 := by
  let c : Fin 3 → ℝ :=
    ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
  refine ⟨c, fun h0 ↦ ?_⟩
  have hdet : det3 a b c = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by
    simp only [det3, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [hdet] at h0
  have hc0 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [c] using (show c 0 = 0 by nlinarith)
  have hc1 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [c] using (show c 1 = 0 by nlinarith)
  have hc2 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [c] using (show c 2 = 0 by nlinarith)
  have ha0 : a ≠ 0 := by simpa using hab.ne_zero 0
  have hex : ∃ r : Fin 3, a r ≠ 0 := by
    by_contra h; push Not at h; exact ha0 (funext h)
  rcases hex with ⟨r, hr⟩
  have hrel : (b r / a r) • a - b = 0 := by
    ext s
    have hminor : a r * b s - a s * b r = 0 := by
      fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        linarith
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    field_simp [hr]; linarith
  have hcomb := (Fintype.linearIndependent_iff.mp hab) ![b r / a r, -1] (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
    simpa [sub_eq_add_neg] using hrel) 1
  simp at hcomb

private lemma exists_det3_ne_zero_of_ne_zero {a : Fin 3 → ℝ} (ha : a ≠ 0) :
    ∃ b c : Fin 3 → ℝ, det3 a b c ≠ 0 := by
  have hex : ∃ r : Fin 3, a r ≠ 0 := by
    by_contra h; push Not at h; exact ha (funext h)
  rcases hex with ⟨r, hr⟩
  let s : Fin 3 := if r = 0 then 1 else 0
  have hrs : r ≠ s := by fin_cases r <;> decide
  let b : Fin 3 → ℝ := Pi.single s 1
  have hab : LinearIndependent ℝ ![a, b] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgr := congr_fun hg r
    have hgs := congr_fun hg s
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, b, Pi.single_eq_same, Pi.single_eq_of_ne hrs,
      mul_zero, add_zero, mul_one] at hgr hgs
    have hg0 : g 0 = 0 := (mul_eq_zero.mp hgr).resolve_right hr
    have hg1 : g 1 = 0 := by linarith [show g 0 * a s = 0 by simp [hg0]]
    intro i; fin_cases i <;> assumption
  rcases exists_det3_ne_zero_of_pair hab with ⟨c, hc⟩
  exact ⟨b, c, hc⟩

private lemma det3_ne_zero_of_triple_eq {I : Type*} {w : I → Fin 3 → ℝ}
    {i₁ j₁ k₁ a b c : I} (hset : ({i₁, j₁, k₁} : Set I) = {a, b, c})
    (h12 : i₁ ≠ j₁) (h23 : j₁ ≠ k₁) (h13 : i₁ ≠ k₁)
    (hdet : det3 (w a) (w b) (w c) ≠ 0) :
    det3 (w i₁) (w j₁) (w k₁) ≠ 0 := by
  have hi : i₁ = a ∨ i₁ = b ∨ i₁ = c := by
    have h := hset ▸ (by simp : i₁ ∈ ({i₁, j₁, k₁} : Set I)); simpa using h
  have hj : j₁ = a ∨ j₁ = b ∨ j₁ = c := by
    have h := hset ▸ (by simp : j₁ ∈ ({i₁, j₁, k₁} : Set I)); simpa using h
  have hk : k₁ = a ∨ k₁ = b ∨ k₁ = c := by
    have h := hset ▸ (by simp : k₁ ∈ ({i₁, j₁, k₁} : Set I)); simpa using h
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl <;> first
    | exact (h12 rfl).elim | exact (h23 rfl).elim | exact (h13 rfl).elim | exact hdet
    | (rw [det3_perm_12]; exact neg_ne_zero.mpr hdet)
    | (rw [det3_perm_23]; exact neg_ne_zero.mpr hdet)
    | (rw [det3_perm_12, det3_perm_23]; simpa using hdet)
    | (rw [det3_perm_23, det3_perm_12]; simpa using hdet)
    | (rw [det3_perm_12, det3_perm_23, det3_perm_12]; simpa using neg_ne_zero.mpr hdet)

private lemma det3_line_const_of_triple_eq {I : Type*} (u w : I → Fin 3 → ℝ)
    {i₂ j₂ k₂ a b c : I} (hset : ({i₂, j₂, k₂} : Set I) = {a, b, c})
    (h12 : i₂ ≠ j₂) (h23 : j₂ ≠ k₂) (h13 : i₂ ≠ k₂)
    (hconst : ∀ t : ℝ,
      det3 (fun r ↦ u a r + t * w a r) (fun r ↦ u b r + t * w b r)
        (fun r ↦ u c r + t * w c r) = det3 (u a) (u b) (u c)) :
    c1 u w i₂ j₂ k₂ = 0 ∧ c2 u w i₂ j₂ k₂ = 0 ∧ c3 w i₂ j₂ k₂ = 0 := by
  have hvanish : ∀ t : ℝ, c1 u w i₂ j₂ k₂ * t + c2 u w i₂ j₂ k₂ * t ^ 2 +
      c3 w i₂ j₂ k₂ * t ^ 3 = 0 := by
    intro t
    have hi : i₂ = a ∨ i₂ = b ∨ i₂ = c := by
      have h := hset ▸ (by simp : i₂ ∈ ({i₂, j₂, k₂} : Set I)); simpa using h
    have hj : j₂ = a ∨ j₂ = b ∨ j₂ = c := by
      have h := hset ▸ (by simp : j₂ ∈ ({i₂, j₂, k₂} : Set I)); simpa using h
    have hk : k₂ = a ∨ k₂ = b ∨ k₂ = c := by
      have h := hset ▸ (by simp : k₂ ∈ ({i₂, j₂, k₂} : Set I)); simpa using h
    have hline : det3 (fun r ↦ u i₂ r + t * w i₂ r) (fun r ↦ u j₂ r + t * w j₂ r)
        (fun r ↦ u k₂ r + t * w k₂ r) = det3 (u i₂) (u j₂) (u k₂) := by
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        rcases hk with rfl | rfl | rfl <;> first
        | exact (h12 rfl).elim | exact (h23 rfl).elim | exact (h13 rfl).elim | exact hconst t
        | (rw [det3_perm_12, det3_perm_12 (u _), hconst t])
        | (rw [det3_perm_23, det3_perm_23 (u _), hconst t])
        | (rw [det3_perm_12, det3_perm_23, det3_perm_12 (u _), det3_perm_23 (u _), hconst t])
        | (rw [det3_perm_23, det3_perm_12, det3_perm_23 (u _), det3_perm_12 (u _), hconst t])
        | (rw [det3_perm_12, det3_perm_23, det3_perm_12,
            det3_perm_12 (u _), det3_perm_23 (u _), det3_perm_12 (u _), hconst t])
    have hexp := det3_line_eq u w i₂ j₂ k₂ t
    unfold c0 at hexp
    linarith
  have h1 := hvanish 1; have hm1 := hvanish (-1); have h2 := hvanish 2
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma exists_witness_sylvRes_ne_zero {I : Type*}
    {u : I → Fin 3 → ℝ} (hu : IsGenericLinearConfig ℝ u)
    {i₁ j₁ k₁ i₂ j₂ k₂ : I}
    (h1 : i₁ ≠ j₁ ∧ j₁ ≠ k₁ ∧ i₁ ≠ k₁) (h2 : i₂ ≠ j₂ ∧ j₂ ≠ k₂ ∧ i₂ ≠ k₂)
    (hne : ({i₁, j₁, k₁} : Set I) ≠ {i₂, j₂, k₂}) :
    ∃ w : I → Fin 3 → ℝ,
      c1 u w i₂ j₂ k₂ = 0 ∧ c2 u w i₂ j₂ k₂ = 0 ∧ c3 w i₂ j₂ k₂ = 0 ∧
      c3 w i₁ j₁ k₁ ≠ 0 := by
  classical
  rw [isGenericLinearConfig_def, isPairwiseLinearIndependent_def] at hu
  let S₁ : Finset I := {i₁, j₁, k₁}
  let S₂ : Finset I := {i₂, j₂, k₂}
  have hc1 : S₁.card = 3 := by simp [S₁, h1.1, h1.2.1, h1.2.2]
  have hc2 : S₂.card = 3 := by simp [S₂, h2.1, h2.2.1, h2.2.2]
  have hSne : S₁ ≠ S₂ := fun h ↦ hne (by simpa [S₁, S₂] using congrArg (↑· : Finset I → Set I) h)
  have hinter_le : (S₁ ∩ S₂).card ≤ 2 := by
    by_contra hgt; push Not at hgt
    have heq1 : S₁ ∩ S₂ = S₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : S₁ ∩ S₂ = S₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hSne (heq1.symm.trans heq2)
  rcases (by omega : (S₁ ∩ S₂).card = 0 ∨ (S₁ ∩ S₂).card = 1 ∨ (S₁ ∩ S₂).card = 2) with
    h0 | h1c | h2c
  · have hdisj : Disjoint S₁ S₂ :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    let w : I → Fin 3 → ℝ := fun m ↦ if m ∈ S₁ then u m else 0
    have hwi₁ : w i₁ = u i₁ := by simp [w, S₁]
    have hwj₁ : w j₁ = u j₁ := by simp [w, S₁]
    have hwk₁ : w k₁ = u k₁ := by simp [w, S₁]
    have hwi₂ : w i₂ = 0 := by simp [w, Finset.disjoint_right.mp hdisj (show i₂ ∈ S₂ by simp [S₂])]
    have hwj₂ : w j₂ = 0 := by simp [w, Finset.disjoint_right.mp hdisj (show j₂ ∈ S₂ by simp [S₂])]
    have hwk₂ : w k₂ = 0 := by simp [w, Finset.disjoint_right.mp hdisj (show k₂ ∈ S₂ by simp [S₂])]
    refine ⟨w, by simp [c1, det3, hwi₂, hwj₂, hwk₂], by simp [c2, det3, hwi₂, hwj₂, hwk₂],
      by simp [c3, det3, hwi₂, hwj₂, hwk₂], ?_⟩
    rw [c3, hwi₁, hwj₁, hwk₁]
    have hdet := (basis_det_ne_zero_iff_linearIndependent (Pi.basisFun ℝ (Fin 3))
      ![u i₁, u j₁, u k₁]).mpr (hu.2 h1.1 h1.2.1 h1.2.2)
    rwa [basis_det_eq_det3] at hdet
  · rcases Finset.card_eq_one.mp h1c with ⟨x, hx⟩
    have hx1 : x ∈ S₁ := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).1
    have hx2 : x ∈ S₂ := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
    rcases Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hx1, hc1]) with ⟨p, q, hpq, hpqeq⟩
    rcases Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hx2, hc2]) with ⟨y, z, _, hyzeq⟩
    have hxp : x ≠ p := fun h ↦ Finset.notMem_erase x S₁ (by rw [hpqeq, h]; simp)
    have hxq : x ≠ q := fun h ↦ Finset.notMem_erase x S₁ (by rw [hpqeq, h]; simp)
    have hxy : x ≠ y := fun h ↦ Finset.notMem_erase x S₂ (by rw [hyzeq, h]; simp)
    have hxz : x ≠ z := fun h ↦ Finset.notMem_erase x S₂ (by rw [hyzeq, h]; simp)
    have hy1 : y ∉ S₁ := fun h ↦ hxy (Finset.mem_singleton.mp (hx ▸ Finset.mem_inter.mpr
      ⟨h, Finset.mem_of_mem_erase (by rw [hyzeq]; simp)⟩)).symm
    have hz1 : z ∉ S₁ := fun h ↦ hxz (Finset.mem_singleton.mp (hx ▸ Finset.mem_inter.mpr
      ⟨h, Finset.mem_of_mem_erase (by rw [hyzeq]; simp)⟩)).symm
    have hp1 : p ∈ S₁ := Finset.mem_of_mem_erase (by rw [hpqeq]; simp)
    have hq1 : q ∈ S₁ := Finset.mem_of_mem_erase (by rw [hpqeq]; simp)
    rcases exists_det3_ne_zero_of_ne_zero (hu.1.1 y) with ⟨vp, vq, hvdet⟩
    let w : I → Fin 3 → ℝ := fun m ↦
      if m = x then u y else if m = p then vp else if m = q then vq else 0
    have hwx : w x = u y := by simp [w]
    have hwp : w p = vp := by simp [w, hxp.symm]
    have hwq : w q = vq := by simp [w, hxq.symm, hpq.symm]
    have hwy : w y = 0 := by
      simp [w, hxy.symm, show y ≠ p from fun h ↦ hy1 (h ▸ hp1),
        show y ≠ q from fun h ↦ hy1 (h ▸ hq1)]
    have hwz : w z = 0 := by
      simp [w, hxz.symm, show z ≠ p from fun h ↦ hz1 (h ▸ hp1),
        show z ≠ q from fun h ↦ hz1 (h ▸ hq1)]
    have hS1eq : ({i₁, j₁, k₁} : Set I) = {x, p, q} := by
      simpa [S₁] using congrArg (↑· : Finset I → Set I)
        (show S₁ = {x, p, q} by rw [← Finset.insert_erase hx1, hpqeq])
    have hS2eq : ({i₂, j₂, k₂} : Set I) = {x, y, z} := by
      simpa [S₂] using congrArg (↑· : Finset I → Set I)
        (show S₂ = {x, y, z} by rw [← Finset.insert_erase hx2, hyzeq])
    have hconst2 := det3_line_const_of_triple_eq u w hS2eq h2.1 h2.2.1 h2.2.2 fun t ↦ by
      rw [hwx, hwy, hwz]; simp only [det3, Pi.zero_apply]; ring
    exact ⟨w, hconst2.1, hconst2.2.1, hconst2.2.2,
      det3_ne_zero_of_triple_eq hS1eq h1.1 h1.2.1 h1.2.2 (by simpa [hwx, hwp, hwq] using hvdet)⟩
  · rcases Finset.card_eq_two.mp h2c with ⟨x, y, hxy, hxyeq⟩
    have hx1 : x ∈ S₁ := (Finset.mem_inter.mp (hxyeq ▸ Finset.mem_insert_self x {y})).1
    have hx2 : x ∈ S₂ := (Finset.mem_inter.mp (hxyeq ▸ Finset.mem_insert_self x {y})).2
    have hy1 : y ∈ S₁ :=
      (Finset.mem_inter.mp (hxyeq ▸ (by simp : y ∈ ({x, y} : Finset I)))).1
    have hy2 : y ∈ S₂ :=
      (Finset.mem_inter.mp (hxyeq ▸ (by simp : y ∈ ({x, y} : Finset I)))).2
    have hpe : ((S₁.erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy1⟩),
        Finset.card_erase_of_mem hx1, hc1]
    have hze : ((S₂.erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy2⟩),
        Finset.card_erase_of_mem hx2, hc2]
    rcases Finset.card_eq_one.mp hpe with ⟨p, hpeq⟩
    rcases Finset.card_eq_one.mp hze with ⟨z, hzeq⟩
    have hp_er : p ∈ (S₁.erase x).erase y := hpeq ▸ Finset.mem_singleton_self p
    have hz_er : z ∈ (S₂.erase x).erase y := hzeq ▸ Finset.mem_singleton_self z
    have hpy : p ≠ y := (Finset.mem_erase.mp hp_er).1
    have hpx : p ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp_er)).1
    have hp1 : p ∈ S₁ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp_er)
    have hzy : z ≠ y := (Finset.mem_erase.mp hz_er).1
    have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz_er)).1
    have hz2 : z ∈ S₂ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz_er)
    have hpz : p ≠ z := fun h ↦ by
      have hzin : z ∈ ({x, y} : Finset I) := hxyeq ▸ Finset.mem_inter.mpr ⟨h ▸ hp1, hz2⟩
      rcases Finset.mem_insert.mp hzin with rfl | hzy'
      · exact hzx rfl
      · exact hzy (Finset.mem_singleton.mp hzy')
    rcases exists_det3_ne_zero_of_pair (hu.1.2 hzx) with ⟨vp, hvdet⟩
    let w : I → Fin 3 → ℝ := fun m ↦
      if m = x then u z else if m = y then u x else if m = p then vp else 0
    have hwx : w x = u z := by simp [w]
    have hwy : w y = u x := by simp [w, hxy.symm]
    have hwp : w p = vp := by simp [w, hpx, hpy]
    have hwz : w z = 0 := by simp [w, hzx, hzy, hpz.symm]
    have hS1eq : ({i₁, j₁, k₁} : Set I) = {x, y, p} := by
      simpa [S₁] using congrArg (↑· : Finset I → Set I) (show S₁ = {x, y, p} by
        rw [← Finset.insert_erase hx1,
          ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hxy.symm, hy1⟩), hpeq])
    have hS2eq : ({i₂, j₂, k₂} : Set I) = {x, y, z} := by
      simpa [S₂] using congrArg (↑· : Finset I → Set I) (show S₂ = {x, y, z} by
        rw [← Finset.insert_erase hx2,
          ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hxy.symm, hy2⟩), hzeq])
    have hconst2 := det3_line_const_of_triple_eq u w hS2eq h2.1 h2.2.1 h2.2.2 fun t ↦ by
      rw [hwx, hwy, hwz]; simp only [det3, Pi.zero_apply]; ring
    exact ⟨w, hconst2.1, hconst2.2.1, hconst2.2.2,
      det3_ne_zero_of_triple_eq hS1eq h1.1 h1.2.1 h1.2.2 (by simpa [hwx, hwy, hwp] using hvdet)⟩

/-! ### 3. Openness of pairwise-independent and generic loci in `I → W` -/

private lemma linearIndependent_pair_iff_minor {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis (Fin 3) ℝ W) (u v : W) :
    LinearIndependent ℝ ![u, v] ↔
      ∃ r s : Fin 3, b.repr u r * b.repr v s - b.repr u s * b.repr v r ≠ 0 := by
  constructor
  · intro hli
    by_contra hall; push Not at hall
    have hu0 : u ≠ 0 := by simpa using hli.ne_zero 0
    have hex : ∃ r : Fin 3, b.repr u r ≠ 0 := by
      by_contra h; push Not at h; exact hu0 (b.repr.injective (by ext r; simp [h r]))
    rcases hex with ⟨r, hr⟩
    have hrel : (b.repr v r / b.repr u r) • u - v = 0 := by
      apply b.repr.injective; ext s
      simp only [map_sub, map_smul, map_zero, Finsupp.coe_sub, Finsupp.coe_smul,
        Finsupp.coe_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have := hall r s; field_simp [hr]; linarith
    have hcomb := (Fintype.linearIndependent_iff.mp hli) ![b.repr v r / b.repr u r, -1] (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
      simpa [sub_eq_add_neg] using hrel) 1
    simp at hcomb
  · rintro ⟨r, s, hrs⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgr := congrArg (fun w ↦ b.repr w r) hg
    have hgs := congrArg (fun w ↦ b.repr w s) hg
    simp only [Fin.sum_univ_two, map_add, map_smul, map_zero, Finsupp.coe_add, Finsupp.coe_smul,
      Finsupp.coe_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hgr hgs
    have h0' : g 0 * (b.repr u r * b.repr v s - b.repr u s * b.repr v r) = 0 := by
      linear_combination b.repr v s * hgr - b.repr v r * hgs
    have h1' : g 1 * (b.repr u r * b.repr v s - b.repr u s * b.repr v r) = 0 := by
      linear_combination b.repr u r * hgs - b.repr u s * hgr
    have hg0 : g 0 = 0 := (mul_eq_zero.mp h0').resolve_right hrs
    have hg1 : g 1 = 0 := (mul_eq_zero.mp h1').resolve_right hrs
    intro i; fin_cases i <;> assumption

private lemma isOpen_isPairwiseLinearIndependent {W I : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Finite I]
    (b : Module.Basis (Fin 3) ℝ W) :
    IsOpen { α : I → W | IsPairwiseLinearIndependent ℝ α } := by
  have hcoord : ∀ (i : I) (r : Fin 3), Continuous (fun α : I → W ↦ b.repr (α i) r) := fun i r ↦
    (b.coord r).continuous_of_finiteDimensional.comp (continuous_apply i)
  have h1 : IsOpen { α : I → W | ∀ i, α i ≠ 0 } := by
    rw [show { α : I → W | ∀ i, α i ≠ 0 } = ⋂ i : I, { α : I → W | α i ≠ 0 } by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage (continuous_apply i)
  have h2 : IsOpen { α : I → W | ∀ ⦃i j : I⦄, i ≠ j → LinearIndependent ℝ ![α i, α j] } := by
    rw [show { α : I → W | ∀ ⦃i j : I⦄, i ≠ j → LinearIndependent ℝ ![α i, α j] } =
        ⋂ (i : I) (j : I) (_ : i ≠ j), ⋃ (r : Fin 3) (s : Fin 3),
          { α : I → W | b.repr (α i) r * b.repr (α j) s - b.repr (α i) s * b.repr (α j) r ≠ 0 } by
      ext α; simp [linearIndependent_pair_iff_minor b]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_iUnion fun r ↦ isOpen_iUnion fun s ↦
        isOpen_ne.preimage (((hcoord i r).mul (hcoord j s)).sub ((hcoord i s).mul (hcoord j r)))
  rw [show { α : I → W | IsPairwiseLinearIndependent ℝ α } =
      { α : I → W | ∀ i, α i ≠ 0 } ∩
        { α : I → W | ∀ ⦃i j : I⦄, i ≠ j → LinearIndependent ℝ ![α i, α j] } by
    ext; simp [isPairwiseLinearIndependent_def]]
  exact h1.inter h2

private lemma isOpen_isGenericLinearConfig {W I : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Finite I]
    (b : Module.Basis (Fin 3) ℝ W) :
    IsOpen { α : I → W | IsGenericLinearConfig ℝ α } := by
  have hcoord : ∀ (i : I) (r : Fin 3), Continuous (fun α : I → W ↦ b.repr (α i) r) := fun i r ↦
    (b.coord r).continuous_of_finiteDimensional.comp (continuous_apply i)
  have hdet : ∀ (i j k : I), Continuous (fun α : I → W ↦ b.det ![α i, α j, α k]) := fun i j k ↦ by
    rw [show (fun α : I → W ↦ b.det ![α i, α j, α k]) =
        fun α ↦ det3 (b.repr (α i)) (b.repr (α j)) (b.repr (α k)) from
      funext fun α ↦ basis_det_eq_det3 b _ _ _]
    unfold det3; fun_prop
  have h3 : IsOpen { α : I → W |
      ∀ ⦃i j k : I⦄, i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ ![α i, α j, α k] } := by
    rw [show { α : I → W |
        ∀ ⦃i j k : I⦄, i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ ![α i, α j, α k] } =
        ⋂ (i : I) (j : I) (k : I) (_ : i ≠ j) (_ : j ≠ k) (_ : i ≠ k),
          { α : I → W | b.det ![α i, α j, α k] ≠ 0 } by
      ext α; simp [basis_det_ne_zero_iff_linearIndependent b]]
    exact isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
          isOpen_ne.preimage (hdet _ _ _)
  rw [show { α : I → W | IsGenericLinearConfig ℝ α } =
      { α : I → W | IsPairwiseLinearIndependent ℝ α } ∩
        { α : I → W | ∀ ⦃i j k : I⦄, i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ ![α i, α j, α k] }
    by ext; simp [isGenericLinearConfig_def]]
  exact (isOpen_isPairwiseLinearIndependent b).inter h3

/-! ### 4. Existence of transverse straight-line vertices in open balls -/

private def IsTransversePair {W I : Type*} [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis (Fin 3) ℝ W) (u v : I → W) : Prop :=
  let uC : I → Fin 3 → ℝ := fun i r ↦ b.repr (u i) r
  let wC : I → Fin 3 → ℝ := fun i r ↦ b.repr (v i) r - b.repr (u i) r
  IsGenericLinearConfig ℝ u ∧ IsGenericLinearConfig ℝ v ∧
  (∀ ⦃i j k : I⦄, i ≠ j → j ≠ k → i ≠ k →
    cubicDisc (c3 wC i j k) (c2 uC wC i j k) (c1 uC wC i j k) (c0 uC i j k) ≠ 0) ∧
  (∀ ⦃i₁ j₁ k₁ i₂ j₂ k₂ : I⦄,
    i₁ ≠ j₁ → j₁ ≠ k₁ → i₁ ≠ k₁ → i₂ ≠ j₂ → j₂ ≠ k₂ → i₂ ≠ k₂ →
    ({i₁, j₁, k₁} : Set I) ≠ {i₂, j₂, k₂} →
    sylvRes (c3 wC i₁ j₁ k₁) (c2 uC wC i₁ j₁ k₁) (c1 uC wC i₁ j₁ k₁) (c0 uC i₁ j₁ k₁)
      (c3 wC i₂ j₂ k₂) (c2 uC wC i₂ j₂ k₂) (c1 uC wC i₂ j₂ k₂) (c0 uC i₂ j₂ k₂) ≠ 0)

private lemma exists_third_ne {I : Type*} [Fintype I] (hcard : 3 ≤ Fintype.card I)
    {i j : I} (hij : i ≠ j) : ∃ k : I, k ≠ i ∧ k ≠ j := by
  classical
  have hpos : 0 < ((Finset.univ.erase i).erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  rcases Finset.card_pos.mp hpos with ⟨k, hk⟩
  exact ⟨k, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1, (Finset.mem_erase.mp hk).1⟩

private lemma isGenericLinearConfig_of_triples_of_card_ge_three {W I : Type*}
    [AddCommGroup W] [Module ℝ W] [Fintype I] (hcard : 3 ≤ Fintype.card I) {v : I → W}
    (h3 : ∀ ⦃i j k : I⦄, i ≠ j → j ≠ k → i ≠ k → LinearIndependent ℝ ![v i, v j, v k]) :
    IsGenericLinearConfig ℝ v := by
  rw [isGenericLinearConfig_def, isPairwiseLinearIndependent_def]
  refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, h3⟩
  · rcases Fintype.exists_ne_of_one_lt_card (by omega) i with ⟨j, hji⟩
    rcases exists_third_ne hcard hji.symm with ⟨k, hki, hkj⟩
    simpa using (h3 hji.symm hkj.symm hki.symm).ne_zero 0
  · rcases exists_third_ne hcard hij with ⟨k, hki, hkj⟩
    have hcomp : ![v i, v j] = ![v i, v j, v k] ∘ (Fin.castLE (by decide : 2 ≤ 3)) := by
      ext m; fin_cases m <;> rfl
    rw [hcomp]
    exact (h3 hij hkj.symm hki.symm).comp _ (Fin.castLE_injective (by decide))

private lemma exists_transverse_in_ball {W I : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype I]
    (b : Module.Basis (Fin 3) ℝ W) (hcard : 3 ≤ Fintype.card I)
    {u : I → W} (hu : IsGenericLinearConfig ℝ u) (v₀ : I → W) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : I → W, ‖v - v₀‖ < ε ∧ IsTransversePair b u v := by
  classical
  have hu' := (isGenericLinearConfig_def ℝ u).mp hu
  have hupair := (isPairwiseLinearIndependent_def ℝ u).mp hu'.1
  let uC : I → Fin 3 → ℝ := fun i r ↦ b.repr (u i) r
  have huC : IsGenericLinearConfig ℝ uC := by
    rw [isGenericLinearConfig_def, isPairwiseLinearIndependent_def]
    refine ⟨⟨fun i h0 ↦ hupair.1 i (b.repr.injective (by
      ext r; simpa [uC] using congr_fun h0 r)), fun i j hij ↦ ?_⟩, fun i j k hij hjk hik ↦ ?_⟩
    · rw [show ![uC i, uC j] = b.equivFun ∘ ![u i, u j] by ext m r; fin_cases m <;> rfl]
      exact (hupair.2 hij).map' b.equivFun.toLinearMap b.equivFun.ker
    · rw [show ![uC i, uC j, uC k] = b.equivFun ∘ ![u i, u j, u k] by ext m r; fin_cases m <;> rfl]
      exact (hu'.2 hij hjk hik).map' b.equivFun.toLinearMap b.equivFun.ker
  let Xv (i : I) (r : Fin 3) : MvPolynomial (I × Fin 3) ℝ := MvPolynomial.X (i, r)
  let Xw (i : I) (r : Fin 3) : MvPolynomial (I × Fin 3) ℝ :=
    MvPolynomial.X (i, r) - MvPolynomial.C (uC i r)
  let Cu (i : I) (r : Fin 3) : MvPolynomial (I × Fin 3) ℝ := MvPolynomial.C (uC i r)
  let detPoly (t : I × I × I) := det3 (Xv t.1) (Xv t.2.1) (Xv t.2.2)
  let discPoly (t : I × I × I) :=
    cubicDisc (c3 Xw t.1 t.2.1 t.2.2) (c2 Cu Xw t.1 t.2.1 t.2.2)
      (c1 Cu Xw t.1 t.2.1 t.2.2) (c0 Cu t.1 t.2.1 t.2.2)
  let resPoly (p : (I × I × I) × (I × I × I)) :=
    sylvRes (c3 Xw p.1.1 p.1.2.1 p.1.2.2) (c2 Cu Xw p.1.1 p.1.2.1 p.1.2.2)
      (c1 Cu Xw p.1.1 p.1.2.1 p.1.2.2) (c0 Cu p.1.1 p.1.2.1 p.1.2.2)
      (c3 Xw p.2.1 p.2.2.1 p.2.2.2) (c2 Cu Xw p.2.1 p.2.2.1 p.2.2.2)
      (c1 Cu Xw p.2.1 p.2.2.1 p.2.2.2) (c0 Cu p.2.1 p.2.2.1 p.2.2.2)
  let triples : Finset (I × I × I) :=
    Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2
  let pairs : Finset ((I × I × I) × (I × I × I)) :=
    (triples ×ˢ triples).filter fun p ↦
      ({p.1.1, p.1.2.1, p.1.2.2} : Finset I) ≠ {p.2.1, p.2.2.1, p.2.2.2}
  have hdet_u : ∀ t ∈ triples, det3 (uC t.1) (uC t.2.1) (uC t.2.2) ≠ 0 := fun t ht ↦ by
    simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have hnz := (basis_det_ne_zero_iff_linearIndependent b ![u t.1, u t.2.1, u t.2.2]).mpr
      (hu'.2 ht.1 ht.2.1 ht.2.2)
    rwa [basis_det_eq_det3] at hnz
  have hdet_ne : ∀ t ∈ triples, detPoly t ≠ 0 := fun t ht h0 ↦ by
    have hev := congrArg (MvPolynomial.eval (fun p : I × Fin 3 ↦ uC p.1 p.2)) h0
    rw [map_zero] at hev
    simp only [detPoly, map_det3, Xv, MvPolynomial.eval_X] at hev
    exact hdet_u t ht hev
  have hdisc_ne : ∀ t ∈ triples, discPoly t ≠ 0 := fun t ht h0 ↦ by
    have ht' := ht
    simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht'
    let xW : I × Fin 3 → ℝ := fun p ↦
      if p.1 = t.1 then -uC t.1 p.2 else if p.1 = t.2.1 then -2 * uC t.2.1 p.2
      else if p.1 = t.2.2 then -3 * uC t.2.2 p.2 else uC p.1 p.2
    have hev := congrArg (MvPolynomial.eval xW) h0
    rw [map_zero] at hev
    have hw1 : (fun r ↦ MvPolynomial.eval xW (Xw t.1 r)) = fun r ↦ -2 * uC t.1 r :=
      funext fun r ↦ by simp [Xw, xW]; ring
    have hw2 : (fun r ↦ MvPolynomial.eval xW (Xw t.2.1 r)) = fun r ↦ -3 * uC t.2.1 r :=
      funext fun r ↦ by simp [Xw, xW, ht'.1.symm]; ring
    have hw3 : (fun r ↦ MvPolynomial.eval xW (Xw t.2.2 r)) = fun r ↦ -4 * uC t.2.2 r :=
      funext fun r ↦ by simp [Xw, xW, ht'.2.2.symm, ht'.2.1.symm]; ring
    have hcu : ∀ i, (fun r ↦ MvPolynomial.eval xW (Cu i r)) = uC i := fun i ↦ funext fun r ↦ by
      simp [Cu]
    let D := det3 (uC t.1) (uC t.2.1) (uC t.2.2)
    have hval : MvPolynomial.eval xW (discPoly t) = 4 * D ^ 4 := by
      have h0' : MvPolynomial.eval xW (c0 Cu t.1 t.2.1 t.2.2) = D := by
        simp only [c0, map_det3, hcu, D]
      have h1' : MvPolynomial.eval xW (c1 Cu Xw t.1 t.2.1 t.2.2) = -9 * D := by
        simp only [c1, map_add, map_det3, hw1, hw2, hw3, hcu]; simp only [det3, D]; ring
      have h2' : MvPolynomial.eval xW (c2 Cu Xw t.1 t.2.1 t.2.2) = 26 * D := by
        simp only [c2, map_add, map_det3, hw1, hw2, hw3, hcu]; simp only [det3, D]; ring
      have h3' : MvPolynomial.eval xW (c3 Xw t.1 t.2.1 t.2.2) = -24 * D := by
        simp only [c3, map_det3, hw1, hw2, hw3]; simp only [det3, D]; ring
      dsimp only [discPoly]
      rw [map_cubicDisc, h0', h1', h2', h3']; simp only [cubicDisc]; ring
    rw [hval] at hev
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 (hdet_u t ht)) hev
  have hres_ne : ∀ p ∈ pairs, resPoly p ≠ 0 := fun p hp h0 ↦ by
    simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp
    have h1 := (Finset.mem_filter.mp hp.1.1).2
    have h2 := (Finset.mem_filter.mp hp.1.2).2
    have hsetne : ({p.1.1, p.1.2.1, p.1.2.2} : Set I) ≠ {p.2.1, p.2.2.1, p.2.2.2} := fun h ↦
      hp.2 (by ext x; simpa using Set.ext_iff.mp h x)
    rcases exists_witness_sylvRes_ne_zero huC h1 h2 hsetne with ⟨w, hc1, hc2, hc3, ha3⟩
    let xW : I × Fin 3 → ℝ := fun q ↦ uC q.1 q.2 + w q.1 q.2
    have hev := congrArg (MvPolynomial.eval xW) h0
    rw [map_zero] at hev
    have hxw : ∀ i, (fun r ↦ MvPolynomial.eval xW (Xw i r)) = w i :=
      fun i ↦ funext fun r ↦ by simp [Xw, xW]
    have hcu : ∀ i, (fun r ↦ MvPolynomial.eval xW (Cu i r)) = uC i :=
      fun i ↦ funext fun r ↦ by simp [Cu]
    have hval : MvPolynomial.eval xW (resPoly p) =
        (c3 w p.1.1 p.1.2.1 p.1.2.2) ^ 3 * (c0 uC p.2.1 p.2.2.1 p.2.2.2) ^ 3 := by
      simp only [resPoly, map_sylvRes, c0, c1, c2, c3, map_add, map_det3, hxw, hcu]
      change sylvRes _ _ _ _ (c3 w p.2.1 p.2.2.1 p.2.2.2) (c2 uC w p.2.1 p.2.2.1 p.2.2.2)
        (c1 uC w p.2.1 p.2.2.1 p.2.2.2) (c0 uC p.2.1 p.2.2.1 p.2.2.2) = _
      rw [hc3, hc2, hc1, sylvRes_const_right]; rfl
    rw [hval] at hev
    exact mul_ne_zero (pow_ne_zero 3 ha3) (pow_ne_zero 3 (hdet_u p.2 hp.1.2)) hev
  let P : MvPolynomial (I × Fin 3) ℝ :=
    (∏ t ∈ triples, detPoly t) * (∏ t ∈ triples, discPoly t) * (∏ p ∈ pairs, resPoly p)
  have hP : P ≠ 0 := mul_ne_zero
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr hdet_ne) (Finset.prod_ne_zero_iff.mpr hdisc_ne))
    (Finset.prod_ne_zero_iff.mpr hres_ne)
  let Φ : (I × Fin 3 → ℝ) → (I → W) := fun x i ↦ ∑ r : Fin 3, x (i, r) • b r
  have hΦ_cont : Continuous Φ := by unfold Φ; fun_prop
  let x₀ : I × Fin 3 → ℝ := fun p ↦ b.repr (v₀ p.1) p.2
  have hΦx₀ : Φ x₀ = v₀ := funext fun i ↦ by simp [Φ, x₀]
  rcases Metric.isOpen_iff.mp ((Metric.isOpen_ball (x := v₀) (ε := ε)).preimage hΦ_cont) x₀
      (by simp [hΦx₀, hε]) with ⟨η, hη, hball⟩
  rcases exists_mem_box_eval_ne_zero P hP x₀ hη with ⟨x, hxbox, hxev⟩
  have hv_dist : ‖Φ x - v₀‖ < ε := by
    have hxball : x ∈ Metric.ball x₀ η :=
      Metric.mem_ball.mpr ((dist_pi_lt_iff hη).mpr fun p ↦ by simpa [Real.dist_eq] using hxbox p)
    simpa [Metric.mem_ball, dist_eq_norm] using hball hxball
  have hrepr : ∀ i : I, (b.repr (Φ x i) : Fin 3 → ℝ) = fun r ↦ x (i, r) := fun i ↦ funext fun r ↦ by
    simp [Φ, map_sum, map_smul, b.repr_self, Finsupp.single_apply]
  have hdet_ev : ∀ t ∈ triples, MvPolynomial.eval x (detPoly t) ≠ 0 := fun t ht h0 ↦ hxev (by
    simp only [P, map_mul, map_prod]
    rw [Finset.prod_eq_zero (f := fun s ↦ MvPolynomial.eval x (detPoly s)) ht h0]; simp)
  have hdisc_ev : ∀ t ∈ triples, MvPolynomial.eval x (discPoly t) ≠ 0 := fun t ht h0 ↦ hxev (by
    simp only [P, map_mul, map_prod]
    rw [Finset.prod_eq_zero (f := fun s ↦ MvPolynomial.eval x (discPoly s)) ht h0]; simp)
  have hres_ev : ∀ p ∈ pairs, MvPolynomial.eval x (resPoly p) ≠ 0 := fun p hp h0 ↦ hxev (by
    simp only [P, map_mul, map_prod]
    rw [Finset.prod_eq_zero (f := fun q ↦ MvPolynomial.eval x (resPoly q)) hp h0]; simp)
  refine ⟨Φ x, hv_dist, hu, ?_, ?_, ?_⟩
  · apply isGenericLinearConfig_of_triples_of_card_ge_three hcard
    intro i j k hij hjk hik
    rw [← basis_det_ne_zero_iff_linearIndependent b, basis_det_eq_det3, hrepr i, hrepr j, hrepr k]
    simpa [detPoly, map_det3, Xv] using hdet_ev (i, j, k) (by simp [triples, hij, hjk, hik])
  · intro i j k hij hjk hik
    have hnz := hdisc_ev (i, j, k) (by simp [triples, hij, hjk, hik])
    simpa [discPoly, map_cubicDisc, c0, c1, c2, c3, map_add, map_det3, Xw, Cu, uC,
      fun m r ↦ congr_fun (hrepr m) r] using hnz
  · intro i₁ j₁ k₁ i₂ j₂ k₂ h1a h1b h1c h2a h2b h2c hsetne
    have hfinne : ({i₁, j₁, k₁} : Finset I) ≠ {i₂, j₂, k₂} := fun h ↦
      hsetne (by simpa using congrArg (↑· : Finset I → Set I) h)
    have hnz := hres_ev ((i₁, j₁, k₁), (i₂, j₂, k₂))
      (by simp [pairs, triples, h1a, h1b, h1c, h2a, h2b, h2c, hfinne])
    simpa [resPoly, map_sylvRes, c0, c1, c2, c3, map_add, map_det3, Xw, Cu, uC,
      fun m r ↦ congr_fun (hrepr m) r] using hnz

/-! ### 5. Reparametrization of subpaths and splitting transverse segments -/

private def unitConvex (t a b : unitInterval) : unitInterval :=
  ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ),
    ⟨by nlinarith [t.2.1, t.2.2, a.2.1, b.2.1], by nlinarith [t.2.1, t.2.2, a.2.2, b.2.2]⟩⟩

private lemma continuous_unitConvex :
    Continuous (fun p : unitInterval × unitInterval × unitInterval ↦
      unitConvex p.1 p.2.1 p.2.2) := Continuous.subtype_mk (by fun_prop) _

private lemma unitInterval_path_homotopic {a b : unitInterval} (φ₁ φ₂ : Path a b) :
    φ₁.Homotopic φ₂ :=
  ⟨{ toFun := fun ut ↦ unitConvex ut.1 (φ₁ ut.2) (φ₂ ut.2)
     continuous_toFun := continuous_unitConvex.comp (continuous_fst.prodMk
       ((φ₁.continuous.comp continuous_snd).prodMk (φ₂.continuous.comp continuous_snd)))
     map_zero_left := fun t ↦ by ext; simp [unitConvex]
     map_one_left := fun t ↦ by ext; simp [unitConvex]
     prop' := fun u t ht ↦ by
       rcases ht with rfl | rfl
       · change unitConvex u (φ₁ 0) (φ₂ 0) = φ₁ 0
         rw [φ₁.source, φ₂.source]; ext; simp [unitConvex]; ring
       · change unitConvex u (φ₁ 1) (φ₂ 1) = φ₁ 1
         rw [φ₁.target, φ₂.target]; ext; simp [unitConvex]; ring }⟩

private def affineUnitPath (a b : unitInterval) : Path a b where
  toFun t := unitConvex t a b
  continuous_toFun := continuous_unitConvex.comp
    (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  source' := by ext; simp [unitConvex]
  target' := by ext; simp [unitConvex]

private def subPath {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y)
    (a b : unitInterval) : Path (γ a) (γ b) := (affineUnitPath a b).map γ.continuous

private lemma subPath_trans_homotopic {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y)
    (a b c : unitInterval) :
    ((subPath γ a b).trans (subPath γ b c)).Homotopic (subPath γ a c) := by
  have hmap : ((affineUnitPath a b).trans (affineUnitPath b c)).map γ.continuous =
      (subPath γ a b).trans (subPath γ b c) := by
    ext t; change γ (((affineUnitPath a b).trans (affineUnitPath b c)) t) = _
    rw [Path.trans_apply, Path.trans_apply]; split_ifs <;> rfl
  rw [← hmap]; exact (unitInterval_path_homotopic _ _).map γ.toContinuousMap

private lemma subPath_self_eq_refl {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y)
    (a : unitInterval) : subPath γ a a = Path.refl (γ a) := by
  ext t; change γ (unitConvex t a a) = γ a; congr 1; ext; simp [unitConvex]; ring

private lemma squareBoundary_homotopic_of_eq {X : Type*} [TopologicalSpace X]
    {x₀₀ x₁₀ x₀₁ x₁₁ : X} (Q : C(unitInterval × unitInterval, X))
    (bot : Path x₀₀ x₁₀) (right : Path x₁₀ x₁₁) (left : Path x₀₀ x₀₁) (top : Path x₀₁ x₁₁)
    (hbot : ∀ u, bot u = Q (u, 0)) (hright : ∀ s, right s = Q (1, s))
    (hleft : ∀ s, left s = Q (0, s)) (htop : ∀ u, top u = Q (u, 1)) :
    (bot.trans right).Homotopic (left.trans top) := by
  have h00 : x₀₀ = Q (0, 0) := by rw [← bot.source, hbot 0]
  have h10 : x₁₀ = Q (1, 0) := by rw [← bot.target, hbot 1]
  have h01 : x₀₁ = Q (0, 1) := by rw [← left.target, hleft 1]
  have h11 : x₁₁ = Q (1, 1) := by rw [← top.target, htop 1]
  subst h00 h10 h01 h11
  rw [show bot = squareBotEdge Q from Path.ext (funext fun u ↦ (hbot u).trans
      (squareBotEdge_apply Q u).symm),
    show right = squareRightEdge Q from Path.ext (funext fun s ↦ (hright s).trans
      (squareRightEdge_apply Q s).symm),
    show left = squareLeftEdge Q from Path.ext (funext fun s ↦ (hleft s).trans
      (squareLeftEdge_apply Q s).symm),
    show top = squareTopEdge Q from Path.ext (funext fun u ↦ (htop u).trans
      (squareTopEdge_apply Q u).symm)]
  exact squareBoundary_homotopic Q

private lemma path_telescope_step {X : Type*} [TopologicalSpace X] {a b c d e : X}
    (bk : Path a b) (bk1 : Path c d) (gk : Path a c) (L : Path b d) (tail : Path c e)
    (hsq : (gk.trans bk1).Homotopic (bk.trans L)) :
    (L.trans (bk1.symm.trans tail)).Homotopic (bk.symm.trans (gk.trans tail)) := by
  have h1 : (L.trans (bk1.symm.trans tail)).Homotopic
      (((bk.symm.trans bk).trans L).trans (bk1.symm.trans tail)) :=
    ((Path.Homotopic.refl_trans L).symm.trans
      ((Path.Homotopic.symm_trans bk).symm.hcomp (Path.Homotopic.refl L))).hcomp
      (Path.Homotopic.refl _)
  have hass1 : ((bk.symm.trans bk).trans L).Homotopic (bk.symm.trans (bk.trans L)) :=
    ⟨Path.Homotopy.transAssoc _ _ _⟩
  have hass2 : ((bk.symm.trans (bk.trans L)).trans (bk1.symm.trans tail)).Homotopic
      (bk.symm.trans ((bk.trans L).trans (bk1.symm.trans tail))) :=
    ⟨Path.Homotopy.transAssoc _ _ _⟩
  have h2 : (((bk.symm.trans bk).trans L).trans (bk1.symm.trans tail)).Homotopic
      (bk.symm.trans (((bk.trans L).trans bk1.symm).trans tail)) :=
    (hass1.hcomp (Path.Homotopic.refl _)).trans (hass2.trans
      ((Path.Homotopic.refl bk.symm).hcomp ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩))
  have h3 : ((bk.trans L).trans bk1.symm).Homotopic gk :=
    ((hsq.symm.hcomp (Path.Homotopic.refl bk1.symm)).trans
      ⟨Path.Homotopy.transAssoc _ _ _⟩).trans
      (((Path.Homotopic.refl gk).hcomp (Path.Homotopic.trans_symm bk1)).trans
        ⟨Path.Homotopy.transRefl gk⟩)
  exact (h1.trans h2).trans ((Path.Homotopic.refl bk.symm).hcomp (h3.hcomp (Path.Homotopic.refl _)))

private lemma cubic_sign_change {a3 a2 a1 a0 a b t₀ : ℝ}
    (ha : a < t₀) (hb : t₀ < b)
    (hroot : a0 + a1 * t₀ + a2 * t₀ ^ 2 + a3 * t₀ ^ 3 = 0)
    (hdisc : cubicDisc a3 a2 a1 a0 ≠ 0)
    (honly : ∀ t ∈ Set.Icc a b, a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 = 0 → t = t₀) :
    (a0 + a1 * a + a2 * a ^ 2 + a3 * a ^ 3) * (a0 + a1 * b + a2 * b ^ 2 + a3 * b ^ 3) < 0 := by
  let g : ℝ → ℝ := fun t ↦ a3 * (t ^ 2 + t * t₀ + t₀ ^ 2) + a2 * (t + t₀) + a1
  have hfac : ∀ t : ℝ, (t - t₀) * g t = a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 := fun t ↦ by
    dsimp [g]; linear_combination -hroot
  have hgt0 : g t₀ ≠ 0 := fun h0 ↦ hdisc (cubicDisc_eq_zero_of_double_root hroot (by
    dsimp [g] at h0; linarith))
  have hgne : ∀ t ∈ Set.Icc a b, g t ≠ 0 := fun t ht hgt ↦ by
    by_cases heq : t = t₀
    · exact hgt0 (heq ▸ hgt)
    · exact heq (honly t ht (by rw [← hfac t, hgt, mul_zero]))
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hprod_pos : 0 < g a * g b := by
    by_contra hle; push Not at hle
    have hga := hgne a ⟨le_rfl, (ha.trans hb).le⟩
    have hgb := hgne b ⟨(ha.trans hb).le, le_rfl⟩
    have h0mem : (0 : ℝ) ∈ g '' Set.Icc a b := by
      rcases lt_or_gt_of_ne hga with hneg | hpos <;> rcases lt_or_gt_of_ne hgb with hgb' | hgb'
      · exfalso; nlinarith
      · exact intermediate_value_Icc (ha.trans hb).le hg_cont.continuousOn ⟨hneg.le, hgb'.le⟩
      · exact intermediate_value_Icc' (ha.trans hb).le hg_cont.continuousOn ⟨hgb'.le, hpos.le⟩
      · exfalso; nlinarith
    rcases h0mem with ⟨t, ht, hgt⟩; exact hgne t ht hgt
  rw [← hfac a, ← hfac b,
    show (a - t₀) * g a * ((b - t₀) * g b) = (a - t₀) * (b - t₀) * (g a * g b) by ring]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hprod_pos

private lemma exists_single_crossing_of_transverse_line {W I : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (b : Module.Basis (Fin 3) ℝ W)
    {u v : LinearConfigurationSpace ℝ W I} (L : Path u v)
    (hL : ∀ (t : unitInterval) (i : I), L t i = (1 - (t : ℝ)) • u i + (t : ℝ) • v i)
    (htrans : IsTransversePair b (u : I → W) (v : I → W))
    {a c : unitInterval} {t₀ : ℝ} (ha_lt : (a : ℝ) < t₀) (ht₀_lt : t₀ < (c : ℝ))
    (ha : IsGenericLinearConfig ℝ (L a : I → W)) (hc : IsGenericLinearConfig ℝ (L c : I → W))
    (hroots : ∀ t : unitInterval, (a : ℝ) < (t : ℝ) → (t : ℝ) < (c : ℝ) →
      (¬ IsGenericLinearConfig ℝ (L t : I → W) ↔ (t : ℝ) = t₀)) :
    ∃ p : WallCrossingPath (L a) (L c), p.toPath.Homotopic (subPath L a c) := by
  let uC : I → Fin 3 → ℝ := fun i r ↦ b.repr (u i) r
  let wC : I → Fin 3 → ℝ := fun i r ↦ b.repr (v i) r - b.repr (u i) r
  have hfC_eq : ∀ (i j k : I) (t : unitInterval), b.det ![L t i, L t j, L t k] =
      c0 uC i j k + c1 uC wC i j k * (t : ℝ) + c2 uC wC i j k * (t : ℝ) ^ 2 +
        c3 wC i j k * (t : ℝ) ^ 3 := fun i j k t ↦ by
    rw [basis_det_eq_det3]
    have hcoord : ∀ m : I, (b.repr (L t m) : Fin 3 → ℝ) = fun r ↦ uC m r + (t : ℝ) * wC m r :=
      fun m ↦ funext fun r ↦ by
        rw [hL t m, map_add, map_smul, map_smul]
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          uC, wC]; ring
    rw [hcoord i, hcoord j, hcoord k, det3_line_eq]
  let t₀U : unitInterval := ⟨t₀, ⟨le_trans a.2.1 ha_lt.le, le_trans ht₀_lt.le c.2.2⟩⟩
  have hng_t₀ : ¬ IsGenericLinearConfig ℝ (L t₀U : I → W) := (hroots t₀U ha_lt ht₀_lt).mpr rfl
  have hex_trip : ∃ i j k : I, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      ¬ LinearIndependent ℝ ![L t₀U i, L t₀U j, L t₀U k] := by
    by_contra hall; push Not at hall
    exact hng_t₀ ((isGenericLinearConfig_def ℝ _).mpr ⟨(L t₀U).isPairwiseLinearIndependent, hall⟩)
  rcases hex_trip with ⟨i, j, k, hij, hjk, hik, hdep⟩
  have hf0 : c0 uC i j k + c1 uC wC i j k * t₀ + c2 uC wC i j k * t₀ ^ 2 +
      c3 wC i j k * t₀ ^ 3 = 0 := by
    have hdet0 : b.det ![L t₀U i, L t₀U j, L t₀U k] = 0 := by
      by_contra hnz; exact hdep ((basis_det_ne_zero_iff_linearIndependent b _).mp hnz)
    simpa [t₀U] using (hfC_eq i j k t₀U).symm.trans hdet0
  let u₀ : unitInterval := ⟨(t₀ - (a : ℝ)) / ((c : ℝ) - (a : ℝ)),
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩⟩
  have hconv_u₀ : unitConvex u₀ a c = t₀U := by
    ext; change (1 - (t₀ - (a : ℝ)) / ((c : ℝ) - (a : ℝ))) * (a : ℝ) +
      (t₀ - (a : ℝ)) / ((c : ℝ) - (a : ℝ)) * (c : ℝ) = t₀
    have hne : (c : ℝ) - (a : ℝ) ≠ 0 := by linarith
    field_simp [hne]; ring
  have hcross : IsElementaryTripleCrossing i j k (subPath L a c) := by
    rw [isElementaryTripleCrossing_def]
    refine ⟨hij, hjk, hik, ha, hc, ⟨u₀, div_pos (by linarith) (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith), ?_, ?_, ?_⟩, ⟨b, ?_⟩⟩
    · intro s hsne
      by_cases hs0 : s = 0
      · simpa [hs0, subPath, affineUnitPath, unitConvex] using ha
      · by_cases hs1 : s = 1
        · simpa [hs1, subPath, affineUnitPath, unitConvex] using hc
        · have hs_gt : (0 : ℝ) < (s : ℝ) :=
            lt_of_le_of_ne s.2.1 (fun h ↦ hs0 (Subtype.ext h.symm))
          have hs_lt : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 (fun h ↦ hs1 (Subtype.ext h))
          have hta : (a : ℝ) < (unitConvex s a c : ℝ) := by
            change (a : ℝ) < (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (c : ℝ); nlinarith
          have htc : (unitConvex s a c : ℝ) < (c : ℝ) := by
            change (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (c : ℝ) < (c : ℝ); nlinarith
          by_contra hng
          have heqt : (unitConvex s a c : ℝ) = t₀ := (hroots (unitConvex s a c) hta htc).mp hng
          exact hsne (Subtype.ext (by
            have h1 : (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (c : ℝ) = t₀ := heqt
            change (s : ℝ) = (t₀ - (a : ℝ)) / ((c : ℝ) - (a : ℝ))
            have hne : (c : ℝ) - (a : ℝ) ≠ 0 := by linarith
            field_simp [hne]; linarith))
    · simpa [subPath, affineUnitPath, hconv_u₀] using hdep
    · intro i' j' k' h1' h2' h3' hsetne
      change LinearIndependent ℝ ![L (unitConvex u₀ a c) i', L (unitConvex u₀ a c) j',
        L (unitConvex u₀ a c) k']
      rw [hconv_u₀, ← basis_det_ne_zero_iff_linearIndependent b, hfC_eq i' j' k' t₀U]
      exact fun hf0' ↦ htrans.2.2.2 hij hjk hik h1' h2' h3' (Ne.symm hsetne)
        (sylvRes_eq_zero_of_common_root hf0 hf0')
    · rw [hfC_eq i j k a, hfC_eq i j k c]
      refine cubic_sign_change ha_lt ht₀_lt hf0 (htrans.2.2.1 hij hjk hik) fun t ht hft ↦ ?_
      have htU : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans a.2.1 ht.1, le_trans ht.2 c.2.2⟩
      by_cases hta : t = (a : ℝ)
      · exfalso; rw [hta, ← hfC_eq i j k a] at hft
        exact (basis_det_ne_zero_iff_linearIndependent b _).mpr
          (((isGenericLinearConfig_def ℝ _).mp ha).2 hij hjk hik) hft
      · by_cases htc : t = (c : ℝ)
        · exfalso; rw [htc, ← hfC_eq i j k c] at hft
          exact (basis_det_ne_zero_iff_linearIndependent b _).mpr
            (((isGenericLinearConfig_def ℝ _).mp hc).2 hij hjk hik) hft
        · have hng : ¬ IsGenericLinearConfig ℝ (L ⟨t, htU⟩ : I → W) := fun hgen ↦
            (basis_det_ne_zero_iff_linearIndependent b _).mpr
              (((isGenericLinearConfig_def ℝ _).mp hgen).2 hij hjk hik)
              (by rw [hfC_eq i j k ⟨t, htU⟩]; exact hft)
          exact (hroots ⟨t, htU⟩ (lt_of_le_of_ne ht.1 (Ne.symm hta))
            (lt_of_le_of_ne ht.2 htc)).mp hng
  exact ⟨.crossing (subPath L a c) i j k hcross, by rw [WallCrossingPath.toPath_crossing]⟩

private lemma exists_wallCrossingPath_of_transverse_line_aux {W I : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (b : Module.Basis (Fin 3) ℝ W)
    {u v : LinearConfigurationSpace ℝ W I} (L : Path u v)
    (hL : ∀ (t : unitInterval) (i : I), L t i = (1 - (t : ℝ)) • u i + (t : ℝ) • v i)
    (htrans : IsTransversePair b (u : I → W) (v : I → W)) :
    ∀ (ts : List ℝ) (a c : unitInterval), (a : ℝ) < (c : ℝ) →
      IsGenericLinearConfig ℝ (L a : I → W) → IsGenericLinearConfig ℝ (L c : I → W) →
      ts.Pairwise (· < ·) → (∀ t ∈ ts, (a : ℝ) < t ∧ t < (c : ℝ)) →
      (∀ t : unitInterval, (a : ℝ) < (t : ℝ) → (t : ℝ) < (c : ℝ) →
        (¬ IsGenericLinearConfig ℝ (L t : I → W) ↔ (t : ℝ) ∈ ts)) →
      ∃ p : WallCrossingPath (L a) (L c), p.toPath.Homotopic (subPath L a c)
  | [], a, c, hac, ha, hc, _, _, hroots => by
      have hseg : IsGenericSegment (subPath L a c) := by
        rw [isGenericSegment_def]
        intro s
        by_cases hs0 : s = 0
        · simpa [hs0, subPath, affineUnitPath, unitConvex] using ha
        · by_cases hs1 : s = 1
          · simpa [hs1, subPath, affineUnitPath, unitConvex] using hc
          · have hs_gt : (0 : ℝ) < (s : ℝ) :=
              lt_of_le_of_ne s.2.1 (fun h ↦ hs0 (Subtype.ext h.symm))
            have hs_lt : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 (fun h ↦ hs1 (Subtype.ext h))
            by_contra hng
            have := (hroots (unitConvex s a c)
              (by change (a : ℝ) < (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (c : ℝ); nlinarith)
              (by change (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (c : ℝ) < (c : ℝ); nlinarith)).mp hng
            simp at this
      exact ⟨.generic (subPath L a c) hseg, by rw [WallCrossingPath.toPath_generic]⟩
  | [t₀], a, c, _, ha, hc, _, hmem, hroots =>
      exists_single_crossing_of_transverse_line b L hL htrans (hmem t₀ (by simp)).1
        (hmem t₀ (by simp)).2 ha hc (fun t hta htc ↦ by simpa using hroots t hta htc)
  | t₀ :: t₁ :: tail, a, c, _, ha, hc, hpair, hmem, hroots => by
      have ht₀_lt_t₁ : t₀ < t₁ := (List.pairwise_cons.mp hpair).1 t₁ (by simp)
      have ht₀_b := hmem t₀ (by simp)
      have ht₁_b := hmem t₁ (by simp)
      let mR : ℝ := (t₀ + t₁) / 2
      have ht₀_m : t₀ < mR := by dsimp [mR]; linarith
      have hm_t₁ : mR < t₁ := by dsimp [mR]; linarith
      let m : unitInterval := ⟨mR, ⟨le_trans a.2.1 (ht₀_b.1.trans ht₀_m).le,
        le_trans (hm_t₁.trans ht₁_b.2).le c.2.2⟩⟩
      have hm_gen : IsGenericLinearConfig ℝ (L m : I → W) := by
        by_contra hng
        have hmemm := (hroots m (ht₀_b.1.trans ht₀_m) (hm_t₁.trans ht₁_b.2)).mp hng
        rcases List.mem_cons.mp hmemm with heq | h'
        · linarith
        · rcases List.mem_cons.mp h' with heq | h''
          · linarith
          · have := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 mR h''; linarith
      have hleft_roots : ∀ t : unitInterval, (a : ℝ) < (t : ℝ) → (t : ℝ) < (m : ℝ) →
          (¬ IsGenericLinearConfig ℝ (L t : I → W) ↔ (t : ℝ) = t₀) := fun t hta htm ↦ by
        rw [hroots t hta (htm.trans (hm_t₁.trans ht₁_b.2))]
        refine ⟨fun h ↦ ?_, fun heq ↦ by rw [heq]; simp⟩
        rcases List.mem_cons.mp h with heq | h'
        · exact heq
        · rcases List.mem_cons.mp h' with heq | h''
          · linarith
          · have := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 (t : ℝ) h''
            linarith
      have hright_roots : ∀ t : unitInterval, (m : ℝ) < (t : ℝ) → (t : ℝ) < (c : ℝ) →
          (¬ IsGenericLinearConfig ℝ (L t : I → W) ↔ (t : ℝ) ∈ (t₁ :: tail)) := fun t htm htc ↦ by
        rw [hroots t ((ht₀_b.1.trans ht₀_m).trans htm) htc]
        exact ⟨fun h ↦ (List.mem_cons.mp h).resolve_left (by linarith), List.mem_cons_of_mem t₀⟩
      rcases exists_single_crossing_of_transverse_line b L hL htrans ht₀_b.1 ht₀_m ha hm_gen
          hleft_roots with ⟨p₁, hp₁⟩
      rcases exists_wallCrossingPath_of_transverse_line_aux b L hL htrans (t₁ :: tail) m c
          (hm_t₁.trans ht₁_b.2) hm_gen hc (List.pairwise_cons.mp hpair).2
          (fun t ht ↦ ⟨by
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hm_t₁
            · exact hm_t₁.trans ((List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 t ht'),
            (hmem t (List.mem_cons_of_mem t₀ ht)).2⟩)
          hright_roots with ⟨p₂, hp₂⟩
      exact ⟨p₁.trans p₂, by
        rw [WallCrossingPath.toPath_trans]
        exact (hp₁.hcomp hp₂).trans (subPath_trans_homotopic L a m c)⟩

private lemma exists_wallCrossingPath_of_transverse_line {W I : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Finite I]
    (b : Module.Basis (Fin 3) ℝ W) {u v : LinearConfigurationSpace ℝ W I} (L : Path u v)
    (hL : ∀ (t : unitInterval) (i : I), L t i = (1 - (t : ℝ)) • u i + (t : ℝ) • v i)
    (htrans : IsTransversePair b (u : I → W) (v : I → W)) :
    ∃ p : WallCrossingPath u v, p.toPath.Homotopic L := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let uC : I → Fin 3 → ℝ := fun i r ↦ b.repr (u i) r
  let wC : I → Fin 3 → ℝ := fun i r ↦ b.repr (v i) r - b.repr (u i) r
  let polyOf (t : I × I × I) : Polynomial ℝ :=
    Polynomial.C (c0 uC t.1 t.2.1 t.2.2) + Polynomial.C (c1 uC wC t.1 t.2.1 t.2.2) * Polynomial.X +
      Polynomial.C (c2 uC wC t.1 t.2.1 t.2.2) * Polynomial.X ^ 2 +
      Polynomial.C (c3 wC t.1 t.2.1 t.2.2) * Polynomial.X ^ 3
  let triples : Finset (I × I × I) :=
    Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2
  have hpoly_eval : ∀ (t : I × I × I) (s : unitInterval),
      (polyOf t).eval (s : ℝ) = b.det ![L s t.1, L s t.2.1, L s t.2.2] := fun t s ↦ by
    rw [basis_det_eq_det3]
    have hcoord : ∀ m : I, (b.repr (L s m) : Fin 3 → ℝ) = fun r ↦ uC m r + (s : ℝ) * wC m r :=
      fun m ↦ funext fun r ↦ by
        rw [hL s m, map_add, map_smul, map_smul]
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          uC, wC]; ring
    rw [hcoord t.1, hcoord t.2.1, hcoord t.2.2, det3_line_eq]
    simp [polyOf]
  have hpoly_ne : ∀ t ∈ triples, polyOf t ≠ 0 := fun t ht h0 ↦ by
    simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have hev := congrArg (fun p : Polynomial ℝ ↦ p.eval 0) h0
    rw [Polynomial.eval_zero] at hev
    have h0' := hpoly_eval t 0; rw [L.source] at h0'
    exact (basis_det_ne_zero_iff_linearIndependent b _).mpr
      (((isGenericLinearConfig_def ℝ _).mp htrans.1).2 ht.1 ht.2.1 ht.2.2) (h0'.symm.trans hev)
  let rootSet : Finset ℝ :=
    (triples.biUnion fun t ↦ (polyOf t).roots.toFinset).filter fun r ↦ 0 < r ∧ r < 1
  let ts : List ℝ := rootSet.sort (· ≤ ·)
  have hpair : ts.Pairwise (· < ·) :=
    ((rootSet.pairwise_sort (· ≤ ·)).and (rootSet.sort_nodup (· ≤ ·))).imp
      fun h ↦ lt_of_le_of_ne h.1 h.2
  have hmem : ∀ t ∈ ts, ((0 : unitInterval) : ℝ) < t ∧ t < ((1 : unitInterval) : ℝ) := fun t ht ↦ by
    simpa [rootSet] using (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp ht)).2
  have hroots : ∀ t : unitInterval, ((0 : unitInterval) : ℝ) < (t : ℝ) →
      (t : ℝ) < ((1 : unitInterval) : ℝ) →
      (¬ IsGenericLinearConfig ℝ (L t : I → W) ↔ (t : ℝ) ∈ ts) := fun t ht0 ht1 ↦ by
    rw [Finset.mem_sort]
    simp only [rootSet, Finset.mem_filter, Finset.mem_biUnion, Multiset.mem_toFinset]
    refine ⟨fun hng ↦ ⟨?_, ht0, ht1⟩, ?_⟩
    · have hex : ∃ i j k : I,
          i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ LinearIndependent ℝ ![L t i, L t j, L t k] := by
        by_contra hall; push Not at hall
        exact hng ((isGenericLinearConfig_def ℝ _).mpr ⟨(L t).isPairwiseLinearIndependent, hall⟩)
      rcases hex with ⟨i, j, k, hij, hjk, hik, hdep⟩
      have htr : (i, j, k) ∈ triples := by simp [triples, hij, hjk, hik]
      refine ⟨(i, j, k), htr, (Polynomial.mem_roots (hpoly_ne _ htr)).mpr ?_⟩
      rw [Polynomial.IsRoot.def, hpoly_eval (i, j, k) t]
      by_contra hnz; exact hdep ((basis_det_ne_zero_iff_linearIndependent b _).mp hnz)
    · rintro ⟨⟨tr, htr, hroot⟩, -, -⟩ hgen
      have hev : b.det ![L t tr.1, L t tr.2.1, L t tr.2.2] = 0 := by
        rw [← hpoly_eval tr t]; exact (Polynomial.mem_roots (hpoly_ne tr htr)).mp hroot
      simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and] at htr
      exact (basis_det_ne_zero_iff_linearIndependent b _).mpr
        (((isGenericLinearConfig_def ℝ _).mp hgen).2 htr.1 htr.2.1 htr.2.2) hev
  rcases exists_wallCrossingPath_of_transverse_line_aux b L hL htrans ts 0 1 (by norm_num)
      (by simpa [L.source] using htrans.1) (by simpa [L.target] using htrans.2.1)
      hpair hmem hroots with ⟨p, hp⟩
  have hcast : ∀ {u' v' : LinearConfigurationSpace ℝ W I} (hu' : u' = u) (hv' : v' = v)
      (q : WallCrossingPath u' v') {γ' : Path u' v'}, q.toPath.Homotopic γ' →
      ∃ p' : WallCrossingPath u v, p'.toPath.Homotopic (γ'.cast hu'.symm hv'.symm) := by
    intro u' v' hu' hv' q γ' hq; subst hu' hv'; exact ⟨q, hq⟩
  rcases hcast L.source L.target p hp with ⟨p', hp'⟩
  have hsub : (subPath L 0 1).cast L.source.symm L.target.symm = L := by
    apply Path.ext; funext t; change L (unitConvex t 0 1) = L t
    congr 1; ext; simp [unitConvex]
  rw [hsub] at hp'
  exact ⟨p', hp'⟩

end WallCrossingApproximation

variable {W I : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Transverse wall-crossing approximation in `dim_ℝ W = 3`** (Thom 1956; Manturov–Nikonov 2015,
Lemma 1): in any three-dimensional real normed vector space `W` (`Module.finrank ℝ W = 3`) and for
any finite indexing set `I`, every continuous path `γ : Path α₀ α₁` in
`LinearConfigurationSpace ℝ W I` between `ℝ`-generic configurations is path-homotopic relative to
`{0, 1}` to a transverse `WallCrossingPath α₀ α₁`. Proved under standard Lean axioms. -/
theorem exists_wallCrossingPath_homotopic [Finite I] (hW : Module.finrank ℝ W = 3)
    {α₀ α₁ : LinearConfigurationSpace ℝ W I}
    (hα₀ : IsGenericLinearConfig ℝ (α₀ : I → W))
    (hα₁ : IsGenericLinearConfig ℝ (α₁ : I → W))
    (γ : Path α₀ α₁) :
    ∃ p : WallCrossingPath α₀ α₁, p.toPath.Homotopic γ := by
  let _ : Fintype I := Fintype.ofFinite I
  by_cases hcard : Fintype.card I ≤ 2
  · rcases exists_wallCrossingPath_of_card_le_two hcard γ with ⟨p, hp⟩
    exact ⟨p, hp ▸ Path.Homotopic.refl γ⟩
  · have hcard3 : 3 ≤ Fintype.card I := by omega
    have _ : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_pos (by omega)
    let b : Module.Basis (Fin 3) ℝ W := (Module.finBasis ℝ W).reindex (finCongr hW)
    let γCoe : C(unitInterval, I → W) :=
      ⟨fun t ↦ (γ t : I → W), LinearConfigurationSpace.continuous_coe.comp γ.continuous⟩
    rcases (isCompact_range γCoe.continuous).exists_thickening_subset_open
        (isOpen_isPairwiseLinearIndependent b)
        (by rintro _ ⟨t, rfl⟩; exact (γ t).isPairwiseLinearIndependent) with ⟨δ, hδ, hthick⟩
    rcases Metric.isOpen_iff.mp (isOpen_isGenericLinearConfig b) (α₀ : I → W) hα₀ with
      ⟨r₀, hr₀, hball₀⟩
    rcases Metric.isOpen_iff.mp (isOpen_isGenericLinearConfig b) (α₁ : I → W) hα₁ with
      ⟨r₁, hr₁, hball₁⟩
    let ε : ℝ := min (δ / 4) (min (r₀ / 2) (r₁ / 2))
    have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have h2ε_lt_δ : 2 * ε < δ := by linarith [min_le_left (δ / 4) (min (r₀ / 2) (r₁ / 2))]
    have h2ε_le_r₀ : 2 * ε ≤ r₀ := by
      linarith [(min_le_right (δ / 4) _).trans (min_le_left (r₀ / 2) (r₁ / 2))]
    have h2ε_le_r₁ : 2 * ε ≤ r₁ := by
      linarith [(min_le_right (δ / 4) _).trans (min_le_right (r₀ / 2) (r₁ / 2))]
    rcases Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous γCoe.continuous) ε hε with ⟨η, hη, hη_unif⟩
    rcases exists_nat_gt (1 / η) with ⟨M, hM⟩
    let N : ℕ := max 2 M
    have hN2 : 2 ≤ N := le_max_left 2 M
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hinv_lt_η : 1 / (N : ℝ) < η := (div_lt_iff₀ hNpos).mpr (by
      have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 2 M
      have := (div_lt_iff₀ hη).mp (lt_of_lt_of_le hM hMN); linarith)
    have hstep_dist : ∀ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) →
        ‖γCoe s - γCoe t‖ < ε := fun s t hst ↦ by
      simpa [dist_eq_norm] using hη_unif (show dist s t < η from lt_of_le_of_lt hst hinv_lt_η)
    let gridPt (k : ℕ) : unitInterval :=
      if hk : k ≤ N then ⟨(k : ℝ) / (N : ℝ), ⟨div_nonneg (Nat.cast_nonneg k) hNpos.le,
        (div_le_one hNpos).mpr (by exact_mod_cast hk)⟩⟩ else 1
    have hgridPt_0 : gridPt 0 = 0 := by ext; simp [gridPt]
    have hgridPt_N : gridPt N = 1 := by ext; simp [gridPt, div_self hNpos.ne']
    have hgrid1_gen : IsGenericLinearConfig ℝ (γCoe (gridPt 1)) := by
      apply hball₀; rw [Metric.mem_ball, dist_eq_norm,
        show (α₀ : I → W) = γCoe (gridPt 0) by simp [hgridPt_0, γCoe, γ.source]]
      have h1N : (1 : ℕ) ≤ N := by omega
      exact lt_of_lt_of_le (hstep_dist _ _ (by simp [gridPt, h1N])) (by linarith)
    let vertSub : ℕ → { v : I → W // IsGenericLinearConfig ℝ v } :=
      Nat.rec ⟨(α₀ : I → W), hα₀⟩ fun k prev ↦
        if hk0 : k = 0 then ⟨γCoe (gridPt 1), hgrid1_gen⟩
        else if hkN : k + 1 < N then
          let ex := exists_transverse_in_ball b hcard3 prev.2 (γCoe (gridPt (k + 1))) hε
          ⟨ex.choose, ex.choose_spec.2.2.1⟩
        else ⟨(α₁ : I → W), hα₁⟩
    let mkConfig (v : I → W) (hv : IsPairwiseLinearIndependent ℝ v) :
        LinearConfigurationSpace ℝ W I :=
      ⟨v, ((isPairwiseLinearIndependent_def ℝ v).mp hv).1,
        ((isPairwiseLinearIndependent_def ℝ v).mp hv).2⟩
    let V (k : ℕ) : LinearConfigurationSpace ℝ W I :=
      mkConfig (vertSub k).1 ((isGenericLinearConfig_def ℝ _).mp (vertSub k).2).1
    have hV0 : V 0 = α₀ := by ext i; rfl
    have hVN : V N = α₁ := by
      obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      have hm0 : m ≠ 0 := by omega
      have hmN : ¬ (m + 1 < N) := by omega
      ext i; change (vertSub N).1 i = α₁ i; rw [hm]; simp [vertSub, hm0, hmN]
    have hV_dist : ∀ k, k ≤ N → ‖(V k : I → W) - γCoe (gridPt k)‖ < ε := by
      intro k hk
      cases k with
      | zero =>
          rw [show (V 0 : I → W) = γCoe (gridPt 0) by simp [hV0, hgridPt_0, γCoe, γ.source],
            sub_self, norm_zero]; exact hε
      | succ m =>
          by_cases hm0 : m = 0
          · subst hm0
            change ‖(V 1 : I → W) - γCoe (gridPt 1)‖ < ε
            rw [show (V 1 : I → W) = γCoe (gridPt 1) by ext i; simp [V, mkConfig, vertSub],
              sub_self, norm_zero]; exact hε
          · by_cases hmN : m + 1 < N
            · change ‖(vertSub (m + 1)).1 - γCoe (gridPt (m + 1))‖ < ε
              simp only [vertSub, hm0, ↓reduceDIte, hmN]
              exact (exists_transverse_in_ball b hcard3 (vertSub m).2
                (γCoe (gridPt (m + 1))) hε).choose_spec.1
            · rw [show m + 1 = N by omega,
                show (V N : I → W) = γCoe (gridPt N) by simp [hVN, hgridPt_N, γCoe, γ.target],
                sub_self, norm_zero]; exact hε
    have hV_trans : ∀ k, 1 ≤ k → k + 1 < N → IsTransversePair b (V k : I → W) (V (k + 1) : I → W) :=
      fun k hk1 hkN ↦ by
        have hk0 : k ≠ 0 := by omega
        change IsTransversePair b (vertSub k).1 (vertSub (k + 1)).1
        simp only [vertSub, hk0, ↓reduceDIte, hkN]
        exact (exists_transverse_in_ball b hcard3 (vertSub k).2
          (γCoe (gridPt (k + 1))) hε).choose_spec.2
    have hthick_ball : ∀ (s : unitInterval) (v : I → W), ‖v - γCoe s‖ < δ →
        IsPairwiseLinearIndependent ℝ v := fun s v hv ↦
      hthick (Metric.mem_thickening_iff.mpr ⟨γCoe s, ⟨s, rfl⟩, by simpa [dist_eq_norm] using hv⟩)
    have hconv_norm : ∀ {u₀ u₁ c : I → W} {r : ℝ} (t : unitInterval),
        ‖u₀ - c‖ < r → ‖u₁ - c‖ < r → ‖((1 - (t : ℝ)) • u₀ + (t : ℝ) • u₁) - c‖ < r := by
      intro u₀ u₁ c r t h0 h1
      rw [show ((1 - (t : ℝ)) • u₀ + (t : ℝ) • u₁) - c =
          (1 - (t : ℝ)) • (u₀ - c) + (t : ℝ) • (u₁ - c) by ext i; simp [smul_sub]; module]
      calc ‖(1 - (t : ℝ)) • (u₀ - c) + (t : ℝ) • (u₁ - c)‖
          ≤ ‖(1 - (t : ℝ)) • (u₀ - c)‖ + ‖(t : ℝ) • (u₁ - c)‖ := norm_add_le _ _
        _ = (1 - (t : ℝ)) * ‖u₀ - c‖ + (t : ℝ) * ‖u₁ - c‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
              Real.norm_of_nonneg t.2.1]
        _ < (1 - (t : ℝ)) * r + (t : ℝ) * r := by
            by_cases ht0 : (t : ℝ) = 0
            · simp [ht0, h0]
            · by_cases ht1 : (t : ℝ) = 1
              · simp [ht1, h1]
              · nlinarith [lt_of_le_of_ne t.2.1 (Ne.symm ht0),
                  sub_pos.mpr (lt_of_le_of_ne t.2.2 ht1)]
        _ = r := by ring
    let bridge (k : ℕ) (hk : k ≤ N) : Path (γ (gridPt k)) (V k) :=
      { toFun := fun t ↦
          mkConfig ((1 - (t : ℝ)) • (γ (gridPt k) : I → W) + (t : ℝ) • (V k : I → W))
            (hthick_ball (gridPt k) _ (hconv_norm t (by simp [γCoe, hδ])
              ((hV_dist k hk).trans (by linarith))))
        continuous_toFun := LinearConfigurationSpace.continuous_iff.mpr fun i ↦ by
          change Continuous fun t : unitInterval ↦ (1 - (t : ℝ)) • γ (gridPt k) i + (t : ℝ) • V k i
          fun_prop
        source' := by ext i; change (1 - (0 : ℝ)) • γ (gridPt k) i + (0 : ℝ) • V k i = _; simp
        target' := by ext i; change (1 - (1 : ℝ)) • γ (gridPt k) i + (1 : ℝ) • V k i = _; simp }
    have hseg_dist : ∀ (k : ℕ) (hk : k < N) (u : unitInterval),
        ‖((1 - (u : ℝ)) • (V k : I → W) + (u : ℝ) • (V (k + 1) : I → W)) -
          γCoe (unitConvex u (gridPt k) (gridPt (k + 1)))‖ < δ := fun k hk u ↦ by
      let s := unitConvex u (gridPt k) (gridPt (k + 1))
      have hgk : (gridPt k : ℝ) = (k : ℝ) / (N : ℝ) := by simp [gridPt, Nat.le_of_lt hk]
      have hgk1 : (gridPt (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by simp [gridPt, hk]
      have hd1 : |(s : ℝ) - (gridPt k : ℝ)| ≤ 1 / (N : ℝ) := by
        rw [show (s : ℝ) - (gridPt k : ℝ) = (u : ℝ) * (1 / (N : ℝ)) by
          change (1 - (u : ℝ)) * (gridPt k : ℝ) + (u : ℝ) * (gridPt (k + 1) : ℝ) -
            (gridPt k : ℝ) = _; rw [hgk, hgk1]; push_cast; ring,
          abs_of_nonneg (mul_nonneg u.2.1 (div_nonneg zero_le_one hNpos.le))]
        exact mul_le_of_le_one_left (div_nonneg zero_le_one hNpos.le) u.2.2
      have hd2 : |(s : ℝ) - (gridPt (k + 1) : ℝ)| ≤ 1 / (N : ℝ) := by
        rw [abs_sub_comm, show (gridPt (k + 1) : ℝ) - (s : ℝ) = (1 - (u : ℝ)) * (1 / (N : ℝ)) by
          change (gridPt (k + 1) : ℝ) - ((1 - (u : ℝ)) * (gridPt k : ℝ) +
            (u : ℝ) * (gridPt (k + 1) : ℝ)) = _; rw [hgk, hgk1]; push_cast; ring,
          abs_of_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) (div_nonneg zero_le_one hNpos.le))]
        exact mul_le_of_le_one_left (div_nonneg zero_le_one hNpos.le) (by linarith [u.2.1])
      refine hconv_norm u ?_ ?_
      · calc ‖(V k : I → W) - γCoe s‖
            ≤ ‖(V k : I → W) - γCoe (gridPt k)‖ + ‖γCoe (gridPt k) - γCoe s‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le ((V k : I → W) - γCoe (gridPt k))
                (γCoe (gridPt k) - γCoe s)
          _ < ε + ε := add_lt_add (hV_dist k (Nat.le_of_lt hk))
              (by rw [norm_sub_rev]; exact hstep_dist s (gridPt k) hd1)
          _ < δ := by linarith
      · calc ‖(V (k + 1) : I → W) - γCoe s‖
            ≤ ‖(V (k + 1) : I → W) - γCoe (gridPt (k + 1))‖ +
                ‖γCoe (gridPt (k + 1)) - γCoe s‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le
                ((V (k + 1) : I → W) - γCoe (gridPt (k + 1))) (γCoe (gridPt (k + 1)) - γCoe s)
          _ < ε + ε := add_lt_add (hV_dist (k + 1) hk)
              (by rw [norm_sub_rev]; exact hstep_dist s (gridPt (k + 1)) hd2)
          _ < δ := by linarith
    let lineSeg (k : ℕ) (hk : k < N) : Path (V k) (V (k + 1)) :=
      { toFun := fun u ↦
          mkConfig ((1 - (u : ℝ)) • (V k : I → W) + (u : ℝ) • (V (k + 1) : I → W))
            (hthick_ball (unitConvex u (gridPt k) (gridPt (k + 1))) _ (hseg_dist k hk u))
        continuous_toFun := LinearConfigurationSpace.continuous_iff.mpr fun i ↦ by
          change Continuous fun u : unitInterval ↦ (1 - (u : ℝ)) • V k i + (u : ℝ) • V (k + 1) i
          fun_prop
        source' := by ext i; change (1 - (0 : ℝ)) • V k i + (0 : ℝ) • V (k + 1) i = _; simp
        target' := by ext i; change (1 - (1 : ℝ)) • V k i + (1 : ℝ) • V (k + 1) i = _; simp }
    have hsquare : ∀ (k : ℕ) (hk : k < N),
        ((subPath γ (gridPt k) (gridPt (k + 1))).trans (bridge (k + 1) hk)).Homotopic
          ((bridge k (Nat.le_of_lt hk)).trans (lineSeg k hk)) := fun k hk ↦ by
      let Q : C(unitInterval × unitInterval, LinearConfigurationSpace ℝ W I) :=
        { toFun := fun us ↦
            mkConfig ((1 - (us.2 : ℝ)) • (γ (unitConvex us.1 (gridPt k) (gridPt (k + 1))) : I → W) +
                (us.2 : ℝ) • ((1 - (us.1 : ℝ)) • (V k : I → W) + (us.1 : ℝ) • (V (k + 1) : I → W)))
              (hthick_ball (unitConvex us.1 (gridPt k) (gridPt (k + 1))) _
                (hconv_norm us.2 (by simp [γCoe, hδ]) (hseg_dist k hk us.1)))
          continuous_toFun := LinearConfigurationSpace.continuous_iff.mpr fun i ↦ by
            have hγu : Continuous fun us : unitInterval × unitInterval ↦
                γ (unitConvex us.1 (gridPt k) (gridPt (k + 1))) i :=
              (LinearConfigurationSpace.continuous_eval i).comp
                (γ.continuous.comp (continuous_unitConvex.comp
                  (continuous_fst.prodMk (continuous_const.prodMk continuous_const))))
            have h1 : Continuous fun us : unitInterval × unitInterval ↦ (us.1 : ℝ) :=
              continuous_subtype_val.comp continuous_fst
            have h2 : Continuous fun us : unitInterval × unitInterval ↦ (us.2 : ℝ) :=
              continuous_subtype_val.comp continuous_snd
            exact ((continuous_const.sub h2).smul hγu).add
              (h2.smul (((continuous_const.sub h1).smul continuous_const).add
                (h1.smul continuous_const))) }
      have hc0 : unitConvex 0 (gridPt k) (gridPt (k + 1)) = gridPt k := by ext; simp [unitConvex]
      have hc1 : unitConvex 1 (gridPt k) (gridPt (k + 1)) = gridPt (k + 1) := by
        ext; simp [unitConvex]
      refine squareBoundary_homotopic_of_eq Q _ _ _ _
        (fun u ↦ by ext i; change γ (unitConvex u _ _) i = (1 - (0 : ℝ)) • _ + (0 : ℝ) • _; simp)
        (fun s ↦ by
          ext i; change (1 - (s : ℝ)) • γ (gridPt (k + 1)) i + (s : ℝ) • V (k + 1) i =
            (1 - (s : ℝ)) • γ (unitConvex 1 (gridPt k) (gridPt (k + 1))) i +
              (s : ℝ) • ((1 - (1 : ℝ)) • V k i + (1 : ℝ) • V (k + 1) i)
          simp [hc1])
        (fun s ↦ by
          ext i; change (1 - (s : ℝ)) • γ (gridPt k) i + (s : ℝ) • V k i =
            (1 - (s : ℝ)) • γ (unitConvex 0 (gridPt k) (gridPt (k + 1))) i +
              (s : ℝ) • ((1 - (0 : ℝ)) • V k i + (0 : ℝ) • V (k + 1) i)
          simp [hc0])
        (fun u ↦ by ext i; change (1 - (u : ℝ)) • V k i + (u : ℝ) • V (k + 1) i =
          (1 - (1 : ℝ)) • _ + (1 : ℝ) • _; simp)
    have hstep_wc : ∀ (k : ℕ) (hk : k < N),
        ∃ w : WallCrossingPath (V k) (V (k + 1)), w.toPath.Homotopic (lineSeg k hk) := fun k hk ↦ by
      by_cases hk0 : k = 0
      · subst hk0
        have hseg : IsGenericSegment (lineSeg 0 hk) := by
          rw [isGenericSegment_def]
          intro u; apply hball₀; rw [Metric.mem_ball, dist_eq_norm]
          have h1 : ‖(V 1 : I → W) - (α₀ : I → W)‖ < r₀ := by
            rw [show (V 1 : I → W) = γCoe (gridPt 1) by ext i; simp [V, mkConfig, vertSub],
              show (α₀ : I → W) = γCoe (gridPt 0) by simp [hgridPt_0, γCoe, γ.source]]
            have h1N : (1 : ℕ) ≤ N := by omega
            exact lt_of_lt_of_le (hstep_dist _ _ (by simp [gridPt, h1N])) (by linarith)
          exact hconv_norm u (by simp [hV0, hr₀]) h1
        exact ⟨.generic (lineSeg 0 hk) hseg, by rw [WallCrossingPath.toPath_generic]⟩
      · by_cases hkLast : k + 1 = N
        · have hseg : IsGenericSegment (lineSeg k hk) := by
            rw [isGenericSegment_def]
            intro u; apply hball₁; rw [Metric.mem_ball, dist_eq_norm]
            have hVk : ‖(V k : I → W) - (α₁ : I → W)‖ < r₁ := by
              rw [show (α₁ : I → W) = γCoe (gridPt N) by simp [hgridPt_N, γCoe, γ.target]]
              have hst : |(gridPt k : ℝ) - (gridPt N : ℝ)| ≤ 1 / (N : ℝ) := by
                have hgk : (gridPt k : ℝ) = (k : ℝ) / (N : ℝ) := by simp [gridPt, Nat.le_of_lt hk]
                have hgkN : (gridPt N : ℝ) = ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
                  rw [hgridPt_N, hkLast, div_self hNpos.ne']; rfl
                rw [hgk, hgkN]; push_cast
                rw [show (k : ℝ) / (N : ℝ) - ((k : ℝ) + 1) / (N : ℝ) = -(1 / (N : ℝ)) by ring,
                  abs_neg, abs_of_nonneg (div_nonneg zero_le_one hNpos.le)]
              calc ‖(V k : I → W) - γCoe (gridPt N)‖
                  ≤ ‖(V k : I → W) - γCoe (gridPt k)‖ + ‖γCoe (gridPt k) - γCoe (gridPt N)‖ := by
                    simpa [sub_add_sub_cancel] using norm_add_le
                      ((V k : I → W) - γCoe (gridPt k)) (γCoe (gridPt k) - γCoe (gridPt N))
                _ < ε + ε := add_lt_add (hV_dist k (Nat.le_of_lt hk)) (hstep_dist _ _ hst)
                _ ≤ r₁ := by linarith
            exact hconv_norm u hVk (by rw [hkLast, hVN, sub_self, norm_zero]; exact hr₁)
          exact ⟨.generic (lineSeg k hk) hseg, by rw [WallCrossingPath.toPath_generic]⟩
        · exact exists_wallCrossingPath_of_transverse_line b (lineSeg k hk) (fun _ _ ↦ rfl)
            (hV_trans k (by omega) (by omega))
    have htail : ∀ (d k : ℕ) (hk : k + d = N),
        ∃ p : WallCrossingPath (V k) (V N),
          p.toPath.Homotopic ((bridge k (by omega)).symm.trans
            ((subPath γ (gridPt k) (gridPt N)).trans (bridge N le_rfl))) := by
      intro d
      induction d with
      | zero =>
          intro k hk
          have hkN : k = N := by omega
          subst hkN
          have hseg : IsGenericSegment (Path.refl (V N)) := by
            rw [isGenericSegment_def]; exact fun _ ↦ (vertSub N).2
          refine ⟨.generic (Path.refl (V N)) hseg, ?_⟩
          rw [WallCrossingPath.toPath_generic, subPath_self_eq_refl]
          exact (Path.Homotopic.symm_trans (bridge N le_rfl)).symm.trans
            ((Path.Homotopic.refl _).hcomp ⟨(Path.Homotopy.reflTrans (bridge N le_rfl)).symm⟩)
      | succ d ih =>
          intro k hk
          have hklt : k < N := by omega
          rcases hstep_wc k hklt with ⟨wk, hwk⟩
          rcases ih (k + 1) (by omega) with ⟨p', hp'⟩
          refine ⟨wk.trans p', ?_⟩
          rw [WallCrossingPath.toPath_trans]
          have hass : ((subPath γ (gridPt k) (gridPt (k + 1))).trans
              ((subPath γ (gridPt (k + 1)) (gridPt N)).trans (bridge N le_rfl))).Homotopic
              (((subPath γ (gridPt k) (gridPt (k + 1))).trans
                (subPath γ (gridPt (k + 1)) (gridPt N))).trans (bridge N le_rfl)) :=
            ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩
          exact ((hwk.hcomp hp').trans
            (path_telescope_step (bridge k (Nat.le_of_lt hklt)) (bridge (k + 1) hklt)
              (subPath γ (gridPt k) (gridPt (k + 1))) (lineSeg k hklt)
              ((subPath γ (gridPt (k + 1)) (gridPt N)).trans (bridge N le_rfl))
              (hsquare k hklt))).trans
            ((Path.Homotopic.refl _).hcomp (hass.trans
              ((subPath_trans_homotopic γ (gridPt k) (gridPt (k + 1)) (gridPt N)).hcomp
                (Path.Homotopic.refl _))))
    rcases htail N 0 (by omega) with ⟨pN, hpN⟩
    have hpt0 : γ (gridPt 0) = V 0 := by rw [hgridPt_0, γ.source, hV0]
    have hptN : γ (gridPt N) = V N := by rw [hgridPt_N, γ.target, hVN]
    have hfin : ∀ {u' v' : LinearConfigurationSpace ℝ W I} (hu' : u' = α₀) (hv' : v' = α₁)
        (q : WallCrossingPath u' v')
        (b0 : Path (γ (gridPt 0)) u') (hb0 : ∀ t, b0 t = u')
        (bN : Path (γ (gridPt N)) v') (hbN : ∀ t, bN t = v')
        (hq : q.toPath.Homotopic (b0.symm.trans ((subPath γ (gridPt 0) (gridPt N)).trans bN))),
        ∃ p : WallCrossingPath α₀ α₁, p.toPath.Homotopic γ := by
      intro u' v' hu' hv' q b0 hb0 bN hbN hq
      subst hu' hv'
      have hcast0 : γ (gridPt 0) = u' := by rw [hgridPt_0, γ.source]
      have hcast1 : γ (gridPt N) = v' := by rw [hgridPt_N, γ.target]
      have hsub : subPath γ (gridPt 0) (gridPt N) = γ.cast hcast0 hcast1 := by
        apply Path.ext; funext t; change γ (unitConvex t (gridPt 0) (gridPt N)) = γ t
        congr 1; ext; simp [hgridPt_0, hgridPt_N, unitConvex]
      have hfin' : ∀ {a0 a1 : LinearConfigurationSpace ℝ W I} (ha0 : a0 = u') (ha1 : a1 = v')
          (b0' : Path a0 u') (hb0' : ∀ t, b0' t = u')
          (bN' : Path a1 v') (hbN' : ∀ t, bN' t = v')
          (g' : Path a0 a1) (hg' : g' = γ.cast ha0 ha1),
          (b0'.symm.trans (g'.trans bN')).Homotopic γ := by
        intro a0 a1 ha0 ha1 b0' hb0' bN' hbN' g' hg'
        subst ha0 ha1
        rw [show b0' = Path.refl a0 from Path.ext (funext hb0'),
          show bN' = Path.refl a1 from Path.ext (funext hbN'), hg']
        exact ⟨(Path.Homotopy.reflTrans _).trans (Path.Homotopy.transRefl γ)⟩
      exact ⟨q, hq.trans (hfin' hcast0 hcast1 b0 hb0 bN hbN _ hsub)⟩
    exact hfin hV0 hVN pN (bridge 0 (Nat.zero_le N))
      (fun t ↦ by
        ext i; change (1 - (t : ℝ)) • γ (gridPt 0) i + (t : ℝ) • V 0 i = V 0 i
        rw [hpt0]; module)
      (bridge N le_rfl)
      (fun t ↦ by
        ext i; change (1 - (t : ℝ)) • γ (gridPt N) i + (t : ℝ) • V N i = V N i
        rw [hptN]; module)
      hpN

/-- **Cerf wall-crossing completeness in `dim_ℝ W = 3`** (Cerf 1970; Manturov–Nikonov 2015,
Theorem 1): in any three-dimensional real normed vector space `W` (`Module.finrank ℝ W = 3`) and for
any finite indexing set `I`, two transverse wall-crossing paths `p, q : WallCrossingPath α₀ α₁`
whose underlying continuous paths `p.toPath` and `q.toPath` are path-homotopic relative to `{0, 1}`
in `LinearConfigurationSpace ℝ W I` are related by `WallCrossingHomotopic p q`. -/
megatheorem wallCrossingHomotopic_of_toPath_homotopic [Finite I] (hW : Module.finrank ℝ W = 3)
    {α₀ α₁ : LinearConfigurationSpace ℝ W I}
    (p q : WallCrossingPath α₀ α₁)
    (h : p.toPath.Homotopic q.toPath) :
    WallCrossingHomotopic p q

/-- In `dim_ℝ W = 3`, two wall-crossing paths are related by `WallCrossingHomotopic` if and only if
their underlying continuous paths are path-homotopic relative to `{0, 1}` in
`LinearConfigurationSpace ℝ W I`. -/
@[megatheorem_corollary]
theorem wallCrossingHomotopic_iff_toPath_homotopic [Finite I] (hW : Module.finrank ℝ W = 3)
    {α₀ α₁ : LinearConfigurationSpace ℝ W I}
    (p q : WallCrossingPath α₀ α₁) :
    WallCrossingHomotopic p q ↔ p.toPath.Homotopic q.toPath :=
  ⟨WallCrossingHomotopic.toPath_homotopic, wallCrossingHomotopic_of_toPath_homotopic hW p q⟩

/-- Every continuous path `β : Path L₀ L₁` in `OrderedConfigurationSpace (ℙ ℝ W) I` (`dim_ℝ W = 3`)
between generic projective configurations lifts from any initial unit-sphere lift
`u₀ : SphereLift L₀` to a path-homotopic `WallCrossingPath` in `LinearConfigurationSpace ℝ W I`. -/
theorem exists_lifted_wallCrossingPath_of_projectivePath [Finite I] (hW : Module.finrank ℝ W = 3)
    {L₀ L₁ : OrderedConfigurationSpace (ℙ ℝ W) I}
    (hL₀ : IsGenericProjectiveConfig L₀) (hL₁ : IsGenericProjectiveConfig L₁)
    (β : Path L₀ L₁) (u₀ : SphereLift L₀) :
    ∃ p : WallCrossingPath u₀.toLinearConfig (terminalSphereLift β u₀).toLinearConfig,
      p.toPath.Homotopic (liftProjectiveConfigPath β u₀) :=
  exists_wallCrossingPath_homotopic hW
    (u₀.isGenericLinearConfig_toLinearConfig_iff.mpr hL₀)
    ((terminalSphereLift β u₀).isGenericLinearConfig_toLinearConfig_iff.mpr hL₁)
    (liftProjectiveConfigPath β u₀)

/-- Endpoint-preserving homotopic projective braids `β₁, β₂ : Path L₀ L₁` in
`OrderedConfigurationSpace (ℙ ℝ W) I` (`dim_ℝ W = 3`) induce wall-crossing-homotopic lifted
approximations from any common initial unit-sphere lift `u₀ : SphereLift L₀`. -/
@[megatheorem_corollary]
theorem wallCrossingHomotopic_of_projectivePath_homotopic [Finite I] (hW : Module.finrank ℝ W = 3)
    {L₀ L₁ : OrderedConfigurationSpace (ℙ ℝ W) I}
    {β₁ β₂ : Path L₀ L₁} (hβ : β₁.Homotopic β₂) (u₀ : SphereLift L₀)
    {p₁ : WallCrossingPath u₀.toLinearConfig (terminalSphereLift β₁ u₀).toLinearConfig}
    {p₂ : WallCrossingPath u₀.toLinearConfig (terminalSphereLift β₂ u₀).toLinearConfig}
    (hp₁ : p₁.toPath.Homotopic (liftProjectiveConfigPath β₁ u₀))
    (hp₂ : p₂.toPath.Homotopic (liftProjectiveConfigPath β₂ u₀)) :
    WallCrossingHomotopic
      (p₁.castRight (congrArg SphereLift.toLinearConfig
        (terminalSphereLift_eq_of_homotopic hβ u₀)))
      p₂ := by
  have hterm : terminalSphereLift β₁ u₀ = terminalSphereLift β₂ u₀ :=
    terminalSphereLift_eq_of_homotopic hβ u₀
  have hlift := liftProjectiveConfigPath_homotopic_of_homotopic hβ u₀
  have hp₁_cast :
      (p₁.castRight (congrArg SphereLift.toLinearConfig hterm)).toPath.Homotopic
        ((liftProjectiveConfigPath β₁ u₀).cast rfl
          (congrArg SphereLift.toLinearConfig hterm).symm) := by
    rw [WallCrossingPath.toPath_castRight]
    exact pathHomotopic_castRight hp₁ (congrArg SphereLift.toLinearConfig hterm)
  exact wallCrossingHomotopic_of_toPath_homotopic hW _ p₂ ((hp₁_cast.trans hlift).trans hp₂.symm)

end

end Topology
