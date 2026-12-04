/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.Analysis.Convex.RegionBetween
public import TauCeti.Geometry.RealAlgebraic.Projection.Delineability
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.Analysis.Convex.ClusterSet
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Topology.Algebra.Polynomial.Root.Extension
import TauCeti.Topology.Homeomorph.RegionBetween

/-!
# Bounded Root Stacks and Semialgebraic Cell Helpers

This module provides auxiliary convex-geometric, sheared-coordinate, and root-stack constructions
used in the inductive proof of compact semialgebraic triangulation for complement Lefschetz:

## Main declarations

* Intrinsic interior helpers: `convex_intrinsicInterior`, `closure_intrinsicInterior_eq`,
  `nonempty_intrinsicInterior_convexHull_face`.
* Sheared coordinates and projections: `shearLinearEquiv`, `shearHomeomorph`,
  `shearLinearEquiv_apply_zero`, `shearHomeomorph_apply_zero`, `shearHomeomorph_apply`,
  `eval_shearHomeomorph`, `isSemialgebraic_fst_preimage_shear`.
* Monotone interval decomposition, subcomplex extraction, and cell homeomorphisms:
  `exists_forall_eq_of_strictMono_connected`, `eq_or_mem_Ioo_of_strictMono`,
  `eq_or_mem_Ioo_between_of_strictMono`, `CellIdx`, `finite_cellIdx`,
  `subcomplexOfOpenSimplexCompatible`, `space_subcomplexOfOpenSimplexCompatible`,
  `exists_cellHomeomorph_graph`, `exists_cellHomeomorph_band`.
* Bounded root stacks from Collins delineability: `BoundedStack`,
  `exists_boundedStack_of_collins`.
-/

public section

noncomputable section

open Set Filter Topology Metric Geometry MvPolynomial TauCeti
open scoped Pointwise

namespace AlgebraicGeometry.BoundedRootStack

/-! ### Intrinsic interior helpers for convex sets and simplices -/

/-- The intrinsic interior of a convex set is convex. -/
lemma convex_intrinsicInterior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) : Convex ℝ (intrinsicInterior ℝ C) := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hy
  rcases hb.eq_or_lt with rfl | hb'
  · have ha1 : a = 1 := by linarith
    simpa [ha1] using hx
  exact hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
    (subset_intrinsicClosure (intrinsicInterior_subset hy)) ⟨a, b, ha', hb', hab, rfl⟩

/-- The closure of the intrinsic interior of a closed convex set with nonempty intrinsic interior
equals the set itself. -/
lemma closure_intrinsicInterior_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) (hCl : IsClosed C) (hne : (intrinsicInterior ℝ C).Nonempty) :
    closure (intrinsicInterior ℝ C) = C := by
  apply Subset.antisymm (closure_minimal intrinsicInterior_subset hCl)
  intro y hy
  obtain ⟨x₀, hx₀⟩ := hne
  have hseg : openSegment ℝ x₀ y ⊆ intrinsicInterior ℝ C :=
    hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx₀
      (subset_intrinsicClosure hy)
  let u : ℕ → E := fun k ↦ ((k + 2 : ℝ)⁻¹) • x₀ + (1 - (k + 2 : ℝ)⁻¹) • y
  have hu_mem : ∀ k : ℕ, u k ∈ intrinsicInterior ℝ C := fun k ↦ by
    have hk : (0 : ℝ) < (k + 2 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    have hk1 : (k + 2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact hseg ⟨(k + 2 : ℝ)⁻¹, 1 - (k + 2 : ℝ)⁻¹, hk, by linarith, by ring, rfl⟩
  have hinv : Tendsto (fun k : ℕ ↦ ((k + 2 : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu_lim : Tendsto u atTop (𝓝 y) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k + 2 : ℝ)⁻¹) • x₀) atTop (𝓝 ((0 : ℝ) • x₀)) :=
      hinv.smul_const x₀
    have h2 : Tendsto (fun k : ℕ ↦ (1 - (k + 2 : ℝ)⁻¹) • y) atTop (𝓝 ((1 - (0 : ℝ)) • y)) :=
      (tendsto_const_nhds.sub hinv).smul_const y
    simpa [u] using h1.add h2
  exact mem_closure_of_tendsto hu_lim (Eventually.of_forall hu_mem)

/-- The intrinsic interior of any face of a geometric simplicial complex is nonempty. -/
lemma nonempty_intrinsicInterior_convexHull_face {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : SimplicialComplex ℝ E) {ρ : Finset E} (hρ : ρ ∈ L.faces) :
    (intrinsicInterior ℝ (convexHull ℝ (ρ : Set E))).Nonempty := by
  let : Nonempty ↥(ρ : Set E) := (L.nonempty_of_mem_faces hρ).to_subtype
  have hcent := (L.indep hρ).centroid_mem_intrinsicInterior_convexHull
  rw [Subtype.range_coe_subtype] at hcent
  exact ⟨_, hcent⟩

/-! ### Sheared coordinates and elementary helpers -/

section Helpers

/-- Linear equivalence `(Fin n → ℝ) × ℝ ≃ₗ[ℝ] (Fin (n + 1) → ℝ)` realizing the shear
`(y, t) ↦ Fin.cons t (y + t • a)`. -/
@[expose]
def shearLinearEquiv {n : ℕ} (a : Fin n → ℝ) :
    ((Fin n → ℝ) × ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun p := Fin.cons p.2 (p.1 + p.2 • a)
  invFun z := (Fin.tail z - z 0 • a, z 0)
  map_add' p q := by
    ext k
    cases k using Fin.cases with
    | zero => simp
    | succ j => simp [add_smul]; ring
  map_smul' c p := by
    ext k
    cases k using Fin.cases with
    | zero => simp
    | succ j => simp [mul_smul]; ring
  left_inv p := by
    ext j
    · simp
    · simp
  right_inv z := by
    ext k
    cases k using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.tail]

/-- The shear linear equivalence as a homeomorphism. -/
@[expose]
def shearHomeomorph {n : ℕ} (a : Fin n → ℝ) :
    ((Fin n → ℝ) × ℝ) ≃ₜ (Fin (n + 1) → ℝ) :=
  (shearLinearEquiv a).toContinuousLinearEquiv.toHomeomorph

/-- Evaluating the shear linear equivalence at coordinate `0` recovers the height coordinate `t`. -/
@[simp]
theorem shearLinearEquiv_apply_zero {n : ℕ} (a : Fin n → ℝ) (y : Fin n → ℝ) (t : ℝ) :
    shearLinearEquiv a (y, t) 0 = t := rfl

/-- Evaluating the shear homeomorphism at coordinate `0` recovers the height coordinate `t`. -/
@[simp]
theorem shearHomeomorph_apply_zero {n : ℕ} (a : Fin n → ℝ) (y : Fin n → ℝ) (t : ℝ) :
    shearHomeomorph a (y, t) 0 = t := rfl

/-- Coordinate formula for `shearHomeomorph` in terms of `Fin.insertNth` at index `0`. -/
lemma shearHomeomorph_apply {n : ℕ} (a : Fin n → ℝ) (y : Fin n → ℝ) (t : ℝ) :
    shearHomeomorph a (y, t) = (0 : Fin (n + 1)).insertNth t (y + t • a) := by
  ext k
  cases k using Fin.cases with
  | zero => simp [shearHomeomorph, shearLinearEquiv]
  | succ j => simp [shearHomeomorph, shearLinearEquiv]

/-- Evaluating a multivariate polynomial along `shearHomeomorph a (y, t)` equals evaluating the
sheared univariate polynomial `shearToPolynomial 0 a p` at `t` with coefficients evaluated at `y`.
-/
lemma eval_shearHomeomorph {n : ℕ} (a : Fin n → ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ)
    (y : Fin n → ℝ) (t : ℝ) :
    MvPolynomial.eval (shearHomeomorph a (y, t)) p =
      Polynomial.eval₂ (MvPolynomial.eval y) t (shearToPolynomial 0 a p) := by
  rw [shearHomeomorph_apply, eval₂_shearToPolynomial]

/-- Pulling back a semialgebraic subset of `ℝⁿ⁺¹` along the shear and forgetting the height
coordinate yields a semialgebraic subset of `ℝⁿ`. -/
lemma isSemialgebraic_fst_preimage_shear {n : ℕ} (a : Fin n → ℝ)
    {B : Set (Fin (n + 1) → ℝ)} (hB : IsSemialgebraic B) :
    IsSemialgebraic (Prod.fst '' (shearHomeomorph a ⁻¹' B)) := by
  let q : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ :=
    Fin.cons (X 0) fun j ↦ X j.succ + C (a j) * X 0
  have hq : ∀ z : Fin (n + 1) → ℝ,
      (fun k ↦ MvPolynomial.eval z (q k)) = shearHomeomorph a (Fin.tail z, z 0) := by
    intro z
    ext k
    cases k using Fin.cases with
    | zero => simp [q, shearHomeomorph, shearLinearEquiv]
    | succ j => simp [q, shearHomeomorph, shearLinearEquiv, Fin.tail, mul_comm]
  have hpre : IsSemialgebraic
      {z : Fin (n + 1) → ℝ | shearHomeomorph a (Fin.tail z, z 0) ∈ B} := by
    have h := hB.preimage_eval q
    convert h using 1
    ext z
    simp [hq z]
  have himg := HasSemialgebraicProjections.isSemialgebraic_image_tail hpre
  convert himg using 1
  ext y
  simp only [mem_image, mem_preimage, mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨w, t, hBt, rfl⟩
    exact ⟨Fin.cons t w, by simpa using hBt, by simp⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Fin.tail z, z 0, hz, rfl⟩

/-- Joint continuity of evaluating a polynomial in `MvPolynomial (Fin n) ℝ` along a continuous map
`g : S → (Fin n → ℝ)`. -/
private lemma continuousOn_eval_map_mvPolynomial {n : ℕ} {S : Set (Fin n → ℝ)}
    (g : S → (Fin n → ℝ)) (hg : Continuous g) (q : Polynomial (MvPolynomial (Fin n) ℝ)) :
    ContinuousOn
      (fun z : (Fin n → ℝ) × ℝ ↦
        ((@dite _ (z.1 ∈ S) (Classical.propDecidable _)
          (fun hz ↦ q.map (MvPolynomial.eval (g ⟨z.1, hz⟩)))
          (fun _ ↦ 0) : Polynomial ℝ)).eval z.2)
      (S ×ˢ (univ : Set ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let hsum : (S ×ˢ (univ : Set ℝ) : Set ((Fin n → ℝ) × ℝ)) → ℝ := fun z ↦
    ∑ i ∈ Finset.range (q.natDegree + 1),
      MvPolynomial.eval (g ⟨z.1.1, z.2.1⟩) (q.coeff i) * z.1.2 ^ i
  have hcont : Continuous hsum := by
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have h1 : Continuous fun z : (S ×ˢ (univ : Set ℝ) : Set ((Fin n → ℝ) × ℝ)) ↦
        MvPolynomial.eval (g ⟨z.1.1, z.2.1⟩) (q.coeff i) :=
      (MvPolynomial.continuous_eval (q.coeff i)).comp
        (hg.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk fun z ↦ z.2.1))
    have h2 : Continuous fun z : (S ×ˢ (univ : Set ℝ) : Set ((Fin n → ℝ) × ℝ)) ↦ z.1.2 ^ i :=
      (continuous_snd.comp continuous_subtype_val).pow i
    exact h1.mul h2
  refine hcont.congr fun z ↦ ?_
  have hz1 : z.1.1 ∈ S := z.2.1
  change (∑ i ∈ Finset.range (q.natDegree + 1),
      MvPolynomial.eval (g ⟨z.1.1, hz1⟩) (q.coeff i) * z.1.2 ^ i) =
    ((@dite _ (z.1.1 ∈ S) (Classical.propDecidable _)
      (fun hz ↦ q.map (MvPolynomial.eval (g ⟨z.1.1, hz⟩)))
      (fun _ ↦ 0) : Polynomial ℝ)).eval z.1.2
  simp only [hz1, ↓reduceDIte, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]

/-- If `f : Fin (k + 1) → X → ℝ` is continuous and pointwise strictly increasing on a connected
space `X`, and `g : X → ℝ` is continuous and pointwise takes values among `f j x`, then `g`
coincides with a single `f j`. -/
lemma exists_forall_eq_of_strictMono_connected {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] {k : ℕ} {f : Fin (k + 1) → X → ℝ} (hf : ∀ j, Continuous (f j))
    (hmono : ∀ x, StrictMono fun j ↦ f j x) {g : X → ℝ} (hg : Continuous g)
    (hmem : ∀ x, ∃ j, f j x = g x) :
    ∃ j : Fin (k + 1), ∀ x, f j x = g x := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
  obtain ⟨j₀, hj₀⟩ := hmem x₀
  let E : Set X := {x | f j₀ x = g x}
  have hcl : IsClosed E := isClosed_eq (hf j₀) hg
  have hcompl : Eᶜ = ⋃ (j : Fin (k + 1)) (_ : j ≠ j₀), {x | f j x = g x} := by
    ext x
    simp only [E, mem_compl_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hne
      obtain ⟨j, hj⟩ := hmem x
      exact ⟨j, fun h ↦ hne (h ▸ hj), hj⟩
    · rintro ⟨j, hne, hj⟩ heq
      exact hne ((hmono x).injective (hj.trans heq.symm))
  have hopen : IsOpen E := by
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite fun j ↦
      isClosed_iUnion_of_finite fun _ ↦ isClosed_eq (hf j) hg
  have huniv : E = univ := IsClopen.eq_univ ⟨hcl, hopen⟩ ⟨x₀, hj₀⟩
  exact ⟨j₀, fun x ↦ by simpa [E] using huniv.ge (mem_univ x)⟩

/-- Given `v : Fin (k + 1) → ℝ`, every `t ∈ [v 0, v (Fin.last k)]` equals some `v j` or lies
strictly between `v j.castSucc` and `v j.succ`. -/
lemma eq_or_mem_Ioo_of_strictMono {k : ℕ} {v : Fin (k + 1) → ℝ}
    {t : ℝ} (hlo : v 0 ≤ t) (hhi : t ≤ v (Fin.last k)) :
    (∃ j : Fin (k + 1), t = v j) ∨
      (∃ j : Fin k, v j.castSucc < t ∧ t < v j.succ) := by
  by_cases heq : ∃ j : Fin (k + 1), t = v j
  · exact Or.inl heq
  · push Not at heq
    right
    let S : Finset (Fin (k + 1)) := Finset.univ.filter fun j ↦ v j < t
    have h0 : (0 : Fin (k + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo.lt_of_ne (heq 0).symm⟩
    let j₀ : Fin (k + 1) := S.max' ⟨0, h0⟩
    have hj₀S : j₀ ∈ S := Finset.max'_mem S ⟨0, h0⟩
    have hj₀lt : v j₀ < t := (Finset.mem_filter.mp hj₀S).2
    have hj₀ne : j₀ ≠ Fin.last k := by
      intro hlast
      rw [hlast] at hj₀lt
      exact hj₀lt.not_ge hhi
    have hj₀_lt_k : j₀.1 < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j₀.2)
      (fun h ↦ hj₀ne (Fin.ext h))
    let j : Fin k := ⟨j₀.1, hj₀_lt_k⟩
    have hj_cast : j.castSucc = j₀ := Fin.ext rfl
    refine ⟨j, hj_cast ▸ hj₀lt, ?_⟩
    by_contra hge
    push Not at hge
    have hlt' : v j.succ < t := hge.lt_of_ne (heq j.succ).symm
    have hmem' : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
    have hle' : j.succ ≤ j₀ := Finset.le_max' S j.succ hmem'
    have hle'' : j₀.1 + 1 ≤ j₀.1 := hle'
    omega

/-- Monotone helper: if `v : Fin (k + 1) → ℝ` is strictly increasing and `v a ≤ t ≤ v b` with
`a ≤ b`, then `t` equals `v j` for some `a ≤ j ≤ b`, or lies in `(v j.castSucc, v j.succ)` for
some `j` with `a ≤ j.castSucc` and `j.succ ≤ b`. -/
lemma eq_or_mem_Ioo_between_of_strictMono {k : ℕ} {v : Fin (k + 1) → ℝ} (hv : StrictMono v)
    {a b : Fin (k + 1)} {t : ℝ} (hlo : v a ≤ t) (hhi : t ≤ v b) :
    (∃ j : Fin (k + 1), a ≤ j ∧ j ≤ b ∧ t = v j) ∨
      (∃ j : Fin k, a ≤ j.castSucc ∧ j.succ ≤ b ∧ v j.castSucc < t ∧ t < v j.succ) := by
  have hlo0 : v 0 ≤ t := (hv.monotone (Fin.zero_le a)).trans hlo
  have hhi0 : t ≤ v (Fin.last k) := hhi.trans (hv.monotone (Fin.le_last b))
  rcases eq_or_mem_Ioo_of_strictMono hlo0 hhi0 with ⟨j, rfl⟩ | ⟨j, hlt1, hlt2⟩
  · exact Or.inl ⟨j, hv.le_iff_le.mp hlo, hv.le_iff_le.mp hhi, rfl⟩
  · refine Or.inr ⟨j, ?_, ?_, hlt1, hlt2⟩
    · by_contra hlt
      push Not at hlt
      have hsucc_le : j.succ ≤ a := by
        change j.1 + 1 ≤ a.1
        have hlt' : j.1 < a.1 := hlt
        omega
      exact (hlt2.trans_le ((hv.monotone hsucc_le).trans hlo)).false
    · by_contra hlt
      push Not at hlt
      have hb_le : b ≤ j.castSucc := Nat.le_of_lt_succ hlt
      exact ((hhi.trans (hv.monotone hb_le)).trans_lt hlt1).false

/-- Cell index over a triangulated base complex `K₁` with `k τ + 1` bounded sections over each
face `τ ∈ K₁.faces`. -/
inductive CellIdx {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K₁ : SimplicialComplex ℝ E) (k : K₁.faces → ℕ)
  /-- Graph cell over face `τ` corresponding to the `j`-th root section. -/
  | graph (τ : K₁.faces) (j : Fin (k τ + 1))
  /-- Open band cell over face `τ` between the `j`-th and `(j + 1)`-st root sections. -/
  | band (τ : K₁.faces) (j : Fin (k τ))
deriving DecidableEq

/-- If a simplicial complex `K₁` has finitely many faces, then the cell index type `CellIdx K₁ k`
is finite. -/
lemma finite_cellIdx {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K₁ : SimplicialComplex ℝ E}
    (hfin : K₁.faces.Finite) (k : K₁.faces → ℕ) : Finite (CellIdx K₁ k) := by
  let : Finite K₁.faces := hfin.to_subtype
  let e : CellIdx K₁ k ≃ (Σ τ : K₁.faces, Fin (k τ + 1)) ⊕ (Σ τ : K₁.faces, Fin (k τ)) :=
    { toFun := fun c ↦ match c with
        | .graph τ j => Sum.inl ⟨τ, j⟩
        | .band τ j => Sum.inr ⟨τ, j⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨τ, j⟩ => .graph τ j
        | Sum.inr ⟨τ, j⟩ => .band τ j
      left_inv := fun c ↦ by cases c <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }
  exact Finite.of_equiv _ e.symm

/-- Extract the closed subcomplex of a simplicial complex `L` consisting of faces whose open
simplices lie inside a closed subset `B'`. -/
@[expose]
def subcomplexOfOpenSimplexCompatible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : SimplicialComplex ℝ E) {B' : Set E} (hB'cl : IsClosed B') :
    SimplicialComplex ℝ E where
  faces := {ρ ∈ L.faces | intrinsicInterior ℝ (convexHull ℝ (ρ : Set E)) ⊆ B'}
  isRelLowerSet_faces := by
    intro ρ hρ
    refine ⟨L.nonempty_of_mem_faces hρ.1, fun τ hτρ hτne ↦ ?_⟩
    refine ⟨L.down_closed hρ.1 hτρ hτne, ?_⟩
    have hcl_int : convexHull ℝ (ρ : Set E) ⊆ B' := by
      have hsub := closure_minimal hρ.2 hB'cl
      have hcl_eq : closure (intrinsicInterior ℝ (convexHull ℝ (ρ : Set E))) =
          convexHull ℝ (ρ : Set E) :=
        closure_intrinsicInterior_eq (convex_convexHull ℝ _)
          (ρ.finite_toSet.isClosed_convexHull (𝕜 := ℝ))
          (nonempty_intrinsicInterior_convexHull_face L hρ.1)
      rwa [hcl_eq] at hsub
    exact intrinsicInterior_subset.trans
      ((convexHull_mono (Finset.coe_subset.mpr hτρ)).trans hcl_int)
  indep hρ := L.indep hρ.1
  inter_subset_convexHull hρ₁ hρ₂ := L.inter_subset_convexHull hρ₁.1 hρ₂.1

/-- The carrier space of `subcomplexOfOpenSimplexCompatible` equals `B'` whenever `B' ⊆ L.space`
is closed and compatible with the open simplices of `L`. -/
lemma space_subcomplexOfOpenSimplexCompatible {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : SimplicialComplex ℝ E) {B' : Set E} (hB'cl : IsClosed B') (hB'sub : B' ⊆ L.space)
    (hcompat : ∀ ρ ∈ L.faces,
      intrinsicInterior ℝ (convexHull ℝ (ρ : Set E)) ⊆ B' ∨
        Disjoint (intrinsicInterior ℝ (convexHull ℝ (ρ : Set E))) B') :
    (subcomplexOfOpenSimplexCompatible L hB'cl).space = B' := by
  ext x
  constructor
  · intro hx
    obtain ⟨ρ, hρ, hxρ⟩ := SimplicialComplex.mem_space_iff.mp hx
    have hcl_int : convexHull ℝ (ρ : Set E) ⊆ B' := by
      have hsub := closure_minimal hρ.2 hB'cl
      have hcl_eq : closure (intrinsicInterior ℝ (convexHull ℝ (ρ : Set E))) =
          convexHull ℝ (ρ : Set E) :=
        closure_intrinsicInterior_eq (convex_convexHull ℝ _)
          (ρ.finite_toSet.isClosed_convexHull (𝕜 := ℝ))
          (nonempty_intrinsicInterior_convexHull_face L hρ.1)
      rwa [hcl_eq] at hsub
    exact hcl_int hxρ
  · intro hx
    obtain ⟨ρ, hρ, hxρ⟩ := (L.existsUnique_mem_intrinsicInterior (hB'sub hx)).exists
    have hρB' : intrinsicInterior ℝ (convexHull ℝ (ρ : Set E)) ⊆ B' :=
      (hcompat ρ hρ).resolve_right fun hdisj ↦ Set.disjoint_left.mp hdisj hxρ hx
    exact SimplicialComplex.mem_space_iff.mpr ⟨ρ, ⟨hρ, hρB'⟩, intrinsicInterior_subset hxρ⟩

/-- Cell homeomorphism between two graphs over the same base `C`, preserving the graph over any
subset `U ⊆ C`. -/
lemma exists_cellHomeomorph_graph {E : Type*} [TopologicalSpace E]
    {C U : Set E} {a c : E → ℝ} (ha : ContinuousOn a C) (hc : ContinuousOn c C) :
    ∃ e : (C.graphOn a : Set (E × ℝ)) ≃ₜ (C.graphOn c : Set (E × ℝ)),
      ∀ z : C.graphOn a, (z : E × ℝ) ∈ U.graphOn a ↔ (e z : E × ℝ) ∈ U.graphOn c := by
  let f : C.graphOn a → C.graphOn c := fun z ↦
    ⟨(z.1.1, c z.1.1), mem_graphOn.mpr ⟨(mem_graphOn.mp z.2).1, rfl⟩⟩
  let g : C.graphOn c → C.graphOn a := fun z ↦
    ⟨(z.1.1, a z.1.1), mem_graphOn.mpr ⟨(mem_graphOn.mp z.2).1, rfl⟩⟩
  have hf_cont : Continuous f := by
    refine ((continuous_fst.comp continuous_subtype_val).prodMk ?_).subtype_mk _
    exact (continuousOn_iff_continuous_domRestrict.mp hc).comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk fun z ↦ (mem_graphOn.mp z.2).1)
  have hg_cont : Continuous g := by
    refine ((continuous_fst.comp continuous_subtype_val).prodMk ?_).subtype_mk _
    exact (continuousOn_iff_continuous_domRestrict.mp ha).comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk fun z ↦ (mem_graphOn.mp z.2).1)
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := fun z ↦ Subtype.ext <| Prod.ext rfl (mem_graphOn.mp z.2).2
    right_inv := fun z ↦ Subtype.ext <| Prod.ext rfl (mem_graphOn.mp z.2).2
    continuous_toFun := hf_cont
    continuous_invFun := hg_cont }, fun z ↦ ?_⟩
  change (z : E × ℝ) ∈ U.graphOn a ↔ (f z : E × ℝ) ∈ U.graphOn c
  simp only [f, mem_graphOn, (mem_graphOn.mp z.2).2, and_true]

/-- Cell homeomorphism between two closed bands over the same base `C` with matching collapse loci,
preserving the open band over any `U ⊆ C` on which both bands are strictly nondegenerate. -/
lemma exists_cellHomeomorph_band {E : Type*} [TopologicalSpace E]
    {C U : Set E} {a b c d : E → ℝ}
    (ha : ContinuousOn a C) (hb : ContinuousOn b C)
    (hc : ContinuousOn c C) (hd : ContinuousOn d C)
    (hab : ∀ x ∈ C, a x ≤ b x) (hcd : ∀ x ∈ C, c x ≤ d x)
    (hcollapse : ∀ x ∈ C, a x = b x ↔ c x = d x)
    (hUab : ∀ x ∈ U, a x < b x) (hUcd : ∀ x ∈ U, c x < d x) :
    ∃ e : (closedRegionBetween a b C : Set (E × ℝ)) ≃ₜ (closedRegionBetween c d C : Set (E × ℝ)),
      ∀ z : closedRegionBetween a b C,
        (z : E × ℝ) ∈ regionBetween a b U ↔ (e z : E × ℝ) ∈ regionBetween c d U := by
  let a' : C → ℝ := fun x ↦ a x.1
  let b' : C → ℝ := fun x ↦ b x.1
  let c' : C → ℝ := fun x ↦ c x.1
  let d' : C → ℝ := fun x ↦ d x.1
  let e₀ := (Homeomorph.refl C).closedRegionBetween a' b' c' d'
    (continuousOn_iff_continuous_domRestrict.mp ha)
    (continuousOn_iff_continuous_domRestrict.mp hb)
    (continuousOn_iff_continuous_domRestrict.mp hc)
    (continuousOn_iff_continuous_domRestrict.mp hd)
    (fun x ↦ hab x.1 x.2) (fun x ↦ hcd x.1 x.2) (fun x ↦ hcollapse x.1 x.2)
  let drop₁ : (closedRegionBetween a' b' univ : Set (C × ℝ)) ≃ₜ
      (closedRegionBetween a b C : Set (E × ℝ)) :=
    { toFun := fun p ↦ ⟨(p.1.1.1, p.1.2),
        mem_closedRegionBetween.mpr ⟨p.1.1.2, (mem_closedRegionBetween.mp p.2).2⟩⟩
      invFun := fun p ↦ ⟨(⟨p.1.1, (mem_closedRegionBetween.mp p.2).1⟩, p.1.2),
        mem_closedRegionBetween.mpr ⟨mem_univ _, (mem_closedRegionBetween.mp p.2).2⟩⟩
      left_inv := fun p ↦ Subtype.ext <| Prod.ext (Subtype.ext rfl) rfl
      right_inv := fun p ↦ Subtype.ext <| Prod.ext rfl rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        (((continuous_fst.comp continuous_subtype_val).subtype_mk
            fun p ↦ (mem_closedRegionBetween.mp p.2).1).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _ }
  let drop₂ : (closedRegionBetween c' d' univ : Set (C × ℝ)) ≃ₜ
      (closedRegionBetween c d C : Set (E × ℝ)) :=
    { toFun := fun p ↦ ⟨(p.1.1.1, p.1.2),
        mem_closedRegionBetween.mpr ⟨p.1.1.2, (mem_closedRegionBetween.mp p.2).2⟩⟩
      invFun := fun p ↦ ⟨(⟨p.1.1, (mem_closedRegionBetween.mp p.2).1⟩, p.1.2),
        mem_closedRegionBetween.mpr ⟨mem_univ _, (mem_closedRegionBetween.mp p.2).2⟩⟩
      left_inv := fun p ↦ Subtype.ext <| Prod.ext (Subtype.ext rfl) rfl
      right_inv := fun p ↦ Subtype.ext <| Prod.ext rfl rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        (((continuous_fst.comp continuous_subtype_val).subtype_mk
            fun p ↦ (mem_closedRegionBetween.mp p.2).1).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _ }
  let e : (closedRegionBetween a b C : Set (E × ℝ)) ≃ₜ
      (closedRegionBetween c d C : Set (E × ℝ)) :=
    (drop₁.symm.trans e₀).trans drop₂
  refine ⟨e, fun z ↦ ?_⟩
  have he_val : (e z : E × ℝ) =
      (z.1.1, c z.1.1 + (z.1.2 - a z.1.1) / (b z.1.1 - a z.1.1) * (d z.1.1 - c z.1.1)) := by
    have h2 : (e₀ (drop₁.symm z) : C × ℝ) =
        regionBetweenMap (Homeomorph.refl C) a' b' c' d' (drop₁.symm z) :=
      Homeomorph.coe_closedRegionBetween_apply (Homeomorph.refl C) a' b' c' d' _ _ _ _ _ _ _
        (drop₁.symm z)
    change ((e₀ (drop₁.symm z) : C × ℝ).1.1, (e₀ (drop₁.symm z) : C × ℝ).2) = _
    rw [h2]
    simp [regionBetweenMap_fst, regionBetweenMap_snd, a', b', c', d', drop₁]
  rw [he_val]
  simp only [regionBetween, mem_ofPred_eq, mem_Ioo]
  refine and_congr_right fun hxU ↦ ?_
  have hba : 0 < b z.1.1 - a z.1.1 := sub_pos.mpr (hUab z.1.1 hxU)
  have hdc : 0 < d z.1.1 - c z.1.1 := sub_pos.mpr (hUcd z.1.1 hxU)
  constructor
  · rintro ⟨h1, h2⟩
    have hq0 : 0 < (z.1.2 - a z.1.1) / (b z.1.1 - a z.1.1) := div_pos (sub_pos.mpr h1) hba
    have hq1 : (z.1.2 - a z.1.1) / (b z.1.1 - a z.1.1) < 1 :=
      (div_lt_one hba).mpr (by linarith)
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    have hq0 : 0 < (z.1.2 - a z.1.1) / (b z.1.1 - a z.1.1) := by nlinarith
    have hq1 : (z.1.2 - a z.1.1) / (b z.1.1 - a z.1.1) < 1 := by nlinarith
    have h1' : 0 < z.1.2 - a z.1.1 := (div_pos_iff_of_pos_right hba).mp hq0
    have h2' : z.1.2 - a z.1.1 < b z.1.1 - a z.1.1 := (div_lt_one hba).mp hq1
    exact ⟨by linarith, by linarith⟩

end Helpers

/-! ### Bounded root stacks from Collins delineability -/

section RootStack

/-- Bounded root stack over a simplex `s` with endpoints `-M` and `M`. -/
structure BoundedStack {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (s : Finset E) (M : ℝ) where
  /-- Number of vertical bands (one less than the number of root sections). -/
  count : ℕ
  /-- Positivity of the band count (at least two bounding sections `-M` and `M`). -/
  pos : 0 < count
  /-- Ordered family of continuous root sections over `convexHull ℝ s`. -/
  fn : Fin (count + 1) → E → ℝ
  /-- Each root section is continuous on the closed simplex `convexHull ℝ s`. -/
  cont : ∀ j, ContinuousOn (fn j) (convexHull ℝ (s : Set E))
  /-- The root sections are strictly increasing at every point of the intrinsic interior of
  `convexHull ℝ s`. -/
  strictMono_int : ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)),
    StrictMono fun j ↦ fn j x
  /-- The root sections are monotonically nondecreasing at every point of `convexHull ℝ s`. -/
  mono_hull : ∀ x ∈ convexHull ℝ (s : Set E), Monotone fun j ↦ fn j x
  /-- The lowest section equals the constant `-M` on `convexHull ℝ s`. -/
  lo : ∀ x ∈ convexHull ℝ (s : Set E), fn 0 x = -M
  /-- The highest section equals the constant `M` on `convexHull ℝ s`. -/
  hi : ∀ x ∈ convexHull ℝ (s : Set E), fn (Fin.last count) x = M

/-- Given a Collins delineation of a polynomial family `G` (containing `X + M` and `X - M`, with
every member specializing to a nonzero polynomial everywhere) over the open simplex `U_s` of a face
`s ∈ K₀.faces`, extract a `BoundedStack s M` whose sections extend continuously to `convexHull ℝ s`
and on whose open sections and open bands every `q ∈ G` is sign-invariant. -/
lemma exists_boundedStack_of_collins {n : ℕ}
    (K₀ : SimplicialComplex ℝ (Fin n → ℝ)) {B₀ : Set (Fin n → ℝ)} (Φ₀ : K₀.space ≃ₜ B₀)
    {M : ℝ} (hMpos : 0 < M)
    {G : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}
    (hpLo : Polynomial.X + Polynomial.C (MvPolynomial.C M) ∈ G)
    (hpHi : Polynomial.X - Polynomial.C (MvPolynomial.C M) ∈ G)
    (hG_ne : ∀ q ∈ G, ∀ y : Fin n → ℝ, q.map (MvPolynomial.eval y) ≠ 0)
    (s : K₀.faces)
    (hproj : ∀ a ∈ G.collinsProjection,
      ∀ x y : intrinsicInterior ℝ (convexHull ℝ (s.1 : Set (Fin n → ℝ))),
        MvPolynomial.eval (Φ₀ ⟨x.1, K₀.convexHull_subset_space s.2
          (intrinsicInterior_subset x.2)⟩ : Fin n → ℝ) a = 0 ↔
        MvPolynomial.eval (Φ₀ ⟨y.1, K₀.convexHull_subset_space s.2
          (intrinsicInterior_subset y.2)⟩ : Fin n → ℝ) a = 0) :
    ∃ st : BoundedStack s.1 M,
      (∀ (j : Fin (st.count + 1)),
        ∃ q : G, ∀ x (hx : x ∈ convexHull ℝ (s.1 : Set (Fin n → ℝ))),
          (q.1.map (MvPolynomial.eval (Φ₀ ⟨x, K₀.convexHull_subset_space s.2 hx⟩ :
            Fin n → ℝ))).eval (st.fn j x) = 0) ∧
      (∀ (q : G) (x : Fin n → ℝ)
        (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s.1 : Set (Fin n → ℝ))))
        (t : ℝ), t ∈ Icc (-M) M →
        (q.1.map (MvPolynomial.eval (Φ₀ ⟨x, K₀.convexHull_subset_space s.2
          (intrinsicInterior_subset hx)⟩ : Fin n → ℝ))).eval t = 0 →
        ∃ j : Fin (st.count + 1), st.fn j x = t) ∧
      (∀ (q : G) (j : Fin (st.count + 1)),
        SignInvariant (fun z : (Fin n → ℝ) × ℝ ↦
          @dite _ (z.1 ∈ K₀.space) (Classical.propDecidable _)
            (fun hz ↦ (q.1.map (MvPolynomial.eval (Φ₀ ⟨z.1, hz⟩ : Fin n → ℝ))).eval z.2)
            (fun _ ↦ 0))
          ((intrinsicInterior ℝ (convexHull ℝ (s.1 : Set (Fin n → ℝ)))).graphOn (st.fn j))) ∧
      (∀ (q : G) (j : Fin st.count),
        SignInvariant (fun z : (Fin n → ℝ) × ℝ ↦
          @dite _ (z.1 ∈ K₀.space) (Classical.propDecidable _)
            (fun hz ↦ (q.1.map (MvPolynomial.eval (Φ₀ ⟨z.1, hz⟩ : Fin n → ℝ))).eval z.2)
            (fun _ ↦ 0))
          (regionBetween (st.fn j.castSucc) (st.fn j.succ)
            (intrinsicInterior ℝ (convexHull ℝ (s.1 : Set (Fin n → ℝ)))))) := by
  classical
  let H_s : Set (Fin n → ℝ) := convexHull ℝ (s.1 : Set (Fin n → ℝ))
  let U_s : Set (Fin n → ℝ) := intrinsicInterior ℝ H_s
  have hH_s_conv : Convex ℝ H_s := convex_convexHull ℝ _
  have hH_s_cl : IsClosed H_s := s.1.finite_toSet.isClosed_convexHull (𝕜 := ℝ)
  have hU_s_conv : Convex ℝ U_s := convex_intrinsicInterior hH_s_conv
  have hU_s_ne : U_s.Nonempty := nonempty_intrinsicInterior_convexHull_face K₀ s.2
  have hU_s_cl : closure U_s = H_s :=
    closure_intrinsicInterior_eq hH_s_conv hH_s_cl hU_s_ne
  let : PreconnectedSpace U_s :=
    isPreconnected_iff_preconnectedSpace.mp hU_s_conv.isPreconnected
  let φ : U_s → MvPolynomial (Fin n) ℝ →+* ℝ := fun x ↦
    MvPolynomial.eval (Φ₀ ⟨x.1, K₀.convexHull_subset_space s.2
      (intrinsicInterior_subset x.2)⟩ : Fin n → ℝ)
  have hφ_cont : ∀ a ∈ G.collinsProjection, Continuous fun x : U_s ↦ φ x a := fun a _ ↦
    (MvPolynomial.continuous_eval a).comp
      (continuous_subtype_val.comp (Φ₀.continuous.comp
        (continuous_subtype_val.subtype_mk fun x ↦
          K₀.convexHull_subset_space s.2 (intrinsicInterior_subset x.2))))
  obtain ⟨D⟩ := nonempty_delineation_of_collinsProjection φ hφ_cont hproj
  -- Identify the constant root sections `-M` and `M`.
  obtain ⟨x₀, hx₀⟩ := hU_s_ne
  let x₀' : U_s := ⟨x₀, hx₀⟩
  let pLo : Polynomial (MvPolynomial (Fin n) ℝ) :=
    Polynomial.X + Polynomial.C (MvPolynomial.C M)
  let pHi : Polynomial (MvPolynomial (Fin n) ℝ) :=
    Polynomial.X - Polynomial.C (MvPolynomial.C M)
  have hpLo_map : ∀ y : Fin n → ℝ,
      pLo.map (MvPolynomial.eval y) = Polynomial.X + Polynomial.C M :=
    fun y ↦ by simp [pLo, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  have hpHi_map : ∀ y : Fin n → ℝ,
      pHi.map (MvPolynomial.eval y) = Polynomial.X - Polynomial.C M :=
    fun y ↦ by simp [pHi, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  obtain ⟨i_lo, hi_lo₀⟩ := D.exists_root_eq ⟨pLo, hpLo⟩ x₀' (hG_ne pLo hpLo _) (-M) (by
    change (pLo.map (φ x₀')).eval (-M) = 0
    simp [φ, hpLo_map])
  have hi_lo_mult : 0 < D.multiplicity ⟨pLo, hpLo⟩ i_lo :=
    (D.multiplicity_pos_iff x₀').mpr ⟨hG_ne pLo hpLo _, by
      change (pLo.map (φ x₀')).eval (D.root i_lo x₀') = 0
      simp [φ, hpLo_map, hi_lo₀]⟩
  have hi_lo : ∀ x : U_s, D.root i_lo x = -M := by
    intro x
    have hrt := ((D.multiplicity_pos_iff x).mp hi_lo_mult).2
    change (pLo.map (φ x)).eval (D.root i_lo x) = 0 at hrt
    simp only [φ, hpLo_map, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hrt
    linarith
  obtain ⟨i_hi, hi_hi₀⟩ := D.exists_root_eq ⟨pHi, hpHi⟩ x₀' (hG_ne pHi hpHi _) M (by
    change (pHi.map (φ x₀')).eval M = 0
    simp [φ, hpHi_map])
  have hi_hi_mult : 0 < D.multiplicity ⟨pHi, hpHi⟩ i_hi :=
    (D.multiplicity_pos_iff x₀').mpr ⟨hG_ne pHi hpHi _, by
      change (pHi.map (φ x₀')).eval (D.root i_hi x₀') = 0
      simp [φ, hpHi_map, hi_hi₀]⟩
  have hi_hi : ∀ x : U_s, D.root i_hi x = M := by
    intro x
    have hrt := ((D.multiplicity_pos_iff x).mp hi_hi_mult).2
    change (pHi.map (φ x)).eval (D.root i_hi x) = 0 at hrt
    simp only [φ, hpHi_map, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hrt
    linarith
  have hlo_lt_hi : i_lo < i_hi := by
    refine (D.strictMono_root x₀').lt_iff_lt.mp ?_
    rw [hi_lo x₀', hi_hi x₀']
    linarith
  let k : ℕ := i_hi.1 - i_lo.1
  have hk_pos : 0 < k := Nat.sub_pos_of_lt hlo_lt_hi
  let idx : Fin (k + 1) → Fin D.count := fun j ↦ ⟨i_lo.1 + j.1, by omega⟩
  have hidx_mono : StrictMono idx := fun a b hab ↦ by
    change i_lo.1 + a.1 < i_lo.1 + b.1
    omega
  have hidx_zero : idx 0 = i_lo := Fin.ext (by simp [idx])
  have hidx_last : idx (Fin.last k) = i_hi := Fin.ext (by
    change i_lo.1 + k = i_hi.1
    omega)
  -- Raw functions on `U_s` and their continuous extensions to `H_s`.
  let fRaw : Fin (k + 1) → (Fin n → ℝ) → ℝ := fun j x ↦
    if hx : x ∈ U_s then D.root (idx j) ⟨x, hx⟩ else 0
  let fn : Fin (k + 1) → (Fin n → ℝ) → ℝ := fun j ↦ extendFrom U_s (fRaw j)
  let gH : H_s → (Fin n → ℝ) := fun x ↦
    (Φ₀ ⟨x.1, K₀.convexHull_subset_space s.2 x.2⟩ : Fin n → ℝ)
  have hgH_cont : Continuous gH :=
    continuous_subtype_val.comp (Φ₀.continuous.comp
      (continuous_subtype_val.subtype_mk fun x ↦ K₀.convexHull_subset_space s.2 x.2))
  have hfRaw_cont : ∀ j, ContinuousOn (fRaw j) U_s := by
    intro j
    rw [continuousOn_iff_continuous_domRestrict]
    exact (D.continuous_root (idx j)).congr fun x ↦ by simp [fRaw, x.2]
  have hfRaw_bdd : ∀ j, Bornology.IsBounded (fRaw j '' U_s) := by
    intro j
    refine (isCompact_Icc (a := -M) (b := M)).isBounded.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [fRaw, hx, ↓reduceDIte, mem_Icc]
    have h1 : D.root (idx 0) ⟨x, hx⟩ ≤ D.root (idx j) ⟨x, hx⟩ :=
      (D.strictMono_root ⟨x, hx⟩).monotone (hidx_mono.monotone (Fin.zero_le j))
    have h2 : D.root (idx j) ⟨x, hx⟩ ≤ D.root (idx (Fin.last k)) ⟨x, hx⟩ :=
      (D.strictMono_root ⟨x, hx⟩).monotone (hidx_mono.monotone (Fin.le_last j))
    rw [hidx_zero, hi_lo] at h1
    rw [hidx_last, hi_hi] at h2
    exact ⟨h1, h2⟩
  -- For each `j`, pick `q_j ∈ G` vanishing on `D.root (idx j)` and extend continuously to `H_s`.
  choose qj hqj_pos using fun j : Fin (k + 1) ↦ D.exists_multiplicity_pos (idx j)
  have hfn_cont : ∀ j, ContinuousOn (fn j) H_s := by
    intro j
    let Pj : (Fin n → ℝ) → Polynomial ℝ := fun x ↦
      @dite _ (x ∈ H_s) (Classical.propDecidable _)
        (fun hx ↦ (qj j).1.map (MvPolynomial.eval (gH ⟨x, hx⟩)))
        (fun _ ↦ 0)
    have hPj_cont : ContinuousOn (fun z : (Fin n → ℝ) × ℝ ↦ (Pj z.1).eval z.2)
        (closure U_s ×ˢ univ) := by
      rw [hU_s_cl]
      exact continuousOn_eval_map_mvPolynomial gH hgH_cont (qj j).1
    have hPj_root : ∀ y ∈ U_s, (Pj y).eval (fRaw j y) = 0 := by
      intro y hy
      have hyH : y ∈ H_s := intrinsicInterior_subset hy
      have hrt := ((D.multiplicity_pos_iff ⟨y, hy⟩).mp (hqj_pos j)).2
      simpa [Pj, hyH, fRaw, hy, φ, gH] using hrt
    have hPj_ne : ∀ x ∈ closure U_s, Pj x ≠ 0 := by
      intro x hx
      rw [hU_s_cl] at hx
      simp only [Pj, hx, ↓reduceDIte]
      exact hG_ne (qj j).1 (qj j).2 _
    rw [← hU_s_cl]
    exact continuousOn_extendFrom_of_polynomial_root hPj_cont (hfRaw_cont j) hPj_root
      (hfRaw_bdd j) hPj_ne (fun x _ ↦ hU_s_conv.isPreconnectedApproachAt x)
  have hfn_eq_raw : ∀ j x (hx : x ∈ U_s), fn j x = D.root (idx j) ⟨x, hx⟩ := by
    intro j x hx
    have := extendFrom_extends (hfRaw_cont j) x hx
    simpa [fn, fRaw, hx] using this
  have hfn_strict : ∀ x ∈ U_s, StrictMono fun j ↦ fn j x := by
    intro x hx a b hab
    dsimp only
    rw [hfn_eq_raw a x hx, hfn_eq_raw b x hx]
    exact D.strictMono_root ⟨x, hx⟩ (hidx_mono hab)
  have hfn_mono : ∀ x ∈ H_s, Monotone fun j ↦ fn j x := by
    intro x hx a b hab
    have hcl : IsClosed {y ∈ H_s | fn a y ≤ fn b y} :=
      hH_s_cl.isClosed_le (hfn_cont a) (hfn_cont b)
    have hsub : U_s ⊆ {y ∈ H_s | fn a y ≤ fn b y} := fun y hy ↦
      ⟨intrinsicInterior_subset hy, (hfn_strict y hy).monotone hab⟩
    exact (closure_minimal hsub hcl (hU_s_cl.symm ▸ hx)).2
  have hfn_lo : ∀ x ∈ H_s, fn 0 x = -M := by
    intro x hx
    have hcl : IsClosed {y ∈ H_s | fn 0 y = -M} :=
      hH_s_cl.isClosed_eq (hfn_cont 0) continuousOn_const
    have hsub : U_s ⊆ {y ∈ H_s | fn 0 y = -M} := fun y hy ↦ by
      refine ⟨intrinsicInterior_subset hy, ?_⟩
      rw [hfn_eq_raw 0 y hy, hidx_zero, hi_lo]
    exact (closure_minimal hsub hcl (hU_s_cl.symm ▸ hx)).2
  have hfn_hi : ∀ x ∈ H_s, fn (Fin.last k) x = M := by
    intro x hx
    have hcl : IsClosed {y ∈ H_s | fn (Fin.last k) y = M} :=
      hH_s_cl.isClosed_eq (hfn_cont (Fin.last k)) continuousOn_const
    have hsub : U_s ⊆ {y ∈ H_s | fn (Fin.last k) y = M} := fun y hy ↦ by
      refine ⟨intrinsicInterior_subset hy, ?_⟩
      rw [hfn_eq_raw (Fin.last k) y hy, hidx_last, hi_hi]
    exact (closure_minimal hsub hcl (hU_s_cl.symm ▸ hx)).2
  refine ⟨⟨k, hk_pos, fn, hfn_cont, hfn_strict, hfn_mono, hfn_lo, hfn_hi⟩, ?_, ?_, ?_, ?_⟩
  · -- Each section `fn j` solves `qj j` on all of `H_s`.
    intro j
    refine ⟨qj j, fun x hx ↦ ?_⟩
    change x ∈ H_s at hx
    let Pj : (Fin n → ℝ) → Polynomial ℝ := fun y ↦
      @dite _ (y ∈ H_s) (Classical.propDecidable _)
        (fun hy ↦ (qj j).1.map (MvPolynomial.eval (gH ⟨y, hy⟩)))
        (fun _ ↦ 0)
    have hPj_cont : ContinuousOn (fun z : (Fin n → ℝ) × ℝ ↦ (Pj z.1).eval z.2)
        (closure U_s ×ˢ univ) := by
      rw [hU_s_cl]
      exact continuousOn_eval_map_mvPolynomial gH hgH_cont (qj j).1
    have hPj_root : ∀ y ∈ U_s, (Pj y).eval (fRaw j y) = 0 := by
      intro y hy
      have hyH : y ∈ H_s := intrinsicInterior_subset hy
      have hrt := ((D.multiplicity_pos_iff ⟨y, hy⟩).mp (hqj_pos j)).2
      simpa [Pj, hyH, fRaw, hy, φ, gH] using hrt
    have hev := eval_extendFrom_eq_zero hPj_cont (hfRaw_cont j) hPj_root
      (hU_s_cl.symm ▸ hfn_cont j) (hU_s_cl.symm ▸ hx)
    simpa [Pj, hx, gH, fn] using hev
  · -- Every root in `[-M, M]` over `U_s` is hit by some `fn j`.
    intro q x hx t ht hrt
    obtain ⟨i, hi⟩ := D.exists_root_eq q ⟨x, hx⟩ (hG_ne q.1 q.2 _) t hrt
    have hge : i_lo ≤ i :=
      (D.strictMono_root ⟨x, hx⟩).le_iff_le.mp (by rw [hi_lo, hi]; exact ht.1)
    have hle : i ≤ i_hi :=
      (D.strictMono_root ⟨x, hx⟩).le_iff_le.mp (by rw [hi, hi_hi]; exact ht.2)
    let j : Fin (k + 1) := ⟨i.1 - i_lo.1, by omega⟩
    have hij : idx j = i := Fin.ext (by change i_lo.1 + (i.1 - i_lo.1) = i.1; omega)
    exact ⟨j, by dsimp only; rw [hfn_eq_raw j x hx, hij, hi]⟩
  · -- Sign-invariance on sections over `U_s`.
    intro q j
    have hsi := D.signInvariant_sectionSet q (idx j)
    have himg : Prod.map Subtype.val id '' sectionSet D.root (idx j) = U_s.graphOn (fn j) := by
      ext ⟨x, t⟩
      simp only [mem_image, Prod.exists, Prod.map_apply, id_eq, Prod.mk.injEq,
        mem_sectionSet, mem_graphOn]
      constructor
      · rintro ⟨⟨x', hx'⟩, t', ht', rfl, rfl⟩
        exact ⟨hx', (hfn_eq_raw j x' hx').trans ht'⟩
      · rintro ⟨hx, hfx⟩
        exact ⟨⟨x, hx⟩, t, (hfn_eq_raw j x hx).symm.trans hfx, rfl, rfl⟩
    rw [← himg, signInvariant_image]
    refine hsi.congr fun z _ ↦ ?_
    have hzK : z.1.1 ∈ K₀.space :=
      K₀.convexHull_subset_space s.2 (intrinsicInterior_subset z.1.2)
    simp [hzK, φ]
  · -- Sign-invariance on open bands over `U_s`.
    intro q j
    let secIdx : Fin (D.count + 1) := (idx j.castSucc).succ
    have hsi := D.signInvariant_sectorSet q secIdx
    have hsub : regionBetween (fn j.castSucc) (fn j.succ) U_s ⊆
        Prod.map Subtype.val id '' sectorSet D.root secIdx := by
      rintro ⟨x, t⟩ ⟨hx, h1, h2⟩
      rw [hfn_eq_raw j.castSucc x hx] at h1
      rw [hfn_eq_raw j.succ x hx] at h2
      refine ⟨(⟨x, hx⟩, t), ?_, rfl⟩
      rw [mem_sectorSet]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hle : i ≤ idx j.castSucc := Nat.le_of_lt_succ hi
        exact ((D.strictMono_root ⟨x, hx⟩).monotone hle).trans_lt h1
      · have hle : idx j.succ ≤ i := by
          change i_lo.1 + (j.1 + 1) ≤ i.1
          have hi' : i_lo.1 + j.1 + 1 ≤ i.1 := hi
          omega
        exact h2.trans_le ((D.strictMono_root ⟨x, hx⟩).monotone hle)
    refine (signInvariant_image.mpr (hsi.congr fun z _ ↦ ?_)).mono hsub
    have hzK : z.1.1 ∈ K₀.space :=
      K₀.convexHull_subset_space s.2 (intrinsicInterior_subset z.1.2)
    simp [hzK, φ]

end RootStack

end AlgebraicGeometry.BoundedRootStack
