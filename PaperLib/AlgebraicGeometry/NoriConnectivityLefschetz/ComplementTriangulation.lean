/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.BoundedRootStack
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.ConvexCellGluing
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.RegionBetween
import TauCeti.Analysis.Convex.SimplicialComplex.Barycentric
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Convex.SimplicialComplex.Interpolation
import TauCeti.Analysis.Convex.SimplicialComplex.Map
import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Projection.Delineability
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.Topology.Algebra.MvPolynomial.GenericShear

/-!
# Topological Triangulation of Compact Semialgebraic Sets

This module proves that every compact semialgebraic subset `B ⊆ (Fin n → ℝ)`, together with any
finite family of semialgebraic subsets `S : Fin r → Set (Fin n → ℝ)`, admits a finite geometric
simplicial complex `K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)` and a homeomorphism
`Φ : K.space ≃ₜ B` such that every open simplex of `K` maps either inside `S j` or disjoint from
`S j`. The proof follows Łojasiewicz and Bochnak–Coste–Roy by induction on `n`.

## Main declarations

In namespace `AlgebraicGeometry.SemialgebraicTriangulation`:

* `exists_finite_simplicialComplex_homeomorph_of_isCompact_isSemialgebraic`:
  finite simplicial triangulation of a compact semialgebraic set in `ℝ^n` compatible with any
  finite family of semialgebraic subsets.
-/

public section

noncomputable section

open Set Filter Topology Metric Geometry MvPolynomial TauCeti
open AlgebraicGeometry.BoundedRootStack AlgebraicGeometry.ConvexCellGluing
open scoped Pointwise

namespace AlgebraicGeometry.SemialgebraicTriangulation

section Triangulation

/-- Main induction step: given compact semialgebraic triangulation in dimension `n`, prove it in
dimension `n + 1`. -/
private theorem triangulate_succ {n : ℕ}
    (ih : ∀ (B₀ : Set (Fin n → ℝ)), IsCompact B₀ → IsSemialgebraic B₀ →
      ∀ (r₀ : ℕ) (S₀ : Fin r₀ → Set (Fin n → ℝ)), (∀ j, IsSemialgebraic (S₀ j)) →
      ∃ (K₀ : SimplicialComplex ℝ (Fin n → ℝ)) (Φ₀ : K₀.space ≃ₜ B₀),
        K₀.faces.Finite ∧
        ∀ (j : Fin r₀) (s : Finset (Fin n → ℝ)), s ∈ K₀.faces →
          (Subtype.val '' (Φ₀ '' {x | (x : Fin n → ℝ) ∈
            intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ)))}) ⊆ S₀ j) ∨
          Disjoint (Subtype.val '' (Φ₀ '' {x | (x : Fin n → ℝ) ∈
            intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ)))})) (S₀ j))
    (B : Set (Fin (n + 1) → ℝ)) (hBcomp : IsCompact B) (hBsa : IsSemialgebraic B)
    (r : ℕ) (S : Fin r → Set (Fin (n + 1) → ℝ)) (hSsa : ∀ j, IsSemialgebraic (S j)) :
    ∃ (K : SimplicialComplex ℝ (Fin (n + 1) → ℝ)) (Φ : K.space ≃ₜ B),
      K.faces.Finite ∧
      ∀ (j : Fin r) (s : Finset (Fin (n + 1) → ℝ)), s ∈ K.faces →
        (Subtype.val '' (Φ '' {x | (x : Fin (n + 1) → ℝ) ∈
          intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin (n + 1) → ℝ)))}) ⊆ S j) ∨
        Disjoint (Subtype.val '' (Φ '' {x | (x : Fin (n + 1) → ℝ) ∈
          intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin (n + 1) → ℝ)))})) (S j) := by
  classical
  -- Step 1: Collect defining polynomials of `B` and each `S j`.
  obtain ⟨mB, pB, ΦB, hB_eq⟩ := hBsa.exists_eq_setOf_sign_eval
  choose mS pS ΦS hS_eq using fun j : Fin r ↦ (hSsa j).exists_eq_setOf_sign_eval
  let P_all : Finset (MvPolynomial (Fin (n + 1)) ℝ) :=
    (Finset.univ.image pB) ∪ Finset.univ.biUnion fun j : Fin r ↦ Finset.univ.image (pS j)
  let P_nz : Finset (MvPolynomial (Fin (n + 1)) ℝ) := P_all.filter (· ≠ 0)
  -- Step 2: Generic shear making every `p ∈ P_nz` have constant nonzero leading coefficient.
  have hdense := dense_setOf_forall_eval_insertNth_homogeneousComponent_ne_zero
    (fun p : P_nz ↦ p.1) (0 : Fin (n + 1))
  obtain ⟨a, ha⟩ := hdense.nonempty
  let sh := shearHomeomorph a
  let B' : Set ((Fin n → ℝ) × ℝ) := sh ⁻¹' B
  have hB'comp : IsCompact B' := sh.isClosedEmbedding.isCompact_preimage hBcomp
  have hSnd_bdd : Bornology.IsBounded (Prod.snd '' B') :=
    (hB'comp.image continuous_snd).isBounded
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hSnd_bdd
  let M : ℝ := max 1 (R + 1)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB'_height : ∀ z ∈ B', z.2 ∈ Icc (-M) M := by
    intro z hz
    have hnorm : |z.2| ≤ R := by simpa [Real.norm_eq_abs] using hR z.2 ⟨z, hz, rfl⟩
    have hRM : R < M := lt_of_lt_of_le (by linarith) (le_max_right 1 (R + 1))
    rw [abs_le] at hnorm
    exact ⟨by linarith, by linarith⟩
  let pLo : Polynomial (MvPolynomial (Fin n) ℝ) := Polynomial.X + Polynomial.C (MvPolynomial.C M)
  let pHi : Polynomial (MvPolynomial (Fin n) ℝ) := Polynomial.X - Polynomial.C (MvPolynomial.C M)
  let G : Finset (Polynomial (MvPolynomial (Fin n) ℝ)) :=
    insert pLo (insert pHi (P_nz.image (shearToPolynomial 0 a)))
  have hpLo : pLo ∈ G := Finset.mem_insert_self _ _
  have hpHi : pHi ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hG_ne : ∀ q ∈ G, ∀ y : Fin n → ℝ, q.map (MvPolynomial.eval y) ≠ 0 := by
    intro q hq y
    simp only [G, Finset.mem_insert, Finset.mem_image] at hq
    rcases hq with rfl | rfl | ⟨p, hp, rfl⟩
    · have hmap : pLo.map (MvPolynomial.eval y) = Polynomial.X + Polynomial.C M := by
        simp [pLo, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
      rw [hmap]
      exact Polynomial.X_add_C_ne_zero M
    · have hmap : pHi.map (MvPolynomial.eval y) = Polynomial.X - Polynomial.C M := by
        simp [pHi, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rw [hmap]
      exact Polynomial.X_sub_C_ne_zero M
    · have hpne : p ≠ 0 := (Finset.mem_filter.mp hp).2
      have htop : MvPolynomial.eval (Fin.insertNth 0 1 a)
          (homogeneousComponent p.totalDegree p) ≠ 0 := ha ⟨p, hp⟩ hpne
      intro hzero
      have hcoeff := congrArg (fun f : Polynomial ℝ ↦ f.coeff p.totalDegree) hzero
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, coeff_shearToPolynomial_totalDegree,
        MvPolynomial.eval_C] at hcoeff
      exact htop hcoeff
  -- Step 3: Triangulate the base `B₀ = Prod.fst '' B'` compatible with `G.collinsProjection`.
  let B₀ : Set (Fin n → ℝ) := Prod.fst '' B'
  have hB₀comp : IsCompact B₀ := hB'comp.image continuous_fst
  have hB₀sa : IsSemialgebraic B₀ := isSemialgebraic_fst_preimage_shear a hBsa
  let projList := G.collinsProjection.equivFin
  let r₀ := G.collinsProjection.card
  let S₀ : Fin r₀ → Set (Fin n → ℝ) :=
    fun j ↦ {y : Fin n → ℝ | MvPolynomial.eval y (projList.symm j).1 = 0}
  have hS₀sa : ∀ j : Fin r₀, IsSemialgebraic (S₀ j) := fun j ↦
    isSemialgebraic_eval_eq_zero (projList.symm j).1
  obtain ⟨K₀, Φ₀, hK₀fin, hK₀compat⟩ := ih B₀ hB₀comp hB₀sa r₀ S₀ hS₀sa
  -- Step 4: Build a `BoundedStack` over every face `s : K₀.faces`.
  have hproj_s : ∀ (s : K₀.faces) (c : MvPolynomial (Fin n) ℝ), c ∈ G.collinsProjection →
      ∀ x y : intrinsicInterior ℝ (convexHull ℝ (s.1 : Set (Fin n → ℝ))),
        MvPolynomial.eval (Φ₀ ⟨x.1, K₀.convexHull_subset_space s.2
          (intrinsicInterior_subset x.2)⟩ : Fin n → ℝ) c = 0 ↔
        MvPolynomial.eval (Φ₀ ⟨y.1, K₀.convexHull_subset_space s.2
          (intrinsicInterior_subset y.2)⟩ : Fin n → ℝ) c = 0 := by
    intro s c hc x y
    let j := projList ⟨c, hc⟩
    have hjc : (projList.symm j).1 = c := congrArg Subtype.val (projList.symm_apply_apply ⟨c, hc⟩)
    rcases hK₀compat j s.1 s.2 with hsub | hdisj
    · have hx : MvPolynomial.eval (Φ₀ ⟨x.1, K₀.convexHull_subset_space s.2
          (intrinsicInterior_subset x.2)⟩ : Fin n → ℝ) c = 0 := by
        have hmem := hsub ⟨Φ₀ ⟨x.1, K₀.convexHull_subset_space s.2 (intrinsicInterior_subset x.2)⟩,
          ⟨⟨x.1, K₀.convexHull_subset_space s.2 (intrinsicInterior_subset x.2)⟩, x.2, rfl⟩, rfl⟩
        simpa [S₀, hjc] using hmem
      have hy : MvPolynomial.eval (Φ₀ ⟨y.1, K₀.convexHull_subset_space s.2
          (intrinsicInterior_subset y.2)⟩ : Fin n → ℝ) c = 0 := by
        have hmem := hsub ⟨Φ₀ ⟨y.1, K₀.convexHull_subset_space s.2 (intrinsicInterior_subset y.2)⟩,
          ⟨⟨y.1, K₀.convexHull_subset_space s.2 (intrinsicInterior_subset y.2)⟩, y.2, rfl⟩, rfl⟩
        simpa [S₀, hjc] using hmem
      simp [hx, hy]
    · have hx : MvPolynomial.eval (Φ₀ ⟨x.1, K₀.convexHull_subset_space s.2
          (intrinsicInterior_subset x.2)⟩ : Fin n → ℝ) c ≠ 0 := by
        intro h0
        refine Set.disjoint_left.mp hdisj ?_ (by simpa [S₀, hjc] using h0)
        exact ⟨Φ₀ ⟨x.1, K₀.convexHull_subset_space s.2 (intrinsicInterior_subset x.2)⟩,
          ⟨⟨x.1, K₀.convexHull_subset_space s.2 (intrinsicInterior_subset x.2)⟩, x.2, rfl⟩, rfl⟩
      have hy : MvPolynomial.eval (Φ₀ ⟨y.1, K₀.convexHull_subset_space s.2
          (intrinsicInterior_subset y.2)⟩ : Fin n → ℝ) c ≠ 0 := by
        intro h0
        refine Set.disjoint_left.mp hdisj ?_ (by simpa [S₀, hjc] using h0)
        exact ⟨Φ₀ ⟨y.1, K₀.convexHull_subset_space s.2 (intrinsicInterior_subset y.2)⟩,
          ⟨⟨y.1, K₀.convexHull_subset_space s.2 (intrinsicInterior_subset y.2)⟩, y.2, rfl⟩, rfl⟩
      simp [hx, hy]
  choose st hst_sol hst_hit hst_sec hst_band using
    fun s : K₀.faces ↦ exists_boundedStack_of_collins K₀ Φ₀ hMpos hpLo hpHi hG_ne s (hproj_s s)
  -- Step 5: Barycentric subdivision `K₁` of `K₀`, affine interpolation, and collapse matching.
  have hK₀lf : LocallyFinite fun s : K₀.faces ↦ convexHull ℝ (s.1 : Set (Fin n → ℝ)) := by
    let : Finite K₀.faces := hK₀fin.to_subtype
    exact locallyFinite_of_finite _
  obtain ⟨K₁, hK₁_space, hK₁_restrict, hK₁_ctrl, _⟩ := K₀.exists_subdivision_centroid_mem hK₀lf
  choose ctrl_raw hctrl_mem hctrl_cent hctrl_int using fun τ : K₁.faces ↦ hK₁_ctrl τ.1 τ.2
  let ctrl : K₁.faces → K₀.faces := fun τ ↦ ⟨ctrl_raw τ, hctrl_mem τ⟩
  have hctrl_hull : ∀ τ : K₁.faces,
      convexHull ℝ (τ.1 : Set (Fin n → ℝ)) ⊆ convexHull ℝ ((ctrl τ).1 : Set (Fin n → ℝ)) := by
    intro τ
    have hcl_eq : closure (intrinsicInterior ℝ (convexHull ℝ (τ.1 : Set (Fin n → ℝ)))) =
        convexHull ℝ (τ.1 : Set (Fin n → ℝ)) :=
      closure_intrinsicInterior_eq (convex_convexHull ℝ _)
        (τ.1.finite_toSet.isClosed_convexHull (𝕜 := ℝ))
        (nonempty_intrinsicInterior_convexHull_face K₁ τ.2)
    rw [← hcl_eq]
    exact closure_minimal ((hctrl_int τ).trans intrinsicInterior_subset)
      ((ctrl τ).1.finite_toSet.isClosed_convexHull (𝕜 := ℝ))
  have hK₁fin : K₁.faces.Finite := by
    let : Finite K₀.faces := hK₀fin.to_subtype
    refine (Set.finite_iUnion fun s : K₀.faces ↦ (hK₁_restrict s.1 s.2).2).subset fun τ hτ ↦ ?_
    refine mem_iUnion.mpr ⟨ctrl ⟨τ, hτ⟩, SimplicialComplex.mem_restrict_faces.mpr ⟨hτ, ?_⟩⟩
    exact (subset_convexHull ℝ _).trans (hctrl_hull ⟨τ, hτ⟩)
  -- Affine interpolation on each face `τ : K₁.faces`.
  let k : K₁.faces → ℕ := fun τ ↦ (st (ctrl τ)).count
  choose aff haff_eq using fun (τ : K₁.faces) (j : Fin (k τ + 1)) ↦
    (K₁.indep τ.2).exists_continuousAffineMap_eqOn ((st (ctrl τ)).fn j)
  -- Helper: `aff τ` is monotone on `convexHull ℝ τ`, equals `-M` at `0` and `M` at `last`,
  -- and is strictly monotone on `intrinsicInterior ℝ (convexHull ℝ τ)`.
  have haff_mono : ∀ (τ : K₁.faces) (x : Fin n → ℝ), x ∈ convexHull ℝ (τ.1 : Set (Fin n → ℝ)) →
      Monotone fun j ↦ aff τ j x := by
    intro τ x hx i j hij
    refine le_of_forall_le_of_mem_convexHull (a := (aff τ i : _ →ᵃ[ℝ] ℝ))
      (b := aff τ j) (fun v hv ↦ ?_) hx
    change aff τ i v ≤ aff τ j v
    rw [haff_eq τ i hv, haff_eq τ j hv]
    exact (st (ctrl τ)).mono_hull v (hctrl_hull τ (subset_convexHull ℝ _ hv)) hij
  have haff_lo : ∀ (τ : K₁.faces) (x : Fin n → ℝ), x ∈ convexHull ℝ (τ.1 : Set (Fin n → ℝ)) →
      aff τ 0 x = -M := by
    intro τ x hx
    have h1 : EqOn (aff τ 0 : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (AffineMap.const ℝ (Fin n → ℝ) (-M))
        (τ.1 : Set (Fin n → ℝ)) := fun v hv ↦ by
      change aff τ 0 v = -M
      rw [haff_eq τ 0 hv]
      exact (st (ctrl τ)).lo v (hctrl_hull τ (subset_convexHull ℝ _ hv))
    exact AffineMap.eqOn_affineSpan h1 (convexHull_subset_affineSpan _ hx)
  have haff_hi : ∀ (τ : K₁.faces) (x : Fin n → ℝ), x ∈ convexHull ℝ (τ.1 : Set (Fin n → ℝ)) →
      aff τ (Fin.last (k τ)) x = M := by
    intro τ x hx
    have h1 : EqOn (aff τ (Fin.last (k τ)) : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
        (AffineMap.const ℝ (Fin n → ℝ) M) (τ.1 : Set (Fin n → ℝ)) := fun v hv ↦ by
      change aff τ (Fin.last (k τ)) v = M
      rw [haff_eq τ (Fin.last (k τ)) hv]
      exact (st (ctrl τ)).hi v (hctrl_hull τ (subset_convexHull ℝ _ hv))
    exact AffineMap.eqOn_affineSpan h1 (convexHull_subset_affineSpan _ hx)
  have hcent_int : ∀ τ : K₁.faces,
      (ctrl τ).1.centroid ℝ id ∈
        intrinsicInterior ℝ (convexHull ℝ ((ctrl τ).1 : Set (Fin n → ℝ))) := by
    intro τ
    let : Nonempty (ctrl τ).1 := (K₀.nonempty_of_mem_faces (ctrl τ).2).coe_sort
    rw [← Finset.centroid_univ, ← Finset.setOfPred_mem, ← Subtype.range_coe_subtype]
    exact (K₀.indep (ctrl τ).2).centroid_mem_intrinsicInterior_convexHull
  have haff_lt_cent : ∀ (τ : K₁.faces) (a b : Fin (k τ + 1)), a < b →
      aff τ a ((ctrl τ).1.centroid ℝ id) < aff τ b ((ctrl τ).1.centroid ℝ id) := by
    intro τ a b hab
    rw [haff_eq τ a (hctrl_cent τ), haff_eq τ b (hctrl_cent τ)]
    exact (st (ctrl τ)).strictMono_int _ (hcent_int τ) hab
  have haff_strict_int : ∀ (τ : K₁.faces) (x : Fin n → ℝ),
      x ∈ intrinsicInterior ℝ (convexHull ℝ (τ.1 : Set (Fin n → ℝ))) →
      StrictMono fun j ↦ aff τ j x := by
    intro τ x hx i j hij
    have hle : aff τ i x ≤ aff τ j x := haff_mono τ x (intrinsicInterior_subset hx) hij.le
    refine hle.lt_of_ne fun heq ↦ ?_
    have hall := eq_of_le_of_mem_intrinsicInterior (a := (aff τ i : _ →ᵃ[ℝ] ℝ)) (b := aff τ j)
      (fun v hv ↦ haff_mono τ v (subset_convexHull ℝ _ hv) hij.le) hx heq
      (subset_convexHull ℝ _ (hctrl_cent τ))
    exact (haff_lt_cent τ i j hij).ne hall
  -- Face-restriction compatibility: for `τ₁ ⊆ τ₂` in `K₁.faces`, each section over `ctrl τ₂`
  -- restricts on `convexHull ℝ τ₁` to a unique section over `ctrl τ₁`.
  have hFaceRestr : ∀ (τ₁ τ₂ : K₁.faces), τ₁.1 ⊆ τ₂.1 →
      ∀ j₂ : Fin (k τ₂ + 1), ∃ j₁ : Fin (k τ₁ + 1),
        (∀ x ∈ convexHull ℝ (τ₁.1 : Set (Fin n → ℝ)),
          (st (ctrl τ₂)).fn j₂ x = (st (ctrl τ₁)).fn j₁ x) ∧
        (∀ x ∈ convexHull ℝ (τ₁.1 : Set (Fin n → ℝ)),
          aff τ₂ j₂ x = aff τ₁ j₁ x) := by
    intro τ₁ τ₂ hsub j₂
    let U₁ := intrinsicInterior ℝ (convexHull ℝ (τ₁.1 : Set (Fin n → ℝ)))
    have hU₁_ne : U₁.Nonempty := nonempty_intrinsicInterior_convexHull_face K₁ τ₁.2
    have hU₁_conn : ConnectedSpace U₁ :=
      isConnected_iff_connectedSpace.mp
        ⟨hU₁_ne, (convex_intrinsicInterior (convex_convexHull ℝ _)).isPreconnected⟩
    have h12_hull : convexHull ℝ (τ₁.1 : Set (Fin n → ℝ)) ⊆
        convexHull ℝ ((ctrl τ₂).1 : Set (Fin n → ℝ)) :=
      (convexHull_mono (Finset.coe_subset.mpr hsub)).trans (hctrl_hull τ₂)
    obtain ⟨q', hq'⟩ := hst_sol (ctrl τ₂) j₂
    have hmem : ∀ x : U₁, ∃ j₁ : Fin (k τ₁ + 1),
        (st (ctrl τ₁)).fn j₁ x.1 = (st (ctrl τ₂)).fn j₂ x.1 := by
      intro x
      have hx2 : x.1 ∈ convexHull ℝ ((ctrl τ₂).1 : Set (Fin n → ℝ)) :=
        h12_hull (intrinsicInterior_subset x.2)
      have hx1 : x.1 ∈ intrinsicInterior ℝ (convexHull ℝ ((ctrl τ₁).1 : Set (Fin n → ℝ))) :=
        hctrl_int τ₁ x.2
      have ht_icc : (st (ctrl τ₂)).fn j₂ x.1 ∈ Icc (-M) M := by
        refine ⟨?_, ?_⟩
        · exact ((st (ctrl τ₂)).lo x.1 hx2).symm.trans_le
            ((st (ctrl τ₂)).mono_hull x.1 hx2 (Fin.zero_le j₂))
        · exact ((st (ctrl τ₂)).mono_hull x.1 hx2 (Fin.le_last j₂)).trans_eq
            ((st (ctrl τ₂)).hi x.1 hx2)
      exact hst_hit (ctrl τ₁) q' x.1 hx1 ((st (ctrl τ₂)).fn j₂ x.1) ht_icc (hq' x.1 hx2)
    have hf_cont : ∀ j₁ : Fin (k τ₁ + 1), Continuous fun x : U₁ ↦ (st (ctrl τ₁)).fn j₁ x.1 :=
      fun j₁ ↦ (continuousOn_iff_continuous_domRestrict.mp ((st (ctrl τ₁)).cont j₁)).comp
        (continuous_subtype_val.subtype_mk fun x ↦ hctrl_hull τ₁ (intrinsicInterior_subset x.2))
    have hg_cont : Continuous fun x : U₁ ↦ (st (ctrl τ₂)).fn j₂ x.1 :=
      (continuousOn_iff_continuous_domRestrict.mp ((st (ctrl τ₂)).cont j₂)).comp
        (continuous_subtype_val.subtype_mk fun x ↦ h12_hull (intrinsicInterior_subset x.2))
    obtain ⟨j₁, hj₁⟩ := exists_forall_eq_of_strictMono_connected hf_cont
      (fun x ↦ (st (ctrl τ₁)).strictMono_int x.1 (hctrl_int τ₁ x.2)) hg_cont hmem
    have hfn_eq : ∀ x ∈ convexHull ℝ (τ₁.1 : Set (Fin n → ℝ)),
        (st (ctrl τ₂)).fn j₂ x = (st (ctrl τ₁)).fn j₁ x := by
      have hcl_eq : closure U₁ = convexHull ℝ (τ₁.1 : Set (Fin n → ℝ)) :=
        closure_intrinsicInterior_eq (convex_convexHull ℝ _)
          (τ₁.1.finite_toSet.isClosed_convexHull (𝕜 := ℝ)) hU₁_ne
      have hcl : IsClosed {x ∈ convexHull ℝ (τ₁.1 : Set (Fin n → ℝ)) |
          (st (ctrl τ₂)).fn j₂ x = (st (ctrl τ₁)).fn j₁ x} :=
        (τ₁.1.finite_toSet.isClosed_convexHull (𝕜 := ℝ)).isClosed_eq
          (((st (ctrl τ₂)).cont j₂).mono h12_hull)
          (((st (ctrl τ₁)).cont j₁).mono (hctrl_hull τ₁))
      have hsubU : U₁ ⊆ {x ∈ convexHull ℝ (τ₁.1 : Set (Fin n → ℝ)) |
          (st (ctrl τ₂)).fn j₂ x = (st (ctrl τ₁)).fn j₁ x} :=
        fun x hx ↦ ⟨intrinsicInterior_subset hx, (hj₁ ⟨x, hx⟩).symm⟩
      intro x hx
      exact (closure_minimal hsubU hcl (hcl_eq.symm ▸ hx)).2
    refine ⟨j₁, hfn_eq, fun x hx ↦ ?_⟩
    have hvert : EqOn (aff τ₂ j₂ : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (aff τ₁ j₁)
        (τ₁.1 : Set (Fin n → ℝ)) := fun v hv ↦ by
      change aff τ₂ j₂ v = aff τ₁ j₁ v
      rw [haff_eq τ₂ j₂ (hsub hv), haff_eq τ₁ j₁ hv]
      exact hfn_eq v (subset_convexHull ℝ _ hv)
    exact AffineMap.eqOn_affineSpan hvert (convexHull_subset_affineSpan _ hx)
  choose mapIdx hmapIdx_fn hmapIdx_aff using hFaceRestr
  have hmapIdx_mono : ∀ (τ₁ τ₂ : K₁.faces) (hsub : τ₁.1 ⊆ τ₂.1),
      Monotone (mapIdx τ₁ τ₂ hsub) := by
    intro τ₁ τ₂ hsub a b hab
    obtain ⟨x₀, hx₀⟩ := nonempty_intrinsicInterior_convexHull_face K₁ τ₁.2
    have hle : (st (ctrl τ₁)).fn (mapIdx τ₁ τ₂ hsub a) x₀ ≤
        (st (ctrl τ₁)).fn (mapIdx τ₁ τ₂ hsub b) x₀ := by
      rw [← hmapIdx_fn τ₁ τ₂ hsub a x₀ (intrinsicInterior_subset hx₀),
        ← hmapIdx_fn τ₁ τ₂ hsub b x₀ (intrinsicInterior_subset hx₀)]
      exact (st (ctrl τ₂)).mono_hull x₀
        ((convexHull_mono (Finset.coe_subset.mpr hsub)).trans (hctrl_hull τ₂)
          (intrinsicInterior_subset hx₀)) hab
    exact ((st (ctrl τ₁)).strictMono_int x₀ (hctrl_int τ₁ hx₀)).le_iff_le.mp hle
  have hmapIdx_refl : ∀ (τ : K₁.faces) (j : Fin (k τ + 1)),
      mapIdx τ τ Subset.rfl j = j := by
    intro τ j
    obtain ⟨x₀, hx₀⟩ := nonempty_intrinsicInterior_convexHull_face K₁ τ.2
    have heq := hmapIdx_fn τ τ Subset.rfl j x₀ (intrinsicInterior_subset hx₀)
    exact ((st (ctrl τ)).strictMono_int x₀ (hctrl_int τ hx₀)).injective heq.symm
  -- Collapse-locus matching for every band!
  have hCollapse : ∀ (τ : K₁.faces) (j : Fin (k τ)) (x : Fin n → ℝ),
      x ∈ convexHull ℝ (τ.1 : Set (Fin n → ℝ)) →
      (aff τ j.castSucc x = aff τ j.succ x ↔
        (st (ctrl τ)).fn j.castSucc x = (st (ctrl τ)).fn j.succ x) := by
    intro τ j x hx
    obtain ⟨τ', hτ'K, hsub, hxint⟩ := K₁.exists_mem_faces_subset_mem_intrinsicInterior τ.2 hx
    let τ₁ : K₁.faces := ⟨τ', hτ'K⟩
    let i₁ := mapIdx τ₁ τ hsub j.castSucc
    let i₂ := mapIdx τ₁ τ hsub j.succ
    have h12 : i₁ ≤ i₂ := hmapIdx_mono τ₁ τ hsub (Fin.castSucc_lt_succ (i := j)).le
    rw [hmapIdx_aff τ₁ τ hsub j.castSucc x (intrinsicInterior_subset hxint),
      hmapIdx_aff τ₁ τ hsub j.succ x (intrinsicInterior_subset hxint),
      hmapIdx_fn τ₁ τ hsub j.castSucc x (intrinsicInterior_subset hxint),
      hmapIdx_fn τ₁ τ hsub j.succ x (intrinsicInterior_subset hxint)]
    constructor
    · intro haff
      have hall := eq_of_le_of_mem_intrinsicInterior (a := (aff τ₁ i₁ : _ →ᵃ[ℝ] ℝ)) (b := aff τ₁ i₂)
        (fun v hv ↦ haff_mono τ₁ v (subset_convexHull ℝ _ hv) h12) hxint haff
        (subset_convexHull ℝ _ (hctrl_cent τ₁))
      have heq : i₁ = i₂ := by
        rcases h12.eq_or_lt with h | hlt
        · exact h
        · exact ((haff_lt_cent τ₁ i₁ i₂ hlt).ne hall).elim
      change (st (ctrl τ₁)).fn i₁ x = (st (ctrl τ₁)).fn i₂ x
      rw [heq]
    · intro hfn
      have heq : i₁ = i₂ :=
        ((st (ctrl τ₁)).strictMono_int x (hctrl_int τ₁ hxint)).injective hfn
      change aff τ₁ i₁ x = aff τ₁ i₂ x
      rw [heq]
  -- Step 6: Rectilinear and curvilinear cell families over `CellIdx K₁ k`.
  let P : CellIdx K₁ k → Set ((Fin n → ℝ) × ℝ) := fun c ↦ match c with
    | .graph τ j => (convexHull ℝ (τ.1 : Set (Fin n → ℝ))).graphOn (aff τ j)
    | .band τ j => closedRegionBetween (aff τ j.castSucc) (aff τ j.succ)
        (convexHull ℝ (τ.1 : Set (Fin n → ℝ)))
  let Q : CellIdx K₁ k → Set ((Fin n → ℝ) × ℝ) := fun c ↦ match c with
    | .graph τ j => (convexHull ℝ (τ.1 : Set (Fin n → ℝ))).graphOn ((st (ctrl τ)).fn j)
    | .band τ j => closedRegionBetween ((st (ctrl τ)).fn j.castSucc) ((st (ctrl τ)).fn j.succ)
        (convexHull ℝ (τ.1 : Set (Fin n → ℝ)))
  let Qo : CellIdx K₁ k → Set ((Fin n → ℝ) × ℝ) := fun c ↦ match c with
    | .graph τ j =>
        (intrinsicInterior ℝ (convexHull ℝ (τ.1 : Set (Fin n → ℝ)))).graphOn ((st (ctrl τ)).fn j)
    | .band τ j => regionBetween ((st (ctrl τ)).fn j.castSucc) ((st (ctrl τ)).fn j.succ)
        (intrinsicInterior ℝ (convexHull ℝ (τ.1 : Set (Fin n → ℝ))))
  have hPc : ∀ c, IsCompact (P c) := by
    intro c
    cases c with
    | graph τ j =>
      have h : P (.graph τ j) = (fun x ↦ (x, aff τ j x)) '' convexHull ℝ (τ.1 : Set (Fin n → ℝ)) :=
        rfl
      rw [h]
      exact (τ.1.finite_toSet.isCompact_convexHull ℝ).image
        (continuous_id.prodMk (aff τ j).continuous)
    | band τ j =>
      exact isCompact_closedRegionBetween_convexHull (a := (aff τ j.castSucc : _ →ᵃ[ℝ] ℝ))
        (b := aff τ j.succ) τ.1.finite_toSet
        (fun v hv ↦ haff_mono τ v (subset_convexHull ℝ _ hv) (Fin.castSucc_lt_succ (i := j)).le)
  have hPv : ∀ c, Convex ℝ (P c) := by
    intro c
    cases c with
    | graph τ j =>
      change Convex ℝ ((convexHull ℝ (τ.1 : Set (Fin n → ℝ))).graphOn (aff τ j : _ →ᵃ[ℝ] ℝ))
      rw [AffineMap.graphOn_convexHull]
      exact convex_convexHull ℝ _
    | band τ j =>
      change Convex ℝ (closedRegionBetween (aff τ j.castSucc : _ →ᵃ[ℝ] ℝ)
        (aff τ j.succ : _ →ᵃ[ℝ] ℝ) (convexHull ℝ (τ.1 : Set (Fin n → ℝ))))
      rw [closedRegionBetween_convexHull (a := (aff τ j.castSucc : _ →ᵃ[ℝ] ℝ)) (b := aff τ j.succ)
        (fun v hv ↦ haff_mono τ v (subset_convexHull ℝ _ hv) (Fin.castSucc_lt_succ (i := j)).le)]
      exact convex_convexHull ℝ _
  have hPne : ∀ c, (P c).Nonempty := by
    intro c
    cases c with
    | graph τ j =>
      obtain ⟨v, hv⟩ := K₁.nonempty_of_mem_faces τ.2
      exact ⟨(v, aff τ j v), mem_graphOn.mpr ⟨subset_convexHull ℝ _ hv, rfl⟩⟩
    | band τ j =>
      obtain ⟨v, hv⟩ := K₁.nonempty_of_mem_faces τ.2
      exact ⟨(v, aff τ j.castSucc v), mem_closedRegionBetween.mpr ⟨subset_convexHull ℝ _ hv, le_rfl,
        haff_mono τ v (subset_convexHull ℝ _ hv) (Fin.castSucc_lt_succ (i := j)).le⟩⟩
  have hPint_graph : ∀ (τ : K₁.faces) (j : Fin (k τ + 1)),
      intrinsicInterior ℝ (P (.graph τ j)) =
        (intrinsicInterior ℝ (convexHull ℝ (τ.1 : Set (Fin n → ℝ)))).graphOn (aff τ j) :=
    fun τ j ↦ (aff τ j).intrinsicInterior_graphOn _
  have hPint_band : ∀ (τ : K₁.faces) (j : Fin (k τ)),
      intrinsicInterior ℝ (P (.band τ j)) =
        regionBetween (aff τ j.castSucc) (aff τ j.succ)
          (intrinsicInterior ℝ (convexHull ℝ (τ.1 : Set (Fin n → ℝ)))) := by
    intro τ j
    exact intrinsicInterior_closedRegionBetween
      (fun x hx ↦ haff_mono τ x hx (Fin.castSucc_lt_succ (i := j)).le)
      ⟨(ctrl τ).1.centroid ℝ id, subset_convexHull ℝ _ (hctrl_cent τ),
        haff_lt_cent τ j.castSucc j.succ (Fin.castSucc_lt_succ (i := j))⟩
  have hQo_sub : ∀ c, Qo c ⊆ Q c := by
    intro c
    cases c with
    | graph τ j =>
      intro z hz
      rw [mem_graphOn] at hz ⊢
      exact ⟨intrinsicInterior_subset hz.1, hz.2⟩
    | band τ j =>
      rintro ⟨x, t⟩ ⟨hx, h1, h2⟩
      exact mem_closedRegionBetween.mpr ⟨intrinsicInterior_subset hx, h1.le, h2.le⟩
  have hPdisj : Pairwise fun c₁ c₂ ↦
      Disjoint (intrinsicInterior ℝ (P c₁)) (intrinsicInterior ℝ (P c₂)) := by
    intro c₁ c₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
    cases c₁ with
    | graph τ₁ j₁ =>
      rw [hPint_graph, mem_graphOn] at hz₁
      cases c₂ with
      | graph τ₂ j₂ =>
        rw [hPint_graph, mem_graphOn] at hz₂
        have hτ : τ₁ = τ₂ := Subtype.ext (K₁.eq_of_mem_intrinsicInterior τ₁.2 τ₂.2 hz₁.1 hz₂.1)
        subst hτ
        have hj : j₁ = j₂ := (haff_strict_int τ₁ z.1 hz₁.1).injective (hz₁.2.trans hz₂.2.symm)
        rw [hj]
      | band τ₂ j₂ =>
        rw [hPint_band] at hz₂
        have hτ : τ₁ = τ₂ := Subtype.ext (K₁.eq_of_mem_intrinsicInterior τ₁.2 τ₂.2 hz₁.1 hz₂.1)
        subst hτ
        have hlt1 : j₂.castSucc < j₁ :=
          (haff_strict_int τ₁ z.1 hz₁.1).lt_iff_lt.mp (hz₁.2.symm ▸ hz₂.2.1)
        have hlt2 : j₁ < j₂.succ :=
          (haff_strict_int τ₁ z.1 hz₁.1).lt_iff_lt.mp (hz₁.2.symm ▸ hz₂.2.2)
        have : j₂.1 < j₁.1 ∧ j₁.1 < j₂.1 + 1 := ⟨hlt1, hlt2⟩
        omega
    | band τ₁ j₁ =>
      rw [hPint_band] at hz₁
      cases c₂ with
      | graph τ₂ j₂ =>
        rw [hPint_graph, mem_graphOn] at hz₂
        have hτ : τ₁ = τ₂ := Subtype.ext (K₁.eq_of_mem_intrinsicInterior τ₁.2 τ₂.2 hz₁.1 hz₂.1)
        subst hτ
        have hlt1 : j₁.castSucc < j₂ :=
          (haff_strict_int τ₁ z.1 hz₁.1).lt_iff_lt.mp (hz₂.2.symm ▸ hz₁.2.1)
        have hlt2 : j₂ < j₁.succ :=
          (haff_strict_int τ₁ z.1 hz₁.1).lt_iff_lt.mp (hz₂.2.symm ▸ hz₁.2.2)
        have : j₁.1 < j₂.1 ∧ j₂.1 < j₁.1 + 1 := ⟨hlt1, hlt2⟩
        omega
      | band τ₂ j₂ =>
        rw [hPint_band] at hz₂
        have hτ : τ₁ = τ₂ := Subtype.ext (K₁.eq_of_mem_intrinsicInterior τ₁.2 τ₂.2 hz₁.1 hz₂.1)
        subst hτ
        have h1 : j₁.castSucc < j₂.succ :=
          (haff_strict_int τ₁ z.1 hz₁.1).lt_iff_lt.mp (hz₁.2.1.trans hz₂.2.2)
        have h2 : j₂.castSucc < j₁.succ :=
          (haff_strict_int τ₁ z.1 hz₁.1).lt_iff_lt.mp (hz₂.2.1.trans hz₁.2.2)
        have hj : j₁ = j₂ := Fin.ext (by
          have : j₁.1 < j₂.1 + 1 ∧ j₂.1 < j₁.1 + 1 := ⟨h1, h2⟩
          omega)
        rw [hj]
  have hQdisj : Pairwise fun c₁ c₂ ↦ Disjoint (Qo c₁) (Qo c₂) := by
    intro c₁ c₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
    cases c₁ with
    | graph τ₁ j₁ =>
      rw [mem_graphOn] at hz₁
      cases c₂ with
      | graph τ₂ j₂ =>
        rw [mem_graphOn] at hz₂
        have hτ : τ₁ = τ₂ := Subtype.ext (K₁.eq_of_mem_intrinsicInterior τ₁.2 τ₂.2 hz₁.1 hz₂.1)
        subst hτ
        have hj : j₁ = j₂ :=
          ((st (ctrl τ₁)).strictMono_int z.1 (hctrl_int τ₁ hz₁.1)).injective
            (hz₁.2.trans hz₂.2.symm)
        rw [hj]
      | band τ₂ j₂ =>
        have hτ : τ₁ = τ₂ := Subtype.ext (K₁.eq_of_mem_intrinsicInterior τ₁.2 τ₂.2 hz₁.1 hz₂.1)
        subst hτ
        have hs := (st (ctrl τ₁)).strictMono_int z.1 (hctrl_int τ₁ hz₁.1)
        have hlt1 : j₂.castSucc < j₁ := hs.lt_iff_lt.mp (hz₁.2.symm ▸ hz₂.2.1)
        have hlt2 : j₁ < j₂.succ := hs.lt_iff_lt.mp (hz₁.2.symm ▸ hz₂.2.2)
        have : j₂.1 < j₁.1 ∧ j₁.1 < j₂.1 + 1 := ⟨hlt1, hlt2⟩
        omega
    | band τ₁ j₁ =>
      cases c₂ with
      | graph τ₂ j₂ =>
        rw [mem_graphOn] at hz₂
        have hτ : τ₁ = τ₂ := Subtype.ext (K₁.eq_of_mem_intrinsicInterior τ₁.2 τ₂.2 hz₁.1 hz₂.1)
        subst hτ
        have hs := (st (ctrl τ₁)).strictMono_int z.1 (hctrl_int τ₁ hz₁.1)
        have hlt1 : j₁.castSucc < j₂ := hs.lt_iff_lt.mp (hz₂.2.symm ▸ hz₁.2.1)
        have hlt2 : j₂ < j₁.succ := hs.lt_iff_lt.mp (hz₂.2.symm ▸ hz₁.2.2)
        have : j₁.1 < j₂.1 ∧ j₂.1 < j₁.1 + 1 := ⟨hlt1, hlt2⟩
        omega
      | band τ₂ j₂ =>
        have hτ : τ₁ = τ₂ := Subtype.ext (K₁.eq_of_mem_intrinsicInterior τ₁.2 τ₂.2 hz₁.1 hz₂.1)
        subst hτ
        have hs := (st (ctrl τ₁)).strictMono_int z.1 (hctrl_int τ₁ hz₁.1)
        have h1 : j₁.castSucc < j₂.succ := hs.lt_iff_lt.mp (hz₁.2.1.trans hz₂.2.2)
        have h2 : j₂.castSucc < j₁.succ := hs.lt_iff_lt.mp (hz₂.2.1.trans hz₁.2.2)
        have hj : j₁ = j₂ := Fin.ext (by
          have : j₁.1 < j₂.1 + 1 ∧ j₂.1 < j₁.1 + 1 := ⟨h1, h2⟩
          omega)
        rw [hj]
  have hPcov : ∀ c, ∀ z ∈ P c, ∃ c', z ∈ intrinsicInterior ℝ (P c') ∧ P c' ⊆ P c := by
    intro c ⟨x, t⟩ hz
    cases c with
    | graph τ j =>
      obtain ⟨hx, hteq⟩ := mem_graphOn.mp hz
      dsimp only at hx hteq; subst hteq
      obtain ⟨τ', hτ'K, hsub, hxint⟩ := K₁.exists_mem_faces_subset_mem_intrinsicInterior τ.2 hx
      let τ₁ : K₁.faces := ⟨τ', hτ'K⟩
      let j₁ := mapIdx τ₁ τ hsub j
      refine ⟨.graph τ₁ j₁, ?_, ?_⟩
      · rw [hPint_graph, mem_graphOn]
        exact ⟨hxint, (hmapIdx_aff τ₁ τ hsub j x (intrinsicInterior_subset hxint)).symm⟩
      · rintro ⟨y, s⟩ hys
        obtain ⟨hy, hseq⟩ := mem_graphOn.mp hys
        dsimp only at hy hseq; subst hseq
        exact mem_graphOn.mpr ⟨convexHull_mono (Finset.coe_subset.mpr hsub) hy,
          hmapIdx_aff τ₁ τ hsub j y hy⟩
    | band τ j =>
      obtain ⟨hx, hlo, hhi⟩ := mem_closedRegionBetween.mp hz
      obtain ⟨τ', hτ'K, hsub, hxint⟩ := K₁.exists_mem_faces_subset_mem_intrinsicInterior τ.2 hx
      let τ₁ : K₁.faces := ⟨τ', hτ'K⟩
      let i₁ := mapIdx τ₁ τ hsub j.castSucc
      let i₂ := mapIdx τ₁ τ hsub j.succ
      rw [hmapIdx_aff τ₁ τ hsub j.castSucc x (intrinsicInterior_subset hxint)] at hlo
      rw [hmapIdx_aff τ₁ τ hsub j.succ x (intrinsicInterior_subset hxint)] at hhi
      rcases eq_or_mem_Ioo_between_of_strictMono (haff_strict_int τ₁ x hxint) hlo hhi with
        ⟨i, hi1, hi2, rfl⟩ | ⟨i, hi1, hi2, hlt1, hlt2⟩
      · refine ⟨.graph τ₁ i, ?_, ?_⟩
        · rw [hPint_graph, mem_graphOn]; exact ⟨hxint, rfl⟩
        · rintro ⟨y, s⟩ hys
          obtain ⟨hy, hseq⟩ := mem_graphOn.mp hys
          dsimp only at hy hseq; subst hseq
          refine mem_closedRegionBetween.mpr ⟨convexHull_mono (Finset.coe_subset.mpr hsub) hy,
            ?_, ?_⟩
          · rw [hmapIdx_aff τ₁ τ hsub j.castSucc y hy]; exact haff_mono τ₁ y hy hi1
          · rw [hmapIdx_aff τ₁ τ hsub j.succ y hy]; exact haff_mono τ₁ y hy hi2
      · refine ⟨.band τ₁ i, ?_, ?_⟩
        · rw [hPint_band]; exact ⟨hxint, hlt1, hlt2⟩
        · rintro ⟨y, s⟩ hys
          obtain ⟨hy, hs1, hs2⟩ := mem_closedRegionBetween.mp hys
          refine mem_closedRegionBetween.mpr ⟨convexHull_mono (Finset.coe_subset.mpr hsub) hy,
            ?_, ?_⟩
          · rw [hmapIdx_aff τ₁ τ hsub j.castSucc y hy]
            exact (haff_mono τ₁ y hy hi1).trans hs1
          · rw [hmapIdx_aff τ₁ τ hsub j.succ y hy]
            exact hs2.trans (haff_mono τ₁ y hy hi2)
  have hQcov : ∀ c, ∀ z ∈ Q c, ∃ c', z ∈ Qo c' ∧ P c' ⊆ P c ∧ Q c' ⊆ Q c := by
    intro c ⟨x, t⟩ hz
    cases c with
    | graph τ j =>
      obtain ⟨hx, hteq⟩ := mem_graphOn.mp hz
      dsimp only at hx hteq; subst hteq
      obtain ⟨τ', hτ'K, hsub, hxint⟩ := K₁.exists_mem_faces_subset_mem_intrinsicInterior τ.2 hx
      let τ₁ : K₁.faces := ⟨τ', hτ'K⟩
      let j₁ := mapIdx τ₁ τ hsub j
      refine ⟨.graph τ₁ j₁, ?_, ?_, ?_⟩
      · exact mem_graphOn.mpr
          ⟨hxint, (hmapIdx_fn τ₁ τ hsub j x (intrinsicInterior_subset hxint)).symm⟩
      · rintro ⟨y, s⟩ hys
        obtain ⟨hy, hseq⟩ := mem_graphOn.mp hys
        dsimp only at hy hseq; subst hseq
        exact mem_graphOn.mpr ⟨convexHull_mono (Finset.coe_subset.mpr hsub) hy,
          hmapIdx_aff τ₁ τ hsub j y hy⟩
      · rintro ⟨y, s⟩ hys
        obtain ⟨hy, hseq⟩ := mem_graphOn.mp hys
        dsimp only at hy hseq; subst hseq
        exact mem_graphOn.mpr ⟨convexHull_mono (Finset.coe_subset.mpr hsub) hy,
          hmapIdx_fn τ₁ τ hsub j y hy⟩
    | band τ j =>
      obtain ⟨hx, hlo, hhi⟩ := mem_closedRegionBetween.mp hz
      obtain ⟨τ', hτ'K, hsub, hxint⟩ := K₁.exists_mem_faces_subset_mem_intrinsicInterior τ.2 hx
      let τ₁ : K₁.faces := ⟨τ', hτ'K⟩
      let i₁ := mapIdx τ₁ τ hsub j.castSucc
      let i₂ := mapIdx τ₁ τ hsub j.succ
      rw [hmapIdx_fn τ₁ τ hsub j.castSucc x (intrinsicInterior_subset hxint)] at hlo
      rw [hmapIdx_fn τ₁ τ hsub j.succ x (intrinsicInterior_subset hxint)] at hhi
      rcases eq_or_mem_Ioo_between_of_strictMono
          ((st (ctrl τ₁)).strictMono_int x (hctrl_int τ₁ hxint)) hlo hhi with
        ⟨i, hi1, hi2, rfl⟩ | ⟨i, hi1, hi2, hlt1, hlt2⟩
      · refine ⟨.graph τ₁ i, mem_graphOn.mpr ⟨hxint, rfl⟩, ?_, ?_⟩
        · rintro ⟨y, s⟩ hys
          obtain ⟨hy, hseq⟩ := mem_graphOn.mp hys
          dsimp only at hy hseq; subst hseq
          refine mem_closedRegionBetween.mpr ⟨convexHull_mono (Finset.coe_subset.mpr hsub) hy,
            ?_, ?_⟩
          · rw [hmapIdx_aff τ₁ τ hsub j.castSucc y hy]; exact haff_mono τ₁ y hy hi1
          · rw [hmapIdx_aff τ₁ τ hsub j.succ y hy]; exact haff_mono τ₁ y hy hi2
        · rintro ⟨y, s⟩ hys
          obtain ⟨hy, hseq⟩ := mem_graphOn.mp hys
          dsimp only at hy hseq; subst hseq
          refine mem_closedRegionBetween.mpr ⟨convexHull_mono (Finset.coe_subset.mpr hsub) hy,
            ?_, ?_⟩
          · rw [hmapIdx_fn τ₁ τ hsub j.castSucc y hy]
            exact (st (ctrl τ₁)).mono_hull y (hctrl_hull τ₁ hy) hi1
          · rw [hmapIdx_fn τ₁ τ hsub j.succ y hy]
            exact (st (ctrl τ₁)).mono_hull y (hctrl_hull τ₁ hy) hi2
      · refine ⟨.band τ₁ i, ⟨hxint, hlt1, hlt2⟩, ?_, ?_⟩
        · rintro ⟨y, s⟩ hys
          obtain ⟨hy, hs1, hs2⟩ := mem_closedRegionBetween.mp hys
          refine mem_closedRegionBetween.mpr ⟨convexHull_mono (Finset.coe_subset.mpr hsub) hy,
            ?_, ?_⟩
          · rw [hmapIdx_aff τ₁ τ hsub j.castSucc y hy]
            exact (haff_mono τ₁ y hy hi1).trans hs1
          · rw [hmapIdx_aff τ₁ τ hsub j.succ y hy]
            exact hs2.trans (haff_mono τ₁ y hy hi2)
        · rintro ⟨y, s⟩ hys
          obtain ⟨hy, hs1, hs2⟩ := mem_closedRegionBetween.mp hys
          refine mem_closedRegionBetween.mpr ⟨convexHull_mono (Finset.coe_subset.mpr hsub) hy,
            ?_, ?_⟩
          · rw [hmapIdx_fn τ₁ τ hsub j.castSucc y hy]
            exact ((st (ctrl τ₁)).mono_hull y (hctrl_hull τ₁ hy) hi1).trans hs1
          · rw [hmapIdx_fn τ₁ τ hsub j.succ y hy]
            exact hs2.trans ((st (ctrl τ₁)).mono_hull y (hctrl_hull τ₁ hy) hi2)
  -- Helper: if `x ∈ intrinsicInterior (convexHull τ₂) ∩ convexHull τ₁`, then `τ₂ ⊆ τ₁`.
  have hface_sub_of_int_inter : ∀ {τ₂ τ₁ : K₁.faces} {x : Fin n → ℝ},
      x ∈ intrinsicInterior ℝ (convexHull ℝ (τ₂.1 : Set (Fin n → ℝ))) →
      x ∈ convexHull ℝ (τ₁.1 : Set (Fin n → ℝ)) → τ₂.1 ⊆ τ₁.1 := by
    intro τ₂ τ₁ x hx2 hx1
    obtain ⟨τ₃, hτ₃K, h31, hx3⟩ := K₁.exists_mem_faces_subset_mem_intrinsicInterior τ₁.2 hx1
    have h23 : τ₂.1 = τ₃ := K₁.eq_of_mem_intrinsicInterior τ₂.2 hτ₃K hx2 hx3
    exact h23 ▸ h31
  -- Helper: if `τ₂ ⊂ τ₁` (`τ₂ ⊆ τ₁` and `τ₂ ≠ τ₁`), then `convexHull τ₂` misses the open
  -- simplex of `τ₁`.
  have hdisj_of_ssub : ∀ {τ₂ τ₁ : K₁.faces}, τ₂.1 ⊆ τ₁.1 → τ₂ ≠ τ₁ →
      ∀ x ∈ convexHull ℝ (τ₂.1 : Set (Fin n → ℝ)),
        x ∉ intrinsicInterior ℝ (convexHull ℝ (τ₁.1 : Set (Fin n → ℝ))) := by
    intro τ₂ τ₁ hsub hne x hx2 hx1
    have h12 : τ₁.1 ⊆ τ₂.1 := hface_sub_of_int_inter hx1 hx2
    exact hne (Subtype.ext (hsub.antisymm h12))
  have hPQsub : ∀ c₁ c₂, c₂ ≠ c₁ → P c₂ ⊆ P c₁ → Q c₂ ⊆ Q c₁ \ Qo c₁ := by
    intro c₁ c₂ hne hPsub
    cases c₁ with
    | graph τ₁ j₁ =>
      cases c₂ with
      | graph τ₂ j₂ =>
        obtain ⟨x₂, hx₂⟩ := nonempty_intrinsicInterior_convexHull_face K₁ τ₂.2
        have hmem := mem_graphOn.mp (hPsub (show (x₂, aff τ₂ j₂ x₂) ∈ P (.graph τ₂ j₂) from
          mem_graphOn.mpr ⟨intrinsicInterior_subset hx₂, rfl⟩))
        have hsub : τ₂.1 ⊆ τ₁.1 := hface_sub_of_int_inter hx₂ hmem.1
        have hjeq : j₂ = mapIdx τ₂ τ₁ hsub j₁ := by
          have heq : aff τ₁ j₁ x₂ = aff τ₂ j₂ x₂ := hmem.2
          rw [hmapIdx_aff τ₂ τ₁ hsub j₁ x₂ (intrinsicInterior_subset hx₂)] at heq
          exact (haff_strict_int τ₂ x₂ hx₂).injective heq.symm
        have hτne : τ₂ ≠ τ₁ := by
          intro hτeq
          subst hτeq
          rw [hmapIdx_refl] at hjeq
          exact hne (by rw [hjeq])
        rintro ⟨y, t⟩ hyt
        obtain ⟨hy, hteq⟩ := mem_graphOn.mp hyt
        dsimp only at hy hteq; subst hteq
        refine ⟨mem_graphOn.mpr ⟨convexHull_mono (Finset.coe_subset.mpr hsub) hy, ?_⟩,
          fun hQo ↦ ?_⟩
        · rw [hjeq]; exact hmapIdx_fn τ₂ τ₁ hsub j₁ y hy
        · exact hdisj_of_ssub hsub hτne y hy (mem_graphOn.mp hQo).1
      | band τ₂ j₂ =>
        obtain ⟨x₂, hx₂⟩ := nonempty_intrinsicInterior_convexHull_face K₁ τ₂.2
        have h1 := mem_graphOn.mp (hPsub (show (x₂, aff τ₂ j₂.castSucc x₂) ∈ P (.band τ₂ j₂) from
          mem_closedRegionBetween.mpr ⟨intrinsicInterior_subset hx₂, le_rfl,
            haff_mono τ₂ x₂ (intrinsicInterior_subset hx₂) (Fin.castSucc_lt_succ (i := j₂)).le⟩))
        have h2 := mem_graphOn.mp (hPsub (show (x₂, aff τ₂ j₂.succ x₂) ∈ P (.band τ₂ j₂) from
          mem_closedRegionBetween.mpr ⟨intrinsicInterior_subset hx₂,
            haff_mono τ₂ x₂ (intrinsicInterior_subset hx₂) (Fin.castSucc_lt_succ (i := j₂)).le,
            le_rfl⟩))
        have hlt := haff_strict_int τ₂ x₂ hx₂ (Fin.castSucc_lt_succ (i := j₂))
        exact (hlt.ne (h1.2.symm.trans h2.2)).elim
    | band τ₁ j₁ =>
      cases c₂ with
      | graph τ₂ j₂ =>
        obtain ⟨x₂, hx₂⟩ := nonempty_intrinsicInterior_convexHull_face K₁ τ₂.2
        have hmem := mem_closedRegionBetween.mp (hPsub
          (show (x₂, aff τ₂ j₂ x₂) ∈ P (.graph τ₂ j₂) from
            mem_graphOn.mpr ⟨intrinsicInterior_subset hx₂, rfl⟩))
        have hsub : τ₂.1 ⊆ τ₁.1 := hface_sub_of_int_inter hx₂ hmem.1
        let a₁ := mapIdx τ₂ τ₁ hsub j₁.castSucc
        let b₁ := mapIdx τ₂ τ₁ hsub j₁.succ
        have ha₁ : a₁ ≤ j₂ := (haff_strict_int τ₂ x₂ hx₂).le_iff_le.mp <| by
          have := hmem.2.1
          rwa [hmapIdx_aff τ₂ τ₁ hsub j₁.castSucc x₂ (intrinsicInterior_subset hx₂)] at this
        have hb₁ : j₂ ≤ b₁ := (haff_strict_int τ₂ x₂ hx₂).le_iff_le.mp <| by
          have := hmem.2.2
          rwa [hmapIdx_aff τ₂ τ₁ hsub j₁.succ x₂ (intrinsicInterior_subset hx₂)] at this
        rintro ⟨y, t⟩ hyt
        obtain ⟨hy, hteq⟩ := mem_graphOn.mp hyt
        dsimp only at hy hteq; subst hteq
        refine ⟨mem_closedRegionBetween.mpr
          ⟨convexHull_mono (Finset.coe_subset.mpr hsub) hy, ?_, ?_⟩, fun hQo ↦ ?_⟩
        · rw [hmapIdx_fn τ₂ τ₁ hsub j₁.castSucc y hy]
          exact (st (ctrl τ₂)).mono_hull y (hctrl_hull τ₂ hy) ha₁
        · rw [hmapIdx_fn τ₂ τ₁ hsub j₁.succ y hy]
          exact (st (ctrl τ₂)).mono_hull y (hctrl_hull τ₂ hy) hb₁
        · by_cases hτeq : τ₂ = τ₁
          · subst hτeq
            have ha' : j₁.castSucc ≤ j₂ := by simpa [a₁, hmapIdx_refl] using ha₁
            have hb' : j₂ ≤ j₁.succ := by simpa [b₁, hmapIdx_refl] using hb₁
            have hcases : j₂ = j₁.castSucc ∨ j₂ = j₁.succ := by
              have h1 : j₁.1 ≤ j₂.1 := ha'
              have h2 : j₂.1 ≤ j₁.1 + 1 := hb'
              rcases Nat.eq_or_lt_of_le h1 with h | h
              · exact Or.inl (Fin.ext h.symm)
              · exact Or.inr (Fin.ext (by change j₂.1 = j₁.1 + 1; omega))
            rcases hcases with rfl | rfl
            · exact hQo.2.1.false
            · exact hQo.2.2.false
          · exact hdisj_of_ssub hsub hτeq y hy hQo.1
      | band τ₂ j₂ =>
        obtain ⟨x₂, hx₂⟩ := nonempty_intrinsicInterior_convexHull_face K₁ τ₂.2
        have h1 := mem_closedRegionBetween.mp (hPsub
          (show (x₂, aff τ₂ j₂.castSucc x₂) ∈ P (.band τ₂ j₂) from
            mem_closedRegionBetween.mpr ⟨intrinsicInterior_subset hx₂, le_rfl,
              haff_mono τ₂ x₂ (intrinsicInterior_subset hx₂)
                (Fin.castSucc_lt_succ (i := j₂)).le⟩))
        have h2 := mem_closedRegionBetween.mp (hPsub
          (show (x₂, aff τ₂ j₂.succ x₂) ∈ P (.band τ₂ j₂) from
            mem_closedRegionBetween.mpr ⟨intrinsicInterior_subset hx₂,
              haff_mono τ₂ x₂ (intrinsicInterior_subset hx₂) (Fin.castSucc_lt_succ (i := j₂)).le,
              le_rfl⟩))
        have hsub : τ₂.1 ⊆ τ₁.1 := hface_sub_of_int_inter hx₂ h1.1
        let a₁ := mapIdx τ₂ τ₁ hsub j₁.castSucc
        let b₁ := mapIdx τ₂ τ₁ hsub j₁.succ
        have ha₁ : a₁ ≤ j₂.castSucc := (haff_strict_int τ₂ x₂ hx₂).le_iff_le.mp <| by
          have := h1.2.1
          rwa [hmapIdx_aff τ₂ τ₁ hsub j₁.castSucc x₂ (intrinsicInterior_subset hx₂)] at this
        have hb₁ : j₂.succ ≤ b₁ := (haff_strict_int τ₂ x₂ hx₂).le_iff_le.mp <| by
          have := h2.2.2
          rwa [hmapIdx_aff τ₂ τ₁ hsub j₁.succ x₂ (intrinsicInterior_subset hx₂)] at this
        have hτne : τ₂ ≠ τ₁ := by
          intro hτeq
          subst hτeq
          have ha' : j₁.castSucc ≤ j₂.castSucc := by simpa [a₁, hmapIdx_refl] using ha₁
          have hb' : j₂.succ ≤ j₁.succ := by simpa [b₁, hmapIdx_refl] using hb₁
          have hj : j₂ = j₁ := Fin.ext (by
            have : j₁.1 ≤ j₂.1 := ha'
            have : j₂.1 + 1 ≤ j₁.1 + 1 := hb'
            omega)
          exact hne (by rw [hj])
        rintro ⟨y, t⟩ hyt
        obtain ⟨hy, ht1, ht2⟩ := mem_closedRegionBetween.mp hyt
        refine ⟨mem_closedRegionBetween.mpr
          ⟨convexHull_mono (Finset.coe_subset.mpr hsub) hy, ?_, ?_⟩, fun hQo ↦ ?_⟩
        · rw [hmapIdx_fn τ₂ τ₁ hsub j₁.castSucc y hy]
          exact ((st (ctrl τ₂)).mono_hull y (hctrl_hull τ₂ hy) ha₁).trans ht1
        · rw [hmapIdx_fn τ₂ τ₁ hsub j₁.succ y hy]
          exact ht2.trans ((st (ctrl τ₂)).mono_hull y (hctrl_hull τ₂ hy) hb₁)
        · exact hdisj_of_ssub hsub hτne y hy hQo.1
  have hCell : ∀ c, ∃ e : P c ≃ₜ Q c,
      ∀ z : P c, (z : (Fin n → ℝ) × ℝ) ∈ intrinsicInterior ℝ (P c) ↔
        (e z : (Fin n → ℝ) × ℝ) ∈ Qo c := by
    intro c
    cases c with
    | graph τ j =>
      obtain ⟨e, he⟩ := exists_cellHomeomorph_graph
        (U := intrinsicInterior ℝ (convexHull ℝ (τ.1 : Set (Fin n → ℝ))))
        (aff τ j).continuous.continuousOn (((st (ctrl τ)).cont j).mono (hctrl_hull τ))
      refine ⟨e, fun z ↦ ?_⟩
      rw [hPint_graph]
      exact he z
    | band τ j =>
      obtain ⟨e, he⟩ := exists_cellHomeomorph_band
        (U := intrinsicInterior ℝ (convexHull ℝ (τ.1 : Set (Fin n → ℝ))))
        (aff τ j.castSucc).continuous.continuousOn
        (aff τ j.succ).continuous.continuousOn
        (((st (ctrl τ)).cont j.castSucc).mono (hctrl_hull τ))
        (((st (ctrl τ)).cont j.succ).mono (hctrl_hull τ))
        (fun x hx ↦ haff_mono τ x hx (Fin.castSucc_lt_succ (i := j)).le)
        (fun x hx ↦ (st (ctrl τ)).mono_hull x (hctrl_hull τ hx) (Fin.castSucc_lt_succ (i := j)).le)
        (fun x hx ↦ hCollapse τ j x hx)
        (fun x hx ↦ haff_strict_int τ x hx (Fin.castSucc_lt_succ (i := j)))
        (fun x hx ↦ (st (ctrl τ)).strictMono_int x (hctrl_int τ hx) (Fin.castSucc_lt_succ (i := j)))
      refine ⟨e, fun z ↦ ?_⟩
      rw [hPint_band]
      exact he z
  -- Glue cell homeomorphisms via `exists_homeomorph_of_cellData`.
  let : Finite (CellIdx K₁ k) := finite_cellIdx hK₁fin k
  obtain ⟨Ψ, _, hΨ_int⟩ :=
    exists_homeomorph_of_cellData P Q Qo hPc hPv hPne hQo_sub hPdisj hQdisj hPcov hQcov hPQsub hCell
  have hUnionP : (⋃ c, P c) = K₁.space ×ˢ Icc (-M) M := by
    ext ⟨x, t⟩
    simp only [mem_iUnion, mem_prod, mem_Icc]
    constructor
    · rintro ⟨c, hc⟩
      cases c with
      | graph τ j =>
        obtain ⟨hx, hteq⟩ := mem_graphOn.mp hc
        dsimp only at hx hteq; subst hteq
        refine ⟨K₁.convexHull_subset_space τ.2 hx, ?_, ?_⟩
        · rw [← haff_lo τ x hx]; exact haff_mono τ x hx (Fin.zero_le j)
        · rw [← haff_hi τ x hx]; exact haff_mono τ x hx (Fin.le_last j)
      | band τ j =>
        obtain ⟨hx, h1, h2⟩ := mem_closedRegionBetween.mp hc
        refine ⟨K₁.convexHull_subset_space τ.2 hx, ?_, ?_⟩
        · rw [← haff_lo τ x hx]; exact (haff_mono τ x hx (Fin.zero_le _)).trans h1
        · rw [← haff_hi τ x hx]; exact h2.trans (haff_mono τ x hx (Fin.le_last _))
    · rintro ⟨hx, hlo, hhi⟩
      obtain ⟨τ, hτK, hxint⟩ := (K₁.existsUnique_mem_intrinsicInterior hx).exists
      let τ' : K₁.faces := ⟨τ, hτK⟩
      have hlo' : aff τ' 0 x ≤ t := by
        rw [haff_lo τ' x (intrinsicInterior_subset hxint)]; exact hlo
      have hhi' : t ≤ aff τ' (Fin.last (k τ')) x := by
        rw [haff_hi τ' x (intrinsicInterior_subset hxint)]; exact hhi
      rcases eq_or_mem_Ioo_of_strictMono (v := fun j ↦ aff τ' j x) hlo' hhi' with
        ⟨j, rfl⟩ | ⟨j, h1, h2⟩
      · exact ⟨.graph τ' j, mem_graphOn.mpr ⟨intrinsicInterior_subset hxint, rfl⟩⟩
      · exact ⟨.band τ' j, mem_closedRegionBetween.mpr
          ⟨intrinsicInterior_subset hxint, h1.le, h2.le⟩⟩
  have hUnionQ : (⋃ c, Q c) = K₁.space ×ˢ Icc (-M) M := by
    ext ⟨x, t⟩
    simp only [mem_iUnion, mem_prod, mem_Icc]
    constructor
    · rintro ⟨c, hc⟩
      cases c with
      | graph τ j =>
        obtain ⟨hx, hteq⟩ := mem_graphOn.mp hc
        dsimp only at hx hteq; subst hteq
        refine ⟨K₁.convexHull_subset_space τ.2 hx, ?_, ?_⟩
        · exact ((st (ctrl τ)).lo x (hctrl_hull τ hx)).symm.trans_le
            ((st (ctrl τ)).mono_hull x (hctrl_hull τ hx) (Fin.zero_le j))
        · exact ((st (ctrl τ)).mono_hull x (hctrl_hull τ hx) (Fin.le_last j)).trans_eq
            ((st (ctrl τ)).hi x (hctrl_hull τ hx))
      | band τ j =>
        obtain ⟨hx, h1, h2⟩ := mem_closedRegionBetween.mp hc
        refine ⟨K₁.convexHull_subset_space τ.2 hx, ?_, ?_⟩
        · exact ((st (ctrl τ)).lo x (hctrl_hull τ hx)).symm.trans_le
            (((st (ctrl τ)).mono_hull x (hctrl_hull τ hx) (Fin.zero_le _)).trans h1)
        · exact (h2.trans ((st (ctrl τ)).mono_hull x (hctrl_hull τ hx) (Fin.le_last _))).trans_eq
            ((st (ctrl τ)).hi x (hctrl_hull τ hx))
    · rintro ⟨hx, hlo, hhi⟩
      obtain ⟨τ, hτK, hxint⟩ := (K₁.existsUnique_mem_intrinsicInterior hx).exists
      let τ' : K₁.faces := ⟨τ, hτK⟩
      have hlo' : (st (ctrl τ')).fn 0 x ≤ t :=
        ((st (ctrl τ')).lo x (hctrl_hull τ' (intrinsicInterior_subset hxint))).trans_le hlo
      have hhi' : t ≤ (st (ctrl τ')).fn (Fin.last (k τ')) x :=
        hhi.trans_eq ((st (ctrl τ')).hi x (hctrl_hull τ' (intrinsicInterior_subset hxint))).symm
      rcases eq_or_mem_Ioo_of_strictMono (v := fun j ↦ (st (ctrl τ')).fn j x) hlo' hhi' with
        ⟨j, rfl⟩ | ⟨j, h1, h2⟩
      · exact ⟨.graph τ' j, mem_graphOn.mpr ⟨intrinsicInterior_subset hxint, rfl⟩⟩
      · exact ⟨.band τ' j, mem_closedRegionBetween.mpr
          ⟨intrinsicInterior_subset hxint, h1.le, h2.le⟩⟩
  -- Subdivide the rectilinear cell family `P` into a finite simplicial complex `L`.
  choose pt hpt using fun c : CellIdx K₁ k ↦ (hPne c).intrinsicInterior (hPv c)
  have hPfr : ∀ c, intrinsicFrontier ℝ (P c) ⊆ ⋃ (c') (_ : c' ≠ c ∧ P c' ⊆ P c), P c' := by
    intro c z hz
    have hz' : z ∈ P c \ intrinsicInterior ℝ (P c) :=
      ((hPc c).isClosed.sdiff_intrinsicInterior (𝕜 := ℝ)).symm ▸ hz
    obtain ⟨c', hzc', hc'P⟩ := hPcov c z hz'.1
    have hne : c' ≠ c := fun h ↦ hz'.2 (h ▸ hzc')
    exact mem_iUnion₂.mpr ⟨c', ⟨hne, hc'P⟩, intrinsicInterior_subset hzc'⟩
  obtain ⟨L, hLspace, hLrestrict, hLface, _⟩ := SimplicialComplex.exists_subdivision
    P hPc hPv pt hpt (locallyFinite_of_finite P) hPdisj hPfr
  have hLfin : L.faces.Finite := by
    refine (Set.finite_iUnion fun c ↦ (hLrestrict c).2).subset fun ρ hρ ↦ ?_
    obtain ⟨c, _, hρP⟩ := hLface ρ hρ
    exact mem_iUnion.mpr ⟨c, SimplicialComplex.mem_restrict_faces.mpr ⟨hρ, hρP⟩⟩
  -- Global homeomorphism `G_map : L.space ≃ₜ sh '' (B₀ ×ˢ Icc (-M) M)`.
  let toBox : (⋃ c, Q c : Set ((Fin n → ℝ) × ℝ)) ≃ₜ (B₀ ×ˢ Icc (-M) M : Set ((Fin n → ℝ) × ℝ)) :=
    { toFun := fun z ↦
        have hz : z.1 ∈ K₁.space ×ˢ Icc (-M) M := (Set.ext_iff.mp hUnionQ z.1).mp z.2
        ⟨((Φ₀ ⟨z.1.1, hK₁_space ▸ hz.1⟩ : Fin n → ℝ), z.1.2),
          (Φ₀ ⟨z.1.1, hK₁_space ▸ hz.1⟩).2, hz.2⟩
      invFun := fun w ↦
        ⟨((Φ₀.symm ⟨w.1.1, w.2.1⟩ : Fin n → ℝ), w.1.2),
          hUnionQ.symm ▸ ⟨hK₁_space.symm ▸ (Φ₀.symm ⟨w.1.1, w.2.1⟩).2, w.2.2⟩⟩
      left_inv := fun z ↦ Subtype.ext <| Prod.ext (by simp) rfl
      right_inv := fun w ↦ Subtype.ext <| Prod.ext (by simp) rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp (Φ₀.continuous.comp
            ((continuous_fst.comp continuous_subtype_val).subtype_mk
              fun z ↦ hK₁_space ▸ ((Set.ext_iff.mp hUnionQ z.1).mp z.2).1))).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp (Φ₀.symm.continuous.comp
            ((continuous_fst.comp continuous_subtype_val).subtype_mk
              fun w ↦ w.2.1))).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _ }
  let shBox : (B₀ ×ˢ Icc (-M) M : Set ((Fin n → ℝ) × ℝ)) ≃ₜ
      (sh '' (B₀ ×ˢ Icc (-M) M) : Set (Fin (n + 1) → ℝ)) :=
    { toFun := fun w ↦ ⟨sh w.1, ⟨w.1, w.2, rfl⟩⟩
      invFun := fun y ↦ ⟨sh.symm y.1, by
        obtain ⟨w, hw, hy⟩ := y.2
        simpa [← hy] using hw⟩
      left_inv := fun w ↦ Subtype.ext (sh.symm_apply_apply w.1)
      right_inv := fun y ↦ Subtype.ext (sh.apply_symm_apply y.1)
      continuous_toFun := continuous_induced_rng.mpr (sh.continuous.comp continuous_subtype_val)
      continuous_invFun :=
        continuous_induced_rng.mpr (sh.symm.continuous.comp continuous_subtype_val) }
  let G_map : L.space ≃ₜ (sh '' (B₀ ×ˢ Icc (-M) M) : Set (Fin (n + 1) → ℝ)) :=
    (((Homeomorph.setCongr hLspace).trans Ψ).trans toBox).trans shBox
  -- Every `p ∈ P_all` is sign-invariant on the `G_map`-image of every open simplex of `L`.
  have hSign_open : ∀ ρ ∈ L.faces, ∀ p ∈ P_all,
      SignInvariant (fun y : Fin (n + 1) → ℝ ↦ MvPolynomial.eval y p)
        (Subtype.val '' (G_map '' {z : L.space |
          (z : (Fin n → ℝ) × ℝ) ∈
            intrinsicInterior ℝ (convexHull ℝ (ρ : Set ((Fin n → ℝ) × ℝ)))})) := by
    intro ρ hρ p hp
    by_cases hp0 : p = 0
    · subst hp0
      exact (signInvariant_const 0).congr fun _ _ ↦ by simp
    · have hp_nz : p ∈ P_nz := Finset.mem_filter.mpr ⟨hp, hp0⟩
      let q : G := ⟨shearToPolynomial 0 a p,
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp_nz))⟩
      obtain ⟨c, hpt_mem, hρP⟩ := hLface ρ hρ
      have hρ_int_sub : intrinsicInterior ℝ (convexHull ℝ (ρ : Set ((Fin n → ℝ) × ℝ))) ⊆
          intrinsicInterior ℝ (P c) :=
        intrinsicInterior_mono_of_inter_intrinsicInterior_nonempty (hPv c)
          (convexHull_min hρP (hPv c)) ⟨pt c, subset_convexHull ℝ _ hpt_mem, hpt c⟩
      -- Every `y` in the `G_map`-image comes from a `u ∈ Qo c`.
      let liftQo : (Fin n → ℝ) × ℝ → Fin (n + 1) → ℝ := fun u ↦
        if hu : u.1 ∈ K₀.space then sh ((Φ₀ ⟨u.1, hu⟩ : Fin n → ℝ), u.2) else 0
      have himg_sub : Subtype.val '' (G_map '' {z : L.space |
          (z : (Fin n → ℝ) × ℝ) ∈ intrinsicInterior ℝ (convexHull ℝ (ρ : Set ((Fin n → ℝ) × ℝ)))}) ⊆
          liftQo '' Qo c := by
        rintro _ ⟨_, ⟨z, hzint, rfl⟩, rfl⟩
        let u := (Ψ ⟨z.1, hLspace ▸ z.2⟩ : (Fin n → ℝ) × ℝ)
        have huQo : u ∈ Qo c := by
          rw [← hΨ_int c]
          exact ⟨Ψ ⟨z.1, hLspace ▸ z.2⟩,
            ⟨⟨z.1, hLspace ▸ z.2⟩, hρ_int_sub hzint, rfl⟩, rfl⟩
        have huQ : u ∈ K₁.space ×ˢ Icc (-M) M :=
          (Set.ext_iff.mp hUnionQ u).mp (Ψ ⟨z.1, hLspace ▸ z.2⟩).2
        have huK : u.1 ∈ K₀.space := hK₁_space ▸ huQ.1
        refine ⟨u, huQo, ?_⟩
        simp only [liftQo, huK, ↓reduceDIte]
        rfl
      refine SignInvariant.mono ?_ himg_sub
      rw [signInvariant_image]
      have hcongr : EqOn ((fun y ↦ MvPolynomial.eval y p) ∘ liftQo)
          (fun u : (Fin n → ℝ) × ℝ ↦
            if hu : u.1 ∈ K₀.space then
              (q.1.map (MvPolynomial.eval (Φ₀ ⟨u.1, hu⟩ : Fin n → ℝ))).eval u.2
            else 0) (Qo c) := by
        intro u hu
        have huK : u.1 ∈ K₀.space := by
          cases c with
          | graph τ j =>
            exact hK₁_space ▸ K₁.convexHull_subset_space τ.2
              (intrinsicInterior_subset (mem_graphOn.mp hu).1)
          | band τ j =>
            exact hK₁_space ▸ K₁.convexHull_subset_space τ.2 (intrinsicInterior_subset hu.1)
        simp only [Function.comp_apply, liftQo, huK, ↓reduceDIte]
        rw [eval_shearHomeomorph, Polynomial.eval_map]
      refine SignInvariant.congr ?_ hcongr.symm
      cases c with
      | graph τ j =>
        exact (hst_sec (ctrl τ) q j).mono fun u hu ↦
          mem_graphOn.mpr ⟨hctrl_int τ (mem_graphOn.mp hu).1, (mem_graphOn.mp hu).2⟩
      | band τ j =>
        exact (hst_band (ctrl τ) q j).mono fun u hu ↦ ⟨hctrl_int τ hu.1, hu.2⟩
  -- Compatibility of `L` with `B` and every `S j`.
  have hB_sub_box : B ⊆ sh '' (B₀ ×ˢ Icc (-M) M) := by
    intro y hy
    refine ⟨sh.symm y, ⟨⟨sh.symm y, by simpa [B'] using hy, rfl⟩, ?_⟩, sh.apply_symm_apply y⟩
    exact hB'_height (sh.symm y) (by simpa [B'] using hy)
  let B_L : Set ((Fin n → ℝ) × ℝ) :=
    Subtype.val '' (G_map.symm '' {y : sh '' (B₀ ×ˢ Icc (-M) M) | (y : Fin (n + 1) → ℝ) ∈ B})
  have hB_L_sub : B_L ⊆ L.space := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  have hLspace_compact : IsCompact L.space := by
    rw [hLspace, hUnionP]
    have hK₁_comp : IsCompact K₁.space := by
      have : K₁.space = ⋃ τ : K₁.faces, convexHull ℝ (τ.1 : Set (Fin n → ℝ)) := by
        ext x; simp [SimplicialComplex.mem_space_iff]
      rw [this]
      let : Finite K₁.faces := hK₁fin.to_subtype
      exact isCompact_iUnion fun τ ↦ τ.1.finite_toSet.isCompact_convexHull ℝ
    exact hK₁_comp.prod isCompact_Icc
  have hB_L_closed : IsClosed B_L := by
    let : CompactSpace L.space := isCompact_iff_compactSpace.mp hLspace_compact
    have hsub_cl : IsClosed {y : sh '' (B₀ ×ˢ Icc (-M) M) | (y : Fin (n + 1) → ℝ) ∈ B} :=
      hBcomp.isClosed.preimage continuous_subtype_val
    have hL_cl : IsClosed (G_map.symm '' {y : sh '' (B₀ ×ˢ Icc (-M) M) |
        (y : Fin (n + 1) → ℝ) ∈ B}) :=
      G_map.symm.isClosedMap _ hsub_cl
    exact (hL_cl.isCompact.image continuous_subtype_val).isClosed
  have hB_L_compat : ∀ ρ ∈ L.faces,
      intrinsicInterior ℝ (convexHull ℝ (ρ : Set ((Fin n → ℝ) × ℝ))) ⊆ B_L ∨
        Disjoint (intrinsicInterior ℝ (convexHull ℝ (ρ : Set ((Fin n → ℝ) × ℝ)))) B_L := by
    intro ρ hρ
    have hsi : ∀ i : Fin mB, SignInvariant (fun y ↦ MvPolynomial.eval y (pB i))
        (Subtype.val '' (G_map '' {z : L.space |
          (z : (Fin n → ℝ) × ℝ) ∈
            intrinsicInterior ℝ (convexHull ℝ (ρ : Set ((Fin n → ℝ) × ℝ)))})) :=
      fun i ↦ hSign_open ρ hρ (pB i)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rcases subset_or_disjoint_setOf_sign hsi ΦB with hsub | hdisj
    · rw [← hB_eq] at hsub
      left
      intro z hz
      have hzL : z ∈ L.space := L.convexHull_subset_space hρ (intrinsicInterior_subset hz)
      have hyB : (G_map ⟨z, hzL⟩ : Fin (n + 1) → ℝ) ∈ B :=
        hsub ⟨G_map ⟨z, hzL⟩, ⟨⟨z, hzL⟩, hz, rfl⟩, rfl⟩
      refine ⟨⟨z, hzL⟩, ⟨G_map ⟨z, hzL⟩, hyB, G_map.symm_apply_apply _⟩, rfl⟩
    · rw [← hB_eq] at hdisj
      right
      refine Set.disjoint_left.mpr fun z hz hzB ↦ ?_
      obtain ⟨z', ⟨y, hyB, rfl⟩, hzz'⟩ := hzB
      have hy_eq : G_map ⟨z, L.convexHull_subset_space hρ (intrinsicInterior_subset hz)⟩ = y := by
        have : (⟨z, L.convexHull_subset_space hρ (intrinsicInterior_subset hz)⟩ : L.space) =
            G_map.symm y := Subtype.ext hzz'.symm
        rw [this, G_map.apply_symm_apply]
      refine Set.disjoint_left.mp hdisj ?_ hyB
      exact ⟨y, ⟨⟨z, L.convexHull_subset_space hρ (intrinsicInterior_subset hz)⟩, hz, hy_eq⟩, rfl⟩
  let L_B : SimplicialComplex ℝ ((Fin n → ℝ) × ℝ) :=
    subcomplexOfOpenSimplexCompatible L hB_L_closed
  have hL_B_space : L_B.space = B_L :=
    space_subcomplexOfOpenSimplexCompatible L hB_L_closed hB_L_sub hB_L_compat
  have hL_B_fin : L_B.faces.Finite := hLfin.subset fun _ hρ ↦ hρ.1
  -- Restrict `G_map` to `Φ_B : L_B.space ≃ₜ B`.
  have hG_maps_B : ∀ z : L_B.space,
      (G_map ⟨z.1, hB_L_sub ((Set.ext_iff.mp hL_B_space z.1).mp z.2)⟩ : Fin (n + 1) → ℝ) ∈ B := by
    intro z
    have hzBL : z.1 ∈ B_L := (Set.ext_iff.mp hL_B_space z.1).mp z.2
    obtain ⟨z', ⟨y, hyB, rfl⟩, hzz'⟩ := hzBL
    have h1 : (⟨z.1, hB_L_sub ((Set.ext_iff.mp hL_B_space z.1).mp z.2)⟩ : L.space) =
        G_map.symm y := Subtype.ext hzz'.symm
    rw [h1, G_map.apply_symm_apply]
    exact hyB
  let Φ_B : L_B.space ≃ₜ B :=
    { toFun := fun z ↦
        ⟨(G_map ⟨z.1, hB_L_sub ((Set.ext_iff.mp hL_B_space z.1).mp z.2)⟩ : Fin (n + 1) → ℝ),
          hG_maps_B z⟩
      invFun := fun y ↦ ⟨(G_map.symm ⟨y.1, hB_sub_box y.2⟩ : (Fin n → ℝ) × ℝ),
        (Set.ext_iff.mp hL_B_space _).mpr ⟨G_map.symm ⟨y.1, hB_sub_box y.2⟩,
          ⟨⟨y.1, hB_sub_box y.2⟩, y.2, rfl⟩, rfl⟩⟩
      left_inv := fun z ↦ Subtype.ext <| by
        change (G_map.symm (G_map ⟨z.1, hB_L_sub ((Set.ext_iff.mp hL_B_space z.1).mp z.2)⟩) :
          (Fin n → ℝ) × ℝ) = z.1
        simp
      right_inv := fun y ↦ Subtype.ext <| by
        change (G_map (G_map.symm ⟨y.1, hB_sub_box y.2⟩) : Fin (n + 1) → ℝ) = y.1
        simp
      continuous_toFun :=
        (continuous_subtype_val.comp (G_map.continuous.comp
          (continuous_subtype_val.subtype_mk
            fun z ↦ hB_L_sub ((Set.ext_iff.mp hL_B_space z.1).mp z.2)))).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp (G_map.symm.continuous.comp
          (continuous_subtype_val.subtype_mk fun y ↦ hB_sub_box y.2))).subtype_mk _ }
  -- Transport `L_B` from `(Fin n → ℝ) × ℝ` to `Fin (n + 1) → ℝ` via `shearLinearEquiv a`.
  let shAff : ((Fin n → ℝ) × ℝ) ≃ᴬ[ℝ] (Fin (n + 1) → ℝ) :=
    (shearLinearEquiv a).toContinuousLinearEquiv.toContinuousAffineEquiv
  let K : SimplicialComplex ℝ (Fin (n + 1) → ℝ) :=
    L_B.map sh (sh.injective.injOn)
      (fun _ _ ↦ ⟨shAff.toAffineEquiv.toAffineMap, fun _ _ ↦ rfl⟩)
  have hK_fin : K.faces.Finite := L_B.finite_faces_map hL_B_fin
  have hK_space : K.space = sh '' L_B.space := L_B.space_map
  let shSub : L_B.space ≃ₜ K.space :=
    { toFun := fun z ↦ ⟨sh z.1, (Set.ext_iff.mp hK_space _).mpr ⟨z.1, z.2, rfl⟩⟩
      invFun := fun y ↦ ⟨sh.symm y.1, by
        have hy' : y.1 ∈ sh '' L_B.space := (Set.ext_iff.mp hK_space y.1).mp y.2
        obtain ⟨z, hz, hy⟩ := hy'
        simpa [← hy] using hz⟩
      left_inv := fun z ↦ Subtype.ext (sh.symm_apply_apply z.1)
      right_inv := fun y ↦ Subtype.ext (sh.apply_symm_apply y.1)
      continuous_toFun := continuous_induced_rng.mpr (sh.continuous.comp continuous_subtype_val)
      continuous_invFun :=
        continuous_induced_rng.mpr (sh.symm.continuous.comp continuous_subtype_val) }
  let Φ : K.space ≃ₜ B := shSub.symm.trans Φ_B
  refine ⟨K, Φ, hK_fin, fun j s hs ↦ ?_⟩
  obtain ⟨ρ, hρLB, hρs⟩ := SimplicialComplex.mem_map_faces.mp hs
  have hsi : ∀ i : Fin (mS j), SignInvariant (fun y ↦ MvPolynomial.eval y (pS j i))
      (Subtype.val '' (G_map '' {z : L.space |
        (z : (Fin n → ℝ) × ℝ) ∈
          intrinsicInterior ℝ (convexHull ℝ (ρ : Set ((Fin n → ℝ) × ℝ)))})) :=
    fun i ↦ hSign_open ρ hρLB.1 (pS j i)
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))
  have himg_eq : Subtype.val '' (Φ '' {y : K.space |
      (y : Fin (n + 1) → ℝ) ∈
        intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin (n + 1) → ℝ)))}) ⊆
      Subtype.val '' (G_map '' {z : L.space |
        (z : (Fin n → ℝ) × ℝ) ∈
          intrinsicInterior ℝ (convexHull ℝ (ρ : Set ((Fin n → ℝ) × ℝ)))}) := by
    rintro _ ⟨_, ⟨y, hyint, rfl⟩, rfl⟩
    have hs_eq : (s : Set (Fin (n + 1) → ℝ)) = shAff '' (ρ : Set ((Fin n → ℝ) × ℝ)) := hρs.symm
    have hch : convexHull ℝ (shAff '' (ρ : Set ((Fin n → ℝ) × ℝ))) =
        shAff '' convexHull ℝ (ρ : Set ((Fin n → ℝ) × ℝ)) :=
      (AffineMap.image_convexHull (f := shAff.toAffineEquiv.toAffineMap) _).symm
    have hint_eq : intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin (n + 1) → ℝ))) =
        shAff '' intrinsicInterior ℝ (convexHull ℝ (ρ : Set ((Fin n → ℝ) × ℝ))) := by
      rw [hs_eq, hch, shAff.intrinsicInterior_image]
    rw [hint_eq] at hyint
    obtain ⟨z, hzint, hzy⟩ := hyint
    have hz_eq : (shSub.symm y : (Fin n → ℝ) × ℝ) = z := by
      change sh.symm y.1 = z
      rw [← hzy]
      exact sh.symm_apply_apply z
    refine ⟨G_map ⟨z, L.convexHull_subset_space hρLB.1 (intrinsicInterior_subset hzint)⟩,
      ⟨⟨z, L.convexHull_subset_space hρLB.1 (intrinsicInterior_subset hzint)⟩, hzint, rfl⟩, ?_⟩
    change (G_map ⟨z, _⟩ : Fin (n + 1) → ℝ) =
      (G_map ⟨(shSub.symm y : (Fin n → ℝ) × ℝ), _⟩ : Fin (n + 1) → ℝ)
    congr 1
    exact congrArg G_map (Subtype.ext hz_eq.symm)
  rcases subset_or_disjoint_setOf_sign hsi (ΦS j) with hsub | hdisj
  · rw [← hS_eq j] at hsub
    exact Or.inl (himg_eq.trans hsub)
  · rw [← hS_eq j] at hdisj
    exact Or.inr (hdisj.mono_left himg_eq)

/-- Base case `n = 0`: every compact semialgebraic subset of `Fin 0 → ℝ` admits a finite
triangulation compatible with any finite family of subsets. -/
private theorem triangulate_zero (B : Set (Fin 0 → ℝ))
    (r : ℕ) (S : Fin r → Set (Fin 0 → ℝ)) :
    ∃ (K : SimplicialComplex ℝ (Fin 0 → ℝ)) (Φ : K.space ≃ₜ B),
      K.faces.Finite ∧
      ∀ (j : Fin r) (s : Finset (Fin 0 → ℝ)), s ∈ K.faces →
        (Subtype.val '' (Φ '' {x | (x : Fin 0 → ℝ) ∈
          intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin 0 → ℝ)))}) ⊆ S j) ∨
        Disjoint (Subtype.val '' (Φ '' {x | (x : Fin 0 → ℝ) ∈
          intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin 0 → ℝ)))})) (S j) := by
  by_cases hB : B.Nonempty
  · have hBuniv : B = {(0 : Fin 0 → ℝ)} := by
      ext x
      rw [mem_singleton_iff]
      obtain ⟨y, hy⟩ := hB
      exact ⟨fun _ ↦ Subsingleton.elim x 0, fun _ ↦ (Subsingleton.elim y x) ▸ hy⟩
    let K : SimplicialComplex ℝ (Fin 0 → ℝ) :=
      { faces := {({0} : Finset (Fin 0 → ℝ))}
        isRelLowerSet_faces := by
          intro s hs
          rw [mem_singleton_iff] at hs
          subst hs
          refine ⟨Finset.singleton_nonempty _, fun t hts htne ↦ ?_⟩
          rw [mem_singleton_iff]
          exact (Finset.subset_singleton_iff.mp hts).resolve_left htne.ne_empty
        indep := by
          intro s hs
          rw [mem_singleton_iff] at hs
          subst hs
          exact affineIndependent_of_subsingleton ℝ _
        inter_subset_convexHull := by
          intro s t hs ht
          rw [mem_singleton_iff] at hs ht
          subst hs ht
          simp }
    have hKspace : K.space = B := by
      rw [hBuniv]
      ext x
      simp [SimplicialComplex.mem_space_iff, K]
    refine ⟨K, Homeomorph.setCongr hKspace, Set.finite_singleton _, fun j s hs ↦ ?_⟩
    by_cases h0 : (0 : Fin 0 → ℝ) ∈ S j
    · left
      rintro y _
      have hy : y = 0 := Subsingleton.elim y 0
      rwa [hy]
    · right
      refine Set.disjoint_left.mpr fun y _ hyS ↦ ?_
      have hy : y = 0 := Subsingleton.elim y 0
      exact h0 (hy ▸ hyS)
  · rw [not_nonempty_iff_eq_empty] at hB
    have hKspace : (⊥ : SimplicialComplex ℝ (Fin 0 → ℝ)).space = B := by
      rw [hB, SimplicialComplex.space_bot]
    refine ⟨⊥, Homeomorph.setCongr hKspace, Set.finite_empty, fun _ _ hs ↦ False.elim hs⟩

/-- **Topological triangulation of compact semialgebraic sets.** Every compact semialgebraic subset
`B ⊆ (Fin n → ℝ)`, together with any finite family of semialgebraic subsets `S j`, admits a finite
geometric simplicial complex `K` and a homeomorphism `Φ : K.space ≃ₜ B` such that every open simplex
of `K` maps either inside `S j` or disjoint from `S j`. -/
theorem exists_finite_simplicialComplex_homeomorph_of_isCompact_isSemialgebraic
    {n : ℕ} {B : Set (Fin n → ℝ)} (hBcomp : IsCompact B) (hBsa : IsSemialgebraic B)
    {r : ℕ} (S : Fin r → Set (Fin n → ℝ)) (hSsa : ∀ j, IsSemialgebraic (S j)) :
    ∃ (K : SimplicialComplex ℝ (Fin n → ℝ)) (Φ : K.space ≃ₜ B),
      K.faces.Finite ∧
      ∀ (j : Fin r) (s : Finset (Fin n → ℝ)), s ∈ K.faces →
        (Subtype.val '' (Φ '' {x | (x : Fin n → ℝ) ∈
          intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ)))}) ⊆ S j) ∨
        Disjoint (Subtype.val '' (Φ '' {x | (x : Fin n → ℝ) ∈
          intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ)))})) (S j) := by
  induction n generalizing r with
  | zero => exact triangulate_zero B r S
  | succ n ih =>
    exact triangulate_succ (fun B₀ h1 h2 r₀ S₀ h3 ↦ ih h1 h2 S₀ h3) B hBcomp hBsa r S hSsa

end Triangulation

end AlgebraicGeometry.SemialgebraicTriangulation
