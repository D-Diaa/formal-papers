module

public import PaperLib.Geometry.Convex.Polytope.BoundaryComplex
public import PaperLib.Topology.Dimension.GeneralPosition

import PaperLib.Geometry.Convex.Polytope.SimpleApprox
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Order.Interval.Finset.Nat

/-!
# Cyclic Polytopes and Gale's Evenness Criterion

This module defines cyclic polytopes $C_d(t_0, \dots, t_{m-1}) \subset \mathbb{R}^d$ in
`EuclideanSpace ℝ (Fin d)` as convex hulls along `EuclideanSpace.momentCurve d`, establishes their
full-dimensionality, simpliciality, vertex sets, and polytopal-sphere boundary complexes, and proves
Gale's Evenness Criterion characterizing their facets together with the alternating-parity
complement criterion.

## Main declarations

- `Convex.cyclicPolytope`, `Convex.stdCyclicParam`, `Convex.stdCyclicPolytope`:
  cyclic polytopes along arbitrary parameterizations and along the standard parameter sequence
  $t_j = j + 1$.
- `Convex.isPolytope_cyclicPolytope`, `Convex.nonempty_interior_cyclicPolytope`,
  `Convex.isSimplicialPolytope_cyclicPolytope`:
  polytopality, nonempty interior ($m \ge d + 1$), and simpliciality of cyclic polytopes.
- `Convex.range_momentCurve_eq_extremePoints_cyclicPolytope`,
  `Convex.range_momentCurve_ne_extremePoints_stdCyclicPolytope_one_three`:
  extreme-point identification for $d \ge 2$ and sharpness counterexample at $d = 1, m = 3$.
- `Convex.cyclicBoundaryComplex`, `Convex.isPolytopalSphere_cyclicBoundaryComplex`:
  boundary abstract simplicial complex of $C_d(t_0, \dots, t_{m-1})$ ($d \ge 2$, $m \ge d + 1$) and
  realization as a polytopal $(d - 1)$-sphere.
- `Finset.IsGaleEven`, `Finset.isGaleEven_compl_of_alternatingParity`,
  `Convex.exists_isFacet_cyclicPolytope_iff_isGaleEven`,
  `Convex.mem_facets_cyclicBoundaryComplex_iff_isGaleEven`:
  Gale's evenness condition, the alternating-parity complement criterion, and Gale's Evenness
  Criterion for facets of cyclic polytopes, with positive and negative witnesses on
  `Convex.stdCyclicPolytope 2 4`.
-/

@[expose] public section

open Set Polynomial
open scoped RealInnerProductSpace

/-! ### 1. Gale's evenness predicate and the alternating-parity criterion -/

namespace Finset

/-- A subset `F ⊆ Fin m` is **Gale-even** if between any two non-elements `u, v ∈ Fᶜ` with `u < v`,
the number of elements `k ∈ F` strictly between `u` and `v` is even. -/
def IsGaleEven {m : ℕ} (F : Finset (Fin m)) : Prop :=
  ∀ u ∈ Fᶜ, ∀ v ∈ Fᶜ, u < v → Even ((F.filter fun k ↦ u < k ∧ k < v).card)

/-- Unfolding identity for `Finset.IsGaleEven`. -/
theorem isGaleEven_def {m : ℕ} (F : Finset (Fin m)) :
    F.IsGaleEven = ∀ u ∈ Fᶜ, ∀ v ∈ Fᶜ, u < v → Even ((F.filter fun k ↦ u < k ∧ k < v).card) :=
  rfl

@[simp, grind =]
theorem isGaleEven_iff {m : ℕ} {F : Finset (Fin m)} :
    F.IsGaleEven ↔ ∀ u ∈ Fᶜ, ∀ v ∈ Fᶜ, u < v → Even ((F.filter fun k ↦ u < k ∧ k < v).card) :=
  Iff.rfl

private lemma card_filter_lt_lt_fin {n : ℕ} (x y : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ x < k ∧ k < y).card = y.val - x.val - 1 := by
  have hmap : (Finset.univ.filter fun k : Fin n ↦ x < k ∧ k < y).map
      ⟨Fin.val, Fin.val_injective⟩ = Finset.Ioo x.val y.val := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_Ioo]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      exact ⟨hk1, hk2⟩
    · rintro ⟨hj1, hj2⟩
      exact ⟨⟨j, hj2.trans y.isLt⟩, ⟨hj1, hj2⟩, rfl⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Nat.card_Ioo]

private lemma parity_and_gap_of_alternating {m r : ℕ} (e : Fin r ↪o Fin m)
    (halt : ∀ a b : Fin r, a.val + 1 = b.val → (e a).val % 2 ≠ (e b).val % 2) :
    ∀ k : ℕ, ∀ a b : Fin r, a.val + k = b.val →
      ((e a).val + a.val) % 2 = ((e b).val + b.val) % 2 ∧
        k ≤ (e b).val - (e a).val := by
  intro k
  induction k with
  | zero =>
    intro a b hab
    have heq : a = b := Fin.ext (by omega)
    subst heq
    exact ⟨rfl, Nat.zero_le _⟩
  | succ k ih =>
    intro a b hab
    have hb'_lt : a.val + k < r := by omega
    obtain ⟨hpar', hgap'⟩ := ih a ⟨a.val + k, hb'_lt⟩ rfl
    have hsucc : (⟨a.val + k, hb'_lt⟩ : Fin r).val + 1 = b.val := by dsimp; omega
    have halt' : (e ⟨a.val + k, hb'_lt⟩).val % 2 ≠ (e b).val % 2 :=
      halt ⟨a.val + k, hb'_lt⟩ b hsucc
    have hlt_e : (e ⟨a.val + k, hb'_lt⟩).val < (e b).val :=
      e.lt_iff_lt.mpr (by rw [Fin.lt_def]; dsimp; omega)
    have ha_le : (e a).val ≤ (e ⟨a.val + k, hb'_lt⟩).val :=
      e.le_iff_le.mpr (by rw [Fin.le_def]; simp)
    set ea := (e a).val
    set eb' := (e ⟨a.val + k, hb'_lt⟩).val
    set eb := (e b).val
    have hpar_val : (ea + a.val) % 2 = (eb' + (a.val + k)) % 2 := hpar'
    have hb_val : b.val = a.val + k + 1 := hab.symm
    omega

/-- **Alternating-parity criterion for Gale evenness**: if the increasing enumeration
`e := σ.orderEmbOfFin hσ` of `σ : Finset (Fin m)` alternates parity at every adjacent pair of
indices, then its complement `σᶜ` satisfies `IsGaleEven`. -/
theorem isGaleEven_compl_of_alternatingParity {m r : ℕ} {σ : Finset (Fin m)} (hσ : σ.card = r)
    (halt : ∀ a b : Fin r, a.val + 1 = b.val →
      (σ.orderEmbOfFin hσ a).val % 2 ≠ (σ.orderEmbOfFin hσ b).val % 2) :
    σᶜ.IsGaleEven := by
  let e := σ.orderEmbOfFin hσ
  rw [isGaleEven_iff, compl_compl]
  intro u hu v hv huv
  have hrange : Set.range e = (σ : Set (Fin m)) := Finset.range_orderEmbOfFin σ hσ
  obtain ⟨a, rfl⟩ : u ∈ Set.range e := hrange.symm ▸ hu
  obtain ⟨b, rfl⟩ : v ∈ Set.range e := hrange.symm ▸ hv
  have hab : a < b := e.lt_iff_lt.mp huv
  obtain ⟨hpar, hgap⟩ :=
    parity_and_gap_of_alternating e halt (b.val - a.val) a b (Nat.add_sub_of_le hab.le)
  let A := Finset.univ.filter fun k : Fin m ↦ e a < k ∧ k < e b
  let A₁ := σᶜ.filter fun k : Fin m ↦ e a < k ∧ k < e b
  let A₂ := σ.filter fun k : Fin m ↦ e a < k ∧ k < e b
  have hpart : A = A₁ ∪ A₂ := by
    ext k
    simp only [A, A₁, A₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl]
    tauto
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp hk1).1) (Finset.mem_filter.mp hk2).1
  have hA_card : A.card = (e b).val - (e a).val - 1 := card_filter_lt_lt_fin (e a) (e b)
  have hA₂_eq : A₂ = (Finset.univ.filter fun c : Fin r ↦ a < c ∧ c < b).map e.toEmbedding := by
    ext k
    simp only [A₂, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hkσ, hk1, hk2⟩
      obtain ⟨c, rfl⟩ : k ∈ Set.range e := hrange.symm ▸ hkσ
      exact ⟨c, ⟨e.lt_iff_lt.mp hk1, e.lt_iff_lt.mp hk2⟩, rfl⟩
    · rintro ⟨c, ⟨hc1, hc2⟩, rfl⟩
      have hec : e c ∈ σ := Finset.mem_coe.mp (hrange ▸ Set.mem_range_self c)
      exact ⟨hec, e.lt_iff_lt.mpr hc1, e.lt_iff_lt.mpr hc2⟩
  have hA₂_card : A₂.card = b.val - a.val - 1 := by
    rw [hA₂_eq, Finset.card_map, card_filter_lt_lt_fin a b]
  have hsum : A.card = A₁.card + A₂.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hab_val : a.val < b.val := hab
  have huv_val : (e a).val < (e b).val := huv
  set ea := (e a).val
  set eb := (e b).val
  set c₁ := A₁.card
  set c₂ := A₂.card
  set cA := A.card
  exact Nat.even_iff.mpr (by omega)

end Finset

/-! ### 2. Cyclic polytopes, simpliciality, and extreme points -/

namespace Convex
open _root_.PaperLib.Convex

/-- The **cyclic polytope** $C_d(t) \subset \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)` associated
to a parameter family `t : ι → ℝ`: the convex hull of `{momentCurve d (t i) | i : ι}`. -/
noncomputable def cyclicPolytope (d : ℕ) {ι : Type*} (t : ι → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (Set.range fun i ↦ EuclideanSpace.momentCurve d (t i))

/-- Unfolding identity for `Convex.cyclicPolytope`. -/
theorem cyclicPolytope_def (d : ℕ) {ι : Type*} (t : ι → ℝ) :
    cyclicPolytope d t = convexHull ℝ (Set.range fun i ↦ EuclideanSpace.momentCurve d (t i)) :=
  rfl

/-- Standard cyclic parameter sequence $t_j = j + 1$ for $j \in \mathrm{Fin}\,m$. -/
def stdCyclicParam (m : ℕ) (j : Fin m) : ℝ :=
  (j.val : ℝ) + 1

/-- Unfolding identity for `Convex.stdCyclicParam`. -/
theorem stdCyclicParam_def (m : ℕ) (j : Fin m) :
    stdCyclicParam m j = (j.val : ℝ) + 1 :=
  rfl

@[simp, grind =]
theorem stdCyclicParam_apply (m : ℕ) (j : Fin m) :
    stdCyclicParam m j = (j.val : ℝ) + 1 :=
  rfl

/-- `Convex.stdCyclicParam m` is strictly monotone. -/
theorem strictMono_stdCyclicParam (m : ℕ) : StrictMono (stdCyclicParam m) := by
  intro i j hij
  simp only [stdCyclicParam_apply, add_lt_add_iff_right, Nat.cast_lt]
  exact hij

/-- The **standard cyclic polytope** $C_d(1, 2, \dots, m) \subset \mathbb{R}^d$. -/
noncomputable def stdCyclicPolytope (d m : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  cyclicPolytope d (stdCyclicParam m)

/-- Unfolding identity for `Convex.stdCyclicPolytope`. -/
theorem stdCyclicPolytope_def (d m : ℕ) :
    stdCyclicPolytope d m = cyclicPolytope d (stdCyclicParam m) :=
  rfl

/-- On any finite index type `ι`, `Convex.cyclicPolytope d t` is a convex polytope. -/
theorem isPolytope_cyclicPolytope {d : ℕ} {ι : Type*} [Finite ι] (t : ι → ℝ) :
    IsPolytope (cyclicPolytope d t) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  exact ⟨Finset.univ.image (fun i ↦ EuclideanSpace.momentCurve d (t i)), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, cyclicPolytope_def]⟩

/-- Every standard cyclic polytope `Convex.stdCyclicPolytope d m` is a convex polytope. -/
theorem isPolytope_stdCyclicPolytope (d m : ℕ) : IsPolytope (stdCyclicPolytope d m) :=
  isPolytope_cyclicPolytope (stdCyclicParam m)

/-- For `d + 1 ≤ m` and strictly monotone parameters `t : Fin m → ℝ`, the cyclic polytope
`cyclicPolytope d t` has nonempty interior in `EuclideanSpace ℝ (Fin d)`. -/
theorem nonempty_interior_cyclicPolytope {d m : ℕ} (hm : d + 1 ≤ m) {t : Fin m → ℝ}
    (ht : StrictMono t) :
    (interior (cyclicPolytope d t)).Nonempty := by
  let t₀ : Fin (d + 1) → ℝ := fun a ↦ t (Fin.castLE hm a)
  have ht₀ : Function.Injective t₀ := ht.injective.comp (Fin.castLE_injective hm)
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
    ⟨fun a ↦ EuclideanSpace.momentCurve d (t₀ a), EuclideanSpace.affineIndependent_momentCurve ht₀⟩
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hs_simp : IsSimplex s.closedSimplex := by
    rw [isSimplex_iff_of_finiteDimensional, hrank]
    exact ⟨s, rfl⟩
  have hsub : s.closedSimplex ⊆ cyclicPolytope d t := by
    rw [Affine.Simplex.closedSimplex_def, cyclicPolytope_def]
    refine convexHull_mono ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨Fin.castLE hm a, rfl⟩
  exact hs_simp.nonempty_interior.mono (interior_mono hsub)

/-- For strictly monotone parameters `t : Fin m → ℝ`, `cyclicPolytope d t` is a simplicial
polytope. -/
theorem isSimplicialPolytope_cyclicPolytope {d m : ℕ} {t : Fin m → ℝ} (ht : StrictMono t) :
    IsSimplicialPolytope (cyclicPolytope d t) := by
  have hgp := EuclideanSpace.inGeneralPosition_momentCurve (d := d) ht.injective
  refine PaperLib.Convex.isSimplicialPolytope_convexHull_of_affineIndependent fun s hs ↦ ?_
  rw [finrank_euclideanSpace_fin] at hs
  exact hgp s hs

/-- For `2 ≤ d` and strictly monotone parameters `t : Fin m → ℝ`, the extreme points of
`cyclicPolytope d t` are precisely the curve points `{momentCurve d (t i) | i : Fin m}`. -/
theorem range_momentCurve_eq_extremePoints_cyclicPolytope {d m : ℕ} (hd : 2 ≤ d)
    {t : Fin m → ℝ} (ht : StrictMono t) :
    Set.range (fun i ↦ EuclideanSpace.momentCurve d (t i)) =
      (cyclicPolytope d t).extremePoints ℝ := by
  refine Subset.antisymm ?_ extremePoints_convexHull_subset
  rintro _ ⟨k, rfl⟩
  let P := cyclicPolytope d t
  have hP : IsPolytope P := isPolytope_cyclicPolytope t
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let u : EuclideanSpace ℝ (Fin d) :=
    (2 * t k) • EuclideanSpace.single i₀ (1 : ℝ) - EuclideanSpace.single i₁ (1 : ℝ)
  have hinner (s : ℝ) :
      ⟪EuclideanSpace.momentCurve d s, u⟫ = t k ^ 2 - (s - t k) ^ 2 := by
    simp only [u, inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, EuclideanSpace.momentCurve_apply, i₀, i₁]
    ring
  have hinner_self : ⟪EuclideanSpace.momentCurve d (t k), u⟫ = t k ^ 2 := by
    rw [hinner (t k)]; ring
  have hle_P : ∀ z ∈ P, ⟪z, u⟫ ≤ t k ^ 2 := by
    have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin d) | ⟪z, u⟫ ≤ t k ^ 2} := by
      convert (convex_Iic (t k ^ 2)).linear_preimage (innerSL ℝ u).toLinearMap using 1
      ext z; simp [real_inner_comm]
    refine convexHull_min ?_ hconv
    rintro _ ⟨i, rfl⟩
    change ⟪EuclideanSpace.momentCurve d (t i), u⟫ ≤ t k ^ 2
    rw [hinner (t i)]
    linarith [sq_nonneg (t i - t k)]
  have hpk_supp : EuclideanSpace.momentCurve d (t k) ∈ supportFaceSet P u := by
    rw [mem_supportFaceSet_iff]
    refine ⟨subset_convexHull ℝ _ ⟨k, rfl⟩, fun z hzP ↦ ?_⟩
    rw [hinner_self]
    exact hle_P z hzP
  have hsupp_eq : supportFaceSet P u = {EuclideanSpace.momentCurve d (t k)} := by
    have hface := isFace_supportFaceSet P u
    refine Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hpk_supp)
    rw [IsFace.eq_convexHull_extremePoints hP hface]
    refine convexHull_min ?_ (convex_singleton _)
    rintro z ⟨hz_ext, hz_supp⟩
    obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hz_ext
    have hge : t k ^ 2 ≤ ⟪EuclideanSpace.momentCurve d (t i), u⟫ := by
      have h1 := (mem_supportFaceSet_iff.mp hz_supp).2 (EuclideanSpace.momentCurve d (t k))
        (subset_convexHull ℝ _ ⟨k, rfl⟩)
      rwa [hinner_self] at h1
    rw [hinner (t i)] at hge
    have hsq : (t i - t k) ^ 2 ≤ 0 := by linarith
    have heq_t : t i = t k := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    exact Set.mem_singleton_iff.mpr (congrArg (fun j ↦ EuclideanSpace.momentCurve d (t j))
      (ht.injective heq_t))
  have hface_sing : IsFace P {EuclideanSpace.momentCurve d (t k)} :=
    hsupp_eq ▸ isFace_supportFaceSet P u
  exact isExtreme_singleton.mp
    ((hP.isFace_iff_isExtreme (convex_singleton _)).mp hface_sing)

/-- **Sharpness counterexample at $d = 1, m = 3$**: for $d = 1$, the middle point
`momentCurve 1 (stdCyclicParam 3 1)` lies in the open segment between the outer two points and is
not an extreme point of `stdCyclicPolytope 1 3`, showing `2 ≤ d` cannot be weakened to `1 ≤ d` in
`range_momentCurve_eq_extremePoints_cyclicPolytope`. -/
theorem range_momentCurve_ne_extremePoints_stdCyclicPolytope_one_three :
    Set.range (fun i : Fin 3 ↦ EuclideanSpace.momentCurve 1 (stdCyclicParam 3 i)) ≠
      (stdCyclicPolytope 1 3).extremePoints ℝ := by
  intro heq
  let p : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun i ↦
    EuclideanSpace.momentCurve 1 (stdCyclicParam 3 i)
  have hp1_ext : p 1 ∈ (stdCyclicPolytope 1 3).extremePoints ℝ := heq ▸ ⟨1, rfl⟩
  have hp0_mem : p 0 ∈ stdCyclicPolytope 1 3 := subset_convexHull ℝ _ ⟨0, rfl⟩
  have hp2_mem : p 2 ∈ stdCyclicPolytope 1 3 := subset_convexHull ℝ _ ⟨2, rfl⟩
  have hmid : p 1 ∈ openSegment ℝ (p 0) (p 2) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j
    fin_cases j
    simp [p, stdCyclicParam]
    norm_num
  have h01_eq : p 0 = p 1 := hp1_ext.2 hp0_mem hp2_mem hmid
  have hval := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h01_eq
  simp [p, stdCyclicParam] at hval

/-! ### 3. Boundary complex of a cyclic polytope -/

/-- The **boundary abstract simplicial complex** of the cyclic polytope $C_d(t_0, \dots, t_{m-1})$
for $2 \le d$ and $d + 1 \le m$ with strictly monotone parameters
$t : \mathrm{Fin}\,m \to \mathbb{R}$. -/
noncomputable def cyclicBoundaryComplex {d m : ℕ} (hd : 2 ≤ d) (hm : d + 1 ≤ m)
    {t : Fin m → ℝ} (ht : StrictMono t) : AbstractSimplicialComplex (Fin m) :=
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  boundaryComplex (cyclicPolytope d t) (fun i ↦ EuclideanSpace.momentCurve d (t i))
    (isPolytope_cyclicPolytope t)
    (nonempty_interior_cyclicPolytope hm ht)
    ((EuclideanSpace.momentCurve_injective (by omega)).comp ht.injective)
    (range_momentCurve_eq_extremePoints_cyclicPolytope hd ht)

/-- Unfolding identity for the face set of `Convex.cyclicBoundaryComplex`. -/
theorem cyclicBoundaryComplex_def {d m : ℕ} (hd : 2 ≤ d) (hm : d + 1 ≤ m)
    {t : Fin m → ℝ} (ht : StrictMono t) :
    (cyclicBoundaryComplex hd hm ht).faces =
      {σ : Finset (Fin m) | σ.Nonempty ∧
        ∃ F : Set (EuclideanSpace ℝ (Fin d)),
          IsFace (cyclicPolytope d t) F ∧ F ≠ cyclicPolytope d t ∧
            (fun i ↦ EuclideanSpace.momentCurve d (t i)) '' (σ : Set (Fin m)) ⊆ F} :=
  rfl

@[simp, grind =]
theorem mem_cyclicBoundaryComplex_iff {d m : ℕ} {hd : 2 ≤ d} {hm : d + 1 ≤ m}
    {t : Fin m → ℝ} {ht : StrictMono t} {σ : Finset (Fin m)} :
    σ ∈ cyclicBoundaryComplex hd hm ht ↔
      σ.Nonempty ∧ ∃ F : Set (EuclideanSpace ℝ (Fin d)),
        IsFace (cyclicPolytope d t) F ∧ F ≠ cyclicPolytope d t ∧
          (fun i ↦ EuclideanSpace.momentCurve d (t i)) '' (σ : Set (Fin m)) ⊆ F :=
  Iff.rfl

/-- For `2 ≤ d`, `d + 1 ≤ m`, and strictly monotone `t : Fin m → ℝ`, the cyclic boundary complex
`cyclicBoundaryComplex hd hm ht` is a polytopal `(d - 1)`-sphere. -/
theorem isPolytopalSphere_cyclicBoundaryComplex {d m : ℕ} (hd : 2 ≤ d) (hm : d + 1 ≤ m)
    {t : Fin m → ℝ} (ht : StrictMono t) :
    (cyclicBoundaryComplex hd hm ht).IsPolytopalSphere (d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  exact ⟨cyclicPolytope (k + 1) t, isSimplicialPolytope_cyclicPolytope ht,
    nonempty_interior_cyclicPolytope hm ht, fun i ↦ EuclideanSpace.momentCurve (k + 1) (t i),
    (EuclideanSpace.momentCurve_injective (by omega)).comp ht.injective,
    range_momentCurve_eq_extremePoints_cyclicPolytope hd ht, rfl⟩

/-! ### 4. Gale's Evenness Criterion -/

section GaleEvenness

private lemma prod_X_sub_C_dvd_of_roots {m : ℕ} {t : Fin m → ℝ} (ht : Function.Injective t)
    (s : Finset (Fin m)) {f : ℝ[X]} (hroots : ∀ k ∈ s, f.eval (t k) = 0) :
    (∏ k ∈ s, (X - C (t k))) ∣ f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨g, hg⟩ := ih (fun k hk ↦ hroots k (Finset.mem_insert_of_mem hk))
    have hev_a : f.eval (t a) = 0 := hroots a (Finset.mem_insert_self a s)
    rw [hg, Polynomial.eval_mul, Polynomial.eval_prod] at hev_a
    have hprod_ne : (∏ k ∈ s, (X - C (t k)).eval (t a)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k hk
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr fun h ↦ ha (ht h ▸ hk)
    have hga : g.IsRoot (t a) := (mul_eq_zero.mp hev_a).resolve_left hprod_ne
    obtain ⟨h, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hga
    exact ⟨h, by rw [hg]; ring⟩

private lemma eval_prod_mul_pos_iff_even {m : ℕ} {t : Fin m → ℝ} (ht : StrictMono t)
    {F : Finset (Fin m)} {u v : Fin m} (hu : u ∈ Fᶜ) (hv : v ∈ Fᶜ) (huv : u < v) :
    0 < (∏ k ∈ F, (t u - t k)) * (∏ k ∈ F, (t v - t k)) ↔
      Even ((F.filter fun k ↦ u < k ∧ k < v).card) := by
  classical
  let S := F.filter fun k ↦ u < k ∧ k < v
  let R := F.filter fun k ↦ ¬ (u < k ∧ k < v)
  have hpart : F = S ∪ R := (Finset.filter_union_filter_not_eq (fun k ↦ u < k ∧ k < v) F).symm
  have hdisj : Disjoint S R := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hR_pos : 0 < ∏ k ∈ R, (t u - t k) * (t v - t k) := by
    refine Finset.prod_pos fun k hk ↦ ?_
    obtain ⟨hkF, hnot⟩ := Finset.mem_filter.mp hk
    have hku : k ≠ u := fun h ↦ (Finset.mem_compl.mp hu) (h ▸ hkF)
    have hkv : k ≠ v := fun h ↦ (Finset.mem_compl.mp hv) (h ▸ hkF)
    rcases lt_or_gt_of_ne hku with hlt_u | hgt_u
    · exact mul_pos (sub_pos.mpr (ht hlt_u)) (sub_pos.mpr (ht (hlt_u.trans huv)))
    · have hgt_v : v < k := (lt_or_gt_of_ne hkv).resolve_left fun hlt_v ↦ hnot ⟨hgt_u, hlt_v⟩
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (ht hgt_u)) (sub_neg.mpr (ht hgt_v))
  have hS_eq : (∏ k ∈ S, (t u - t k) * (t v - t k)) =
      (-1 : ℝ) ^ S.card * ∏ k ∈ S, ((t k - t u) * (t v - t k)) := by
    have h1 : ∀ k ∈ S, (t u - t k) * (t v - t k) = (-1 : ℝ) * ((t k - t u) * (t v - t k)) :=
      fun _ _ ↦ by ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
  have hS_pos : 0 < ∏ k ∈ S, ((t k - t u) * (t v - t k)) :=
    Finset.prod_pos fun k hk ↦ by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hk
      exact mul_pos (sub_pos.mpr (ht h1)) (sub_pos.mpr (ht h2))
  have hlhs : (∏ k ∈ F, (t u - t k)) * (∏ k ∈ F, (t v - t k)) =
      (-1 : ℝ) ^ S.card *
        ((∏ k ∈ S, ((t k - t u) * (t v - t k))) * ∏ k ∈ R, (t u - t k) * (t v - t k)) := by
    rw [← Finset.prod_mul_distrib, hpart, Finset.prod_union hdisj, hS_eq, mul_assoc]
  rw [hlhs]
  have hpos_tail : 0 < (∏ k ∈ S, ((t k - t u) * (t v - t k))) *
      ∏ k ∈ R, (t u - t k) * (t v - t k) := mul_pos hS_pos hR_pos
  rw [mul_pos_iff_of_pos_right hpos_tail]
  change 0 < (-1 : ℝ) ^ S.card ↔ Even S.card
  rcases Nat.even_or_odd S.card with heven | hodd
  · rw [heven.neg_one_pow]
    exact ⟨fun _ ↦ heven, fun _ ↦ zero_lt_one⟩
  · rw [hodd.neg_one_pow]
    exact ⟨fun h ↦ absurd h (by norm_num), fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hodd)⟩

private lemma poly_eval_eq_coeff_zero_add_inner_momentCurve {d : ℕ} (f : ℝ[X])
    (hdeg : f.natDegree ≤ d) (s : ℝ) :
    f.eval s = f.coeff 0 +
      ⟪EuclideanSpace.momentCurve d s, WithLp.toLp 2 fun j : Fin d ↦ f.coeff (j.val + 1)⟫ := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ']
  simp only [pow_zero, mul_one, PiLp.inner_apply,
    EuclideanSpace.momentCurve_apply, RCLike.inner_apply, conj_trivial]
  rw [add_comm, Fin.sum_univ_eq_sum_range (fun k ↦ f.coeff (k + 1) * s ^ (k + 1)) d]

private lemma linear_poly_eval_and_deg {d : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    let f : ℝ[X] := C c - ∑ j : Fin d, C (w j) * X ^ (j.val + 1)
    f.natDegree ≤ d ∧ (w ≠ 0 → f ≠ 0) ∧
      ∀ s : ℝ, f.eval s = c - ⟪EuclideanSpace.momentCurve d s, w⟫ := by
  intro f
  have hdeg_sum : (∑ j : Fin d, C (w j) * X ^ (j.val + 1)).natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (w j) (j.val + 1)).trans (by omega)
  have hdeg : f.natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hdeg_sum)
    simp
  have hne : w ≠ 0 → f ≠ 0 := by
    intro hw hf0
    apply hw
    ext j
    have hc : Polynomial.lcoeff ℝ (j.val + 1) f = 0 := by rw [hf0, map_zero]
    rw [show f = C c - ∑ i : Fin d, C (w i) * X ^ (i.val + 1) from rfl, map_sub, map_sum] at hc
    have hterm : ∀ i : Fin d,
        Polynomial.lcoeff ℝ (j.val + 1) (C (w i) * X ^ (i.val + 1)) =
          if i = j then w i else 0 := fun i ↦ by
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hij : i = j
      · subst hij; simp
      · have hne_val : j.val ≠ i.val := fun h ↦ hij (Fin.ext h.symm)
        simp [hij, hne_val]
    have hc0 : Polynomial.lcoeff ℝ (j.val + 1) (C c) = 0 := by
      simp [Polynomial.lcoeff_apply]
    rw [hc0, Finset.sum_congr rfl fun i _ ↦ hterm i] at hc
    simpa [Finset.sum_ite_eq'] using hc
  have heval : ∀ s : ℝ, f.eval s = c - ⟪EuclideanSpace.momentCurve d s, w⟫ := fun s ↦ by
    change Polynomial.evalRingHom s f = _
    rw [show f = C c - ∑ j : Fin d, C (w j) * X ^ (j.val + 1) from rfl, map_sub, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, PiLp.inner_apply,
      EuclideanSpace.momentCurve_apply, RCLike.inner_apply, conj_trivial]
  exact ⟨hdeg, hne, heval⟩

private lemma isGaleEven_of_isFace_cyclicPolytope {d m : ℕ} (hd : 2 ≤ d) (hm : d + 1 ≤ m)
    {t : Fin m → ℝ} (ht : StrictMono t) {F : Finset (Fin m)} (hF : F.card = d)
    (hG₀_ext : (convexHull ℝ
      ((fun i ↦ EuclideanSpace.momentCurve d (t i)) '' (F : Set (Fin m)))).extremePoints ℝ =
      (fun i ↦ EuclideanSpace.momentCurve d (t i)) '' (F : Set (Fin m)))
    (hface : IsFace (cyclicPolytope d t)
      (convexHull ℝ ((fun i ↦ EuclideanSpace.momentCurve d (t i)) '' (F : Set (Fin m))))) :
    F.IsGaleEven := by
  let P := cyclicPolytope d t
  let p : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.momentCurve d (t i)
  let G₀ := convexHull ℝ (p '' (F : Set (Fin m)))
  have hp_inj : Function.Injective p :=
    (EuclideanSpace.momentCurve_injective (by omega)).comp ht.injective
  have hp_range : Set.range p = P.extremePoints ℝ :=
    range_momentCurve_eq_extremePoints_cyclicPolytope hd ht
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hG₀_ne : G₀.Nonempty := ((Finset.coe_nonempty.mpr hF_ne).image p).convexHull
  have hG₀_ne_P : G₀ ≠ P := fun heq ↦ by
    have hcard_eq : (G₀.extremePoints ℝ).ncard = (P.extremePoints ℝ).ncard := by rw [heq]
    rw [hG₀_ext, Set.ncard_image_of_injective _ hp_inj, Set.ncard_coe_finset, hF,
      ← hp_range, Set.ncard_range_of_injective hp_inj, Nat.card_fin] at hcard_eq
    omega
  obtain ⟨w, hwG₀⟩ := (isFace_iff_exists_supportFaceSet hG₀_ne).mp hface
  have hw_ne : w ≠ 0 := fun hw0 ↦ hG₀_ne_P (by rw [hwG₀, hw0, supportFaceSet_zero])
  obtain ⟨k₀, hk₀F⟩ := hF_ne
  have hpk₀ : p k₀ ∈ supportFaceSet P w := hwG₀ ▸ subset_convexHull ℝ _ ⟨k₀, hk₀F, rfl⟩
  let c : ℝ := ⟪p k₀, w⟫
  have h_on_F : ∀ k ∈ F, ⟪p k, w⟫ = c := fun k hk ↦ by
    have hpk : p k ∈ supportFaceSet P w := hwG₀ ▸ subset_convexHull ℝ _ ⟨k, hk, rfl⟩
    exact le_antisymm ((mem_supportFaceSet_iff.mp hpk₀).2 (p k) (mem_supportFaceSet_iff.mp hpk).1)
      ((mem_supportFaceSet_iff.mp hpk).2 (p k₀) (mem_supportFaceSet_iff.mp hpk₀).1)
  have h_off_F : ∀ i ∈ Fᶜ, ⟪p i, w⟫ < c := fun i hi ↦ by
    have hpi_P : p i ∈ P := subset_convexHull ℝ _ ⟨i, rfl⟩
    refine lt_of_le_of_ne ((mem_supportFaceSet_iff.mp hpk₀).2 (p i) hpi_P) fun heq ↦ ?_
    have hpi_G₀ : p i ∈ G₀ := by
      rw [hwG₀, mem_supportFaceSet_iff]
      exact ⟨hpi_P, fun y hyP ↦ heq.symm ▸ (mem_supportFaceSet_iff.mp hpk₀).2 y hyP⟩
    have hpi_ext : p i ∈ G₀.extremePoints ℝ :=
      hface.extremePoints_eq ▸ ⟨hp_range ▸ ⟨i, rfl⟩, hpi_G₀⟩
    rw [hG₀_ext] at hpi_ext
    obtain ⟨j, hjF, hpji⟩ := hpi_ext
    exact (Finset.mem_compl.mp hi) (hp_inj hpji ▸ hjF)
  obtain ⟨hdeg_f, hne_f, heval_f⟩ := linear_poly_eval_and_deg c w
  let f : ℝ[X] := C c - ∑ j : Fin d, C (w j) * X ^ (j.val + 1)
  have hf_deg : f.natDegree ≤ d := hdeg_f
  have hf_ne : f ≠ 0 := hne_f hw_ne
  let q : ℝ[X] := ∏ k ∈ F, (X - C (t k))
  have hq_monic : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _
  have hq_deg : q.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ ↦ Polynomial.monic_X_sub_C _)]
    simp [hF]
  have hroots : ∀ k ∈ F, f.eval (t k) = 0 := fun k hk ↦ by
    rw [heval_f (t k), show EuclideanSpace.momentCurve d (t k) = p k from rfl, h_on_F k hk,
      sub_self]
  obtain ⟨r, hfr⟩ := prod_X_sub_C_dvd_of_roots ht.injective F hroots
  have hr_ne : r ≠ 0 := fun hr0 ↦ hf_ne (by rw [hfr, hr0, mul_zero])
  have hr_deg : r.natDegree = 0 := by
    have h1 := Polynomial.natDegree_mul hq_monic.ne_zero hr_ne
    change (q * r).natDegree = q.natDegree + r.natDegree at h1
    rw [← hfr, hq_deg] at h1
    omega
  have hr_eq : r = C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_deg
  let a : ℝ := r.coeff 0
  have ha_ne : a ≠ 0 := fun ha0 ↦ hr_ne (by rw [hr_eq]; change C a = 0; rw [ha0, map_zero])
  rw [Finset.isGaleEven_iff]
  intro u hu v hv huv
  refine (eval_prod_mul_pos_iff_even ht hu hv huv).mp ?_
  have hfu : 0 < f.eval (t u) := by
    rw [heval_f (t u)]; exact sub_pos.mpr (h_off_F u hu)
  have hfv : 0 < f.eval (t v) := by
    rw [heval_f (t v)]; exact sub_pos.mpr (h_off_F v hv)
  have hprod_f : 0 < f.eval (t u) * f.eval (t v) := mul_pos hfu hfv
  have heval_q (s : ℝ) : f.eval s = a * ∏ k ∈ F, (s - t k) := by
    rw [hfr, hr_eq, Polynomial.eval_mul, Polynomial.eval_C, mul_comm, Polynomial.eval_prod]
    exact congrArg (a * ·) (Finset.prod_congr rfl fun k _ ↦ by simp)
  rw [heval_q (t u), heval_q (t v)] at hprod_f
  have hsq : a * (∏ k ∈ F, (t u - t k)) * (a * ∏ k ∈ F, (t v - t k)) =
      a ^ 2 * ((∏ k ∈ F, (t u - t k)) * ∏ k ∈ F, (t v - t k)) := by ring
  rw [hsq] at hprod_f
  exact (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero ha_ne)).mp hprod_f

private lemma isFace_cyclicPolytope_of_isGaleEven {d m : ℕ} (hd : 2 ≤ d) (hm : d + 1 ≤ m)
    {t : Fin m → ℝ} (ht : StrictMono t) {F : Finset (Fin m)} (hF : F.card = d)
    (hgale : F.IsGaleEven) :
    IsFace (cyclicPolytope d t)
      (convexHull ℝ ((fun i ↦ EuclideanSpace.momentCurve d (t i)) '' (F : Set (Fin m)))) := by
  classical
  let P := cyclicPolytope d t
  let p : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.momentCurve d (t i)
  let G₀ := convexHull ℝ (p '' (F : Set (Fin m)))
  have hP : IsPolytope P := isPolytope_cyclicPolytope t
  have hp_range : Set.range p = P.extremePoints ℝ :=
    range_momentCurve_eq_extremePoints_cyclicPolytope hd ht
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hcompl_ne : Fᶜ.Nonempty := by
    have hcard_c : Fᶜ.card = m - d := by rw [Finset.card_compl, Fintype.card_fin, hF]
    exact Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hcompl_ne
  let q : ℝ[X] := ∏ k ∈ F, (X - C (t k))
  have hq_deg : q.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ ↦ Polynomial.monic_X_sub_C _)]
    simp [hF]
  have hqi₀_ne : q.eval (t i₀) ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro k hk
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr fun h ↦ (Finset.mem_compl.mp hi₀) (ht.injective h ▸ hk)
  let f : ℝ[X] := C (q.eval (t i₀)) * q
  have hf_deg : f.natDegree ≤ d :=
    (Polynomial.natDegree_C_mul_le _ _).trans hq_deg.le
  have hf_on_F : ∀ k ∈ F, f.eval (t k) = 0 := fun k hk ↦ by
    have hqk : q.eval (t k) = 0 := by
      dsimp [q]; rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hk (by simp)
    dsimp [f]; rw [Polynomial.eval_mul, hqk, mul_zero]
  have hf_off_F : ∀ i ∈ Fᶜ, 0 < f.eval (t i) := fun i hi ↦ by
    rw [show f = C (q.eval (t i₀)) * q from rfl, Polynomial.eval_mul, Polynomial.eval_C]
    by_cases hii₀ : i = i₀
    · subst hii₀; exact mul_self_pos.mpr hqi₀_ne
    · have hq_prod (s : ℝ) : q.eval s = ∏ k ∈ F, (s - t k) := by
        simp [q, Polynomial.eval_prod]
      rw [hq_prod (t i₀), hq_prod (t i)]
      rcases lt_or_gt_of_ne hii₀ with hlt | hgt
      · rw [mul_comm]
        exact (eval_prod_mul_pos_iff_even ht hi hi₀ hlt).mpr (hgale i hi i₀ hi₀ hlt)
      · exact (eval_prod_mul_pos_iff_even ht hi₀ hi hgt).mpr (hgale i₀ hi₀ i hi hgt)
  let u_f : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦ f.coeff (j.val + 1)
  let w : EuclideanSpace ℝ (Fin d) := -u_f
  let c : ℝ := f.coeff 0
  have hinner_w (s : ℝ) : ⟪EuclideanSpace.momentCurve d s, w⟫ = c - f.eval s := by
    rw [poly_eval_eq_coeff_zero_add_inner_momentCurve f hf_deg s]
    simp [w, c, u_f, inner_neg_right]
  have hle_P : ∀ z ∈ P, ⟪z, w⟫ ≤ c := by
    have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin d) | ⟪z, w⟫ ≤ c} := by
      convert (convex_Iic c).linear_preimage (innerSL ℝ w).toLinearMap using 1
      ext z; simp [real_inner_comm]
    refine convexHull_min ?_ hconv
    rintro _ ⟨i, rfl⟩
    change ⟪p i, w⟫ ≤ c
    rw [hinner_w (t i)]
    by_cases hiF : i ∈ F
    · rw [hf_on_F i hiF, sub_zero]
    · linarith [hf_off_F i (Finset.mem_compl.mpr hiF)]
  have hsupp_eq : G₀ = supportFaceSet P w := by
    obtain ⟨k₀, hk₀F⟩ := hF_ne
    have hpk₀_eq : ⟪p k₀, w⟫ = c := by rw [hinner_w (t k₀), hf_on_F k₀ hk₀F, sub_zero]
    refine Subset.antisymm ?_ ?_
    · refine convexHull_min ?_ (convex_supportFaceSet hP.convex w)
      rintro _ ⟨k, hkF, rfl⟩
      rw [mem_supportFaceSet_iff, hinner_w (t k), hf_on_F k hkF, sub_zero]
      exact ⟨subset_convexHull ℝ _ ⟨k, rfl⟩, hle_P⟩
    · have hface_w := isFace_supportFaceSet P w
      rw [IsFace.eq_convexHull_extremePoints hP hface_w]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro z ⟨hz_ext, hz_supp⟩
      obtain ⟨i, rfl⟩ : z ∈ Set.range p := hp_range.symm ▸ hz_ext
      have hge : c ≤ ⟪p i, w⟫ := by
        rw [← hpk₀_eq]
        exact (mem_supportFaceSet_iff.mp hz_supp).2 (p k₀) (subset_convexHull ℝ _ ⟨k₀, rfl⟩)
      rw [hinner_w (t i)] at hge
      have hiF : i ∈ F := by
        by_contra hi_not
        linarith [hf_off_F i (Finset.mem_compl.mpr hi_not)]
      exact subset_convexHull ℝ _ ⟨i, hiF, rfl⟩
  change IsFace P G₀
  rw [hsupp_eq]
  exact isFace_supportFaceSet P w

/-- **Gale's Evenness Criterion (geometric facet form)**: for `2 ≤ d`, `d + 1 ≤ m`, strictly
monotone `t : Fin m → ℝ`, and `F : Finset (Fin m)` with `F.card = d`, the vertex subset indexed by
`F` is the extreme-point set of a facet of `cyclicPolytope d t` if and only if `F.IsGaleEven`. -/
theorem exists_isFacet_cyclicPolytope_iff_isGaleEven {d m : ℕ} (hd : 2 ≤ d) (hm : d + 1 ≤ m)
    {t : Fin m → ℝ} (ht : StrictMono t) {F : Finset (Fin m)} (hF : F.card = d) :
    (∃ G : Set (EuclideanSpace ℝ (Fin d)),
      IsFacet (cyclicPolytope d t) G ∧
        (fun i ↦ EuclideanSpace.momentCurve d (t i)) '' (F : Set (Fin m)) = G.extremePoints ℝ) ↔
      F.IsGaleEven := by
  classical
  let P := cyclicPolytope d t
  let p : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.momentCurve d (t i)
  have hP : IsPolytope P := isPolytope_cyclicPolytope t
  have hint : (interior P).Nonempty := nonempty_interior_cyclicPolytope hm ht
  let G₀ : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (p '' (F : Set (Fin m)))
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hG₀_ne : G₀.Nonempty := ((Finset.coe_nonempty.mpr hF_ne).image p).convexHull
  let eF : Fin d ≃ F := (finCongr hF.symm).trans F.equivFin.symm
  have haff_F : AffineIndependent ℝ (fun a : Fin d ↦ p (eF a).1) :=
    EuclideanSpace.affineIndependent_momentCurve_of_card_le (by rw [Fintype.card_fin]; omega)
      (ht.injective.comp (fun a b h ↦ eF.injective (Subtype.ext h)))
  let sF : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 1) :=
    ⟨fun a ↦ p (eF (Fin.cast (Nat.sub_add_cancel (by omega)) a)).1,
      haff_F.comp_embedding (finCongr (Nat.sub_add_cancel (by omega))).toEmbedding⟩
  have hrange_sF : Set.range sF.points = p '' (F : Set (Fin m)) := by
    ext x
    simp only [Set.mem_range, sF, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, (eF _).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fin.cast (Nat.sub_add_cancel (by omega)).symm (eF.symm ⟨i, hi⟩), by simp⟩
  have hG₀_simplex : G₀ = sF.closedSimplex := by
    rw [Affine.Simplex.closedSimplex_def, hrange_sF]
  have hG₀_ext : G₀.extremePoints ℝ = p '' (F : Set (Fin m)) := by
    rw [hG₀_simplex, extremePoints_closedSimplex, hrange_sF]
  have hG₀_dim : Module.finrank ℝ (vectorSpan ℝ G₀) + 1 = Module.finrank ℝ (vectorSpan ℝ P) := by
    have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = d := by
      rw [← direction_affineSpan,
        eq_top_iff.mpr ((isOpen_interior.affineSpan_eq_top hint).symm.le.trans
          (affineSpan_mono ℝ interior_subset)),
        AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
    have hdimG : Module.finrank ℝ (vectorSpan ℝ G₀) = d - 1 := by
      rw [hG₀_simplex, Affine.Simplex.closedSimplex_def, ← direction_affineSpan,
        affineSpan_convexHull, direction_affineSpan]
      exact sF.independent.finrank_vectorSpan (Fintype.card_fin _)
    omega
  have hiff_face : (∃ G : Set (EuclideanSpace ℝ (Fin d)),
      IsFacet P G ∧ p '' (F : Set (Fin m)) = G.extremePoints ℝ) ↔ IsFace P G₀ := by
    constructor
    · rintro ⟨G, hG, hGext⟩
      have hGG₀ : G = G₀ := by
        rw [(hP.of_isFace hG.isFace).convexHull_extremePoints, ← hGext]
      exact hGG₀ ▸ hG.isFace
    · intro hface
      exact ⟨G₀, isFacet_iff_finrank_vectorSpan.mpr ⟨hface, hG₀_ne, hG₀_dim⟩, hG₀_ext.symm⟩
  rw [hiff_face]
  exact ⟨isGaleEven_of_isFace_cyclicPolytope hd hm ht hF hG₀_ext,
    isFace_cyclicPolytope_of_isGaleEven hd hm ht hF⟩

/-- **Gale's Evenness Criterion (simplicial boundary complex form)**: for `2 ≤ d`, `d + 1 ≤ m`,
strictly monotone `t : Fin m → ℝ`, and `F : Finset (Fin m)` with `F.card = d`, `F` is a maximal face
(facet) of `cyclicBoundaryComplex hd hm ht` if and only if `F.IsGaleEven`. -/
theorem mem_facets_cyclicBoundaryComplex_iff_isGaleEven {d m : ℕ} (hd : 2 ≤ d) (hm : d + 1 ≤ m)
    {t : Fin m → ℝ} (ht : StrictMono t) {F : Finset (Fin m)} (hF : F.card = d) :
    Maximal (· ∈ cyclicBoundaryComplex hd hm ht) F ↔ F.IsGaleEven := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  dsimp only [cyclicBoundaryComplex]
  exact maximal_mem_boundaryComplex_iff.trans
    (exists_isFacet_cyclicPolytope_iff_isGaleEven hd hm ht hF)

/-! ### 5. Concrete witnesses on `stdCyclicPolytope 2 4` -/

/-- Positive witness in `Fin 4`: `{0, 1}` is Gale-even (its complement `{2, 3}` has alternating
parity) and therefore spans a facet of `cyclicBoundaryComplex` on `stdCyclicPolytope 2 4`. -/
theorem isGaleEven_pair_zero_one_fin_four :
    (({0, 1} : Finset (Fin 4))).IsGaleEven ∧
      Maximal (· ∈ cyclicBoundaryComplex (d := 2) (m := 4) le_rfl (by omega)
        (strictMono_stdCyclicParam 4)) ({0, 1} : Finset (Fin 4)) := by
  have hg : ({0, 1} : Finset (Fin 4)).IsGaleEven := by
    let σ : Finset (Fin 4) := {2, 3}
    have hσ : σ.card = 2 := by decide
    have hcompl : σᶜ = ({0, 1} : Finset (Fin 4)) := by decide
    rw [← hcompl]
    refine Finset.isGaleEven_compl_of_alternatingParity hσ ?_
    let e := σ.orderEmbOfFin hσ
    have he0_mem : e 0 ∈ σ := Finset.orderEmbOfFin_mem σ hσ 0
    have he1_mem : e 1 ∈ σ := Finset.orderEmbOfFin_mem σ hσ 1
    have hlt : e 0 < e 1 := e.lt_iff_lt.mpr (by decide)
    have he0 : e 0 = 2 := by
      rcases Finset.mem_insert.mp he0_mem with h | h
      · exact h
      · rw [Finset.mem_singleton.mp h] at hlt
        rcases Finset.mem_insert.mp he1_mem with h1 | h1
        · rw [h1] at hlt; exact absurd hlt (by decide)
        · rw [Finset.mem_singleton.mp h1] at hlt; exact absurd hlt (by decide)
    have he1 : e 1 = 3 := by
      rcases Finset.mem_insert.mp he1_mem with h1 | h1
      · rw [he0, h1] at hlt; exact absurd hlt (by decide)
      · exact Finset.mem_singleton.mp h1
    intro a b hab
    change (e a).val % 2 ≠ (e b).val % 2
    fin_cases a <;> fin_cases b <;> simp_all
  exact ⟨hg, (mem_facets_cyclicBoundaryComplex_iff_isGaleEven le_rfl (by omega)
    (strictMono_stdCyclicParam 4) (by decide)).mpr hg⟩

/-- Negative witness in `Fin 4`: the diagonal `{0, 2}` is not Gale-even and therefore is not a
facet of `cyclicBoundaryComplex` on `stdCyclicPolytope 2 4`. -/
theorem not_isGaleEven_pair_zero_two_fin_four :
    ¬ (({0, 2} : Finset (Fin 4))).IsGaleEven ∧
      ¬ Maximal (· ∈ cyclicBoundaryComplex (d := 2) (m := 4) le_rfl (by omega)
        (strictMono_stdCyclicParam 4)) ({0, 2} : Finset (Fin 4)) := by
  have hng : ¬ ({0, 2} : Finset (Fin 4)).IsGaleEven := by
    rw [Finset.isGaleEven_iff]
    intro h
    have h13 := h 1 (by decide) 3 (by decide) (by decide)
    revert h13
    decide
  exact ⟨hng, fun hm ↦ hng ((mem_facets_cyclicBoundaryComplex_iff_isGaleEven le_rfl (by omega)
    (strictMono_stdCyclicParam 4) (by decide)).mp hm)⟩

end GaleEvenness

end Convex
