/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Tropical.NewtonPolytope

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Newton Polytope Vertex Positivity and Exponent Parity for Nonnegative Polynomials

This module establishes the strict linear exposure characterization of extreme points of
multivariate Newton polytopes and deduces the vertex coefficient positivity and even-exponent
necessary conditions for globally nonnegative real polynomials:

1. **Strict linear exposure of Newton polytope vertices**:
   For any commutative semiring `R`, variable index type `ι`, polynomial `f : MvPolynomial ι R`,
   and exponent vector `α : ι →₀ ℕ`, `MvPolynomial.exponentCast α` is an extreme point of
   `f.newtonPolytope` if and only if `α ∈ f.support` and there exists a weight vector `w : ι → ℝ`
   whose finitely supported pairing `β ↦ ∑ i ∈ β.support, (β i : ℝ) * w i` is strictly
   maximized at `α` across `f.support`. The forward direction projects `ι → ℝ` onto the finite
   coordinate subspace spanned by the variables occurring in `f.support` and applies geometric
   Hahn–Banach separation in `EuclideanSpace ℝ I` to separate `exponentCast α` from the compact
   convex hull of the remaining exponent vectors.
2. **Vertex coefficient positivity and coordinate parity for nonnegative polynomials**:
   Whenever `f : MvPolynomial ι ℝ` satisfies `∀ x : ι → ℝ, 0 ≤ eval x f` and
   `exponentCast α ∈ f.newtonPolytope.extremePoints ℝ`, evaluating `f` along exponential curves
   `t ↦ (s i * Real.exp (t * w i))` aligned with a strictly exposing weight `w` as `t → +∞`
   isolates the dominant vertex term `f.coeff α`, yielding `0 < f.coeff α` and `Even (α i₀)` for
   every coordinate `i₀ : ι`. Combining this with the Krein–Milman theorem shows that every
   nonzero globally nonnegative real polynomial admits an exponent vector in its support with
   strictly positive coefficient and all-even coordinates.
3. **Sharpness examples**:
   On `p = (X 0 - X 1) ^ 2 : MvPolynomial (Fin 2) ℝ`, the interior Newton polytope point `(1, 1)`
   has negative coefficient `-2` and odd coordinates despite global nonnegativity of `p`, while on
   `q = X 0 ^ 2 - X 1 ^ 2`, the extreme vertex `(0, 2)` has negative coefficient `-1` when
   global nonnegativity is dropped.

## Main results

* `MvPolynomial.mem_support_of_exponentCast_mem_extremePoints_newtonPolytope`,
  `MvPolynomial.exponentCast_notMem_convexHull_erase_of_mem_extremePoints_newtonPolytope`:
  support membership and non-membership in the convex hull of the remaining exponent casts for
  extreme points of `f.newtonPolytope`.
* `MvPolynomial.exists_strict_max_on_support_of_mem_extremePoints_newtonPolytope`,
  `MvPolynomial.exponentCast_mem_extremePoints_newtonPolytope_of_strict_max`,
  `MvPolynomial.exponentCast_mem_extremePoints_newtonPolytope_iff`: strict linear exposure
  characterization of extreme points of `f.newtonPolytope`.
* `MvPolynomial.coeff_pos_of_mem_extremePoints_newtonPolytope`,
  `MvPolynomial.even_of_mem_extremePoints_newtonPolytope`: vertex coefficient positivity and
  even-exponent parity for globally nonnegative real polynomials.
* `MvPolynomial.exists_support_coeff_pos_and_even_of_mem_extremePoints_newtonPolytope`,
  `MvPolynomial.exists_coeff_pos_and_even_of_eval_nonneg`: vertex and Krein–Milman existence of
  a positive-coefficient, all-even-exponent term for nonzero globally nonnegative polynomials.
* `MvPolynomial.sub_X_sq_newtonPolytope_coeff_neg_and_odd`,
  `MvPolynomial.X_sq_sub_X_sq_extremePoints_newtonPolytope_coeff_neg`: sharpness examples for
  the extreme-point and global-nonnegativity hypotheses.

## References

* B. Reznick, *Extremal PSD forms with few terms*, Duke Math. J. **45** (1978), no. 2, 363–374,
  `doi:10.1215/s0012-7094-78-04519-2`.
* I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, Boston, 1994, `doi:10.1007/978-0-8176-4771-1`.
* D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in
  Mathematics 161, American Mathematical Society, 2015, `ISBN 978-0-8218-5198-2`,
  `doi:10.1090/gsm/161`.
* M. Dressler, S. Iliman, and T. de Wolff, *An approach to constrained polynomial optimization via
  nonnegative circuit polynomials and geometric programming*, J. Symbolic Comput. **91** (2019),
  149–172 (Proposition 2.1).

## Tags

Newton polytope, extreme points, nonnegative polynomials, vertex positivity, Reznick
-/

public section

namespace MvPolynomial

/-! ### Strict linear exposure of extreme points of Newton polytopes -/

section StrictLinearExposure

variable {ι R : Type*} [CommSemiring R]

private lemma sum_support_mul_eq_biUnion [DecidableEq ι] {f : MvPolynomial ι R}
    {β : ι →₀ ℕ} (hβ : β ∈ f.support) (w : ι → ℝ) :
    ∑ i ∈ β.support, (β i : ℝ) * w i =
      ∑ i ∈ f.support.biUnion Finsupp.support, (β i : ℝ) * w i := by
  refine Finset.sum_subset (fun i hi ↦ Finset.mem_biUnion.mpr ⟨β, hβ, hi⟩) fun i _ hi ↦ ?_
  simp [Finsupp.notMem_support_iff.mp hi]

/-- If `exponentCast α` is an extreme point of `f.newtonPolytope`, then `α` belongs to
`f.support`. -/
theorem mem_support_of_exponentCast_mem_extremePoints_newtonPolytope {f : MvPolynomial ι R}
    {α : ι →₀ ℕ} (hα : exponentCast α ∈ f.newtonPolytope.extremePoints ℝ) :
    α ∈ f.support :=
  exponentCast_mem_exponentSupport_iff.mp (extremePoints_newtonPolytope_subset f hα)

/-- If `exponentCast α` is an extreme point of `f.newtonPolytope`, then `exponentCast α` does not
lie in the convex hull of the real casts of `f.support.erase α`. -/
theorem exponentCast_notMem_convexHull_erase_of_mem_extremePoints_newtonPolytope
    [DecidableEq ι] {f : MvPolynomial ι R} {α : ι →₀ ℕ}
    (hα : exponentCast α ∈ f.newtonPolytope.extremePoints ℝ) :
    exponentCast α ∉
      convexHull ℝ (exponentCast '' ((f.support.erase α : Finset (ι →₀ ℕ)) : Set (ι →₀ ℕ))) := by
  have hnot : exponentCast α ∉ convexHull ℝ (f.newtonPolytope \ {exponentCast α}) :=
    ((convex_newtonPolytope f).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hα).2
  intro hmem
  refine hnot (convexHull_mono ?_ hmem)
  rintro _ ⟨β, hβ, rfl⟩
  rw [Finset.mem_coe, Finset.mem_erase] at hβ
  exact ⟨exponentCast_mem_newtonPolytope hβ.2, exponentCast_inj.ne.mpr hβ.1⟩

/-- **Strict linear exposure of Newton polytope vertices**: if `exponentCast α` is an extreme
point of `f.newtonPolytope`, then there exists a weight vector `w : ι → ℝ` whose finitely
supported pairing `β ↦ ∑ i ∈ β.support, (β i : ℝ) * w i` is strictly maximized at `α` over
`f.support`. -/
theorem exists_strict_max_on_support_of_mem_extremePoints_newtonPolytope {f : MvPolynomial ι R}
    {α : ι →₀ ℕ} (hα : exponentCast α ∈ f.newtonPolytope.extremePoints ℝ) :
    ∃ w : ι → ℝ, ∀ β ∈ f.support, β ≠ α →
      ∑ i ∈ β.support, (β i : ℝ) * w i < ∑ i ∈ α.support, (α i : ℝ) * w i := by
  classical
  -- Step 1: Project `ι → ℝ` onto the finite support `I` of all monomials of `f`.
  let I : Finset ι := f.support.biUnion Finsupp.support
  let proj : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ I :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun j : I ↦ x j.1)
      map_add' := fun x y ↦ by ext j; rfl
      map_smul' := fun c x ↦ by ext j; rfl }
  let extMap : EuclideanSpace ℝ I →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun y i ↦ if hi : i ∈ I then y.ofLp ⟨i, hi⟩ else 0
      map_add' := fun x y ↦ by
        ext i
        by_cases hi : i ∈ I <;> simp [hi]
      map_smul' := fun c x ↦ by
        ext i
        by_cases hi : i ∈ I <;> simp [hi] }
  have hretract : ∀ {β : ι →₀ ℕ}, β ∈ f.support →
      extMap (proj (exponentCast β)) = exponentCast β := by
    intro β hβ
    ext i
    by_cases hi : i ∈ I
    · simp [extMap, proj, hi]
    · have hiβ : i ∉ β.support := fun hmem ↦ hi (Finset.mem_biUnion.mpr ⟨β, hβ, hmem⟩)
      simp [extMap, hi, Finsupp.notMem_support_iff.mp hiβ]
  -- Step 2: Separate `proj (exponentCast α)` from the compact convex hull `K` in `ℝ^I`.
  let S₀ : Set (ι → ℝ) :=
    exponentCast '' ((f.support.erase α : Finset (ι →₀ ℕ)) : Set (ι →₀ ℕ))
  let K : Set (EuclideanSpace ℝ I) := convexHull ℝ (proj '' S₀)
  have hα_supp : α ∈ f.support := mem_support_of_exponentCast_mem_extremePoints_newtonPolytope hα
  have hnotMem : proj (exponentCast α) ∉ K := by
    intro hmem
    have himg : extMap (proj (exponentCast α)) ∈ extMap '' K := ⟨_, hmem, rfl⟩
    rw [hretract hα_supp, extMap.image_convexHull (proj '' S₀)] at himg
    have hsub : extMap '' (proj '' S₀) ⊆ S₀ := by
      rintro _ ⟨_, ⟨_, ⟨β, hβ, rfl⟩, rfl⟩, rfl⟩
      rw [Finset.mem_coe, Finset.mem_erase] at hβ
      rw [hretract hβ.2]
      exact ⟨β, Finset.mem_coe.mpr (Finset.mem_erase.mpr hβ), rfl⟩
    exact exponentCast_notMem_convexHull_erase_of_mem_extremePoints_newtonPolytope hα
      (convexHull_mono hsub himg)
  have hS₀_fin : (proj '' S₀).Finite :=
    ((f.support.erase α).finite_toSet.image exponentCast).image proj
  have hK_closed : IsClosed K := (hS₀_fin.isCompact_convexHull ℝ).isClosed
  have hK_convex : Convex ℝ K := convex_convexHull ℝ (proj '' S₀)
  obtain ⟨φ, u, hα_lt, hu_lt⟩ := geometric_hahn_banach_point_closed hK_convex hK_closed hnotMem
  -- Step 3: Pull `-φ` back to a coordinate weight `w : ι → ℝ` strictly maximized at `α`.
  let w : ι → ℝ := fun i ↦ if hi : i ∈ I then -φ (WithLp.toLp 2 (Pi.single ⟨i, hi⟩ 1)) else 0
  have hpair : ∀ {β : ι →₀ ℕ}, β ∈ f.support →
      ∑ i ∈ β.support, (β i : ℝ) * w i = -φ (proj (exponentCast β)) := by
    intro β hβ
    have hdecomp : proj (exponentCast β) =
        ∑ j : I, (β j.1 : ℝ) • WithLp.toLp 2 (Pi.single j (1 : ℝ)) := by
      ext k
      simp [proj, Pi.single_apply]
    rw [sum_support_mul_eq_biUnion hβ w, ← Finset.sum_attach I, hdecomp, map_sum]
    simp only [Finset.univ_eq_attach, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [w, j.2, map_smul, smul_eq_mul]
  refine ⟨w, fun β hβ hne ↦ ?_⟩
  have hβK : proj (exponentCast β) ∈ K :=
    subset_convexHull ℝ (proj '' S₀)
      ⟨exponentCast β, ⟨β, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hβ⟩), rfl⟩, rfl⟩
  rw [hpair hβ, hpair hα_supp]
  linarith [hα_lt, hu_lt _ hβK]

/-- Conversely, if `α ∈ f.support` strictly maximizes a weight pairing
`β ↦ ∑ i ∈ β.support, (β i : ℝ) * w i` over `f.support`, then `exponentCast α` is an extreme
point of `f.newtonPolytope`. -/
theorem exponentCast_mem_extremePoints_newtonPolytope_of_strict_max {f : MvPolynomial ι R}
    {α : ι →₀ ℕ} (hα : α ∈ f.support) {w : ι → ℝ}
    (hw : ∀ β ∈ f.support, β ≠ α →
      ∑ i ∈ β.support, (β i : ℝ) * w i < ∑ i ∈ α.support, (α i : ℝ) * w i) :
    exponentCast α ∈ f.newtonPolytope.extremePoints ℝ := by
  classical
  let I : Finset ι := f.support.biUnion Finsupp.support
  let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i ∈ I, x i * w i
      map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [mul_assoc, Finset.mul_sum] }
  have hL_eq : ∀ {β : ι →₀ ℕ}, β ∈ f.support →
      L (exponentCast β) = ∑ i ∈ β.support, (β i : ℝ) * w i :=
    fun hβ ↦ (sum_support_mul_eq_biUnion hβ w).symm
  have hconv : Convex ℝ {x : ι → ℝ | L x < L (exponentCast α) ∨ x = exponentCast α} := by
    intro a ha b hb s t hs ht hst
    by_cases hveq : s • a + t • b = exponentCast α
    · exact Or.inr hveq
    refine Or.inl ?_
    have hle : ∀ z, L z < L (exponentCast α) ∨ z = exponentCast α →
        L z ≤ L (exponentCast α) := fun z hz ↦ hz.elim le_of_lt (fun h ↦ h ▸ le_rfl)
    have hlt : (0 < s ∧ L a < L (exponentCast α)) ∨ (0 < t ∧ L b < L (exponentCast α)) := by
      rcases hs.eq_or_lt with rfl | hs'
      · have ht1 : t = 1 := by linarith
        subst ht1
        exact Or.inr ⟨zero_lt_one, hb.resolve_right (fun h ↦ hveq (by simp [h]))⟩
      · rcases ht.eq_or_lt with rfl | ht'
        · have hs1 : s = 1 := by linarith
          subst hs1
          exact Or.inl ⟨zero_lt_one, ha.resolve_right (fun h ↦ hveq (by simp [h]))⟩
        · by_cases ha_eq : a = exponentCast α
          · exact Or.inr ⟨ht', hb.resolve_right fun hb_eq ↦
              hveq (by rw [ha_eq, hb_eq, ← add_smul, hst, one_smul])⟩
          · exact Or.inl ⟨hs', ha.resolve_right ha_eq⟩
    simp only [map_add, map_smul, smul_eq_mul]
    rcases hlt with ⟨hs', ha'⟩ | ⟨ht', hb'⟩
    · calc s * L a + t * L b
          < s * L (exponentCast α) + t * L (exponentCast α) :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha' hs')
              (mul_le_mul_of_nonneg_left (hle b hb) ht)
        _ = L (exponentCast α) := by rw [← add_mul, hst, one_mul]
    · calc s * L a + t * L b
          < s * L (exponentCast α) + t * L (exponentCast α) :=
            add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hle a ha) hs)
              (mul_lt_mul_of_pos_left hb' ht')
        _ = L (exponentCast α) := by rw [← add_mul, hst, one_mul]
  have hsub : f.newtonPolytope ⊆ {x : ι → ℝ | L x < L (exponentCast α) ∨ x = exponentCast α} := by
    refine convexHull_min ?_ hconv
    rintro _ ⟨β, hβ, rfl⟩
    by_cases hβα : β = α
    · exact Or.inr (congrArg exponentCast hβα)
    · left
      rw [hL_eq hβ, hL_eq hα]
      exact hw β hβ hβα
  refine ⟨exponentCast_mem_newtonPolytope hα, fun x hx y hy ⟨a, b, ha, hb, hab, hxy⟩ ↦ ?_⟩
  by_contra hne
  have h1 : a * L x < a * L (exponentCast α) :=
    mul_lt_mul_of_pos_left ((hsub hx).resolve_right hne) ha
  have h2 : b * L y ≤ b * L (exponentCast α) :=
    mul_le_mul_of_nonneg_left
      ((hsub hy).elim le_of_lt (fun h ↦ h ▸ le_rfl)) hb.le
  have hL : a * L x + b * L y = L (exponentCast α) := by
    have := congrArg L hxy
    simpa [map_add, map_smul, smul_eq_mul] using this
  have hlt : a * L x + b * L y < (a + b) * L (exponentCast α) := by linarith
  rw [hab, one_mul, hL] at hlt
  exact lt_irrefl _ hlt

/-- Characterization of extreme points of `f.newtonPolytope` of the form `exponentCast α` in terms
of strict maximization of a linear weight over `f.support`. -/
theorem exponentCast_mem_extremePoints_newtonPolytope_iff {f : MvPolynomial ι R} {α : ι →₀ ℕ} :
    exponentCast α ∈ f.newtonPolytope.extremePoints ℝ ↔
      α ∈ f.support ∧ ∃ w : ι → ℝ, ∀ β ∈ f.support, β ≠ α →
        ∑ i ∈ β.support, (β i : ℝ) * w i < ∑ i ∈ α.support, (α i : ℝ) * w i :=
  ⟨fun hα ↦ ⟨mem_support_of_exponentCast_mem_extremePoints_newtonPolytope hα,
    exists_strict_max_on_support_of_mem_extremePoints_newtonPolytope hα⟩,
    fun ⟨hα, _, hw⟩ ↦ exponentCast_mem_extremePoints_newtonPolytope_of_strict_max hα hw⟩

end StrictLinearExposure

/-! ### Vertex positivity and coordinate parity for globally nonnegative real polynomials -/

section VertexPositivityAndParity

open Filter Topology

private lemma coeff_mul_prod_pow_nonneg_of_strict_max {ι : Type*} {f : MvPolynomial ι ℝ}
    (hf : ∀ x : ι → ℝ, 0 ≤ eval x f) {α : ι →₀ ℕ} (hα_supp : α ∈ f.support) {w : ι → ℝ}
    (hw : ∀ β ∈ f.support, β ≠ α →
      ∑ i ∈ β.support, (β i : ℝ) * w i < ∑ i ∈ α.support, (α i : ℝ) * w i)
    (s : ι → ℝ) :
    0 ≤ f.coeff α * ∏ i ∈ α.support, s i ^ α i := by
  classical
  let pair : (ι →₀ ℕ) → ℝ := fun β ↦ ∑ i ∈ β.support, (β i : ℝ) * w i
  let g : ℝ → ℝ := fun t ↦
    f.coeff α * (∏ i ∈ α.support, s i ^ α i) +
      ∑ β ∈ f.support.erase α,
        (f.coeff β * ∏ i ∈ β.support, s i ^ β i) * Real.exp (t * (pair β - pair α))
  -- Step 1: Normalize `eval (s * exp (t * w)) f` by `exp (-(t * pair α))` to isolate `α`.
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := by
    intro t
    have heval := hf (fun i ↦ s i * Real.exp (t * w i))
    have hmul : 0 ≤ eval (fun i ↦ s i * Real.exp (t * w i)) f * Real.exp (-(t * pair α)) :=
      mul_nonneg heval (Real.exp_pos _).le
    have hrewrite :
        eval (fun i ↦ s i * Real.exp (t * w i)) f * Real.exp (-(t * pair α)) = g t := by
      rw [MvPolynomial.eval_eq, Finset.sum_mul]
      have hterm : ∀ β ∈ f.support,
          (f.coeff β * ∏ i ∈ β.support, (s i * Real.exp (t * w i)) ^ β i) *
              Real.exp (-(t * pair α)) =
            (f.coeff β * ∏ i ∈ β.support, s i ^ β i) * Real.exp (t * (pair β - pair α)) := by
        intro β _
        have hprod :
            ∏ i ∈ β.support, (s i * Real.exp (t * w i)) ^ β i =
              (∏ i ∈ β.support, s i ^ β i) * Real.exp (t * pair β) := by
          calc
            ∏ i ∈ β.support, (s i * Real.exp (t * w i)) ^ β i
                = ∏ i ∈ β.support, (s i ^ β i * Real.exp (t * w i) ^ β i) :=
                  Finset.prod_congr rfl fun i _ ↦ mul_pow _ _ _
            _ = (∏ i ∈ β.support, s i ^ β i) * ∏ i ∈ β.support, Real.exp (t * w i) ^ β i :=
                  Finset.prod_mul_distrib
            _ = (∏ i ∈ β.support, s i ^ β i) *
                  ∏ i ∈ β.support, Real.exp ((β i : ℝ) * (t * w i)) := by
                  congr 1
                  exact Finset.prod_congr rfl fun i _ ↦ (Real.exp_nat_mul _ _).symm
            _ = (∏ i ∈ β.support, s i ^ β i) *
                  Real.exp (∑ i ∈ β.support, (β i : ℝ) * (t * w i)) := by
                  rw [Real.exp_sum]
            _ = (∏ i ∈ β.support, s i ^ β i) * Real.exp (t * pair β) := by
                  congr 2
                  simp only [pair, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hprod, mul_assoc, mul_assoc, ← Real.exp_add]
        have hexp : t * pair β + -(t * pair α) = t * (pair β - pair α) := by ring
        rw [hexp, mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ hα_supp]
      simp [g]
    rwa [hrewrite] at hmul
  -- Step 2: Every non-`α` exponent term decays exponentially to `0` as `t → +∞`.
  have hg_lim : Tendsto g atTop (𝓝 (f.coeff α * ∏ i ∈ α.support, s i ^ α i)) := by
    have hsum_lim : ∀ S : Finset (ι →₀ ℕ), S ⊆ f.support.erase α →
        Tendsto (fun t : ℝ ↦ ∑ β ∈ S,
          (f.coeff β * ∏ i ∈ β.support, s i ^ β i) * Real.exp (t * (pair β - pair α)))
          atTop (𝓝 0) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | insert β S hβS ih =>
        have hβ := Finset.mem_erase.mp (hS (Finset.mem_insert_self β S))
        have hneg : pair β - pair α < 0 := sub_neg.mpr (hw β hβ.2 hβ.1)
        have hexp : Tendsto (fun t : ℝ ↦ Real.exp (t * (pair β - pair α))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)
        have hhead := hexp.const_mul (f.coeff β * ∏ i ∈ β.support, s i ^ β i)
        have htail := ih (fun x hx ↦ hS (Finset.mem_insert_of_mem hx))
        simpa [Finset.sum_insert hβS] using hhead.add htail
    simpa [g] using tendsto_const_nhds.add (hsum_lim _ Finset.Subset.rfl)
  -- Step 3: Pass `0 ≤ g t` to the limit.
  have hneg_le : -(f.coeff α * ∏ i ∈ α.support, s i ^ α i) ≤ 0 :=
    le_of_tendsto hg_lim.neg (Filter.Eventually.of_forall fun t ↦ neg_nonpos.mpr (hg_nonneg t))
  linarith

/-- **Newton polytope vertex positivity**: if `f : MvPolynomial ι ℝ` is globally nonnegative on
`ι → ℝ` and `exponentCast α` is an extreme point of `f.newtonPolytope`, then `0 < f.coeff α`. -/
theorem coeff_pos_of_mem_extremePoints_newtonPolytope {ι : Type*} {f : MvPolynomial ι ℝ}
    (hf : ∀ x : ι → ℝ, 0 ≤ eval x f) {α : ι →₀ ℕ}
    (hα : exponentCast α ∈ f.newtonPolytope.extremePoints ℝ) :
    0 < f.coeff α := by
  have hα_supp : α ∈ f.support := mem_support_of_exponentCast_mem_extremePoints_newtonPolytope hα
  obtain ⟨w, hw⟩ := exists_strict_max_on_support_of_mem_extremePoints_newtonPolytope hα
  have hle : 0 ≤ f.coeff α := by
    simpa using coeff_mul_prod_pow_nonneg_of_strict_max hf hα_supp hw (fun _ ↦ 1)
  exact lt_of_le_of_ne hle (mem_support_iff.mp hα_supp).symm

/-- **Newton polytope vertex parity**: if `f : MvPolynomial ι ℝ` is globally nonnegative on
`ι → ℝ` and `exponentCast α` is an extreme point of `f.newtonPolytope`, then every coordinate
`α i₀` is even. -/
theorem even_of_mem_extremePoints_newtonPolytope {ι : Type*} {f : MvPolynomial ι ℝ}
    (hf : ∀ x : ι → ℝ, 0 ≤ eval x f) {α : ι →₀ ℕ}
    (hα : exponentCast α ∈ f.newtonPolytope.extremePoints ℝ) (i₀ : ι) :
    Even (α i₀) := by
  classical
  by_contra hnot_even
  have hodd : Odd (α i₀) := Nat.not_even_iff_odd.mp hnot_even
  have hi₀_supp : i₀ ∈ α.support := Finsupp.mem_support_iff.mpr hodd.pos.ne'
  have hα_supp : α ∈ f.support := mem_support_of_exponentCast_mem_extremePoints_newtonPolytope hα
  obtain ⟨w, hw⟩ := exists_strict_max_on_support_of_mem_extremePoints_newtonPolytope hα
  let s : ι → ℝ := fun i ↦ if i = i₀ then -1 else 1
  have hprod : ∏ i ∈ α.support, s i ^ α i = -1 := by
    rw [Finset.prod_eq_single i₀]
    · simp [s, hodd.neg_one_pow]
    · intro i _ hne
      simp [s, hne]
    · intro hnot
      exact absurd hi₀_supp hnot
  have hnonneg := coeff_mul_prod_pow_nonneg_of_strict_max hf hα_supp hw s
  rw [hprod, mul_neg_one] at hnonneg
  have hpos := coeff_pos_of_mem_extremePoints_newtonPolytope hf hα
  linarith

/-- Every extreme point `v` of `f.newtonPolytope` for a globally nonnegative polynomial
`f : MvPolynomial ι ℝ` arises from an exponent vector `α ∈ f.support` with `0 < f.coeff α` and
all coordinates even. -/
theorem exists_support_coeff_pos_and_even_of_mem_extremePoints_newtonPolytope {ι : Type*}
    {f : MvPolynomial ι ℝ} (hf : ∀ x : ι → ℝ, 0 ≤ eval x f) {v : ι → ℝ}
    (hv : v ∈ f.newtonPolytope.extremePoints ℝ) :
    ∃ α ∈ f.support, exponentCast α = v ∧ 0 < f.coeff α ∧ ∀ i : ι, Even (α i) := by
  rcases mem_exponentSupport_iff.mp (extremePoints_newtonPolytope_subset f hv) with ⟨α, hα, rfl⟩
  exact ⟨α, hα, rfl, coeff_pos_of_mem_extremePoints_newtonPolytope hf hv,
    even_of_mem_extremePoints_newtonPolytope hf hv⟩

/-- Every nonzero globally nonnegative polynomial `f : MvPolynomial ι ℝ` admits at least one
exponent vector `α ∈ f.support` with strictly positive coefficient and all coordinates even. -/
theorem exists_coeff_pos_and_even_of_eval_nonneg {ι : Type*} {f : MvPolynomial ι ℝ}
    (hf_ne : f ≠ 0) (hf : ∀ x : ι → ℝ, 0 ≤ eval x f) :
    ∃ α ∈ f.support, 0 < f.coeff α ∧ ∀ i : ι, Even (α i) := by
  obtain ⟨v, hv⟩ :=
    (isCompact_newtonPolytope f).extremePoints_nonempty (newtonPolytope_nonempty_iff.mpr hf_ne)
  obtain ⟨α, hα, _, hpos, heven⟩ :=
    exists_support_coeff_pos_and_even_of_mem_extremePoints_newtonPolytope hf hv
  exact ⟨α, hα, hpos, heven⟩

end VertexPositivityAndParity

/-! ### Sharpness examples -/

section SharpnessExamples

/-- Sharpness of the extreme-point hypothesis: `p = (X 0 - X 1) ^ 2` on `ℝ[X₀, X₁]` is globally
nonnegative and contains `![1, 1]` in its Newton polytope, yet the coefficient at `(1, 1)` is
`-2 < 0` and coordinate `0` of `(1, 1)` is odd (in particular, `![1, 1]` is not an extreme point
of `p.newtonPolytope`). -/
theorem sub_X_sq_newtonPolytope_coeff_neg_and_odd :
    (∀ x : Fin 2 → ℝ, 0 ≤ eval x ((X 0 - X 1 : MvPolynomial (Fin 2) ℝ) ^ 2)) ∧
      (![(1 : ℝ), 1] : Fin 2 → ℝ) ∈
        ((X 0 - X 1 : MvPolynomial (Fin 2) ℝ) ^ 2).newtonPolytope ∧
      (![(1 : ℝ), 1] : Fin 2 → ℝ) ∉
        ((X 0 - X 1 : MvPolynomial (Fin 2) ℝ) ^ 2).newtonPolytope.extremePoints ℝ ∧
      ((X 0 - X 1 : MvPolynomial (Fin 2) ℝ) ^ 2).coeff
        (Finsupp.equivFunOnFinite.symm ![1, 1]) = -2 ∧
      ((X 0 - X 1 : MvPolynomial (Fin 2) ℝ) ^ 2).coeff
        (Finsupp.equivFunOnFinite.symm ![1, 1]) < 0 ∧
      Odd ((![1, 1] : Fin 2 → ℕ) 0) := by
  let p : MvPolynomial (Fin 2) ℝ := (X 0 - X 1) ^ 2
  let α : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 1]
  have hnonneg : ∀ x : Fin 2 → ℝ, 0 ≤ eval x p := fun x ↦ by simp [p, sq_nonneg]
  have hp_expand : p =
      monomial (Finsupp.single 0 2) 1 -
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 2 +
        monomial (Finsupp.single 1 2) 1 := by
    have hring : p = X 0 ^ 2 - C 2 * X 0 * X 1 + X 1 ^ 2 := by
      simp only [p, map_ofNat]
      ring
    rw [hring, X_pow_eq_monomial, X_pow_eq_monomial, ← monomial_zero', X, X,
      monomial_mul_monomial, monomial_mul_monomial]
    simp
  have hα_eq : α = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    ext i
    fin_cases i <;> simp [α]
  have hne0 : Finsupp.single (0 : Fin 2) 2 ≠ α := fun h ↦ by
    simpa [α] using DFunLike.congr_fun h 0
  have hne1 : Finsupp.single (1 : Fin 2) 2 ≠ α := fun h ↦ by
    simpa [α] using DFunLike.congr_fun h 0
  have hcoeff : p.coeff α = -2 := by
    simp [hp_expand, coeff_monomial, hne0, hne1, hα_eq.symm]
  have hcast : exponentCast α = (![(1 : ℝ), 1] : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> simp [α]
  have hmem : (![(1 : ℝ), 1] : Fin 2 → ℝ) ∈ p.newtonPolytope := by
    rw [← hcast]
    refine exponentCast_mem_newtonPolytope (mem_support_iff.mpr ?_)
    rw [hcoeff]
    norm_num
  have hnot_ext : (![(1 : ℝ), 1] : Fin 2 → ℝ) ∉ p.newtonPolytope.extremePoints ℝ := by
    rw [← hcast]
    intro hext
    have hpos := coeff_pos_of_mem_extremePoints_newtonPolytope hnonneg hext
    linarith [hcoeff]
  exact ⟨hnonneg, hmem, hnot_ext, hcoeff, by linarith [hcoeff], ⟨0, by simp⟩⟩

/-- Sharpness of the global nonnegativity hypothesis: on `q = X 0 ^ 2 - X 1 ^ 2` in `ℝ[X₀, X₁]`,
`exponentCast (Finsupp.single 1 2)` is an extreme point of `q.newtonPolytope`, while its
coefficient is `-1 < 0`. -/
theorem X_sq_sub_X_sq_extremePoints_newtonPolytope_coeff_neg :
    exponentCast (Finsupp.single (1 : Fin 2) 2) ∈
      ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 - X 1 ^ 2).newtonPolytope.extremePoints ℝ ∧
      ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 - X 1 ^ 2).coeff (Finsupp.single 1 2) = -1 ∧
      ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 - X 1 ^ 2).coeff (Finsupp.single 1 2) < 0 := by
  let q : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 - X 1 ^ 2
  have hq_expand : q = monomial (Finsupp.single 0 2) 1 - monomial (Finsupp.single 1 2) 1 := by
    simp [q, X_pow_eq_monomial]
  have hne01 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 2 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  have hcoeff1 : q.coeff (Finsupp.single 1 2) = -1 := by
    rw [hq_expand, MvPolynomial.coeff_sub, coeff_monomial, coeff_monomial,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne01)]
    simp
  have hsupp1 : Finsupp.single (1 : Fin 2) 2 ∈ q.support :=
    mem_support_iff.mpr (by linarith [hcoeff1])
  have hext : exponentCast (Finsupp.single (1 : Fin 2) 2) ∈ q.newtonPolytope.extremePoints ℝ := by
    refine exponentCast_mem_extremePoints_newtonPolytope_of_strict_max hsupp1
      (w := ![(0 : ℝ), 1]) fun β hβ hne ↦ ?_
    have hβ_eq : β = Finsupp.single 0 2 := by
      by_contra hne0
      have hc0 : q.coeff β = 0 := by
        rw [hq_expand, MvPolynomial.coeff_sub, coeff_monomial, coeff_monomial,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), sub_zero]
      exact mem_support_iff.mp hβ hc0
    subst hβ_eq
    rw [Finsupp.support_single _ (Nat.succ_ne_zero 1),
      Finsupp.support_single _ (Nat.succ_ne_zero 1)]
    norm_num
  exact ⟨hext, hcoeff1, by linarith [hcoeff1]⟩

end SharpnessExamples

end MvPolynomial
