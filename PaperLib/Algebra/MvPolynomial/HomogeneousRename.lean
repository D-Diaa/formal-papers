/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Variable Renaming for Homogeneous and Weighted-Homogeneous Multivariate Polynomials

This module develops variable-renaming preservation, reflection, component equivariance, and degree
bounds for weighted-homogeneous and standard homogeneous multivariate polynomials over arbitrary
commutative semirings `R`, index types `σ, τ`, and additive commutative weight monoids `M`. All
results are proved unconditionally under standard Lean axioms.

1. **Weighted homogeneity under variable renaming**:
   for `f : σ → τ` and `w : τ → M`, `MvPolynomial.rename f` preserves `(w ∘ f)`-homogeneity
   (`PaperLib.MvPolynomial.isWeightedHomogeneous_rename`,
   `PaperLib.MvPolynomial.isWeightedHomogeneous_rename_of_weight_eq`,
   `PaperLib.MvPolynomial.rename_mem_weightedHomogeneousSubmodule`), commutes with weighted
   homogeneous components (`PaperLib.MvPolynomial.rename_weightedHomogeneousComponent`), satisfies
   `(rename f P).weightedTotalDegree w ≤ P.weightedTotalDegree (w ∘ f)`
   (`PaperLib.MvPolynomial.weightedTotalDegree_rename_le`), and reflects `w`-homogeneity and
   preserves weighted total degree whenever `f` is injective
   (`PaperLib.MvPolynomial.isWeightedHomogeneous_rename_iff`,
   `PaperLib.MvPolynomial.rename_mem_weightedHomogeneousSubmodule_iff`,
   `PaperLib.MvPolynomial.isWeightedHomogeneous_renameEquiv_iff`,
   `PaperLib.MvPolynomial.weightedTotalDegree_rename_eq_of_injective`).
2. **Standard homogeneity under variable renaming**:
   specializing to the constant unit weight yields preservation, reflection, equivalence, and
   submodule invariance for `MvPolynomial.IsHomogeneous`
   (`PaperLib.MvPolynomial.isHomogeneous_rename`,
   `PaperLib.MvPolynomial.isHomogeneous_rename_iff`,
   `PaperLib.MvPolynomial.isHomogeneous_renameEquiv_iff`,
   `PaperLib.MvPolynomial.rename_mem_homogeneousSubmodule`,
   `PaperLib.MvPolynomial.rename_mem_homogeneousSubmodule_iff`).

## Main results

* `PaperLib.MvPolynomial.isWeightedHomogeneous_rename`,
  `PaperLib.MvPolynomial.isWeightedHomogeneous_rename_of_weight_eq`,
  `PaperLib.MvPolynomial.isWeightedHomogeneous_rename_iff`,
  `PaperLib.MvPolynomial.isWeightedHomogeneous_renameEquiv_iff`,
  `PaperLib.MvPolynomial.rename_mem_weightedHomogeneousSubmodule`,
  `PaperLib.MvPolynomial.rename_mem_weightedHomogeneousSubmodule_iff`:
  weighted homogeneity and weighted homogeneous submodule invariance under variable renaming.
* `PaperLib.MvPolynomial.rename_weightedHomogeneousComponent`,
  `PaperLib.MvPolynomial.weightedTotalDegree_rename_le`,
  `PaperLib.MvPolynomial.weightedTotalDegree_rename_eq_of_injective`:
  equivariance of weighted homogeneous components and weighted total-degree bounds under renaming.
* `PaperLib.MvPolynomial.isHomogeneous_rename`,
  `PaperLib.MvPolynomial.isHomogeneous_rename_iff`,
  `PaperLib.MvPolynomial.isHomogeneous_renameEquiv_iff`,
  `PaperLib.MvPolynomial.rename_mem_homogeneousSubmodule`,
  `PaperLib.MvPolynomial.rename_mem_homogeneousSubmodule_iff`:
  standard homogeneity and homogeneous submodule invariance under variable renaming.

## References

* S. Lang, *Algebra*, Graduate Texts in Mathematics, vol. 211, Springer, New York, 2002,
  Ch. IV, Sections 1–2, `doi:10.1007/978-1-4613-0041-0`, ISBN `978-0-387-95385-4`.
* N. Bourbaki, *Algebra. II. Chapters 4–7*, Elements of Mathematics, Springer-Verlag, Berlin,
  1990, Ch. IV, §1, ISBN `3-540-19375-8`.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics, vol. 150, Springer, New York, 1995, Ch. 1, `doi:10.1007/978-1-4612-5350-1`,
  ISBN `978-0-387-94268-1`.

## Tags

mvpolynomial, homogeneous, weighted homogeneous, variable renaming
-/

public section

open _root_.MvPolynomial

namespace PaperLib.MvPolynomial

/-! ### 1. Weighted homogeneity under variable renaming -/

section WeightedHomogeneous

private lemma weight_mapDomain {σ τ M : Type*} [AddCommMonoid M]
    (w : τ → M) (f : σ → τ) (d : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain f d) = Finsupp.weight (w ∘ f) d := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun j ↦ zero_smul ℕ (w j))
    (fun j _ _ ↦ add_smul _ _ (w j))

private lemma rename_weightedHomogeneousComponent_monomial {σ τ R M : Type*}
    [CommSemiring R] [AddCommMonoid M] (f : σ → τ) (w : τ → M) (m : M)
    (d : σ →₀ ℕ) (r : R) :
    rename f (weightedHomogeneousComponent (w ∘ f) m (monomial d r)) =
      weightedHomogeneousComponent w m (rename f (monomial d r)) := by
  classical
  by_cases h : Finsupp.weight (w ∘ f) d = m
  · have h1 : (monomial d r).IsWeightedHomogeneous (w ∘ f) m :=
      isWeightedHomogeneous_monomial (w ∘ f) d r h
    have h2 : (rename f (monomial d r)).IsWeightedHomogeneous w m := by
      rw [rename_monomial]
      exact isWeightedHomogeneous_monomial w _ r (by rw [weight_mapDomain, h])
    rw [weightedHomogeneousComponent_eq_self h1, weightedHomogeneousComponent_eq_self h2]
  · have h1 : weightedHomogeneousComponent (w ∘ f) m (monomial d r) = 0 := by
      ext u
      rw [coeff_weightedHomogeneousComponent]
      split_ifs with hu
      · rw [coeff_monomial]
        split_ifs with hdu
        · exact absurd (hdu ▸ hu) h
        · simp
      · simp
    have h2 : weightedHomogeneousComponent w m (rename f (monomial d r)) = 0 := by
      rw [rename_monomial]
      ext c
      rw [coeff_weightedHomogeneousComponent]
      split_ifs with hc
      · rw [coeff_monomial]
        split_ifs with hdc
        · rw [← hdc, weight_mapDomain] at hc
          exact absurd hc h
        · simp
      · simp
    rw [h1, map_zero, h2]

section AddCommMonoid

variable {σ τ R M : Type*} [CommSemiring R] [AddCommMonoid M]

/-- Variable renaming along `f : σ → τ` maps `(w ∘ f)`-homogeneous polynomials of weighted degree
`m` to `w`-homogeneous polynomials of weighted degree `m`. -/
theorem isWeightedHomogeneous_rename (f : σ → τ) (w : τ → M) {m : M}
    {P : MvPolynomial σ R} (hP : P.IsWeightedHomogeneous (w ∘ f) m) :
    (rename f P).IsWeightedHomogeneous w m := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero f P d hd
  rw [weight_mapDomain]
  exact hP hu

/-- Variable renaming along `f : σ → τ` maps `w₁`-homogeneous polynomials to `w₂`-homogeneous
polynomials of the same weighted degree whenever `∀ i, w₂ (f i) = w₁ i`. -/
theorem isWeightedHomogeneous_rename_of_weight_eq (f : σ → τ) {w₁ : σ → M} {w₂ : τ → M}
    (hw : ∀ i, w₂ (f i) = w₁ i) {m : M} {P : MvPolynomial σ R}
    (hP : P.IsWeightedHomogeneous w₁ m) :
    (rename f P).IsWeightedHomogeneous w₂ m := by
  refine isWeightedHomogeneous_rename f w₂ ?_
  rwa [show w₂ ∘ f = w₁ from funext hw]

/-- An injective variable renaming `f : σ → τ` preserves and reflects weighted homogeneity. -/
theorem isWeightedHomogeneous_rename_iff {f : σ → τ} (hf : Function.Injective f) (w : τ → M)
    {m : M} (P : MvPolynomial σ R) :
    (rename f P).IsWeightedHomogeneous w m ↔ P.IsWeightedHomogeneous (w ∘ f) m := by
  refine ⟨fun h u hu ↦ ?_, fun h ↦ isWeightedHomogeneous_rename f w h⟩
  rw [← weight_mapDomain w f u]
  refine h ?_
  rwa [coeff_rename_mapDomain f hf P u]

/-- Variable renaming along an equivalence `e : σ ≃ τ` preserves and reflects weighted
homogeneity. -/
theorem isWeightedHomogeneous_renameEquiv_iff (e : σ ≃ τ) (w : τ → M) {m : M}
    (P : MvPolynomial σ R) :
    (renameEquiv R e P).IsWeightedHomogeneous w m ↔ P.IsWeightedHomogeneous (w ∘ e) m := by
  simpa only [renameEquiv_apply] using isWeightedHomogeneous_rename_iff e.injective w P

/-- Variable renaming commutes with extracting the degree-`m` weighted homogeneous component. -/
theorem rename_weightedHomogeneousComponent (f : σ → τ) (w : τ → M) (m : M)
    (P : MvPolynomial σ R) :
    rename f (weightedHomogeneousComponent (w ∘ f) m P) =
      weightedHomogeneousComponent w m (rename f P) := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun d _ ↦
    rename_weightedHomogeneousComponent_monomial f w m d (P.coeff d)

/-- Variable renaming along `f : σ → τ` maps the degree-`m` `(w ∘ f)`-homogeneous submodule into
the degree-`m` `w`-homogeneous submodule. -/
theorem rename_mem_weightedHomogeneousSubmodule (f : σ → τ) (w : τ → M) {m : M}
    {P : MvPolynomial σ R} (hP : P ∈ weightedHomogeneousSubmodule R (w ∘ f) m) :
    rename f P ∈ weightedHomogeneousSubmodule R w m :=
  (mem_weightedHomogeneousSubmodule R w m _).mpr
    (isWeightedHomogeneous_rename f w ((mem_weightedHomogeneousSubmodule R (w ∘ f) m P).mp hP))

/-- An injective variable renaming `f : σ → τ` preserves and reflects membership in the degree-`m`
weighted homogeneous submodule. -/
theorem rename_mem_weightedHomogeneousSubmodule_iff {f : σ → τ} (hf : Function.Injective f)
    (w : τ → M) (m : M) (P : MvPolynomial σ R) :
    rename f P ∈ weightedHomogeneousSubmodule R w m ↔
      P ∈ weightedHomogeneousSubmodule R (w ∘ f) m := by
  rw [mem_weightedHomogeneousSubmodule, mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_rename_iff hf w P

end AddCommMonoid

section SemilatticeSup

variable {σ τ R M : Type*} [CommSemiring R] [AddCommMonoid M] [SemilatticeSup M] [OrderBot M]

/-- Variable renaming along `f : σ → τ` cannot increase weighted total degree. -/
theorem weightedTotalDegree_rename_le (f : σ → τ) (w : τ → M) (P : MvPolynomial σ R) :
    (rename f P).weightedTotalDegree w ≤ P.weightedTotalDegree (w ∘ f) := by
  refine Finset.sup_le fun d hd ↦ ?_
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero f P d (mem_support_iff.mp hd)
  rw [weight_mapDomain]
  exact le_weightedTotalDegree (w ∘ f) (mem_support_iff.mpr hu)

/-- An injective variable renaming `f : σ → τ` preserves weighted total degree. -/
theorem weightedTotalDegree_rename_eq_of_injective {f : σ → τ} (hf : Function.Injective f)
    (w : τ → M) (P : MvPolynomial σ R) :
    (rename f P).weightedTotalDegree w = P.weightedTotalDegree (w ∘ f) := by
  classical
  rw [weightedTotalDegree, support_rename_of_injective hf, Finset.sup_image]
  refine Finset.sup_congr rfl fun u _ ↦ ?_
  exact weight_mapDomain w f u

end SemilatticeSup

end WeightedHomogeneous

/-! ### 2. Standard homogeneity under variable renaming -/

section Homogeneous

variable {σ τ R : Type*} [CommSemiring R]

/-- Variable renaming along `f : σ → τ` preserves homogeneity of multivariate polynomials. -/
theorem isHomogeneous_rename (f : σ → τ) {n : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous n) : (rename f P).IsHomogeneous n :=
  isWeightedHomogeneous_rename f 1 hP

/-- An injective variable renaming `f : σ → τ` preserves and reflects homogeneity. -/
theorem isHomogeneous_rename_iff {f : σ → τ} (hf : Function.Injective f) {n : ℕ}
    (P : MvPolynomial σ R) : (rename f P).IsHomogeneous n ↔ P.IsHomogeneous n :=
  isWeightedHomogeneous_rename_iff hf 1 P

/-- Variable renaming along an equivalence `e : σ ≃ τ` preserves and reflects homogeneity. -/
theorem isHomogeneous_renameEquiv_iff (e : σ ≃ τ) {n : ℕ} (P : MvPolynomial σ R) :
    (renameEquiv R e P).IsHomogeneous n ↔ P.IsHomogeneous n :=
  isWeightedHomogeneous_renameEquiv_iff e 1 P

/-- Variable renaming along `f : σ → τ` maps the degree-`n` homogeneous submodule into the
degree-`n` homogeneous submodule. -/
theorem rename_mem_homogeneousSubmodule (f : σ → τ) {n : ℕ} {P : MvPolynomial σ R}
    (hP : P ∈ homogeneousSubmodule σ R n) : rename f P ∈ homogeneousSubmodule τ R n :=
  (mem_homogeneousSubmodule n _).mpr
    (isHomogeneous_rename f ((mem_homogeneousSubmodule n P).mp hP))

/-- An injective variable renaming `f : σ → τ` preserves and reflects membership in the degree-`n`
homogeneous submodule. -/
theorem rename_mem_homogeneousSubmodule_iff {f : σ → τ} (hf : Function.Injective f) (n : ℕ)
    (P : MvPolynomial σ R) :
    rename f P ∈ homogeneousSubmodule τ R n ↔ P ∈ homogeneousSubmodule σ R n := by
  rw [mem_homogeneousSubmodule, mem_homogeneousSubmodule]
  exact isHomogeneous_rename_iff hf P

end Homogeneous

/-! ### 3. Non-vacuity and sharpness examples -/

section Examples

example :
    (rename (Fin.castSucc : Fin 2 → Fin 3)
      (X 0 ^ 2 + X 0 * X 1 : MvPolynomial (Fin 2) ℤ)).IsHomogeneous 2 := by
  refine isHomogeneous_rename Fin.castSucc ?_
  exact ((isHomogeneous_X ℤ 0).pow 2).add ((isHomogeneous_X ℤ 0).mul (isHomogeneous_X ℤ 1))

example :
    let w₂ : Fin 3 → ℕ := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 5
    (rename (Fin.castSucc : Fin 2 → Fin 3)
      (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) ℤ)).IsWeightedHomogeneous w₂ 2 := by
  intro w₂
  let w₁ : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 2
  refine isWeightedHomogeneous_rename_of_weight_eq Fin.castSucc (w₁ := w₁) ?_ ?_
  · intro i
    fin_cases i <;> rfl
  · refine IsWeightedHomogeneous.add ?_ (isWeightedHomogeneous_X ℤ w₁ 1)
    simpa [w₁] using (isWeightedHomogeneous_X ℤ w₁ 0).pow 2

example :
    let f : Fin 2 → Fin 1 := fun _ ↦ 0
    let P : MvPolynomial (Fin 2) ℤ := X 0 - X 1 + 1
    (rename f P).IsHomogeneous 0 ∧ ¬ P.IsHomogeneous 0 := by
  intro f P
  refine ⟨?_, ?_⟩
  · have hren : rename f P = 1 := by
      simp [P, f]
    rw [hren]
    exact isHomogeneous_one (Fin 1) ℤ
  · intro hP
    have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro h
      have h0 := DFunLike.congr_fun h 0
      simp at h0
    have hne0 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by
      intro h
      have h0 := DFunLike.congr_fun h 0
      simp at h0
    have h0 : P.coeff (Finsupp.single 0 1) ≠ 0 := by
      simp [P, coeff_X, coeff_one, hne.symm, hne0.symm]
    have hwt := hP h0
    have h1 : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.single 0 1) = 1 := by
      simp [Finsupp.weight_single]
    omega

example :
    let w₁ : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 2
    let w₂ : Fin 2 → ℕ := fun _ ↦ 1
    let P : MvPolynomial (Fin 2) ℤ := X 0 ^ 2 + X 1
    P.IsWeightedHomogeneous w₁ 2 ∧ ¬ (rename id P).IsWeightedHomogeneous w₂ 2 := by
  intro w₁ w₂ P
  refine ⟨?_, ?_⟩
  · refine IsWeightedHomogeneous.add ?_ (isWeightedHomogeneous_X ℤ w₁ 1)
    simpa [w₁] using (isWeightedHomogeneous_X ℤ w₁ 0).pow 2
  · intro hren
    have hne : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro h
      have h0 := DFunLike.congr_fun h 0
      simp at h0
    have hcoeff : (rename id P).coeff (Finsupp.single 1 1) ≠ 0 := by
      simp [P, rename_id, X_pow_eq_monomial, coeff_monomial, coeff_X, hne]
    have hwt := hren hcoeff
    have h1 : Finsupp.weight w₂ (Finsupp.single 1 1) = 1 := by
      simp [w₂, Finsupp.weight_single]
    omega

end Examples

end PaperLib.MvPolynomial
