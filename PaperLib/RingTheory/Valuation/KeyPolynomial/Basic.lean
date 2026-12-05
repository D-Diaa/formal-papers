/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Valuation.KeyPolynomial.Expansion
public import PaperLib.RingTheory.Valuation.KeyPolynomial.GradedRing
public import PaperLib.RingTheory.Valuation.AlgebraicExtension

/-!
# Key Polynomials, Ordinary Augmentations, and Homogeneous Factorization

This module develops Mac Lane–Vaquié key polynomials on `K[X]` for an additive valuation
`v : AddValuation K[X] (WithTop Γ)`, including graded primeness, exactness of truncations,
ordinary augmentations, the comparison lemma and chain stability, and Nart's theorem on
homogeneous irreducibles and factorization in `PaperLib.AddValuation.GradedRing v`.

## Main definitions

* `PaperLib.AddValuation.IsKeyPolynomial`: Mac Lane–Vaquié key polynomials on `K[X]`.
* `PaperLib.AddValuation.IsMinDegKeyPolynomial`: minimal-degree key polynomials for `v`.
* `PaperLib.AddValuation.ordinaryAugmentation`: ordinary augmentation `[v; v'(Q) = α]` along a key
  polynomial `Q` with `v Q < α`.

## Main results

* `PaperLib.AddValuation.prime_of_isHomogeneous_initialForm_dvd_mul`: graded primeness criterion.
* `PaperLib.AddValuation.IsKeyPolynomial.irreducible`,
  `PaperLib.AddValuation.IsKeyPolynomial.truncation_eq`: irreducibility and exact truncation for
  key polynomials.
* `PaperLib.AddValuation.lt_ordinaryAugmentation_iff`,
  `PaperLib.AddValuation.ofQAdicWeight_isKeyPolynomial_of_lt_top`,
  `PaperLib.AddValuation.isKeyPolynomial_ordinaryAugmentation_of_lt_top`,
  `PaperLib.AddValuation.isMinDegKeyPolynomial_ordinaryAugmentation_of_lt_top`: strict increase
  criterion and persistence of key polynomials under ordinary augmentation.
* `PaperLib.AddValuation.exists_monic_min_natDegree_val_lt`,
  `PaperLib.AddValuation.isKeyPolynomial_of_monic_min_natDegree_val_lt`,
  `PaperLib.AddValuation.ordinaryAugmentation_le_of_monic_min_natDegree_val_lt`,
  `PaperLib.AddValuation.val_eq_of_lt_of_lt_of_val_eq`,
  `PaperLib.AddValuation.strictMono_or_isEventuallyStable`: comparison lemma, chain stability, and
  dichotomy for strictly increasing families of valuations.
* `PaperLib.AddValuation.exists_keyPolynomial_of_isHomogeneous_irreducible`,
  `PaperLib.AddValuation.prime_of_isHomogeneous_irreducible`,
  `PaperLib.AddValuation.exists_factorization_initialForm_keyPolynomial`,
  `PaperLib.AddValuation.exists_factorization_initialForm`: Nart's theorem on homogeneous
  irreducibles and homogeneous factorization.
* `PaperLib.AddValuation.exists_isKeyPolynomial_and_not_isKeyPolynomial_ratPoly`: non-vacuity
  witness on `ℚ[X]`.

## References

* S. Mac Lane, *A construction for absolute values in polynomial rings*, Trans. Amer. Math. Soc.
  (1936), DOI: `10.1090/s0002-9947-1936-1501879-8`.
* M. Vaquié, *Extension d'une valuation*, Trans. Amer. Math. Soc. (2007),
  DOI: `10.1090/s0002-9947-07-04184-0`.
* J. Novacoski and M. Spivakovsky, *Key polynomials and pseudo-convergent sequences*, J. Algebra
  (2017), DOI: `10.1016/j.jalgebra.2017.11.006`.
* J. Novacoski, *Key polynomials and minimal pairs*, J. Algebra (2019),
  DOI: `10.1016/j.jalgebra.2018.12.022`.
* E. Nart, *Key polynomials over valued fields*, Publ. Mat. (2019),
  DOI: `10.5565/publmat6412009`.

## Tags

additive valuation, key polynomial, ordinary augmentation, associated graded ring, factorization
-/

public section

open scoped DirectSum Polynomial
open Polynomial (C X modByMonic_add_div degree_modByMonic_lt natDegree_divByMonic
  natDegree_lt_natDegree degree_eq_natDegree modByMonic_eq_self_iff eq_C_of_natDegree_eq_zero
  eq_one_of_monic_natDegree_zero isUnit_iff_degree_eq_zero)
open PaperLib.Polynomial (weightedMin expansionCoeff expansionDeg sum_range_expansionDeg_succ
  exists_weightedMin_eq degree_expansionCoeff_lt weightedMin_le_of_le_expansionDeg
  expansionCoeff_zero weightedMin_mono weightedMin_congr weightedMin_le_val
  expansionCoeff_expansionDeg_ne_zero)
open AddValuation

namespace PaperLib.AddValuation

/-! ### 1. Graded Primeness and Cancellation Helpers -/

section GradedHelpers
variable {R Γ : Type*} [CommRing R] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private lemma ne_zero_of_val_ne_top {v : AddValuation R (WithTop Γ)} {x : R} (hx : v x ≠ ⊤) :
    x ≠ 0 := fun h ↦ hx (h ▸ v.map_zero)

private lemma nsmul_lt_nsmul_of_lt_withTop {a b : WithTop Γ} (hab : a < b) {n : ℕ} (hn : 0 < n) :
    n • a < n • b := by
  lift a to Γ using hab.ne_top; cases b with
  | top =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [← WithTop.coe_nsmul, succ_nsmul (⊤ : WithTop Γ)]
  | coe b =>
    rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, WithTop.coe_lt_coe]
    exact nsmul_lt_nsmul_right hn.ne' (WithTop.coe_lt_coe.mp hab)

private lemma dvd_initialForm_sub_of_dvd {v : AddValuation R (WithTop Γ)} {φ : GradedRing v}
    {x y : R} (hx : φ ∣ initialForm v x) (hy : φ ∣ initialForm v y)
    (hle : v x = v y → v (x - y) ≤ v x) : φ ∣ initialForm v (x - y) := by
  rw [sub_eq_add_neg]; rcases lt_trichotomy (v x) (v y) with hlt | heq | hgt
  · rw [initialForm_add_eq_left_of_lt v (by rwa [v.map_neg])]; exact hx
  · have hxy := le_antisymm (sub_eq_add_neg x y ▸ hle heq)
      (v.map_le_add le_rfl (by rw [v.map_neg, heq]))
    rw [initialForm_add_eq_add_of_eq v (by rw [v.map_neg, heq]) hxy, initialForm_neg]
    exact dvd_add hx (dvd_neg.mpr hy)
  · rw [initialForm_add_eq_right_of_lt v (by rwa [v.map_neg]), initialForm_neg]
    exact dvd_neg.mpr hy

private lemma sum_initialForm_eq_zero_of_lt (v : AddValuation R (WithTop Γ))
    {ι : Type*} {s : Finset ι} {f : ι → R} {γ : Γ}
    (hmin : ∀ i ∈ s, (γ : WithTop Γ) ≤ v (f i)) (hlt : (γ : WithTop Γ) < v (∑ i ∈ s, f i)) :
    ∑ i ∈ s.filter (fun i ↦ v (f i) = (γ : WithTop Γ)), initialForm v (f i) = 0 := by
  classical
  have hzero : ∑ i : s,
      DirectSum.of (GradedPiece v) γ (gradedPieceMk v (f i.1) (hmin i.1 i.2)) = 0 := by
    rw [← _root_.map_sum, ← gradedPieceMk_sum v hmin,
      (gradedPieceMk_eq_zero_iff v _ _).mpr hlt, _root_.map_zero]
  simp_rw [show ∀ i : s,
      DirectSum.of (GradedPiece v) γ (gradedPieceMk v (f i.1) (hmin i.1 i.2)) =
      if v (f i.1) = (γ : WithTop Γ) then initialForm v (f i.1) else 0 from fun i ↦ by
    split_ifs with hfi
    · exact (initialForm_of_eq_coe v hfi).symm
    · rw [(gradedPieceMk_eq_zero_iff v _ _).mpr (lt_of_le_of_ne (hmin i.1 i.2) (Ne.symm hfi)),
        _root_.map_zero]] at hzero
  rwa [Finset.sum_coe_sort s
    (fun i ↦ if v (f i) = (γ : WithTop Γ) then initialForm v (f i) else 0),
    ← Finset.sum_filter] at hzero

private lemma mul_apply_min' (v : AddValuation R (WithTop Γ))
    [∀ γ (x : GradedPiece v γ), Decidable (x ≠ 0)] {f g : GradedRing v}
    (hf : f.support.Nonempty) (hg : g.support.Nonempty) :
    (f * g) (f.support.min' hf + g.support.min' hg) =
      gradedMul v _ _ (f (f.support.min' hf)) (g (g.support.min' hg)) := by
  let of := DirectSum.of (GradedPiece v)
  set α := f.support.min' hf; set β := g.support.min' hg
  have hα := Finset.min'_mem _ hf; have hβ := Finset.min'_mem _ hg
  have huniq : ∀ i ∈ f.support, ∀ j ∈ g.support, i + j = α + β → i = α ∧ j = β := fun i hi j hj e ↦
    ⟨by_contra fun h ↦ (add_lt_add_of_lt_of_le (lt_of_le_of_ne (Finset.min'_le _ i hi)
        (Ne.symm h)) (Finset.min'_le _ j hj)).ne' e,
     by_contra fun h ↦ (add_lt_add_of_le_of_lt (Finset.min'_le _ i hi)
        (lt_of_le_of_ne (Finset.min'_le _ j hj) (Ne.symm h))).ne' e⟩
  conv_lhs => rw [← DFinsupp.sum_single (f := f), ← DFinsupp.sum_single (f := g)]
  change ((∑ i ∈ f.support, of i (f i)) * (∑ j ∈ g.support, of j (g j))) (α + β) = _
  rw [Finset.sum_mul_sum]; simp_rw [of, of_mul_of v, DirectSum.sum_apply]
  rw [Finset.sum_eq_single α (fun i hi hia ↦ Finset.sum_eq_zero fun j hj ↦
    DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hia (huniq i hi j hj h.symm).1)) (fun h ↦ absurd hα h),
    Finset.sum_eq_single β (fun j hj hjb ↦
      DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hjb (huniq α hα j hj h.symm).2)) (fun h ↦ absurd hβ h)]
  exact DirectSum.of_eq_same (α + β) _

private lemma dvd_of_component_of_dvd_of_isHomogeneous (v : AddValuation R (WithTop Γ))
    {p z : GradedRing v} (hp : IsHomogeneous v p) (hdvd : p ∣ z) (γ : Γ) :
    p ∣ DirectSum.of (GradedPiece v) γ (z γ) := by
  classical
  let of := DirectSum.of (GradedPiece v)
  rcases hp with ⟨θ, c, rfl⟩; rcases hdvd with ⟨q, rfl⟩
  have hcomp : ∀ δ : Γ, (of θ c * q) (θ + δ) = gradedMul v θ δ c (q δ) := fun δ ↦ by
    conv_lhs => rw [← DFinsupp.sum_single (f := q)]
    change (of θ c * ∑ j ∈ q.support, of j (q j)) (θ + δ) = _
    rw [Finset.mul_sum]; simp_rw [of, of_mul_of v, DirectSum.sum_apply]
    by_cases hδ : δ ∈ q.support
    · rw [Finset.sum_eq_single δ (fun j _ hj ↦ DirectSum.of_eq_of_ne _ _ _
        (fun h ↦ hj (add_left_cancel h.symm))) (fun h ↦ absurd hδ h)]
      exact DirectSum.of_eq_same (θ + δ) _
    · rw [show q δ = 0 from by_contra fun h ↦ hδ ((DFinsupp.mem_support_iff (f := q)).mpr h),
        _root_.map_zero]
      exact Finset.sum_eq_zero fun j hj ↦
        DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hδ (add_left_cancel h ▸ hj))
  refine ⟨of (γ - θ) (q (γ - θ)), ?_⟩; rw [of_mul_of v, ← hcomp (γ - θ)]
  exact congrArg (fun d ↦ of d ((of θ c * q) d)) (add_sub_cancel θ γ).symm

/-- **Graded primeness criterion**: a nonzero, non-unit homogeneous element `p : GradedRing v`
is prime once `p ∣ initialForm v (a * b)` implies `p ∣ initialForm v a ∨ p ∣ initialForm v b`
for all `a, b : R`. -/
theorem prime_of_isHomogeneous_initialForm_dvd_mul {v : AddValuation R (WithTop Γ)}
    {p : GradedRing v} (hp : IsHomogeneous v p) (hp0 : p ≠ 0) (hpnu : ¬ IsUnit p)
    (hprime : ∀ a b : R, p ∣ initialForm v (a * b) →
      p ∣ initialForm v a ∨ p ∣ initialForm v b) : Prime p := by
  classical
  refine ⟨hp0, hpnu, fun x y hxy ↦ ?_⟩; by_contra hnot; push Not at hnot
  let of := DirectSum.of (GradedPiece v)
  let split : GradedRing v → GradedRing v := fun z ↦
    ∑ γ ∈ z.support.filter (fun γ ↦ ¬ (p ∣ of γ (z γ))), of γ (z γ)
  have hsplit_dvd : ∀ z : GradedRing v, p ∣ z - split z := fun z ↦ by
    have hsum : (∑ γ ∈ z.support.filter (fun γ ↦ p ∣ of γ (z γ)), of γ (z γ)) + split z = z := by
      conv_rhs => rw [← DFinsupp.sum_single (f := z)]
      exact Finset.sum_filter_add_sum_filter_not z.support _ _
    rw [← eq_sub_of_add_eq hsum]; exact Finset.dvd_sum fun γ hγ ↦ (Finset.mem_filter.mp hγ).2
  have hsplit_apply : ∀ (z : GradedRing v) (γ : Γ), (split z) γ =
      if γ ∈ z.support ∧ ¬ (p ∣ of γ (z γ)) then z γ else 0 := fun z γ ↦ by
    simp only [split, of, DirectSum.sum_apply]
    by_cases hm : γ ∈ z.support.filter (fun δ ↦ ¬ (p ∣ DirectSum.of (GradedPiece v) δ (z δ)))
    · rw [Finset.sum_eq_single γ (fun δ _ hδ ↦ DirectSum.of_eq_of_ne δ γ (z δ) hδ.symm)
        (fun h ↦ absurd hm h), ite_eq_left (Finset.mem_filter.mp hm)]
      exact DirectSum.of_eq_same γ (z γ)
    · rw [ite_eq_right (by simpa [Finset.mem_filter] using hm)]
      exact Finset.sum_eq_zero fun δ hδ ↦ DirectSum.of_eq_of_ne δ γ _ (fun e ↦ hm (e ▸ hδ))
  have hsplit_ne : ∀ {z : GradedRing v}, ¬ (p ∣ z) → (split z).support.Nonempty := fun {z} hz ↦
    Finset.nonempty_iff_ne_empty.mpr (mt DFinsupp.support_eq_empty.mp fun h0 ↦ hz <| by
      simpa [h0] using hsplit_dvd z)
  have hndvd_at : ∀ {z : GradedRing v} {γ : Γ}, γ ∈ (split z).support →
      ¬ (p ∣ of γ ((split z) γ)) := fun {z γ} hmem ↦ by
    have hc : γ ∈ z.support ∧ ¬ (p ∣ of γ (z γ)) := by_contra fun h ↦
      (DFinsupp.mem_support_iff (f := split z)).mp hmem (by rw [hsplit_apply z γ, ite_eq_right h])
    rw [hsplit_apply z γ, ite_eq_left hc]; exact hc.2
  set x' := split x; set y' := split y
  have hx'_ne := hsplit_ne hnot.1; have hy'_ne := hsplit_ne hnot.2
  set α := x'.support.min' hx'_ne; set β := y'.support.min' hy'_ne
  have hdvd_prod : p ∣ of α (x' α) * of β (y' β) := by
    rw [of_mul_of v, ← mul_apply_min' v hx'_ne hy'_ne]
    refine dvd_of_component_of_dvd_of_isHomogeneous v hp ?_ (α + β)
    rw [show x' * y' = x * y - (x - x') * y - x' * (y - y') by ring]
    exact dvd_sub (dvd_sub hxy (dvd_mul_of_dvd_left (hsplit_dvd x) y))
      (dvd_mul_of_dvd_right (hsplit_dvd y) x')
  obtain ⟨a, ha⟩ := exists_initialForm_eq_of_isHomogeneous v (isHomogeneous_of v α (x' α))
  obtain ⟨b, hb⟩ := exists_initialForm_eq_of_isHomogeneous v (isHomogeneous_of v β (y' β))
  rcases hprime a b (by rwa [initialForm_mul, ha, hb]) with h | h
  · exact hndvd_at (Finset.min'_mem _ hx'_ne) (ha ▸ h)
  · exact hndvd_at (Finset.min'_mem _ hy'_ne) (hb ▸ h)
end GradedHelpers

/-! ### 2. Key Polynomials -/

section KeyPolynomial
variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
private lemma val_ne_top_of_isKrull {v : AddValuation K[X] (WithTop Γ)} (hv : v.IsKrull)
    {f : K[X]} (hf : f ≠ 0) : v f ≠ ⊤ := (isKrull_iff_forall_ne_top v).mp hv f hf

private lemma isKrull_of_not_isUnit_hom {v : AddValuation K[X] (WithTop Γ)} {φ : GradedRing v}
    (hhom : IsHomogeneous v φ) (h0 : φ ≠ 0) (hnu : ¬ IsUnit φ) : v.IsKrull := by_contra fun hs ↦
  hnu (isUnit_of_isHomogeneous_of_not_isKrull v ((isKrull_iff _).not.mp hs) hhom h0)

private lemma ne_zero_of_val_lt {v μ : AddValuation K[X] (WithTop Γ)} {f : K[X]}
    (h : v f < μ f) : f ≠ 0 := fun h0 ↦ by rw [h0, v.map_zero, μ.map_zero] at h; exact lt_irrefl _ h

private lemma degree_lt_of_natDegree_lt {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p.natDegree < q.natDegree) : p.degree < q.degree :=
  degree_eq_natDegree hp ▸ degree_eq_natDegree hq ▸ WithBot.coe_lt_coe.mpr h

private lemma weightedMin_le_modByMonic (v : AddValuation K[X] (WithTop Γ)) (q : K[X])
    (γ : WithTop Γ) (f : K[X]) : weightedMin v q γ f ≤ v (f %ₘ q) := by
  simpa [expansionCoeff_zero] using weightedMin_le_of_le_expansionDeg v q γ f (Nat.zero_le _)

private lemma dvd_initialForm_of_val_lt_mod {v : AddValuation K[X] (WithTop Γ)} {Q f : K[X]}
    (hf : v f ≠ ⊤) (hlt : v f < v (f %ₘ Q)) : initialForm v Q ∣ initialForm v f :=
  (dvd_initialForm_iff_of_ne_top v hf).mpr
    ⟨f /ₘ Q, by rwa [← eq_sub_of_add_eq (modByMonic_add_div f Q)]⟩

private lemma monic_C_inv_leadingCoeff_mul {f : K[X]} (hf : f ≠ 0) :
    (C f.leadingCoeff⁻¹ * f).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf)]

private lemma natDegree_C_inv_leadingCoeff_mul {f : K[X]} (hf : f ≠ 0) :
    (C f.leadingCoeff⁻¹ * f).natDegree = f.natDegree := by
  rw [Polynomial.natDegree_mul
      (Polynomial.C_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf))) hf,
    Polynomial.natDegree_C, zero_add]

private lemma initialForm_eq_mul_div_of_val_lt {v : AddValuation K[X] (WithTop Γ)} {Q f : K[X]}
    (hlt : v f < v (f %ₘ Q)) : initialForm v f = initialForm v Q * initialForm v (f /ₘ Q) := by
  have hval : v (Q * (f /ₘ Q)) = v f := by
    rw [eq_sub_of_add_eq' (modByMonic_add_div f Q), v.map_sub_eq_of_lt_left hlt]
  rw [← initialForm_mul]; conv_lhs => rw [← modByMonic_add_div f Q]
  exact initialForm_add_eq_right_of_lt v (hval.symm ▸ hlt)

private lemma natDegree_pos_of_monic_not_isUnit_initialForm {v : AddValuation K[X] (WithTop Γ)}
    {Q : K[X]} (hQm : Q.Monic) (hnu : ¬ IsUnit (initialForm v Q)) : 0 < Q.natDegree :=
  by_contra fun h ↦ hnu <| by
    rw [eq_one_of_monic_natDegree_zero hQm (by omega), initialForm_one]; exact isUnit_one

/-- A monic polynomial `Q : K[X]` of positive degree is a *key polynomial* for `v` if
`initialForm v Q` is prime in `GradedRing v` and `Q` has minimal degree among all `f : K[X]`
with `v f ≠ ⊤` and `initialForm v Q ∣ initialForm v f`. -/
@[expose] def IsKeyPolynomial (v : AddValuation K[X] (WithTop Γ)) (Q : K[X]) : Prop :=
  Q.Monic ∧ 0 < Q.natDegree ∧ Prime (initialForm v Q) ∧
    ∀ f : K[X], v f ≠ ⊤ → initialForm v Q ∣ initialForm v f → Q.natDegree ≤ f.natDegree

theorem isKeyPolynomial_def (v : AddValuation K[X] (WithTop Γ)) (Q : K[X]) :
    IsKeyPolynomial v Q = (Q.Monic ∧ 0 < Q.natDegree ∧ Prime (initialForm v Q) ∧
      ∀ f : K[X], v f ≠ ⊤ → initialForm v Q ∣ initialForm v f → Q.natDegree ≤ f.natDegree) := rfl

@[grind =] theorem isKeyPolynomial_iff (v : AddValuation K[X] (WithTop Γ)) (Q : K[X]) :
    IsKeyPolynomial v Q ↔ Q.Monic ∧ 0 < Q.natDegree ∧ Prime (initialForm v Q) ∧
      ∀ f : K[X], v f ≠ ⊤ → initialForm v Q ∣ initialForm v f → Q.natDegree ≤ f.natDegree := Iff.rfl
section KeyPolyProps
variable {v : AddValuation K[X] (WithTop Γ)} {Q : K[X]}
theorem IsKeyPolynomial.monic (hQ : IsKeyPolynomial v Q) : Q.Monic := hQ.1

theorem IsKeyPolynomial.natDegree_pos (hQ : IsKeyPolynomial v Q) : 0 < Q.natDegree := hQ.2.1

theorem IsKeyPolynomial.ne_zero (hQ : IsKeyPolynomial v Q) : Q ≠ 0 := hQ.monic.ne_zero

theorem IsKeyPolynomial.prime_initialForm (hQ : IsKeyPolynomial v Q) :
    Prime (initialForm v Q) := hQ.2.2.1

theorem IsKeyPolynomial.irreducible_initialForm (hQ : IsKeyPolynomial v Q) :
    Irreducible (initialForm v Q) := hQ.prime_initialForm.irreducible

theorem IsKeyPolynomial.not_isUnit_initialForm (hQ : IsKeyPolynomial v Q) :
    ¬ IsUnit (initialForm v Q) := hQ.prime_initialForm.not_isUnit

theorem IsKeyPolynomial.val_ne_top (hQ : IsKeyPolynomial v Q) : v Q ≠ ⊤ :=
  (initialForm_ne_zero_iff v Q).mp hQ.prime_initialForm.ne_zero

theorem IsKeyPolynomial.natDegree_le_of_dvd (hQ : IsKeyPolynomial v Q) {f : K[X]}
    (hf : v f ≠ ⊤) (hdvd : initialForm v Q ∣ initialForm v f) : Q.natDegree ≤ f.natDegree :=
  hQ.2.2.2 f hf hdvd

/-- Any valuation admitting a key polynomial is Krull (`v.supp = ⊥`). -/
theorem isKrull_of_isKeyPolynomial (hQ : IsKeyPolynomial v Q) : v.IsKrull :=
  isKrull_of_not_isUnit_hom (isHomogeneous_initialForm v Q) hQ.prime_initialForm.ne_zero
    hQ.not_isUnit_initialForm

/-- Over a Krull valuation `v`, the finiteness guard `v f ≠ ⊤` simplifies to `f ≠ 0`. -/
theorem isKeyPolynomial_iff_of_isKrull (hv : v.IsKrull) (Q : K[X]) :
    IsKeyPolynomial v Q ↔ Q.Monic ∧ 0 < Q.natDegree ∧ Prime (initialForm v Q) ∧
      ∀ f : K[X], f ≠ 0 → initialForm v Q ∣ initialForm v f → Q.natDegree ≤ f.natDegree := by
  have hne : ∀ f : K[X], v f ≠ ⊤ ↔ f ≠ 0 := fun f ↦
    ⟨ne_zero_of_val_ne_top, val_ne_top_of_isKrull hv⟩
  rw [isKeyPolynomial_iff]; simp_rw [hne]

theorem IsKeyPolynomial.val_ne_top_of_ne_zero (hQ : IsKeyPolynomial v Q) {f : K[X]} (hf : f ≠ 0) :
    v f ≠ ⊤ := val_ne_top_of_isKrull (isKrull_of_isKeyPolynomial hQ) hf

/-- No polynomial of degree `< Q.degree` with finite valuation is `v`-divisible by `Q`. -/
theorem IsKeyPolynomial.not_initialForm_dvd_of_degree_lt (hQ : IsKeyPolynomial v Q) {f : K[X]}
    (hf : v f ≠ ⊤) (hdeg : f.degree < Q.degree) : ¬ initialForm v Q ∣ initialForm v f :=
  fun hdvd ↦ (natDegree_lt_natDegree (ne_zero_of_val_ne_top hf) hdeg).not_ge
    (hQ.natDegree_le_of_dvd hf hdvd)

/-- Every key polynomial is irreducible in `K[X]`. -/
theorem IsKeyPolynomial.irreducible (hQ : IsKeyPolynomial v Q) : Irreducible Q := by
  refine ⟨fun hu ↦ hQ.natDegree_pos.ne' (WithBot.coe_injective (by
    rwa [isUnit_iff_degree_eq_zero, degree_eq_natDegree hQ.ne_zero] at hu)), fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hQ.ne_zero (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hQ.ne_zero (by rw [hab, h, mul_zero])
  have hnd : Q.natDegree = a.natDegree + b.natDegree := hab ▸ Polynomial.natDegree_mul ha0 hb0
  rcases hQ.prime_initialForm.dvd_or_dvd
      (by rw [← initialForm_mul, ← hab] : initialForm v Q ∣ _) with hd | hd
  · right; have := hQ.natDegree_le_of_dvd (hQ.val_ne_top_of_ne_zero ha0) hd
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hb0, show b.natDegree = 0 by omega]; rfl
  · left; have := hQ.natDegree_le_of_dvd (hQ.val_ne_top_of_ne_zero hb0) hd
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree ha0, show a.natDegree = 0 by omega]; rfl

private lemma val_lt_modByMonic_of_dvd_aux (hQ : Q.Monic) {φ : GradedRing v}
    (hφQ : φ ∣ initialForm v Q)
    (hmin : ∀ g : K[X], v g ≠ ⊤ → g.degree < Q.degree → ¬ (φ ∣ initialForm v g))
    {f : K[X]} (hf : v f ≠ ⊤) (hφf : φ ∣ initialForm v f) : v f < v (f %ₘ Q) := by
  by_contra hnot; have hle := le_of_not_gt hnot
  have hdec : f %ₘ Q = f - Q * (f /ₘ Q) := eq_sub_of_add_eq (modByMonic_add_div f Q)
  refine hmin (f %ₘ Q) (fun htop ↦ hf (top_unique (htop ▸ hle))) (degree_modByMonic_lt f hQ) ?_
  rw [hdec]; exact dvd_initialForm_sub_of_dvd hφf
    (by rw [initialForm_mul]; exact dvd_mul_of_dvd_left hφQ _) (fun _ ↦ hdec ▸ hle)

/-- If `Q ∈ KP(v)` and `initialForm v Q ∣ initialForm v f` (`v f ≠ ⊤`), then
`v f < v (f %ₘ Q)`. -/
theorem IsKeyPolynomial.val_lt_modByMonic_of_dvd (hQ : IsKeyPolynomial v Q) {f : K[X]}
    (hf : v f ≠ ⊤) (hdvd : initialForm v Q ∣ initialForm v f) : v f < v (f %ₘ Q) :=
  val_lt_modByMonic_of_dvd_aux hQ.monic dvd_rfl
    (fun _ hg hdeg ↦ hQ.not_initialForm_dvd_of_degree_lt hg hdeg) hf hdvd

/-- Euclidean factorization: if `Q ∈ KP(v)` and `initialForm v Q ∣ initialForm v f` (`v f ≠ ⊤`),
then `initialForm v f = initialForm v Q * initialForm v (f /ₘ Q)`. -/
theorem IsKeyPolynomial.initialForm_eq_mul_divByMonic_of_dvd (hQ : IsKeyPolynomial v Q) {f : K[X]}
    (hf : v f ≠ ⊤) (hdvd : initialForm v Q ∣ initialForm v f) :
    initialForm v f = initialForm v Q * initialForm v (f /ₘ Q) :=
  initialForm_eq_mul_div_of_val_lt (hQ.val_lt_modByMonic_of_dvd hf hdvd)

/-- **Exact truncation property of key polynomials**: for `Q ∈ KP(v)` and any `f : K[X]`,
`truncation v Q f = v f`. -/
theorem IsKeyPolynomial.truncation_eq (hQ : IsKeyPolynomial v Q) (f : K[X]) :
    truncation v Q f = v f := by
  classical
  refine le_antisymm (truncation_le v hQ.monic hQ.natDegree_pos f) (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
  let t : ℕ → K[X] := fun i ↦ expansionCoeff Q f i * Q ^ i
  set S := (Finset.range (expansionDeg Q f + 1)).filter (fun i ↦ v (t i) = (m : WithTop Γ))
  have hsum0 := sum_initialForm_eq_zero_of_lt v (f := t) (fun i hi ↦ by
      dsimp only [t]; rw [hm, v.map_mul, v.map_pow]
      exact weightedMin_le_of_le_expansionDeg v Q (v Q) f
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    (by dsimp only [t]; rwa [sum_range_expansionDeg_succ hQ.monic hQ.natDegree_pos f, hm])
  have hS_ne : S.Nonempty := by
    obtain ⟨j, hj_le, hj_eq⟩ := exists_weightedMin_eq v Q (v Q) f
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le),
      by dsimp only [t]; rw [hm, truncation_def, hj_eq, v.map_mul, v.map_pow]⟩⟩
  set k := S.min' hS_ne; have hk_mem := Finset.min'_mem _ hS_ne
  rw [← Finset.add_sum_erase S _ hk_mem] at hsum0
  have hdvd : initialForm v Q ^ (k + 1) ∣ initialForm v (t k) := by
    rw [eq_neg_of_add_eq_zero_left hsum0]; refine dvd_neg.mpr (Finset.dvd_sum fun i hi ↦ ?_)
    dsimp only [t]; rw [initialForm_mul, initialForm_pow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (lt_of_le_of_ne
      (Finset.min'_le _ i (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi).symm)) _
  dsimp only [t] at hdvd; rw [pow_succ', initialForm_mul, initialForm_pow] at hdvd
  rcases hdvd with ⟨c, hc⟩
  exact hQ.not_initialForm_dvd_of_degree_lt (fun htop ↦ WithTop.coe_ne_top <|
      (Finset.mem_filter.mp hk_mem).2.symm.trans (by dsimp only [t]; rw [v.map_mul, htop]; simp))
    (degree_expansionCoeff_lt hQ.monic hQ.natDegree_pos f k)
    ⟨c, mul_right_cancel₀ (pow_ne_zero k hQ.prime_initialForm.ne_zero) (by rw [hc]; ring)⟩

/-- For `Q ∈ KP(v)` and `a, b` of degree `< Q.degree`, `v (a * b %ₘ Q) = v a + v b`. -/
theorem IsKeyPolynomial.val_modByMonic_eq (hQ : IsKeyPolynomial v Q) {a b : K[X]}
    (ha : a.degree < Q.degree) (hb : b.degree < Q.degree) : v (a * b %ₘ Q) = v a + v b := by
  by_cases ha0 : a = 0; · subst ha0; simp [Polynomial.zero_modByMonic]
  by_cases hb0 : b = 0; · subst hb0; simp [Polynomial.zero_modByMonic]
  rw [← v.map_mul]; refine le_antisymm (le_of_not_gt fun hlt ↦ ?_)
    (by rw [← hQ.truncation_eq (a * b), truncation_def]; exact weightedMin_le_modByMonic _ _ _ _)
  have hdvd := dvd_initialForm_of_val_lt_mod (hQ.val_ne_top_of_ne_zero (mul_ne_zero ha0 hb0)) hlt
  rw [initialForm_mul] at hdvd; rcases hQ.prime_initialForm.dvd_or_dvd hdvd with hda | hdb
  · exact hQ.not_initialForm_dvd_of_degree_lt (hQ.val_ne_top_of_ne_zero ha0) ha hda
  · exact hQ.not_initialForm_dvd_of_degree_lt (hQ.val_ne_top_of_ne_zero hb0) hb hdb

/-- For `Q ∈ KP(v)` and `a, b` of degree `< Q.degree`, `v a + v b ≤ v (a * b /ₘ Q) + v Q`. -/
theorem IsKeyPolynomial.val_divByMonic_ge (hQ : IsKeyPolynomial v Q) {a b : K[X]}
    (ha : a.degree < Q.degree) (hb : b.degree < Q.degree) :
    v a + v b ≤ v (a * b /ₘ Q) + v Q := by
  conv_rhs => rw [← v.map_mul, mul_comm, eq_sub_of_add_eq' (modByMonic_add_div (a * b) Q)]
  exact (by rw [v.map_mul, hQ.val_modByMonic_eq ha hb, min_self] :
    v a + v b = min (v (a * b)) (v (a * b %ₘ Q))).trans_le (v.map_sub _ _)
end KeyPolyProps

/-- A key polynomial `Q` for `v` is of *minimal degree* if no key polynomial of `v` has smaller
`natDegree`. -/
@[expose] def IsMinDegKeyPolynomial (v : AddValuation K[X] (WithTop Γ)) (Q : K[X]) : Prop :=
  IsKeyPolynomial v Q ∧ ∀ Q' : K[X], IsKeyPolynomial v Q' → Q.natDegree ≤ Q'.natDegree

theorem isMinDegKeyPolynomial_def (v : AddValuation K[X] (WithTop Γ)) (Q : K[X]) :
    IsMinDegKeyPolynomial v Q =
      (IsKeyPolynomial v Q ∧ ∀ Q' : K[X], IsKeyPolynomial v Q' → Q.natDegree ≤ Q'.natDegree) := rfl

@[grind =] theorem isMinDegKeyPolynomial_iff (v : AddValuation K[X] (WithTop Γ)) (Q : K[X]) :
    IsMinDegKeyPolynomial v Q ↔
      IsKeyPolynomial v Q ∧ ∀ Q' : K[X], IsKeyPolynomial v Q' → Q.natDegree ≤ Q'.natDegree :=
  Iff.rfl
end KeyPolynomial
/-! ### 3. Ordinary Augmentation -/
section OrdinaryAugmentation
variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
/-- If `Q ∈ KP(v)` and `v Q < α` in `WithTop Γ`, `(Q, α)` defines a $Q$-adic weight valuation. -/
theorem isQAdicWeight_of_isKeyPolynomial {v : AddValuation K[X] (WithTop Γ)} {Q : K[X]}
    (hQ : IsKeyPolynomial v Q) {α : WithTop Γ} (hα : v Q < α) : IsQAdicWeight v Q α :=
  isQAdicWeight_of_mod_div hQ.monic hQ.natDegree_pos (fun _ _ ha hb ↦ hQ.val_modByMonic_eq ha hb)
    (fun _ _ ha hb ↦ (hQ.val_divByMonic_ge ha hb).trans (add_le_add_right hα.le _))
section OrdinaryAugAPI
variable (v : AddValuation K[X] (WithTop Γ)) (Q : K[X]) (α : WithTop Γ)
  (hQ : IsKeyPolynomial v Q) (hα : v Q < α)
/-- The **ordinary augmentation** `[v; v'(Q) = α]` of `v` along `Q ∈ KP(v)` with `v Q < α`. -/
@[expose] noncomputable def ordinaryAugmentation : AddValuation K[X] (WithTop Γ) :=
  ofQAdicWeight v Q α (isQAdicWeight_of_isKeyPolynomial hQ hα)

theorem ordinaryAugmentation_apply (f : K[X]) :
    ordinaryAugmentation v Q α hQ hα f = weightedMin v Q α f := rfl

theorem ordinaryAugmentation_of_degree_lt {f : K[X]} (hf : f.degree < Q.degree) :
    ordinaryAugmentation v Q α hQ hα f = v f :=
  ofQAdicWeight_of_degree_lt v Q α (isQAdicWeight_of_isKeyPolynomial hQ hα) hf

@[simp] theorem ordinaryAugmentation_C (c : K) :
    ordinaryAugmentation v Q α hQ hα (C c) = v (C c) :=
  ofQAdicWeight_C v Q α (isQAdicWeight_of_isKeyPolynomial hQ hα) c

@[simp] theorem ordinaryAugmentation_self : ordinaryAugmentation v Q α hQ hα Q = α :=
  ofQAdicWeight_self v Q α (isQAdicWeight_of_isKeyPolynomial hQ hα)

theorem ordinaryAugmentation_comap_C :
    (ordinaryAugmentation v Q α hQ hα).comap C = v.comap C :=
  ext fun c ↦ ordinaryAugmentation_C v Q α hQ hα c

/-- Every ordinary augmentation dominates `v` pointwise. -/
theorem le_ordinaryAugmentation : v ≤ ordinaryAugmentation v Q α hQ hα := fun f ↦ by
  rw [ordinaryAugmentation_apply, ← hQ.truncation_eq f, truncation_def]
  exact weightedMin_mono v Q hα.le f

/-- Every ordinary augmentation strictly dominates `v`. -/
theorem lt_ordinaryAugmentation : v < ordinaryAugmentation v Q α hQ hα :=
  lt_def.mpr ⟨le_ordinaryAugmentation v Q α hQ hα, Q, by rw [ordinaryAugmentation_self]; exact hα⟩

/-- Exact characterization: `v f < (ordinaryAugmentation v Q α hQ hα) f` iff
`v f ≠ ⊤ ∧ initialForm v Q ∣ initialForm v f`. -/
theorem lt_ordinaryAugmentation_iff (f : K[X]) :
    v f < ordinaryAugmentation v Q α hQ hα f ↔ v f ≠ ⊤ ∧ initialForm v Q ∣ initialForm v f := by
  refine ⟨fun hlt ↦ ⟨hlt.ne_top, dvd_initialForm_of_val_lt_mod hlt.ne_top
      (hlt.trans_le (weightedMin_le_modByMonic v Q α f))⟩, fun ⟨hf, hdvd⟩ ↦ ?_⟩
  obtain ⟨i, hi_le, hi_eq⟩ := exists_weightedMin_eq v Q α f
  rw [ordinaryAugmentation_apply, hi_eq]; cases i with
  | zero => simpa [expansionCoeff_zero] using hQ.val_lt_modByMonic_of_dvd hf hdvd
  | succ j =>
    have htr : v f ≤ v (expansionCoeff Q f (j + 1)) + (j + 1) • v Q := by
      rw [← hQ.truncation_eq f, truncation_def]
      exact weightedMin_le_of_le_expansionDeg v Q (v Q) f hi_le
    by_cases hci : v (expansionCoeff Q f (j + 1)) = ⊤
    · rw [hci, WithTop.top_add]; exact lt_top_iff_ne_top.mpr hf
    · exact htr.trans_lt (WithTop.add_lt_add_left hci
        (nsmul_lt_nsmul_of_lt_withTop hα (Nat.succ_pos j)))

/-- Variant of `lt_ordinaryAugmentation_iff` stated with `f ≠ 0`. -/
theorem lt_ordinaryAugmentation_iff_of_ne_zero (f : K[X]) :
    v f < ordinaryAugmentation v Q α hQ hα f ↔ f ≠ 0 ∧ initialForm v Q ∣ initialForm v f := by
  rw [lt_ordinaryAugmentation_iff]
  exact and_congr_left' ⟨ne_zero_of_val_ne_top, hQ.val_ne_top_of_ne_zero⟩
end OrdinaryAugAPI

/-- When `α = ⊤`, the support ideal of `ordinaryAugmentation v Q α hQ hα` is `Ideal.span {Q}`. -/
theorem ordinaryAugmentation_supp_of_eq_top (v : AddValuation K[X] (WithTop Γ)) (Q : K[X])
    {α : WithTop Γ} (hQ : IsKeyPolynomial v Q) (hα : v Q < α) (htop : α = ⊤) :
    (ordinaryAugmentation v Q α hQ hα).supp = Ideal.span {Q} :=
  ofQAdicWeight_supp_of_eq_top v Q (isQAdicWeight_of_isKeyPolynomial hQ hα) htop
    fun _ _ hp ↦ Classical.byContradiction fun hp0 ↦ hQ.val_ne_top_of_ne_zero hp0 hp

/-- If `γ < ⊤` and `v` is finite on nonzero polynomials of degree `< q.degree`, then
`ofQAdicWeight v q γ h` is Krull. -/
theorem isKrull_ofQAdicWeight {v : AddValuation K[X] (WithTop Γ)} {q : K[X]} {γ : WithTop Γ}
    (h : IsQAdicWeight v q γ) (hγ : γ < ⊤)
    (hfin : ∀ g : K[X], g ≠ 0 → g.degree < q.degree → v g ≠ ⊤) :
    (ofQAdicWeight v q γ h).IsKrull := by
  rw [isKrull_iff_forall_ne_top]; intro f hf; set r := expansionDeg q f
  have hcr := hfin _ (expansionCoeff_expansionDeg_ne_zero h.1 h.2.1 hf)
    (degree_expansionCoeff_lt h.1 h.2.1 f r)
  lift γ to Γ using hγ.ne_top
  exact ne_top_of_le_ne_top
    (WithTop.add_ne_top.mpr ⟨hcr, by rw [← WithTop.coe_nsmul]; exact WithTop.coe_ne_top⟩)
    (weightedMin_le_of_le_expansionDeg v q γ f le_rfl)

/-- Divisibility by `initialForm μ q` for `μ = ofQAdicWeight v q γ h`:
for `μ f ≠ ⊤`, `initialForm μ q ∣ initialForm μ f` iff `μ f < v (f %ₘ q)`. -/
theorem dvd_initialForm_ofQAdicWeight_iff {v : AddValuation K[X] (WithTop Γ)} {q : K[X]}
    {γ : WithTop Γ} (h : IsQAdicWeight v q γ) {f : K[X]} (hf : ofQAdicWeight v q γ h f ≠ ⊤) :
    initialForm (ofQAdicWeight v q γ h) q ∣ initialForm (ofQAdicWeight v q γ h) f ↔
      ofQAdicWeight v q γ h f < v (f %ₘ q) := by
  set μ := ofQAdicWeight v q γ h; rw [dvd_initialForm_iff_of_ne_top μ hf]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hlt ↦ ⟨f /ₘ q, ?_⟩⟩
  · have hmod : (f - q * g) %ₘ q = f %ₘ q := by
      rw [Polynomial.sub_modByMonic, mul_comm q g, Polynomial.mul_self_modByMonic h.1, sub_zero]
    exact hg.trans_le (hmod ▸ weightedMin_le_modByMonic v q γ (f - q * g))
  · rw [← eq_sub_of_add_eq (modByMonic_add_div f q)]
    rwa [ofQAdicWeight_of_degree_lt v q γ h (degree_modByMonic_lt f h.1)]

/-- General key-polynomial theorem for `ofQAdicWeight`: when `γ < ⊤`, `v` is finite below
`q.degree`, and `v (a * b %ₘ q) = v a + v b` for `deg a, deg b < deg q`, `q` is a key polynomial
for `ofQAdicWeight v q γ h`. -/
theorem ofQAdicWeight_isKeyPolynomial_of_lt_top {v : AddValuation K[X] (WithTop Γ)} {q : K[X]}
    {γ : WithTop Γ} (h : IsQAdicWeight v q γ) (hγ : γ < ⊤)
    (hfin : ∀ g : K[X], g ≠ 0 → g.degree < q.degree → v g ≠ ⊤)
    (hmod : ∀ a b : K[X], a.degree < q.degree → b.degree < q.degree →
      v (a * b %ₘ q) = v a + v b) : IsKeyPolynomial (ofQAdicWeight v q γ h) q := by
  set μ := ofQAdicWeight v q γ h; have hkrull := isKrull_ofQAdicWeight h hγ hfin
  have hpnu : ¬ IsUnit (initialForm μ q) := fun hu ↦ by
    have hlt := (dvd_initialForm_ofQAdicWeight_iff h (by rw [μ.map_one]; exact WithTop.coe_ne_top))
      |>.mp (by rw [initialForm_one]; exact hu.dvd)
    have h1deg : (1 : K[X]).degree < q.degree := by
      rw [Polynomial.degree_one, degree_eq_natDegree h.1.ne_zero]; exact_mod_cast h.2.1
    rw [(modByMonic_eq_self_iff h.1).mpr h1deg, μ.map_one, v.map_one] at hlt; exact lt_irrefl _ hlt
  have heq_mod : ∀ {g : K[X]}, ¬ initialForm μ q ∣ initialForm μ g → μ g = v (g %ₘ q) ∧ g ≠ 0 :=
    fun {g} hnd ↦
      have hg0 : g ≠ 0 := fun h0 ↦ hnd (by rw [h0, initialForm_zero]; exact dvd_zero _)
      ⟨le_antisymm (weightedMin_le_modByMonic v q γ g) (le_of_not_gt
        (mt (dvd_initialForm_ofQAdicWeight_iff h (val_ne_top_of_isKrull hkrull hg0)).mpr hnd)), hg0⟩
  refine ⟨h.1, h.2.1, prime_of_isHomogeneous_initialForm_dvd_mul (isHomogeneous_initialForm μ q)
      ((initialForm_ne_zero_iff μ q).mpr (by rw [ofQAdicWeight_self]; exact hγ.ne_top)) hpnu
      fun a b hdvd ↦ by_contra fun hnot ↦ ?_, fun f hf hdvd ↦ by_contra fun hnot ↦ ?_⟩
  · push Not at hnot; obtain ⟨ha_eq, ha0⟩ := heq_mod hnot.1; obtain ⟨hb_eq, hb0⟩ := heq_mod hnot.2
    have hmod_ab : v (a * b %ₘ q) = μ (a * b) := by
      rw [Polynomial.mul_modByMonic, hmod _ _ (degree_modByMonic_lt a h.1)
        (degree_modByMonic_lt b h.1), ← ha_eq, ← hb_eq, μ.map_mul]
    exact lt_irrefl _ (hmod_ab ▸ (dvd_initialForm_ofQAdicWeight_iff h
      (val_ne_top_of_isKrull hkrull (mul_ne_zero ha0 hb0))).mp hdvd)
  · have hfdeg := degree_lt_of_natDegree_lt (ne_zero_of_val_ne_top hf) h.1.ne_zero
      (lt_of_not_ge hnot)
    have hlt := (dvd_initialForm_ofQAdicWeight_iff h hf).mp hdvd
    rw [ofQAdicWeight_of_degree_lt v q γ h hfdeg, (modByMonic_eq_self_iff h.1).mpr hfdeg] at hlt
    exact lt_irrefl _ hlt

/-- If `α < ⊤`, then `ordinaryAugmentation v Q α hQ hα` is Krull. -/
theorem isKrull_ordinaryAugmentation_of_lt_top {v : AddValuation K[X] (WithTop Γ)} {Q : K[X]}
    {α : WithTop Γ} (hQ : IsKeyPolynomial v Q) (hα : v Q < α) (hα_top : α < ⊤) :
    (ordinaryAugmentation v Q α hQ hα).IsKrull :=
  isKrull_ofQAdicWeight (isQAdicWeight_of_isKeyPolynomial hQ hα) hα_top
    fun _ hg _ ↦ hQ.val_ne_top_of_ne_zero hg

/-- If `α < ⊤`, then `Q` remains a key polynomial for `ordinaryAugmentation v Q α hQ hα`. -/
theorem isKeyPolynomial_ordinaryAugmentation_of_lt_top {v : AddValuation K[X] (WithTop Γ)}
    {Q : K[X]} {α : WithTop Γ} (hQ : IsKeyPolynomial v Q) (hα : v Q < α) (hα_top : α < ⊤) :
    IsKeyPolynomial (ordinaryAugmentation v Q α hQ hα) Q :=
  ofQAdicWeight_isKeyPolynomial_of_lt_top (isQAdicWeight_of_isKeyPolynomial hQ hα) hα_top
    (fun _ hg _ ↦ hQ.val_ne_top_of_ne_zero hg) (fun _ _ ha hb ↦ hQ.val_modByMonic_eq ha hb)

/-- Degree lower bound: if `v` and `μ` agree below `Q.degree` and `v Q < μ Q`, every key polynomial
`P` of `μ` satisfies `Q.natDegree ≤ P.natDegree`. -/
theorem natDegree_le_of_isKeyPolynomial_of_agree_lt {v μ : AddValuation K[X] (WithTop Γ)}
    {Q P : K[X]} (hagree : ∀ g : K[X], g.degree < Q.degree → v g = μ g)
    (hlt : v Q < μ Q) (hP : IsKeyPolynomial μ P) : Q.natDegree ≤ P.natDegree := by_contra fun hnot ↦
  have hPQ := degree_lt_of_natDegree_lt hP.ne_zero (ne_zero_of_val_lt hlt) (lt_of_not_ge hnot)
  hlt.not_ge (by
    rw [← hP.truncation_eq Q, truncation_congr hP.monic hP.natDegree_pos
      (fun p hp ↦ (hagree p (hp.trans hPQ)).symm) (hagree P hPQ).symm Q]
    exact truncation_le v hP.monic hP.natDegree_pos Q)

/-- If `α < ⊤`, then `Q` is a minimal-degree key polynomial for `ordinaryAugmentation`. -/
theorem isMinDegKeyPolynomial_ordinaryAugmentation_of_lt_top {v : AddValuation K[X] (WithTop Γ)}
    {Q : K[X]} {α : WithTop Γ} (hQ : IsKeyPolynomial v Q) (hα : v Q < α) (hα_top : α < ⊤) :
    IsMinDegKeyPolynomial (ordinaryAugmentation v Q α hQ hα) Q :=
  ⟨isKeyPolynomial_ordinaryAugmentation_of_lt_top hQ hα hα_top, fun _ hP ↦
    natDegree_le_of_isKeyPolynomial_of_agree_lt
      (fun _ hg ↦ (ordinaryAugmentation_of_degree_lt v Q α hQ hα hg).symm)
      (by rwa [ordinaryAugmentation_self]) hP⟩

private lemma degree_le_zero_of_lt_one_poly {p : K[X]} (hp : p.degree < 1) : p.degree ≤ 0 := by
  cases h : p.degree with
  | bot => exact bot_le
  | coe n => rw [h] at hp; obtain rfl : n = 0 := Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hp); rfl

/-- For `γ < ⊤`, `X - C b` is a key polynomial for `linearExtension v₀ b γ`. -/
theorem isKeyPolynomial_linearExtension_of_lt_top (v₀ : AddValuation K (WithTop Γ))
    (b : K) {γ : WithTop Γ} (hγ : γ < ⊤) :
    IsKeyPolynomial (linearExtension v₀ b γ) (X - C b) := by
  refine ofQAdicWeight_isKeyPolynomial_of_lt_top _ hγ (fun g hg hdeg ↦ ?_) (fun a c ha hc ↦ ?_)
  · rw [Polynomial.degree_X_sub_C] at hdeg
    have hgc := Polynomial.eq_C_of_degree_le_zero (degree_le_zero_of_lt_one_poly hdeg)
    rw [hgc, comap_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    exact v₀.ne_top_iff.mpr fun h0 ↦ hg (by rw [hgc, h0, Polynomial.C_0])
  · rw [(modByMonic_eq_self_iff (Polynomial.monic_X_sub_C b)).mpr (by
      rw [Polynomial.degree_X_sub_C] at ha hc ⊢
      exact (Polynomial.degree_mul_le _ _).trans_lt ((add_le_add (degree_le_zero_of_lt_one_poly ha)
        (degree_le_zero_of_lt_one_poly hc)).trans_lt (by simp))), _root_.AddValuation.map_mul]

/-- For `γ < ⊤`, `X - C b` is a minimal-degree key polynomial for `linearExtension v₀ b γ`. -/
theorem isMinDegKeyPolynomial_linearExtension_of_lt_top (v₀ : AddValuation K (WithTop Γ))
    (b : K) {γ : WithTop Γ} (hγ : γ < ⊤) :
    IsMinDegKeyPolynomial (linearExtension v₀ b γ) (X - C b) :=
  ⟨isKeyPolynomial_linearExtension_of_lt_top v₀ b hγ, fun _ hQ' ↦
    Polynomial.natDegree_X_sub_C (R := K) b ▸ hQ'.natDegree_pos⟩
end OrdinaryAugmentation

/-! ### 4. Comparison Lemma, Stability, and Dichotomy -/

section ComparisonAndStability
variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {ν μ : AddValuation K[X] (WithTop Γ)}

/-- If `ν ≤ μ` on `K[X]`, their restrictions to constants `K` coincide automatically. -/
theorem comap_C_eq_of_le (h : ν ≤ μ) : ν.comap C = μ.comap C := eq_of_le_of_field (comap_mono C h)

/-- If `ν < μ` on `K[X]`, then `ν` is Krull (`ν.supp = ⊥`). -/
theorem isKrull_of_lt (h : ν < μ) : ν.IsKrull := by_contra fun hkrull ↦
  h.ne (eq_of_le_of_not_isKrull hkrull h.le)

/-- Whenever `ν < μ` on `K[X]`, there exists a monic polynomial `Q` of positive minimal degree
satisfying `ν Q < μ Q` (so `ν` and `μ` agree on all polynomials of degree `< Q.degree`). -/
theorem exists_monic_min_natDegree_val_lt (h : ν < μ) :
    ∃ Q : K[X], Q.Monic ∧ 0 < Q.natDegree ∧ ν Q < μ Q ∧
      ∀ g : K[X], g.degree < Q.degree → ν g = μ g := by
  classical
  obtain ⟨h_le, f₀, hf₀⟩ := lt_def.mp h
  have hex : ∃ n : ℕ, ∃ f : K[X], f.natDegree = n ∧ ν f < μ f := ⟨f₀.natDegree, f₀, rfl, hf₀⟩
  obtain ⟨f, hfd, hflt⟩ := Nat.find_spec hex; have hf0 := ne_zero_of_val_lt hflt
  have hC : ∀ c : K, ν (C c) = μ (C c) := fun c ↦ DFunLike.congr_fun (comap_C_eq_of_le h_le) c
  have hd_pos : 0 < Nat.find hex := by_contra fun hd0 ↦ by
    rw [eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0), hC] at hflt; exact lt_irrefl _ hflt
  let Q : K[X] := C f.leadingCoeff⁻¹ * f
  have hQnd : Q.natDegree = Nat.find hex := (natDegree_C_inv_leadingCoeff_mul hf0).trans hfd
  refine ⟨Q, monic_C_inv_leadingCoeff_mul hf0, hQnd.symm ▸ hd_pos, by
    dsimp only [Q]; rw [ν.map_mul, μ.map_mul, hC]
    exact WithTop.add_lt_add_left (hC _ ▸ val_ne_top_of_isKrull (isKrull_of_lt h)
      (Polynomial.C_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf0)))) hflt,
    fun g hg ↦ ?_⟩
  by_cases hg0 : g = 0; · subst hg0; rw [ν.map_zero, μ.map_zero]
  exact le_antisymm (h_le g) (le_of_not_gt fun hglt ↦ Nat.find_min hex
    (hQnd ▸ natDegree_lt_natDegree hg0 hg) ⟨g, rfl, hglt⟩)

private lemma lt_of_initialForm_dvd_of_le (hle : ν ≤ μ) {Q : K[X]} (hQlt : ν Q < μ Q) {f : K[X]}
    (hf : ν f ≠ ⊤) (hdvd : initialForm ν Q ∣ initialForm ν f) : ν f < μ f := by
  obtain ⟨g, hg⟩ := (dvd_initialForm_iff_of_ne_top ν hf).mp hdvd
  have hQg_val : ν (Q * g) = ν f := by
    rw [show Q * g = f - (f - Q * g) by ring, ν.map_sub_eq_of_lt_left hg]
  have hgv_ne : ν g ≠ ⊤ := fun htop ↦ hf (hQg_val.symm.trans (by rw [ν.map_mul, htop]; simp))
  conv_rhs => rw [show f = (f - Q * g) + Q * g by ring]
  exact μ.map_lt_add (hg.trans_le (hle _)) (by
    rw [← hQg_val, ν.map_mul, μ.map_mul]; exact WithTop.add_lt_add_of_lt_of_le hgv_ne hQlt (hle g))

/-- Divisibility equivalence for a minimal-degree monic polynomial `Q` witnessing `ν < μ`:
for every `f : K[X]`, `ν f < μ f ↔ f ≠ 0 ∧ initialForm ν Q ∣ initialForm ν f`. -/
theorem lt_iff_initialForm_dvd_of_monic_min_natDegree (hle : ν ≤ μ) {Q : K[X]} (hQm : Q.Monic)
    (hQlt : ν Q < μ Q) (hmin : ∀ g : K[X], g.degree < Q.degree → ν g = μ g) (f : K[X]) :
    ν f < μ f ↔ f ≠ 0 ∧ initialForm ν Q ∣ initialForm ν f := by
  have hkrull := isKrull_of_lt (lt_def.mpr ⟨hle, Q, hQlt⟩)
  refine ⟨fun hf ↦ ⟨ne_zero_of_val_lt hf, dvd_initialForm_of_val_lt_mod hf.ne_top ?_⟩,
    fun ⟨hf0, hdvd⟩ ↦ lt_of_initialForm_dvd_of_le hle hQlt (val_ne_top_of_isKrull hkrull hf0) hdvd⟩
  set r := f %ₘ Q; set q := f /ₘ Q; have hr_eq := hmin r (degree_modByMonic_lt f hQm)
  by_contra hnot; have hr_le := le_of_not_gt hnot
  have hq0 : q ≠ 0 := fun h0 ↦ lt_irrefl (μ r) <| by
    have hfr : f = r := by simpa [r, q, h0] using (modByMonic_add_div f Q).symm
    rwa [hfr, hr_eq] at hf
  have hμQq : μ (Q * q) = ν r := by
    rw [eq_sub_of_add_eq' (modByMonic_add_div f Q),
      μ.map_sub_eq_of_lt_right (hr_eq ▸ hr_le.trans_lt hf), hr_eq]
  have hνQq_lt : ν (Q * q) < ν r := by
    rw [← hμQq, ν.map_mul, μ.map_mul]
    exact WithTop.add_lt_add_of_lt_of_le (val_ne_top_of_isKrull hkrull hq0) hQlt (hle q)
  rw [← modByMonic_add_div f Q] at hr_le
  exact hr_le.not_gt ((ν.map_add_eq_of_lt_right hνQq_lt).symm ▸ hνQq_lt)

/-- Any monic polynomial `Q` of minimal degree with `ν Q < μ Q` (for `ν ≤ μ`) is a key polynomial
for `ν`. -/
theorem isKeyPolynomial_of_monic_min_natDegree_val_lt (hle : ν ≤ μ) {Q : K[X]} (hQm : Q.Monic)
    (hQlt : ν Q < μ Q) (hmin : ∀ g : K[X], g.degree < Q.degree → ν g = μ g) :
    IsKeyPolynomial ν Q := by
  have hpnu : ¬ IsUnit (initialForm ν Q) := fun hu ↦ by
    have hlt1 := lt_of_initialForm_dvd_of_le hle hQlt (by rw [ν.map_one]; exact WithTop.coe_ne_top)
      (by rw [initialForm_one]; exact hu.dvd)
    rw [ν.map_one, μ.map_one] at hlt1; exact lt_irrefl _ hlt1
  have hiff := lt_iff_initialForm_dvd_of_monic_min_natDegree hle hQm hQlt hmin
  refine ⟨hQm, natDegree_pos_of_monic_not_isUnit_initialForm hQm hpnu,
    prime_of_isHomogeneous_initialForm_dvd_mul (isHomogeneous_initialForm ν Q)
      ((initialForm_ne_zero_iff ν Q).mpr hQlt.ne_top) hpnu fun a b hdvd ↦ by
        by_cases ha0 : a = 0; · left; rw [ha0, initialForm_zero]; exact dvd_zero _
        by_cases hb0 : b = 0; · right; rw [hb0, initialForm_zero]; exact dvd_zero _
        have hlt_ab := (hiff (a * b)).mpr ⟨mul_ne_zero ha0 hb0, hdvd⟩
        rw [ν.map_mul, μ.map_mul] at hlt_ab; by_contra hnot; push Not at hnot
        have h_eq : ∀ g, ¬ initialForm ν Q ∣ initialForm ν g → ν g = μ g := fun g h ↦
          le_antisymm (hle g) (le_of_not_gt fun hlt ↦ h ((hiff g).mp hlt).2)
        rw [h_eq a hnot.1, h_eq b hnot.2] at hlt_ab; exact lt_irrefl _ hlt_ab,
    fun f hf hdvd ↦ by_contra fun hnot ↦ lt_irrefl _ <| by
      have hf_lt := lt_of_initialForm_dvd_of_le hle hQlt hf hdvd
      rwa [hmin f (degree_lt_of_natDegree_lt (ne_zero_of_val_ne_top hf) hQm.ne_zero
        (lt_of_not_ge hnot))] at hf_lt⟩

/-- The ordinary augmentation `[ν; ν'(Q) = μ(Q)]` at a minimal-degree monic `Q` with `ν Q < μ Q`
satisfies `ordinaryAugmentation ν Q (μ Q) ≤ μ`. -/
theorem ordinaryAugmentation_le_of_monic_min_natDegree_val_lt (hle : ν ≤ μ) {Q : K[X]}
    (hQm : Q.Monic) (hQlt : ν Q < μ Q) (hmin : ∀ g : K[X], g.degree < Q.degree → ν g = μ g) :
    ordinaryAugmentation ν Q (μ Q)
      (isKeyPolynomial_of_monic_min_natDegree_val_lt hle hQm hQlt hmin) hQlt ≤ μ := fun f ↦ by
  have hQ := isKeyPolynomial_of_monic_min_natDegree_val_lt hle hQm hQlt hmin
  rw [ordinaryAugmentation_apply]
  exact (weightedMin_congr hQ.monic hQ.natDegree_pos hmin (μ Q) f).trans_le
    (weightedMin_le_val hQ.monic hQ.natDegree_pos μ f)

/-- Whenever `ν < μ` on `K[X]`, there exists a key polynomial `Q` for `ν` with `ν Q < μ Q`. -/
theorem exists_isKeyPolynomial_of_lt (h : ν < μ) :
    ∃ Q : K[X], IsKeyPolynomial ν Q ∧ ν Q < μ Q := by
  obtain ⟨Q, hQm, _, hQlt, hmin⟩ := exists_monic_min_natDegree_val_lt h
  exact ⟨Q, isKeyPolynomial_of_monic_min_natDegree_val_lt h.le hQm hQlt hmin, hQlt⟩

/-- **Valuation stability along strict chains**: if `η < ν < μ` on `K[X]` and `η f = ν f`, then
`ν f = μ f`. -/
theorem val_eq_of_lt_of_lt_of_val_eq {η : AddValuation K[X] (WithTop Γ)}
    (h₁ : η < ν) (h₂ : ν < μ) {f : K[X]} (hf : η f = ν f) : ν f = μ f := by
  by_cases hf0 : f = 0; · subst hf0; rw [ν.map_zero, μ.map_zero]
  obtain ⟨Q, hQm, _, hQlt, hQmin⟩ := exists_monic_min_natDegree_val_lt h₁
  obtain ⟨P, hPm, _, hPlt, hPmin⟩ := exists_monic_min_natDegree_val_lt h₂
  have hQkp := isKeyPolynomial_of_monic_min_natDegree_val_lt h₁.le hQm hQlt hQmin
  have hPkp := isKeyPolynomial_of_monic_min_natDegree_val_lt h₂.le hPm hPlt hPmin
  have hQP_deg : Q.degree ≤ P.degree := by
    rw [degree_eq_natDegree hQm.ne_zero, degree_eq_natDegree hPm.ne_zero]
    exact_mod_cast natDegree_le_of_isKeyPolynomial_of_agree_lt hQmin hQlt hPkp
  set q := f /ₘ Q; set r := f %ₘ Q; have hr_degQ := degree_modByMonic_lt f hQm
  have hr_η_ν := hQmin r hr_degQ; have hr_ν_μ := hPmin r (hr_degQ.trans_le hQP_deg)
  have hf_ne := val_ne_top_of_isKrull (isKrull_of_lt h₁) hf0
  have hηr : η r = η f := le_antisymm (le_of_not_gt fun hlt ↦
    (hf ▸ lt_of_initialForm_dvd_of_le h₁.le hQlt hf_ne
      (dvd_initialForm_of_val_lt_mod hf_ne hlt)).false)
    (by rw [← hQkp.truncation_eq f, truncation_def]; exact weightedMin_le_modByMonic η Q (η Q) f)
  by_cases hq0 : q = 0
  · rw [show f = r by simpa [r, q, hq0] using (modByMonic_add_div f Q).symm, hr_ν_μ]
  · have hηQq : η f ≤ η (Q * q) := by
      rw [eq_sub_of_add_eq' (modByMonic_add_div f Q)]
      exact (by rw [hηr, min_self] : η f = min (η f) (η r)).trans_le (η.map_sub f r)
    have hμr_lt : μ r < μ (Q * q) := by
      rw [← hr_ν_μ, ← hr_η_ν, hηr]; refine (hηQq.trans_lt ?_).trans_le (h₂.le _)
      rw [η.map_mul, ν.map_mul]
      exact WithTop.add_lt_add_of_lt_of_le (val_ne_top_of_isKrull (isKrull_of_lt h₁) hq0)
        hQlt (h₁.le q)
    conv_rhs => rw [← modByMonic_add_div f Q, μ.map_add_eq_of_lt_left hμr_lt]
    rw [← hr_ν_μ, ← hr_η_ν, hηr, hf]

/-- **Dichotomy for strictly increasing chains of valuations**: for any strictly monotone family
`v : ι → AddValuation K[X] (WithTop Γ)` over a linear order `ι` and any `f : K[X]`, either
`i ↦ v i f` is strictly increasing or it stabilizes from some index `i₀` onward. -/
theorem strictMono_or_isEventuallyStable {ι : Type*} [LinearOrder ι]
    {v : ι → AddValuation K[X] (WithTop Γ)} (hv : StrictMono v) (f : K[X]) :
    StrictMono (fun i ↦ v i f) ∨ ∃ i₀ : ι, ∀ i : ι, i₀ ≤ i → v i f = v i₀ f := by
  by_cases hmono : StrictMono (fun i ↦ v i f); · exact Or.inl hmono
  right; simp only [StrictMono] at hmono; push Not at hmono
  obtain ⟨i, j, hij, hnot⟩ := hmono
  exact ⟨j, fun k hjk ↦ (eq_or_lt_of_le hjk).elim (fun h ↦ h ▸ rfl) fun hlt ↦
    (val_eq_of_lt_of_lt_of_val_eq (hv hij) (hv hlt) (le_antisymm ((hv hij).le f) hnot)).symm⟩
end ComparisonAndStability

/-! ### 5. Nart's Theorem on Homogeneous Irreducibles and Factorization -/

section NartTheorem
variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private lemma exists_monic_min_natDegree_of_isHomogeneous {v : AddValuation K[X] (WithTop Γ)}
    (hv : v.IsKrull) {φ : GradedRing v} (hφ : IsHomogeneous v φ) (hφ0 : φ ≠ 0) :
    ∃ Q : K[X], Q.Monic ∧ Associated φ (initialForm v Q) ∧
      (∀ h : K[X], h ≠ 0 → φ ∣ initialForm v h → Q.natDegree ≤ h.natDegree) ∧
      (∀ h : K[X], h ≠ 0 → initialForm v Q ∣ initialForm v h → v h < v (h %ₘ Q)) := by
  classical
  obtain ⟨f₀, hf₀⟩ := exists_initialForm_eq_of_isHomogeneous v hφ
  have hf₀0 : f₀ ≠ 0 := fun h0 ↦ hφ0 (by rw [← hf₀, h0, initialForm_zero])
  have hex : ∃ n : ℕ, ∃ f : K[X], f ≠ 0 ∧ f.natDegree = n ∧ φ ∣ initialForm v f :=
    ⟨f₀.natDegree, f₀, hf₀0, rfl, hf₀ ▸ dvd_rfl⟩
  obtain ⟨f, hf0, hfd, hφf⟩ := Nat.find_spec hex
  let Q : K[X] := C f.leadingCoeff⁻¹ * f; have hQm := monic_C_inv_leadingCoeff_mul hf0
  have hQnd : Q.natDegree = Nat.find hex := (natDegree_C_inv_leadingCoeff_mul hf0).trans hfd
  have hφQ : φ ∣ initialForm v Q := by
    dsimp only [Q]; rw [initialForm_mul]; exact dvd_mul_of_dvd_right hφf _
  have hmin_nd : ∀ h : K[X], h ≠ 0 → φ ∣ initialForm v h → Q.natDegree ≤ h.natDegree :=
    fun h hh0 hφh ↦ hQnd ▸ Nat.find_min' hex ⟨h, hh0, rfl, hφh⟩
  have hval_lt : ∀ h : K[X], h ≠ 0 → φ ∣ initialForm v h → v h < v (h %ₘ Q) := fun h hh0 hφh ↦
    val_lt_modByMonic_of_dvd_aux hQm hφQ (fun g hg hdeg hφg ↦
      (natDegree_lt_natDegree (ne_zero_of_val_ne_top hg) hdeg).not_ge
        (hmin_nd g (ne_zero_of_val_ne_top hg) hφg)) (val_ne_top_of_isKrull hv hh0) hφh
  have hassoc := associated_of_dvd_dvd hφQ (hf₀ ▸ dvd_initialForm_of_val_lt_mod
    (val_ne_top_of_isKrull hv hf₀0) (hval_lt f₀ hf₀0 (hf₀ ▸ dvd_rfl)))
  exact ⟨Q, hQm, hassoc, hmin_nd, fun h hh0 hQh ↦ hval_lt h hh0 (hassoc.dvd.trans hQh)⟩

private lemma initialForm_sub_modByMonic_dvd {v : AddValuation K[X] (WithTop Γ)}
    (hv : v.IsKrull) {Q : K[X]} (hQm : Q.Monic)
    (hmin : ∀ g : K[X], g ≠ 0 → g.degree < Q.degree → ¬ (initialForm v Q ∣ initialForm v g))
    {f : K[X]} (hf : ¬ (initialForm v Q ∣ initialForm v f)) :
    initialForm v Q ∣ initialForm v f - initialForm v (f %ₘ Q) ∧ f %ₘ Q ≠ 0 := by
  have hf0 : f ≠ 0 := fun h0 ↦ hf (by rw [h0, initialForm_zero]; exact dvd_zero _)
  have hvf_ne := val_ne_top_of_isKrull hv hf0; set r := f %ₘ Q; set q := f /ₘ Q
  have hvr_le : v r ≤ v f := le_of_not_gt fun hlt ↦ hf (dvd_initialForm_of_val_lt_mod hvf_ne hlt)
  have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0, v.map_zero] at hvr_le; exact hvf_ne (top_unique hvr_le)
  have hvr_eq : v r = v f := le_antisymm hvr_le <| le_of_not_gt fun hlt ↦ by
    have hQq : v (Q * q) = v r := by
      rw [eq_sub_of_add_eq' (modByMonic_add_div f Q), v.map_sub_eq_of_lt_right hlt]
    have heq : r = f + -(Q * q) := by
      rw [← sub_eq_add_neg]; exact eq_sub_of_add_eq (modByMonic_add_div f Q)
    refine hmin r hr0 (degree_modByMonic_lt f hQm) ?_
    rw [heq, initialForm_add_eq_right_of_lt v (by rw [v.map_neg, hQq]; exact hlt),
      initialForm_neg, initialForm_mul]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  refine ⟨?_, hr0⟩
  have hQq_ge : v f ≤ v (Q * q) := by
    rw [eq_sub_of_add_eq' (modByMonic_add_div f Q)]
    exact (by rw [hvr_eq, min_self] : v f = min (v f) (v r)).trans_le (v.map_sub f r)
  rcases lt_or_eq_of_le hQq_ge with hlt | heq
  · rw [show initialForm v f = initialForm v r by
      conv_lhs => rw [← modByMonic_add_div f Q]
      exact initialForm_add_eq_left_of_lt v (hvr_eq.symm ▸ hlt), sub_self]; exact dvd_zero _
  · rw [show initialForm v f = initialForm v r + initialForm v (Q * q) by
      conv_lhs => rw [← modByMonic_add_div f Q]
      exact initialForm_add_eq_add_of_eq v (hvr_eq.trans heq) (by rw [modByMonic_add_div, hvr_eq]),
      add_sub_cancel_left, initialForm_mul]; exact dvd_mul_right _ _

/-- **Nart's Theorem (Key Polynomial Existence)**: every homogeneous irreducible element `φ` of
`GradedRing v` is associated to `initialForm v Q` for some key polynomial `Q` of `v`. -/
theorem exists_keyPolynomial_of_isHomogeneous_irreducible {v : AddValuation K[X] (WithTop Γ)}
    {φ : GradedRing v} (hφ_hom : IsHomogeneous v φ) (hφ_irr : Irreducible φ) :
    ∃ Q : K[X], IsKeyPolynomial v Q ∧ Associated φ (initialForm v Q) := by
  classical
  have hv := isKrull_of_not_isUnit_hom hφ_hom hφ_irr.ne_zero hφ_irr.not_isUnit
  obtain ⟨Q, hQm, hassoc, hmin_nd, _⟩ :=
    exists_monic_min_natDegree_of_isHomogeneous hv hφ_hom hφ_irr.ne_zero
  have hQ_irr := hassoc.irreducible hφ_irr
  have hQ_min_nd : ∀ h : K[X], h ≠ 0 → initialForm v Q ∣ initialForm v h →
      Q.natDegree ≤ h.natDegree := fun h hh0 hdvd ↦ hmin_nd h hh0 (hassoc.dvd.trans hdvd)
  have hQ_min_deg : ∀ g : K[X], g ≠ 0 → g.degree < Q.degree →
      ¬ (initialForm v Q ∣ initialForm v g) := fun g hg0 hdeg hdvd ↦
    (natDegree_lt_natDegree hg0 hdeg).not_ge (hQ_min_nd g hg0 hdvd)
  have hno_pair : ∀ f g : K[X], f ≠ 0 → g ≠ 0 → f.degree < Q.degree → g.degree < Q.degree →
      ¬ (initialForm v Q ∣ initialForm v (f * g)) := fun f₀ g₀ hf₀ hg₀ hfd₀ hgd₀ hdvd₀ ↦ by
    have hex : ∃ n : ℕ, ∃ f g : K[X], f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree = n ∧
        f.degree < Q.degree ∧ g.degree < Q.degree ∧ initialForm v Q ∣ initialForm v (f * g) :=
      ⟨f₀.natDegree, f₀, g₀, hf₀, hg₀, rfl, hfd₀, hgd₀, hdvd₀⟩
    obtain ⟨f, g, hf0, hg0, hfd, hfd_lt, hgd_lt, hdvd_fg⟩ := Nat.find_spec hex
    set q₁ := Q / f; set r₁ := Q % f
    have hdiv_eq : f * q₁ + r₁ = Q := by
      rw [add_comm, mul_comm]; exact EuclideanDomain.mod_add_div' Q f
    have hunit_contra : initialForm v Q = initialForm v f * initialForm v q₁ → False :=
      fun heq ↦ by
        rcases hQ_irr.isUnit_or_isUnit heq with hf_u | hq_u
        · exact hQ_min_deg g hg0 hgd_lt (hf_u.dvd_mul_left.mp (initialForm_mul v f g ▸ hdvd_fg))
        · exact hQ_min_deg f hf0 hfd_lt (heq ▸ hq_u.mul_right_dvd.mpr dvd_rfl)
    by_cases hr0 : r₁ = 0
    · exact hunit_contra (by rw [← hdiv_eq, hr0, add_zero, initialForm_mul])
    · have hr_deg := Polynomial.degree_mod_lt Q hf0
      have hrg_eq : r₁ * g = Q * g - q₁ * (f * g) := by rw [eq_sub_of_add_eq' hdiv_eq]; ring
      by_cases hlt_rg : v (Q * g) = v (q₁ * (f * g)) ∧ v (Q * g) < v (r₁ * g)
      · have hQr_lt : v Q < v r₁ := lt_of_not_ge fun hrQ ↦ hlt_rg.2.not_ge (by
          rw [v.map_mul, v.map_mul]; exact add_le_add hrQ le_rfl)
        refine hunit_contra ?_; rw [← initialForm_mul]; symm
        rw [show f * q₁ = Q + -r₁ by rw [← sub_eq_add_neg]; exact eq_sub_of_add_eq hdiv_eq,
          initialForm_add_eq_left_of_lt v (by rwa [v.map_neg])]
      · refine Nat.find_min hex (hfd ▸ natDegree_lt_natDegree hr0 hr_deg)
          ⟨r₁, g, hr0, hg0, rfl, hr_deg.trans hfd_lt, hgd_lt, ?_⟩
        rw [hrg_eq]; exact dvd_initialForm_sub_of_dvd
          (by rw [initialForm_mul]; exact dvd_mul_right _ _)
          (by rw [initialForm_mul]; exact dvd_mul_of_dvd_right hdvd_fg _)
          (fun heq ↦ le_of_not_gt fun hlt ↦ hlt_rg ⟨heq, hrg_eq.symm ▸ hlt⟩)
  refine ⟨Q, (isKeyPolynomial_iff_of_isKrull hv Q).mpr ⟨hQm,
    natDegree_pos_of_monic_not_isUnit_initialForm hQm hQ_irr.not_isUnit,
    prime_of_isHomogeneous_initialForm_dvd_mul (isHomogeneous_initialForm v Q)
      hQ_irr.ne_zero hQ_irr.not_isUnit fun a b hdvd ↦ by_contra fun hnot ↦ ?_,
    hQ_min_nd⟩, hassoc⟩
  push Not at hnot
  obtain ⟨hda, ha0⟩ := initialForm_sub_modByMonic_dvd hv hQm hQ_min_deg hnot.1
  obtain ⟨hdb, hb0⟩ := initialForm_sub_modByMonic_dvd hv hQm hQ_min_deg hnot.2
  have hdiff : initialForm v (a * b) - initialForm v ((a %ₘ Q) * (b %ₘ Q)) =
      (initialForm v a - initialForm v (a %ₘ Q)) * initialForm v b +
        initialForm v (a %ₘ Q) * (initialForm v b - initialForm v (b %ₘ Q)) := by
    rw [initialForm_mul, initialForm_mul]; ring
  exact hno_pair (a %ₘ Q) (b %ₘ Q) ha0 hb0 (degree_modByMonic_lt a hQm)
    (degree_modByMonic_lt b hQm) ((dvd_sub_right hdvd).mp (by
      rw [hdiff]; exact dvd_add (dvd_mul_of_dvd_left hda _) (dvd_mul_of_dvd_right hdb _)))

/-- **Nart's Theorem (Primeness)**: every homogeneous irreducible in `GradedRing v` is prime. -/
theorem prime_of_isHomogeneous_irreducible {v : AddValuation K[X] (WithTop Γ)}
    {φ : GradedRing v} (hφ_hom : IsHomogeneous v φ) (hφ_irr : Irreducible φ) : Prime φ :=
  let ⟨_, hQ, hassoc⟩ := exists_keyPolynomial_of_isHomogeneous_irreducible hφ_hom hφ_irr
  hassoc.symm.prime hQ.prime_initialForm

/-- Every polynomial `f` with `v f ≠ ⊤` and non-unit `initialForm v f` has a key polynomial divisor
in `GradedRing v`. -/
theorem exists_isKeyPolynomial_initialForm_dvd_of_not_isUnit {v : AddValuation K[X] (WithTop Γ)}
    {f : K[X]} (hf : v f ≠ ⊤) (hnu : ¬ IsUnit (initialForm v f)) :
    ∃ Q : K[X], IsKeyPolynomial v Q ∧ initialForm v Q ∣ initialForm v f := by
  classical
  have hv := isKrull_of_not_isUnit_hom (isHomogeneous_initialForm v f)
    ((initialForm_ne_zero_iff v f).mpr hf) hnu
  have hex : ∃ n : ℕ, ∃ g : K[X], g ≠ 0 ∧ g.natDegree = n ∧
      ¬ IsUnit (initialForm v g) ∧ initialForm v g ∣ initialForm v f :=
    ⟨f.natDegree, f, ne_zero_of_val_ne_top hf, rfl, hnu, dvd_rfl⟩
  obtain ⟨g, hg0, hgd, hgnu, hgf⟩ := Nat.find_spec hex
  have hgirr : Irreducible (initialForm v g) := ⟨hgnu, fun a b hab ↦ by_contra fun hnot ↦ by
    push Not at hnot
    have hg_ne0 := (initialForm_ne_zero_iff v g).mpr (val_ne_top_of_isKrull hv hg0)
    have hhom := isHomogeneous_of_mul_eq v hab.symm hg_ne0 (isHomogeneous_initialForm v g)
    have ha0 : a ≠ 0 := fun h0 ↦ hg_ne0 (by rw [hab, h0, zero_mul])
    obtain ⟨Q₁, hQ₁m, hassoc, hmin_nd, hlt_mod⟩ :=
      exists_monic_min_natDegree_of_isHomogeneous hv hhom.1 ha0
    have hQ₁_pos := natDegree_pos_of_monic_not_isUnit_initialForm hQ₁m
      (fun hu ↦ hnot.1 (hassoc.symm.isUnit_iff.mp hu))
    have hmul_g := initialForm_eq_mul_div_of_val_lt (hlt_mod g hg0 (hassoc.symm.dvd.trans ⟨b, hab⟩))
    have hdiv0 : g /ₘ Q₁ ≠ 0 := fun h0 ↦
      hg_ne0 (by rw [hmul_g, h0, initialForm_zero, mul_zero])
    have hassoc_b : Associated b (initialForm v (g /ₘ Q₁)) := by
      rcases hassoc with ⟨u, hu⟩
      have hbu : b = (u : GradedRing v) * initialForm v (g /ₘ Q₁) :=
        mul_left_cancel₀ ha0 (by rw [← hab, hmul_g, ← hu, mul_assoc])
      exact ⟨u⁻¹, by rw [hbu, mul_right_comm, Units.mul_inv, one_mul]⟩
    exact Nat.find_min hex (by
        have := hmin_nd g hg0 ⟨b, hab⟩; rw [← hgd, natDegree_divByMonic g hQ₁m]; omega)
      ⟨g /ₘ Q₁, hdiv0, rfl, fun hu ↦ hnot.2 (hassoc_b.isUnit_iff.mpr hu),
        dvd_trans ⟨initialForm v Q₁, by rw [hmul_g, mul_comm]⟩ hgf⟩⟩
  obtain ⟨Q, hQ, hassoc⟩ :=
    exists_keyPolynomial_of_isHomogeneous_irreducible (isHomogeneous_initialForm v g) hgirr
  exact ⟨Q, hQ, hassoc.symm.dvd.trans hgf⟩

/-- Factorization of any nonzero `initialForm v f` into a unit times a product of initial forms
of key polynomials. -/
theorem exists_factorization_initialForm_keyPolynomial (v : AddValuation K[X] (WithTop Γ))
    {f : K[X]} (hf : v f ≠ ⊤) :
    ∃ (u : (GradedRing v)ˣ) (L : List K[X]), (∀ Q ∈ L, IsKeyPolynomial v Q) ∧
      initialForm v f = (u : GradedRing v) * (L.map (initialForm v)).prod := by
  suffices ∀ n (f : K[X]), f.natDegree = n → v f ≠ ⊤ →
      ∃ (u : (GradedRing v)ˣ) (L : List K[X]), (∀ Q ∈ L, IsKeyPolynomial v Q) ∧
        initialForm v f = (u : GradedRing v) * (L.map (initialForm v)).prod from
    this f.natDegree f rfl hf
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hnd hvf
    by_cases hu : IsUnit (initialForm v f)
    · obtain ⟨u, hu_eq⟩ := hu; exact ⟨u, [], fun _ h ↦ (nomatch h), by simp [hu_eq]⟩
    · obtain ⟨Q, hQ, hdvd⟩ := exists_isKeyPolynomial_initialForm_dvd_of_not_isUnit hvf hu
      have hfac := hQ.initialForm_eq_mul_divByMonic_of_dvd hvf hdvd
      have hdiv0 : f /ₘ Q ≠ 0 := fun h0 ↦
        ((initialForm_ne_zero_iff v f).mpr hvf) (by rw [hfac, h0, initialForm_zero, mul_zero])
      have hlt : (f /ₘ Q).natDegree < n := by
        rw [natDegree_divByMonic f hQ.monic]
        have := hQ.natDegree_le_of_dvd hvf hdvd; have := hQ.natDegree_pos; omega
      obtain ⟨u, L, hL, hL_eq⟩ := ih _ hlt (f /ₘ Q) rfl (hQ.val_ne_top_of_ne_zero hdiv0)
      exact ⟨u, Q :: L, List.forall_mem_cons.mpr ⟨hQ, hL⟩, by
        rw [hfac, hL_eq, List.map_cons, List.prod_cons]; ring⟩

/-- **Homogeneous irreducible factorization**: every nonzero initial form `initialForm v f` factors
as `u * L.prod` with `u` a unit and each `φ ∈ L` homogeneous and irreducible in `GradedRing v`. -/
theorem exists_factorization_initialForm (v : AddValuation K[X] (WithTop Γ))
    {f : K[X]} (hf : v f ≠ ⊤) :
    ∃ (u : (GradedRing v)ˣ) (L : List (GradedRing v)),
      (∀ φ ∈ L, IsHomogeneous v φ ∧ Irreducible φ) ∧
      initialForm v f = (u : GradedRing v) * L.prod := by
  obtain ⟨u, L, hL, hprod⟩ := exists_factorization_initialForm_keyPolynomial v hf
  exact ⟨u, L.map (initialForm v), fun φ hφ ↦
    let ⟨Q, hQm, hQe⟩ := List.mem_map.mp hφ
    hQe ▸ ⟨isHomogeneous_initialForm v Q, (hL Q hQm).irreducible_initialForm⟩, hprod⟩
end NartTheorem

/-! ### 6. Non-Vacuity Witnesses over `ℚ[X]` -/

section Witnesses
/-- Non-vacuity witness on `ℚ[X]`: for the Gauss valuation `v = linearExtension ratTrivialVal 0 0`,
`X` is a minimal-degree key polynomial, `X ^ 2` is not, and augmenting `v` at `X` with weight `1`
strictly increases `v` while keeping `X` minimal-degree. -/
theorem exists_isKeyPolynomial_and_not_isKeyPolynomial_ratPoly :
    ∃ v : AddValuation ℚ[X] (WithTop ℤ),
      IsMinDegKeyPolynomial v X ∧ ¬ IsKeyPolynomial v (X ^ 2) ∧
      ∃ (hX : IsKeyPolynomial v X) (hα : v X < (1 : WithTop ℤ)),
        v < ordinaryAugmentation v X 1 hX hα ∧
        IsMinDegKeyPolynomial (ordinaryAugmentation v X 1 hX hα) X := by
  let v : AddValuation ℚ[X] (WithTop ℤ) := linearExtension ratTrivialVal 0 0
  have hX_min : IsMinDegKeyPolynomial v X := by
    simpa [v] using isMinDegKeyPolynomial_linearExtension_of_lt_top ratTrivialVal (0 : ℚ)
      (WithTop.coe_lt_top (0 : ℤ))
  have hX2 : ¬ IsKeyPolynomial v (X ^ 2) := fun h ↦ by
    have hp := h.prime_initialForm; rw [initialForm_pow, sq] at hp
    obtain ⟨c, hc⟩ : initialForm v X * initialForm v X ∣ initialForm v X := by
      rcases hp.dvd_or_dvd dvd_rfl with hd | hd <;> exact hd
    exact hX_min.1.not_isUnit_initialForm (isUnit_iff_exists_inv.mpr ⟨c, mul_left_cancel₀
      hX_min.1.prime_initialForm.ne_zero (by rw [mul_one, ← mul_assoc]; exact hc.symm)⟩)
  have hα : v X < (1 : WithTop ℤ) :=
    (show v X = (0 : WithTop ℤ) by simpa [v] using linearExtension_self ratTrivialVal 0 0).symm ▸
      WithTop.coe_lt_coe.mpr zero_lt_one
  exact ⟨v, hX_min, hX2, hX_min.1, hα, lt_ordinaryAugmentation v X 1 hX_min.1 hα,
    isMinDegKeyPolynomial_ordinaryAugmentation_of_lt_top hX_min.1 hα (WithTop.coe_lt_top (1 : ℤ))⟩
end Witnesses

end PaperLib.AddValuation
