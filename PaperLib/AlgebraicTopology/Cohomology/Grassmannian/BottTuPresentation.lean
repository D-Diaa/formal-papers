module

public import PaperLib.AlgebraicGeometry.FlagVarieties.SchubertCalculus
public import PaperLib.Combinatorics.SymmetricFunction.Bases

import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Bott–Tu Presentation, Weighted Grading, and Infinite-Ambient Limit of Grassmannian Cohomology

This module formalizes the two-alphabet Bott–Tu polynomial presentation of the cohomology ring
$H^*(\mathrm{Gr}_k(\mathbb{C}^{k+m}); R)$ over a commutative ring $R$, its weighted
cohomological grading, its canonical identification with `MvPolynomial.SchubertRing R k m`, its
surjective limit map from `TauCeti.SymmetricFunction R`, and projective-space/point base cases.

## Main definitions

* `PaperLib.AlgebraicTopology.bottTuSubGen`, `PaperLib.AlgebraicTopology.bottTuQuotGen`,
  `PaperLib.AlgebraicTopology.bottTuRel`, `PaperLib.AlgebraicTopology.bottTuIdeal`,
  `PaperLib.AlgebraicTopology.BottTuRing`, `PaperLib.AlgebraicTopology.bottTuSubClass`,
  `PaperLib.AlgebraicTopology.bottTuQuotClass`: two-alphabet Bott–Tu Chern generators, Whitney-sum
  relation ideal, and quotient presentation ring.
* `PaperLib.AlgebraicTopology.bottTuWeight`, `PaperLib.AlgebraicTopology.bottTuGradedPiece`:
  weighted cohomological grading on `BottTuRing R k m`.
* `PaperLib.AlgebraicTopology.bottTuEquivSchubertRing`, `PaperLib.AlgebraicTopology.bottTuBasis`:
  canonical $R$-algebra isomorphism with `MvPolynomial.SchubertRing R k m` and Schubert basis.
* `PaperLib.AlgebraicTopology.symmetricFunctionToSchubertRing`,
  `PaperLib.AlgebraicTopology.symmetricFunctionToBottTuRing`: surjective specializations from
  `TauCeti.SymmetricFunction R`.
* `PaperLib.AlgebraicTopology.bottTuRingEquivProjective`,
  `PaperLib.AlgebraicTopology.bottTuRingEquivPoint`,
  `PaperLib.AlgebraicTopology.bottTuRingEquivTopPoint`: projective-space and point base cases.

## Main results

* `PaperLib.AlgebraicTopology.whitneySum_poly_mul_bottTuGen`,
  `PaperLib.AlgebraicTopology.sum_antidiagonal_bottTuSubClass_mul_bottTuQuotClass_eq_zero`:
  univariate Whitney-sum factorization and antidiagonal relations.
* `PaperLib.AlgebraicTopology.isInternal_bottTuGradedPiece`,
  `PaperLib.AlgebraicTopology.bottTuGradedPiece_odd_eq_bot`,
  `PaperLib.AlgebraicTopology.map_bottTuGradedPiece_bottTuEquivSchubertRing`,
  `PaperLib.AlgebraicTopology.bottTuGradedPiece_eq_bot_of_gt`,
  `PaperLib.AlgebraicTopology.finrank_bottTuRing`: internal even grading, graded isomorphism,
  top-degree vanishing, and free rank $\binom{k+m}{k}$.
* `PaperLib.AlgebraicTopology.symmetricFunctionToSchubertRing_surjective`,
  `PaperLib.AlgebraicTopology.symmetricFunctionToBottTuRing_surjective`,
  `PaperLib.AlgebraicTopology.nontrivial_bottTuRing_one_one`: limit surjectivity and non-vacuity.

## References

* R. Bott and L. W. Tu (1982), *Differential Forms in Algebraic Topology*, Springer,
  doi:10.1007/978-1-4757-3951-0.
* J. W. Milnor and J. D. Stasheff (1974), *Characteristic Classes*, Princeton Univ. Press,
  doi:10.1515/9781400881826.
* W. Fulton (1997), *Young Tableaux with Applications to Representation Theory and Geometry*,
  Cambridge Univ. Press, ISBN 0-521-56724-6.
-/

public section

namespace PaperLib.AlgebraicTopology

open MvPolynomial

/-! ### Section 1: Two-Alphabet Bott–Tu Chern Polynomial Generators and Relations -/

section BottTuGenerators

variable (R : Type*) [CommRing R]

/-- The $r$-th universal subbundle Chern generator $c_r(\mathcal{S})$: $1$ for $r = 0$,
$X(\mathrm{inl}(r - 1))$ for $1 \le r \le k$, and $0$ otherwise. -/
noncomputable def bottTuSubGen (k m : ℕ) (r : ℤ) : MvPolynomial (Fin k ⊕ Fin m) R :=
  if r = 0 then 1
  else if hr : 1 ≤ r ∧ r ≤ k then MvPolynomial.X (Sum.inl ⟨r.toNat - 1, by omega⟩) else 0

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.bottTuSubGen`. -/
theorem bottTuSubGen_def (k m : ℕ) (r : ℤ) :
    bottTuSubGen R k m r =
      if r = 0 then 1
      else if hr : 1 ≤ r ∧ r ≤ k then
        MvPolynomial.X (Sum.inl ⟨r.toNat - 1, by omega⟩) else 0 := by rfl

/-- Degree-$0$ normalization $c_0(\mathcal{S}) = 1$. -/
@[simp, grind =]
theorem bottTuSubGen_zero (k m : ℕ) : bottTuSubGen R k m 0 = 1 := by
  rw [bottTuSubGen_def, ite_eq_left rfl]

/-- Vanishing of `bottTuSubGen` in negative degrees. -/
@[simp]
theorem bottTuSubGen_of_neg (k m : ℕ) {r : ℤ} (hr : r < 0) : bottTuSubGen R k m r = 0 := by
  rw [bottTuSubGen_def, ite_eq_right hr.ne, dite_eq_right (by omega)]

/-- Vanishing of `bottTuSubGen` above the subbundle rank $k$. -/
theorem bottTuSubGen_of_gt (k m : ℕ) {r : ℤ} (hr : (k : ℤ) < r) : bottTuSubGen R k m r = 0 := by
  rw [bottTuSubGen_def, ite_eq_right (by omega), dite_eq_right (by omega)]

/-- On $i \in \mathrm{Fin}\,k$, `bottTuSubGen R k m (i.val + 1)` is $X(\mathrm{inl}\,i)$. -/
theorem bottTuSubGen_coe_fin {k m : ℕ} (i : Fin k) :
    bottTuSubGen R k m (i.val + 1) = MvPolynomial.X (Sum.inl i) := by
  rw [bottTuSubGen_def, ite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg MvPolynomial.X (congrArg Sum.inl (Fin.ext (by simp)))

/-- The $s$-th universal quotient-bundle Chern generator $c_s(\mathcal{Q})$: $1$ for $s = 0$,
$X(\mathrm{inr}(s - 1))$ for $1 \le s \le m$, and $0$ otherwise. -/
noncomputable def bottTuQuotGen (k m : ℕ) (s : ℤ) : MvPolynomial (Fin k ⊕ Fin m) R :=
  if s = 0 then 1
  else if hs : 1 ≤ s ∧ s ≤ m then MvPolynomial.X (Sum.inr ⟨s.toNat - 1, by omega⟩) else 0

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.bottTuQuotGen`. -/
theorem bottTuQuotGen_def (k m : ℕ) (s : ℤ) :
    bottTuQuotGen R k m s =
      if s = 0 then 1
      else if hs : 1 ≤ s ∧ s ≤ m then
        MvPolynomial.X (Sum.inr ⟨s.toNat - 1, by omega⟩) else 0 := by rfl

/-- Degree-$0$ normalization $c_0(\mathcal{Q}) = 1$. -/
@[simp, grind =]
theorem bottTuQuotGen_zero (k m : ℕ) : bottTuQuotGen R k m 0 = 1 := by
  rw [bottTuQuotGen_def, ite_eq_left rfl]

/-- Vanishing of `bottTuQuotGen` in negative degrees. -/
@[simp]
theorem bottTuQuotGen_of_neg (k m : ℕ) {s : ℤ} (hs : s < 0) : bottTuQuotGen R k m s = 0 := by
  rw [bottTuQuotGen_def, ite_eq_right hs.ne, dite_eq_right (by omega)]

/-- Vanishing of `bottTuQuotGen` above the quotient rank $m$. -/
theorem bottTuQuotGen_of_gt (k m : ℕ) {s : ℤ} (hs : (m : ℤ) < s) : bottTuQuotGen R k m s = 0 := by
  rw [bottTuQuotGen_def, ite_eq_right (by omega), dite_eq_right (by omega)]

/-- On $j \in \mathrm{Fin}\,m$, `bottTuQuotGen R k m (j.val + 1)` is $X(\mathrm{inr}\,j)$. -/
theorem bottTuQuotGen_coe_fin {k m : ℕ} (j : Fin m) :
    bottTuQuotGen R k m (j.val + 1) = MvPolynomial.X (Sum.inr j) := by
  rw [bottTuQuotGen_def, ite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg MvPolynomial.X (congrArg Sum.inr (Fin.ext (by simp)))

/-- The $d$-th Whitney-sum relation polynomial $\sum_{r + s = d} c_r(\mathcal{S}) c_s(\mathcal{Q})$.
-/
noncomputable def bottTuRel (k m d : ℕ) : MvPolynomial (Fin k ⊕ Fin m) R :=
  ∑ x ∈ Finset.antidiagonal d, bottTuSubGen R k m x.1 * bottTuQuotGen R k m x.2

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.bottTuRel`. -/
theorem bottTuRel_def (k m d : ℕ) :
    bottTuRel R k m d =
      ∑ x ∈ Finset.antidiagonal d, bottTuSubGen R k m x.1 * bottTuQuotGen R k m x.2 := by rfl

/-- Degree-$0$ relation polynomial equals $1$. -/
@[simp]
theorem bottTuRel_zero (k m : ℕ) : bottTuRel R k m 0 = 1 := by simp [bottTuRel_def]

/-- Degree-$1$ relation polynomial equals $c_1(\mathcal{S}) + c_1(\mathcal{Q})$. -/
theorem bottTuRel_one (k m : ℕ) :
    bottTuRel R k m 1 = bottTuSubGen R k m 1 + bottTuQuotGen R k m 1 := by
  rw [bottTuRel_def, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ bottTuSubGen R k m a * bottTuQuotGen R k m b), Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [add_comm]

/-- Range-sum form of `PaperLib.AlgebraicTopology.bottTuRel`. -/
theorem bottTuRel_eq_sum_range (k m d : ℕ) :
    bottTuRel R k m d =
      ∑ r ∈ Finset.range (d + 1),
        bottTuSubGen R k m r * bottTuQuotGen R k m ((d : ℤ) - r) := by
  rw [bottTuRel_def, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ bottTuSubGen R k m a * bottTuQuotGen R k m b)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [show ((d - r : ℕ) : ℤ) = (d : ℤ) - r by omega]

/-- Vanishing of `bottTuRel R k m d` for $d > k + m$. -/
theorem bottTuRel_of_gt (k m : ℕ) {d : ℕ} (hd : k + m < d) : bottTuRel R k m d = 0 := by
  rw [bottTuRel_def]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
  rcases lt_or_ge k x.1 with hk | hk
  · rw [bottTuSubGen_of_gt R k m (by omega), zero_mul]
  · rw [bottTuQuotGen_of_gt R k m (by omega), mul_zero]

/-- **Whitney-sum univariate polynomial factorization**. -/
theorem whitneySum_poly_mul_bottTuGen (k m : ℕ) :
    (∑ r ∈ Finset.range (k + 1), Polynomial.C (bottTuSubGen R k m r) * Polynomial.X ^ (k - r)) *
        (∑ s ∈ Finset.range (m + 1),
          Polynomial.C (bottTuQuotGen R k m s) * Polynomial.X ^ (m - s)) =
      ∑ d ∈ Finset.range (k + m + 1),
        Polynomial.C (bottTuRel R k m d) * Polynomial.X ^ (k + m - d) := by
  classical
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
  have hterm :
      (∑ x ∈ Finset.range (k + 1) ×ˢ Finset.range (m + 1),
          (Polynomial.C (bottTuSubGen R k m x.1) * Polynomial.X ^ (k - x.1)) *
            (Polynomial.C (bottTuQuotGen R k m x.2) * Polynomial.X ^ (m - x.2))) =
        ∑ x ∈ Finset.range (k + 1) ×ˢ Finset.range (m + 1),
          Polynomial.C (bottTuSubGen R k m x.1 * bottTuQuotGen R k m x.2) *
            Polynomial.X ^ (k + m - (x.1 + x.2)) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    have hx1' : x.1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx1)
    have hx2' : x.2 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx2)
    rw [map_mul, mul_mul_mul_comm, ← pow_add, show k - x.1 + (m - x.2) = k + m - (x.1 + x.2) by
      omega]
  have hmap : ∀ x ∈ Finset.range (k + 1) ×ˢ Finset.range (m + 1),
      x.1 + x.2 ∈ Finset.range (k + m + 1) := fun x hx ↦ by
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    rw [Finset.mem_range] at hx1 hx2 ⊢; omega
  rw [hterm, ← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hpow : ∑ i ∈ Finset.range (k + 1) ×ˢ Finset.range (m + 1) with i.1 + i.2 = d,
      Polynomial.C (bottTuSubGen R k m i.1 * bottTuQuotGen R k m i.2) *
        Polynomial.X ^ (k + m - (i.1 + i.2)) =
      (∑ i ∈ Finset.range (k + 1) ×ˢ Finset.range (m + 1) with i.1 + i.2 = d,
        Polynomial.C (bottTuSubGen R k m i.1 * bottTuQuotGen R k m i.2)) *
          Polynomial.X ^ (k + m - d) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  have hcs : ∑ i ∈ Finset.range (k + 1) ×ˢ Finset.range (m + 1) with i.1 + i.2 = d,
        Polynomial.C (bottTuSubGen R k m i.1 * bottTuQuotGen R k m i.2) =
      Polynomial.C (∑ i ∈ Finset.range (k + 1) ×ˢ Finset.range (m + 1) with i.1 + i.2 = d,
        bottTuSubGen R k m i.1 * bottTuQuotGen R k m i.2) :=
    (map_sum (Polynomial.C : MvPolynomial (Fin k ⊕ Fin m) R →+*
      Polynomial (MvPolynomial (Fin k ⊕ Fin m) R)) _ _).symm
  rw [hpow, hcs]
  apply congrArg (fun p ↦ Polynomial.C p * Polynomial.X ^ (k + m - d))
  rw [bottTuRel_def, ← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal d)
    (fun x ↦ x.1 ≤ k ∧ x.2 ≤ m)]
  have hzero : ∑ x ∈ (Finset.antidiagonal d).filter (fun x ↦ ¬ (x.1 ≤ k ∧ x.2 ≤ m)),
      bottTuSubGen R k m x.1 * bottTuQuotGen R k m x.2 = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hnot := (Finset.mem_filter.mp hx).2
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hk | hm
    · rw [bottTuSubGen_of_gt R k m (by omega), zero_mul]
    · rw [bottTuQuotGen_of_gt R k m (by omega), mul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_antidiagonal]
  omega

end BottTuGenerators

/-! ### Section 2: Bott–Tu Ideal and Quotient Algebra -/

section BottTuQuotient

variable (R : Type*) [CommRing R]

/-- The Bott–Tu relation ideal generated by `bottTuRel R k m d` ($1 \le d \le k + m$). -/
noncomputable def bottTuIdeal (k m : ℕ) : Ideal (MvPolynomial (Fin k ⊕ Fin m) R) :=
  Ideal.span {f | ∃ d : ℕ, 1 ≤ d ∧ d ≤ k + m ∧ f = bottTuRel R k m d}

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.bottTuIdeal`. -/
theorem bottTuIdeal_def (k m : ℕ) :
    bottTuIdeal R k m = Ideal.span {f | ∃ d : ℕ, 1 ≤ d ∧ d ≤ k + m ∧ f = bottTuRel R k m d} := by
  rfl

/-- `bottTuIdeal R k m` is generated by `bottTuRel R k m d` over all $d \ge 1$. -/
theorem bottTuIdeal_eq_span_pos (k m : ℕ) :
    bottTuIdeal R k m = Ideal.span {f | ∃ d : ℕ, 1 ≤ d ∧ f = bottTuRel R k m d} := by
  refine le_antisymm (Ideal.span_mono fun _ ⟨d, hd1, _, h⟩ ↦ ⟨d, hd1, h⟩) ?_
  rw [Ideal.span_le]; rintro _ ⟨d, hd1, rfl⟩
  by_cases hle : d ≤ k + m
  · exact Ideal.subset_span ⟨d, hd1, hle, rfl⟩
  · rw [bottTuRel_of_gt R k m (not_le.mp hle)]; exact Ideal.zero_mem _

/-- Every relation polynomial `bottTuRel R k m d` with $1 \le d$ lies in `bottTuIdeal R k m`. -/
theorem bottTuRel_mem_bottTuIdeal (k m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    bottTuRel R k m d ∈ bottTuIdeal R k m := by
  rw [bottTuIdeal_eq_span_pos]; exact Ideal.subset_span ⟨d, hd, rfl⟩

/-- The Bott–Tu Grassmannian cohomology presentation algebra over $R$ for
$\mathrm{Gr}_k(\mathbb{C}^{k+m})$. -/
abbrev BottTuRing (k m : ℕ) : Type _ :=
  MvPolynomial (Fin k ⊕ Fin m) R ⧸ bottTuIdeal R k m

private noncomputable def liftBottTuAlgHom {S : Type*} [CommRing S] [Algebra R S] {k m : ℕ}
    (f : MvPolynomial (Fin k ⊕ Fin m) R →ₐ[R] S)
    (hf : ∀ d : ℕ, 1 ≤ d → d ≤ k + m → f (bottTuRel R k m d) = 0) :
    BottTuRing R k m →ₐ[R] S :=
  Ideal.Quotient.liftₐ (bottTuIdeal R k m) f fun _ hp ↦ by
    rw [bottTuIdeal_def] at hp
    exact (Ideal.span_le (I := RingHom.ker f.toRingHom)).mpr
      (by rintro _ ⟨d, hd1, hdm, rfl⟩; exact hf d hd1 hdm) hp

@[simp]
private lemma liftBottTuAlgHom_mk {S : Type*} [CommRing S] [Algebra R S] {k m : ℕ}
    (f : MvPolynomial (Fin k ⊕ Fin m) R →ₐ[R] S)
    (hf : ∀ d : ℕ, 1 ≤ d → d ≤ k + m → f (bottTuRel R k m d) = 0)
    (p : MvPolynomial (Fin k ⊕ Fin m) R) :
    liftBottTuAlgHom R f hf (Ideal.Quotient.mk (bottTuIdeal R k m) p) = f p := rfl

/-- The $r$-th subbundle Chern class $c_r(\mathcal{S}) \in \mathrm{BottTuRing}\,R\,k\,m$. -/
noncomputable def bottTuSubClass (k m : ℕ) (r : ℤ) : BottTuRing R k m :=
  Ideal.Quotient.mk (bottTuIdeal R k m) (bottTuSubGen R k m r)

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.bottTuSubClass`. -/
theorem bottTuSubClass_def (k m : ℕ) (r : ℤ) :
    bottTuSubClass R k m r = Ideal.Quotient.mk (bottTuIdeal R k m) (bottTuSubGen R k m r) := by
  rfl

/-- Degree-$0$ normalization $c_0(\mathcal{S}) = 1$ in `BottTuRing R k m`. -/
@[simp, grind =]
theorem bottTuSubClass_zero (k m : ℕ) : bottTuSubClass R k m 0 = 1 := by
  rw [bottTuSubClass_def, bottTuSubGen_zero, map_one]

/-- Vanishing of `bottTuSubClass` in negative degrees. -/
@[simp]
theorem bottTuSubClass_of_neg (k m : ℕ) {r : ℤ} (hr : r < 0) : bottTuSubClass R k m r = 0 := by
  rw [bottTuSubClass_def, bottTuSubGen_of_neg R k m hr, map_zero]

/-- Vanishing of `bottTuSubClass` above the subbundle rank $k$. -/
@[simp]
theorem bottTuSubClass_of_gt (k m : ℕ) {r : ℤ} (hr : (k : ℤ) < r) :
    bottTuSubClass R k m r = 0 := by
  rw [bottTuSubClass_def, bottTuSubGen_of_gt R k m hr, map_zero]

/-- The $s$-th quotient-bundle Chern class $c_s(\mathcal{Q}) \in \mathrm{BottTuRing}\,R\,k\,m$. -/
noncomputable def bottTuQuotClass (k m : ℕ) (s : ℤ) : BottTuRing R k m :=
  Ideal.Quotient.mk (bottTuIdeal R k m) (bottTuQuotGen R k m s)

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.bottTuQuotClass`. -/
theorem bottTuQuotClass_def (k m : ℕ) (s : ℤ) :
    bottTuQuotClass R k m s = Ideal.Quotient.mk (bottTuIdeal R k m) (bottTuQuotGen R k m s) := by
  rfl

/-- Degree-$0$ normalization $c_0(\mathcal{Q}) = 1$ in `BottTuRing R k m`. -/
@[simp, grind =]
theorem bottTuQuotClass_zero (k m : ℕ) : bottTuQuotClass R k m 0 = 1 := by
  rw [bottTuQuotClass_def, bottTuQuotGen_zero, map_one]

/-- Vanishing of `bottTuQuotClass` in negative degrees. -/
@[simp]
theorem bottTuQuotClass_of_neg (k m : ℕ) {s : ℤ} (hs : s < 0) : bottTuQuotClass R k m s = 0 := by
  rw [bottTuQuotClass_def, bottTuQuotGen_of_neg R k m hs, map_zero]

/-- Vanishing of `bottTuQuotClass` above the quotient rank $m$. -/
@[simp]
theorem bottTuQuotClass_of_gt (k m : ℕ) {s : ℤ} (hs : (m : ℤ) < s) :
    bottTuQuotClass R k m s = 0 := by
  rw [bottTuQuotClass_def, bottTuQuotGen_of_gt R k m hs, map_zero]

/-- First Chern class relation $c_1(\mathcal{Q}) = -c_1(\mathcal{S})$. -/
@[simp]
theorem bottTuQuotClass_one_eq_neg_bottTuSubClass_one (k m : ℕ) :
    bottTuQuotClass R k m 1 = -bottTuSubClass R k m 1 := by
  have h0 : Ideal.Quotient.mk (bottTuIdeal R k m)
      (bottTuSubGen R k m 1 + bottTuQuotGen R k m 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (by rw [← bottTuRel_one]; exact bottTuRel_mem_bottTuIdeal R k m le_rfl)
  rw [map_add, ← bottTuSubClass_def, ← bottTuQuotClass_def] at h0
  exact eq_neg_of_add_eq_zero_right h0

/-- **Bott–Tu Whitney-sum relation**: $\sum_{r + s = d} c_r(\mathcal{S}) c_s(\mathcal{Q}) = 0$
for $1 \le d$. -/
@[simp]
theorem sum_antidiagonal_bottTuSubClass_mul_bottTuQuotClass_eq_zero (k m : ℕ) {d : ℕ}
    (hd : 1 ≤ d) :
    ∑ x ∈ Finset.antidiagonal d,
      bottTuSubClass R k m x.1 * bottTuQuotClass R k m x.2 = 0 := by
  have h0 : Ideal.Quotient.mk (bottTuIdeal R k m) (bottTuRel R k m d) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (bottTuRel_mem_bottTuIdeal R k m hd)
  rw [bottTuRel_def, map_sum] at h0
  simpa only [map_mul, bottTuSubClass_def, bottTuQuotClass_def] using h0

end BottTuQuotient

/-- Extensionality for $R$-algebra homomorphisms out of `BottTuRing R k m` on Chern generators. -/
theorem bottTuRing_algHom_ext {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {k m : ℕ}
    {f g : BottTuRing R k m →ₐ[R] S}
    (hsub : ∀ i : Fin k,
      f (bottTuSubClass R k m (i.val + 1)) = g (bottTuSubClass R k m (i.val + 1)))
    (hquot : ∀ j : Fin m,
      f (bottTuQuotClass R k m (j.val + 1)) = g (bottTuQuotClass R k m (j.val + 1))) :
    f = g := by
  ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← Ideal.Quotient.mkₐ_eq_mk R]
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext ?_ :
    f.comp (Ideal.Quotient.mkₐ R (bottTuIdeal R k m)) =
      g.comp (Ideal.Quotient.mkₐ R (bottTuIdeal R k m))) p
  rintro (i | j)
  · simpa [AlgHom.comp_apply, bottTuSubClass_def, bottTuSubGen_coe_fin] using hsub i
  · simpa [AlgHom.comp_apply, bottTuQuotClass_def, bottTuQuotGen_coe_fin] using hquot j

/-! ### Section 3: Weighted Cohomological Grading -/

section WeightedGrading

/-- Cohomological variable weights: `Sum.inl i ↦ 2 * (i + 1)`, `Sum.inr j ↦ 2 * (j + 1)`. -/
def bottTuWeight (k m : ℕ) : Fin k ⊕ Fin m → ℕ :=
  Sum.elim (fun i ↦ 2 * (i.val + 1)) (fun j ↦ 2 * (j.val + 1))

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.bottTuWeight`. -/
theorem bottTuWeight_def (k m : ℕ) :
    bottTuWeight k m = Sum.elim (fun i ↦ 2 * (i.val + 1)) (fun j ↦ 2 * (j.val + 1)) := by rfl

/-- Weight of `Sum.inl i` equals $2(i + 1)$. -/
@[simp, grind =]
theorem bottTuWeight_inl (k m : ℕ) (i : Fin k) :
    bottTuWeight k m (Sum.inl i) = 2 * (i.val + 1) := by rfl

/-- Weight of `Sum.inr j` equals $2(j + 1)$. -/
@[simp, grind =]
theorem bottTuWeight_inr (k m : ℕ) (j : Fin m) :
    bottTuWeight k m (Sum.inr j) = 2 * (j.val + 1) := by rfl

variable (R : Type*) [CommRing R]

/-- `bottTuSubGen R k m r` is weighted homogeneous of degree $2r$ for $r \ge 0$. -/
theorem isWeightedHomogeneous_bottTuSubGen (k m : ℕ) {r : ℤ} (hr : 0 ≤ r) :
    (bottTuSubGen R k m r).IsWeightedHomogeneous (bottTuWeight k m) (2 * r.toNat) := by
  rw [bottTuSubGen_def]; split_ifs with h0 hk
  · subst h0; simp [isWeightedHomogeneous_one]
  · rw [show 2 * r.toNat = bottTuWeight k m (Sum.inl ⟨r.toNat - 1, by omega⟩) from by
      rw [bottTuWeight_inl, Fin.val_mk]; omega]
    exact isWeightedHomogeneous_X _ _ _
  · exact isWeightedHomogeneous_zero _ _ _

/-- `bottTuQuotGen R k m s` is weighted homogeneous of degree $2s$ for $s \ge 0$. -/
theorem isWeightedHomogeneous_bottTuQuotGen (k m : ℕ) {s : ℤ} (hs : 0 ≤ s) :
    (bottTuQuotGen R k m s).IsWeightedHomogeneous (bottTuWeight k m) (2 * s.toNat) := by
  rw [bottTuQuotGen_def]; split_ifs with h0 hm
  · subst h0; simp [isWeightedHomogeneous_one]
  · rw [show 2 * s.toNat = bottTuWeight k m (Sum.inr ⟨s.toNat - 1, by omega⟩) from by
      rw [bottTuWeight_inr, Fin.val_mk]; omega]
    exact isWeightedHomogeneous_X _ _ _
  · exact isWeightedHomogeneous_zero _ _ _

/-- `bottTuRel R k m d` is weighted homogeneous of degree $2d$. -/
theorem isWeightedHomogeneous_bottTuRel (k m d : ℕ) :
    (bottTuRel R k m d).IsWeightedHomogeneous (bottTuWeight k m) (2 * d) := by
  rw [bottTuRel_def]
  refine IsWeightedHomogeneous.sum _ _ (2 * d) fun x hx ↦ ?_
  have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
  have h1 := isWeightedHomogeneous_bottTuSubGen R k m (r := x.1) (Int.natCast_nonneg _)
  have h2 := isWeightedHomogeneous_bottTuQuotGen R k m (s := x.2) (Int.natCast_nonneg _)
  rw [Int.toNat_natCast] at h1 h2
  rw [show 2 * d = 2 * x.1 + 2 * x.2 by omega]; exact h1.mul h2

/-- `bottTuIdeal R k m` is homogeneous with respect to `bottTuWeight k m`. -/
theorem bottTuIdeal_isHomogeneous (k m : ℕ) :
    let _ := MvPolynomial.weightedGradedAlgebra (R := R) (w := bottTuWeight k m)
    (bottTuIdeal R k m).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule R (bottTuWeight k m)) := by
  let _ := MvPolynomial.weightedGradedAlgebra (R := R) (w := bottTuWeight k m)
  rw [bottTuIdeal_def]
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨d, _, _, rfl⟩; exact ⟨2 * d, isWeightedHomogeneous_bottTuRel R k m d⟩

/-- The degree-$d$ cohomological graded piece of `BottTuRing R k m`. -/
noncomputable def bottTuGradedPiece (k m d : ℕ) : Submodule R (BottTuRing R k m) :=
  (MvPolynomial.weightedHomogeneousSubmodule R (bottTuWeight k m) d).map
    (Ideal.Quotient.mkₐ R (bottTuIdeal R k m)).toLinearMap

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.bottTuGradedPiece`. -/
theorem bottTuGradedPiece_def (k m d : ℕ) :
    bottTuGradedPiece R k m d =
      (MvPolynomial.weightedHomogeneousSubmodule R (bottTuWeight k m) d).map
        (Ideal.Quotient.mkₐ R (bottTuIdeal R k m)).toLinearMap := by rfl

/-- Membership characterization for `PaperLib.AlgebraicTopology.bottTuGradedPiece`. -/
theorem mem_bottTuGradedPiece_iff {k m d : ℕ} {x : BottTuRing R k m} :
    x ∈ bottTuGradedPiece R k m d ↔
      ∃ p : MvPolynomial (Fin k ⊕ Fin m) R,
        p.IsWeightedHomogeneous (bottTuWeight k m) d ∧
          Ideal.Quotient.mk (bottTuIdeal R k m) p = x := by
  simp [bottTuGradedPiece_def]

/-- `bottTuSubClass R k m r` lies in `bottTuGradedPiece R k m (2 * r.toNat)` for $r \ge 0$. -/
theorem bottTuSubClass_mem_bottTuGradedPiece (k m : ℕ) {r : ℤ} (hr : 0 ≤ r) :
    bottTuSubClass R k m r ∈ bottTuGradedPiece R k m (2 * r.toNat) :=
  (mem_bottTuGradedPiece_iff R).mpr
    ⟨bottTuSubGen R k m r, isWeightedHomogeneous_bottTuSubGen R k m hr, rfl⟩

/-- `bottTuQuotClass R k m s` lies in `bottTuGradedPiece R k m (2 * s.toNat)` for $s \ge 0$. -/
theorem bottTuQuotClass_mem_bottTuGradedPiece (k m : ℕ) {s : ℤ} (hs : 0 ≤ s) :
    bottTuQuotClass R k m s ∈ bottTuGradedPiece R k m (2 * s.toNat) :=
  (mem_bottTuGradedPiece_iff R).mpr
    ⟨bottTuQuotGen R k m s, isWeightedHomogeneous_bottTuQuotGen R k m hs, rfl⟩

/-- Odd cohomological degrees of `BottTuRing R k m` vanish. -/
@[simp]
theorem bottTuGradedPiece_odd_eq_bot (k m j : ℕ) :
    bottTuGradedPiece R k m (2 * j + 1) = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  obtain ⟨p, hp, rfl⟩ := (mem_bottTuGradedPiece_iff R).mp hx
  have hp0 : p = 0 := hp.eq_zero_of_no_monomials fun c hc ↦ by
    have heven : 2 ∣ Finsupp.weight (bottTuWeight k m) c := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      refine Finset.dvd_sum fun v _ ↦ ?_
      rcases v with i | l
      · rw [smul_eq_mul, bottTuWeight_inl]; exact dvd_mul_of_dvd_right (dvd_mul_right 2 _) _
      · rw [smul_eq_mul, bottTuWeight_inr]; exact dvd_mul_of_dvd_right (dvd_mul_right 2 _) _
    omega
  rw [hp0, map_zero]; exact Submodule.zero_mem ⊥

/-- Odd-degree vanishing of `bottTuGradedPiece` for arbitrary `Odd d`. -/
theorem bottTuGradedPiece_eq_bot_of_odd (k m : ℕ) {d : ℕ} (hd : Odd d) :
    bottTuGradedPiece R k m d = ⊥ := by
  obtain ⟨j, rfl⟩ := hd; exact bottTuGradedPiece_odd_eq_bot R k m j

instance instGradedMonoidBottTuGradedPiece (k m : ℕ) :
    SetLike.GradedMonoid (bottTuGradedPiece R k m) where
  one_mem := (mem_bottTuGradedPiece_iff R).mpr ⟨1, isWeightedHomogeneous_one R _, map_one _⟩
  mul_mem {i j} _ _ hx hy := by
    obtain ⟨p, hp, rfl⟩ := (mem_bottTuGradedPiece_iff R).mp hx
    obtain ⟨q, hq, rfl⟩ := (mem_bottTuGradedPiece_iff R).mp hy
    exact (mem_bottTuGradedPiece_iff R).mpr ⟨p * q, hp.mul hq, map_mul _ p q⟩

/-- **Internal direct-sum decomposition of `BottTuRing R k m`**. -/
theorem isInternal_bottTuGradedPiece (k m : ℕ) :
    DirectSum.IsInternal (bottTuGradedPiece R k m) := by
  let _ := MvPolynomial.weightedGradedAlgebra (R := R) (w := bottTuWeight k m)
  let W := MvPolynomial.weightedHomogeneousSubmodule R (bottTuWeight k m)
  let q := (Ideal.Quotient.mkₐ R (bottTuIdeal R k m)).toLinearMap
  have hW : DirectSum.IsInternal W := DirectSum.Decomposition.isInternal W
  have hI : (bottTuIdeal R k m).IsHomogeneous W := bottTuIdeal_isHomogeneous R k m
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · refine _root_.iSupIndep.map_of_ker_inf_iSup_le hW.submodule_iSupIndep q ?_
    intro p hp
    have hker : p ∈ bottTuIdeal R k m := by
      have hp' := LinearMap.mem_ker.mp hp.1
      change Ideal.Quotient.mk (bottTuIdeal R k m) p = 0 at hp'
      exact Ideal.Quotient.eq_zero_iff_mem.mp hp'
    rw [← MvPolynomial.sum_weightedHomogeneousComponent (bottTuWeight k m) p,
      finsum_eq_sum _ (MvPolynomial.weightedHomogeneousComponent_finsupp p)]
    refine Submodule.sum_mem _ fun d _ ↦ Submodule.mem_iSup_of_mem d ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      change Ideal.Quotient.mk (bottTuIdeal R k m)
        (MvPolynomial.weightedHomogeneousComponent (bottTuWeight k m) d p) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (MvPolynomial.weightedHomogeneousComponent_mem_of_mem R (bottTuWeight k m) hI hker d)
    · exact MvPolynomial.weightedHomogeneousComponent_mem (bottTuWeight k m) p d
  · have hpie : bottTuGradedPiece R k m = fun d ↦ (W d).map q := funext fun d ↦ by
      rw [bottTuGradedPiece_def]
    rw [hpie, ← Submodule.map_iSup, hW.submodule_iSup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top]
    exact Ideal.Quotient.mk_surjective

noncomputable instance instGradedAlgebraBottTuGradedPiece (k m : ℕ) :
    GradedAlgebra (bottTuGradedPiece R k m) :=
  (isInternal_bottTuGradedPiece R k m).gradedAlgebra

end WeightedGrading

/-! ### Section 4: Canonical Schubert-Ring Isomorphism, Freeness, and Rank -/

section SchubertIsomorphism

variable (R : Type*) [CommRing R]

private lemma mem_symSubalg_signed_esymm (k r : ℕ) :
    (-1 : MvPolynomial (Fin k) R) ^ r * MvPolynomial.esymm (Fin k) R r ∈
      symmetricSubalgebra (Fin k) R :=
  Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
    (MvPolynomial.esymm_isSymmetric _ _ _)

private noncomputable def bottTuToSymSubalgebra (k m : ℕ) :
    MvPolynomial (Fin k ⊕ Fin m) R →ₐ[R] symmetricSubalgebra (Fin k) R :=
  MvPolynomial.aeval <| Sum.elim
    (fun i : Fin k ↦ (-1 : R) ^ (i.val + 1) •
      (⟨MvPolynomial.esymm (Fin k) R (i.val + 1), MvPolynomial.esymm_isSymmetric (Fin k) R _⟩ :
        symmetricSubalgebra (Fin k) R))
    (fun j : Fin m ↦ MvPolynomial.hsymmSym R k (j.val + 1))

private lemma bottTuToSymSubalgebra_subGen (k m r : ℕ) :
    bottTuToSymSubalgebra R k m (bottTuSubGen R k m r) =
      (-1 : symmetricSubalgebra (Fin k) R) ^ r *
        ⟨MvPolynomial.esymm (Fin k) R r, MvPolynomial.esymm_isSymmetric (Fin k) R r⟩ := by
  apply Subtype.ext
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [bottTuSubGen_zero, MvPolynomial.esymm_zero]
  · by_cases hrk : r ≤ k
    · let i : Fin k := ⟨r - 1, by omega⟩
      rw [show (r : ℤ) = (i.val : ℤ) + 1 from by simp [i]; omega, bottTuSubGen_coe_fin,
        bottTuToSymSubalgebra, aeval_X, Sum.elim_inl]
      simp only [SetLike.val_smul, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
        NegMemClass.coe_neg, OneMemClass.coe_one, i]
      rw [show r - 1 + 1 = r by omega, Algebra.smul_def, algebraMap_eq, map_pow, map_neg, map_one]
    · have hes : MvPolynomial.esymm (Fin k) R r = 0 := by
        rw [MvPolynomial.esymm_eq_multiset_esymm,
          Multiset.esymm_of_card_lt (by simpa using not_le.mp hrk)]
      rw [bottTuSubGen_of_gt R k m (by omega), map_zero, ZeroMemClass.coe_zero,
        MulMemClass.coe_mul]
      change 0 = _ * MvPolynomial.esymm (Fin k) R r; rw [hes, mul_zero]

private lemma bottTuToSchubert_quotGen (k m s : ℕ) :
    Ideal.Quotient.mk (MvPolynomial.schubertIdeal R k m)
        (bottTuToSymSubalgebra R k m (bottTuQuotGen R k m s)) =
      MvPolynomial.specialSchubertClass R k m s := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [bottTuQuotGen_zero]
  · by_cases hsm : s ≤ m
    · let j : Fin m := ⟨s - 1, by omega⟩
      rw [show (s : ℤ) = (j.val : ℤ) + 1 from by simp [j]; omega, bottTuQuotGen_coe_fin,
        bottTuToSymSubalgebra, aeval_X, Sum.elim_inr]
      simp [MvPolynomial.specialSchubertClass_def, j]
    · rw [bottTuQuotGen_of_gt R k m (by omega), map_zero, map_zero,
        MvPolynomial.specialSchubertClass_of_gt (by omega)]

private noncomputable def bottTuToSchubertAlgHom (k m : ℕ) :
    BottTuRing R k m →ₐ[R] MvPolynomial.SchubertRing R k m :=
  liftBottTuAlgHom R
    ((Ideal.Quotient.mkₐ R (MvPolynomial.schubertIdeal R k m)).comp (bottTuToSymSubalgebra R k m))
    fun d hd1 _ ↦ by
      rw [AlgHom.comp_apply, bottTuRel_def, map_sum, map_sum, Ideal.Quotient.mkₐ_eq_mk]
      have hsub : ∀ x : ℕ × ℕ,
          Ideal.Quotient.mk (MvPolynomial.schubertIdeal R k m)
              (bottTuToSymSubalgebra R k m (bottTuSubGen R k m x.1 * bottTuQuotGen R k m x.2)) =
            Ideal.Quotient.mk (MvPolynomial.schubertIdeal R k m)
              ⟨MvPolynomial.hsymm (Fin k) R x.2 *
                  ((-1 : MvPolynomial (Fin k) R) ^ x.1 * MvPolynomial.esymm (Fin k) R x.1),
                Subalgebra.mul_mem _ (MvPolynomial.hsymm_isSymmetric _ _ _)
                  (mem_symSubalg_signed_esymm R k x.1)⟩ := fun x ↦ by
        rw [map_mul, map_mul, bottTuToSchubert_quotGen, MvPolynomial.specialSchubertClass_def,
          ← map_mul, bottTuToSymSubalgebra_subGen]
        congr 1; apply Subtype.ext
        change ((-1 : MvPolynomial (Fin k) R) ^ x.1 * MvPolynomial.esymm (Fin k) R x.1) *
          (MvPolynomial.hsymmSym R k x.2 : MvPolynomial (Fin k) R) = _
        rw [MvPolynomial.coe_hsymmSym, TauCeti.hsymmInt_natCast]; ring
      simp_rw [hsub, ← map_sum]
      have hid := TauCeti.sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin k) R d
      rw [ite_eq_right (by omega : d ≠ 0)] at hid
      have hzero : (∑ x ∈ Finset.antidiagonal d,
          (⟨MvPolynomial.hsymm (Fin k) R x.2 *
              ((-1 : MvPolynomial (Fin k) R) ^ x.1 * MvPolynomial.esymm (Fin k) R x.1),
            Subalgebra.mul_mem _ (MvPolynomial.hsymm_isSymmetric _ _ _)
              (mem_symSubalg_signed_esymm R k x.1)⟩ :
            symmetricSubalgebra (Fin k) R)) = 0 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← hid]
        exact Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (fun _ ↦ by simp [add_comm]) (fun _ _ ↦ rfl)
      rw [hzero, map_zero]

@[simp]
private lemma bottTuToSchubertAlgHom_mk (k m : ℕ) (p : MvPolynomial (Fin k ⊕ Fin m) R) :
    bottTuToSchubertAlgHom R k m (Ideal.Quotient.mk (bottTuIdeal R k m) p) =
      Ideal.Quotient.mk (MvPolynomial.schubertIdeal R k m) (bottTuToSymSubalgebra R k m p) := rfl

private noncomputable def symSubalgebraToBottTu (k m : ℕ) :
    symmetricSubalgebra (Fin k) R →ₐ[R] BottTuRing R k m :=
  (MvPolynomial.aeval fun i : Fin k ↦
      (-1 : R) ^ (i.val + 1) • bottTuSubClass R k m (i.val + 1)).comp
    (MvPolynomial.esymmAlgEquiv (Fin k) R (Fintype.card_fin k)).symm.toAlgHom

private lemma symSubalgebraToBottTu_esymm (k m r : ℕ) :
    symSubalgebraToBottTu R k m
        ⟨MvPolynomial.esymm (Fin k) R r, MvPolynomial.esymm_isSymmetric (Fin k) R r⟩ =
      (-1 : BottTuRing R k m) ^ r * bottTuSubClass R k m r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · have h1 : (⟨MvPolynomial.esymm (Fin k) R 0,
        MvPolynomial.esymm_isSymmetric (Fin k) R 0⟩ : symmetricSubalgebra (Fin k) R) = 1 :=
      Subtype.ext (by simp [MvPolynomial.esymm_zero])
    rw [h1, map_one, pow_zero, one_mul, Nat.cast_zero, bottTuSubClass_zero]
  · by_cases hrk : r ≤ k
    · let i : Fin k := ⟨r - 1, by omega⟩
      rw [show r = i.val + 1 from by simp [i]; omega, symSubalgebraToBottTu, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, MvPolynomial.esymmAlgEquiv_symm_apply, aeval_X]
      simp [Algebra.smul_def, map_pow, map_neg, map_one]
    · have h0 : (⟨MvPolynomial.esymm (Fin k) R r,
          MvPolynomial.esymm_isSymmetric (Fin k) R r⟩ : symmetricSubalgebra (Fin k) R) = 0 :=
        Subtype.ext (by
          change MvPolynomial.esymm (Fin k) R r = 0
          rw [MvPolynomial.esymm_eq_multiset_esymm,
            Multiset.esymm_of_card_lt (by simpa using not_le.mp hrk)])
      rw [h0, map_zero, bottTuSubClass_of_gt R k m (by omega), mul_zero]

private lemma symSubalgebraToBottTu_hsymmSym (k m d : ℕ) :
    symSubalgebraToBottTu R k m (MvPolynomial.hsymmSym R k d) = bottTuQuotClass R k m d := by
  let H : PowerSeries (BottTuRing R k m) :=
    PowerSeries.mk fun n ↦ symSubalgebraToBottTu R k m (MvPolynomial.hsymmSym R k n)
  let E : PowerSeries (BottTuRing R k m) := PowerSeries.mk fun n ↦ bottTuSubClass R k m n
  let Q : PowerSeries (BottTuRing R k m) := PowerSeries.mk fun n ↦ bottTuQuotClass R k m n
  have hEQ : E * Q = 1 := by
    ext n; rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]; simp only [E, Q, PowerSeries.coeff_mk]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [ite_eq_right hn0]
      exact sum_antidiagonal_bottTuSubClass_mul_bottTuQuotClass_eq_zero R k m
        (Nat.pos_of_ne_zero hn0)
  have hHE : H * E = 1 := by
    ext n; rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]; simp only [H, E, PowerSeries.coeff_mk]
    have hterm : ∀ x : ℕ × ℕ,
        symSubalgebraToBottTu R k m (MvPolynomial.hsymmSym R k x.1) * bottTuSubClass R k m x.2 =
          symSubalgebraToBottTu R k m (MvPolynomial.hsymmSym R k x.1 *
            ⟨(-1 : MvPolynomial (Fin k) R) ^ x.2 * MvPolynomial.esymm (Fin k) R x.2,
              mem_symSubalg_signed_esymm R k x.2⟩) := fun x ↦ by
      have heq : (⟨(-1 : MvPolynomial (Fin k) R) ^ x.2 * MvPolynomial.esymm (Fin k) R x.2,
          mem_symSubalg_signed_esymm R k x.2⟩ : symmetricSubalgebra (Fin k) R) =
          (-1 : symmetricSubalgebra (Fin k) R) ^ x.2 *
            ⟨MvPolynomial.esymm (Fin k) R x.2, MvPolynomial.esymm_isSymmetric (Fin k) R x.2⟩ :=
        Subtype.ext (by simp)
      rw [map_mul, heq, map_mul, map_pow, map_neg, map_one, symSubalgebraToBottTu_esymm,
        ← mul_assoc ((-1 : BottTuRing R k m) ^ x.2), ← pow_add, ← two_mul, pow_mul, neg_one_sq,
        one_pow, one_mul]
    simp_rw [hterm, ← map_sum]
    have hsum : (∑ x ∈ Finset.antidiagonal n, MvPolynomial.hsymmSym R k x.1 *
          ⟨(-1 : MvPolynomial (Fin k) R) ^ x.2 * MvPolynomial.esymm (Fin k) R x.2,
            mem_symSubalg_signed_esymm R k x.2⟩) = if n = 0 then 1 else 0 := by
      apply Subtype.ext
      have hid := TauCeti.sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin k) R n
      split_ifs with hn
      · subst hn; simp [MvPolynomial.hsymmSym_zero, MvPolynomial.esymm_zero]
      · rw [ite_eq_right hn] at hid
        simpa [MvPolynomial.coe_hsymmSym, TauCeti.hsymmInt_natCast] using hid
    rw [hsum]; split_ifs <;> simp
  have hHQ : H = Q := by rw [← mul_one H, ← hEQ, ← mul_assoc, hHE, one_mul]
  simpa [H, Q] using congrArg (PowerSeries.coeff d) hHQ

private noncomputable def schubertToBottTuAlgHom (k m : ℕ) :
    MvPolynomial.SchubertRing R k m →ₐ[R] BottTuRing R k m :=
  Ideal.Quotient.liftₐ (MvPolynomial.schubertIdeal R k m) (symSubalgebraToBottTu R k m)
    fun p hp ↦ by
    change symSubalgebraToBottTu R k m p = 0
    rw [MvPolynomial.schubertIdeal_def] at hp
    refine (Ideal.span_le (I := RingHom.ker (symSubalgebraToBottTu R k m).toRingHom)).mpr ?_ hp
    rintro _ ⟨d, hd, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      symSubalgebraToBottTu_hsymmSym, bottTuQuotClass_of_gt R k m (by omega)]

@[simp]
private lemma schubertToBottTuAlgHom_mk (k m : ℕ) (p : symmetricSubalgebra (Fin k) R) :
    schubertToBottTuAlgHom R k m (Ideal.Quotient.mk (MvPolynomial.schubertIdeal R k m) p) =
      symSubalgebraToBottTu R k m p := rfl

/-- **Canonical $R$-algebra isomorphism** `BottTuRing R k m ≃ₐ[R] MvPolynomial.SchubertRing R k m`,
sending $c_j(\mathcal{S}) \mapsto (-1)^j [e_j]$ and $c_l(\mathcal{Q}) \mapsto \sigma_l = [h_l]$. -/
noncomputable def bottTuEquivSchubertRing (k m : ℕ) :
    BottTuRing R k m ≃ₐ[R] MvPolynomial.SchubertRing R k m :=
  AlgEquiv.ofAlgHom (bottTuToSchubertAlgHom R k m) (schubertToBottTuAlgHom R k m)
    (by
      ext x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨p, rfl⟩ := (MvPolynomial.esymmAlgEquiv (Fin k) R (Fintype.card_fin k)).surjective q
      rw [← Ideal.Quotient.mkₐ_eq_mk R]
      refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_ :
        ((bottTuToSchubertAlgHom R k m).comp ((schubertToBottTuAlgHom R k m).comp
          ((Ideal.Quotient.mkₐ R (MvPolynomial.schubertIdeal R k m)).comp
            (MvPolynomial.esymmAlgEquiv (Fin k) R (Fintype.card_fin k)).toAlgHom))) =
        ((Ideal.Quotient.mkₐ R (MvPolynomial.schubertIdeal R k m)).comp
          (MvPolynomial.esymmAlgEquiv (Fin k) R (Fintype.card_fin k)).toAlgHom)) p
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.esymmAlgEquiv_apply,
        MvPolynomial.esymmAlgHom, aeval_X, Ideal.Quotient.mkₐ_eq_mk, schubertToBottTuAlgHom_mk,
        symSubalgebraToBottTu_esymm, map_mul, map_pow, map_neg, map_one, bottTuSubClass_def,
        bottTuToSchubertAlgHom_mk]
      have hgen := bottTuToSymSubalgebra_subGen R k m (i.val + 1)
      rw [hgen, map_mul, map_pow, map_neg, map_one, ← mul_assoc, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, one_mul])
    (bottTuRing_algHom_ext
      (fun i ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, bottTuSubClass_def, bottTuSubGen_coe_fin,
          bottTuToSchubertAlgHom_mk, bottTuToSymSubalgebra, aeval_X,
          Sum.elim_inl, ← Ideal.Quotient.mkₐ_eq_mk R, map_smul, Ideal.Quotient.mkₐ_eq_mk,
          ← Ideal.Quotient.mkₐ_eq_mk R, map_smul, Ideal.Quotient.mkₐ_eq_mk,
          schubertToBottTuAlgHom_mk, symSubalgebraToBottTu_esymm]
        simp [Algebra.smul_def, map_pow, map_neg, map_one, ← mul_assoc, ← pow_add, ← two_mul,
          pow_mul, bottTuSubClass_def, bottTuSubGen_coe_fin])
      (fun j ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, bottTuQuotClass_def, bottTuQuotGen_coe_fin,
          bottTuToSchubertAlgHom_mk, bottTuToSymSubalgebra, aeval_X,
          Sum.elim_inr, schubertToBottTuAlgHom_mk,
          show ((j.val : ℤ) + 1) = ((j.val + 1 : ℕ) : ℤ) by push_cast; rfl,
          symSubalgebraToBottTu_hsymmSym, bottTuQuotClass_def]
        push_cast; rw [bottTuQuotGen_coe_fin]))

/-- Forward action of `bottTuEquivSchubertRing` on `bottTuSubClass R k m (i.val + 1)`. -/
@[simp]
theorem bottTuEquivSchubertRing_bottTuSubClass_coe_fin (k m : ℕ) (i : Fin k) :
    bottTuEquivSchubertRing R k m (bottTuSubClass R k m (i.val + 1)) =
      (-1 : R) ^ (i.val + 1) •
        Ideal.Quotient.mk (MvPolynomial.schubertIdeal R k m)
          ⟨MvPolynomial.esymm (Fin k) R (i.val + 1),
            MvPolynomial.esymm_isSymmetric (Fin k) R (i.val + 1)⟩ := by
  change bottTuToSchubertAlgHom R k m (Ideal.Quotient.mk _ (bottTuSubGen R k m (i.val + 1))) = _
  rw [bottTuSubGen_coe_fin, bottTuToSchubertAlgHom_mk, bottTuToSymSubalgebra, aeval_X,
    Sum.elim_inl]
  rfl

/-- Forward action of `bottTuEquivSchubertRing` on `bottTuQuotClass R k m (j.val + 1)`. -/
@[simp]
theorem bottTuEquivSchubertRing_bottTuQuotClass_coe_fin (k m : ℕ) (j : Fin m) :
    bottTuEquivSchubertRing R k m (bottTuQuotClass R k m (j.val + 1)) =
      MvPolynomial.specialSchubertClass R k m (j.val + 1) := by
  change bottTuToSchubertAlgHom R k m (Ideal.Quotient.mk _ (bottTuQuotGen R k m (j.val + 1))) = _
  rw [bottTuQuotGen_coe_fin, bottTuToSchubertAlgHom_mk, bottTuToSymSubalgebra, aeval_X,
    Sum.elim_inr, MvPolynomial.specialSchubertClass_def]

/-- Inverse action of `bottTuEquivSchubertRing` on `[e_{i+1}]`. -/
@[simp]
theorem bottTuEquivSchubertRing_symm_mk_esymm (k m : ℕ) (i : Fin k) :
    (bottTuEquivSchubertRing R k m).symm
        (Ideal.Quotient.mk (MvPolynomial.schubertIdeal R k m)
          ⟨MvPolynomial.esymm (Fin k) R (i.val + 1),
            MvPolynomial.esymm_isSymmetric (Fin k) R (i.val + 1)⟩) =
      (-1 : R) ^ (i.val + 1) • bottTuSubClass R k m (i.val + 1) := by
  rw [AlgEquiv.symm_apply_eq, map_smul, bottTuEquivSchubertRing_bottTuSubClass_coe_fin,
    smul_smul, ← mul_pow]
  simp

/-- Inverse action of `bottTuEquivSchubertRing` on $\sigma_d$ ($d \in \mathbb{Z}$). -/
@[simp]
theorem bottTuEquivSchubertRing_symm_specialSchubertClass (k m : ℕ) (d : ℤ) :
    (bottTuEquivSchubertRing R k m).symm (MvPolynomial.specialSchubertClass R k m d) =
      bottTuQuotClass R k m d := by
  rcases lt_or_ge d 0 with hd | hd
  · rw [MvPolynomial.specialSchubertClass_of_neg k m hd, map_zero,
      bottTuQuotClass_of_neg R k m hd]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    change schubertToBottTuAlgHom R k m (MvPolynomial.specialSchubertClass R k m n) = _
    rw [MvPolynomial.specialSchubertClass_def, schubertToBottTuAlgHom_mk]
    exact symSubalgebraToBottTu_hsymmSym R k m n

/-- Forward action of `bottTuEquivSchubertRing` on `bottTuQuotClass R k m s` ($s \in \mathbb{Z}$).
-/
theorem bottTuEquivSchubertRing_bottTuQuotClass (k m : ℕ) (s : ℤ) :
    bottTuEquivSchubertRing R k m (bottTuQuotClass R k m s) =
      MvPolynomial.specialSchubertClass R k m s :=
  (AlgEquiv.eq_symm_apply (bottTuEquivSchubertRing R k m)).mp
    (bottTuEquivSchubertRing_symm_specialSchubertClass R k m s).symm

/-- Forward action of `bottTuEquivSchubertRing` on `bottTuSubClass R k m r` ($r \in \mathbb{N}$).
-/
theorem bottTuEquivSchubertRing_bottTuSubClass_nat (k m r : ℕ) :
    bottTuEquivSchubertRing R k m (bottTuSubClass R k m r) =
      (-1 : R) ^ r •
        Ideal.Quotient.mk (MvPolynomial.schubertIdeal R k m)
          ⟨MvPolynomial.esymm (Fin k) R r, MvPolynomial.esymm_isSymmetric (Fin k) R r⟩ := by
  change bottTuToSchubertAlgHom R k m (Ideal.Quotient.mk _ (bottTuSubGen R k m r)) = _
  rw [bottTuToSchubertAlgHom_mk, bottTuToSymSubalgebra_subGen, map_mul, map_pow, map_neg,
    map_one]
  simp [Algebra.smul_def, map_pow, map_neg, map_one]

/-- **Grading compatibility of `bottTuEquivSchubertRing`**: the degree-$2j$ Bott–Tu graded piece
maps onto the $R$-span of Schubert classes $\sigma_\lambda$ with $|\lambda| = j$. -/
theorem map_bottTuGradedPiece_bottTuEquivSchubertRing (k m j : ℕ) :
    (bottTuGradedPiece R k m (2 * j)).map (bottTuEquivSchubertRing R k m).toLinearMap =
      Submodule.span R
        {x | ∃ lam : YoungDiagram.BoxDiagram k m, lam.1.card = j ∧
          x = MvPolynomial.schubertClass R k m lam.1} := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := (mem_bottTuGradedPiece_iff R).mp hx
    have hp' : p.IsWeightedHomogeneous (Sum.elim (fun i : Fin k ↦ i.val + 1)
        (fun l : Fin m ↦ l.val + 1)) j := fun c hc ↦ by
      have hw := hp hc
      have h2 : Finsupp.weight (bottTuWeight k m) c =
          2 * Finsupp.weight (Sum.elim (fun i : Fin k ↦ i.val + 1)
            (fun l : Fin m ↦ l.val + 1)) c := by
        simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rcases v with i | l <;> simp <;> ring
      omega
    have hsym_hom : ((bottTuToSymSubalgebra R k m p : MvPolynomial (Fin k) R)).IsHomogeneous j := by
      let g : Fin k ⊕ Fin m → MvPolynomial (Fin k) R := Sum.elim
        (fun i : Fin k ↦ (-1 : R) ^ (i.val + 1) • MvPolynomial.esymm (Fin k) R (i.val + 1))
        (fun l : Fin m ↦ MvPolynomial.hsymm (Fin k) R (l.val + 1))
      have hval : (bottTuToSymSubalgebra R k m p : MvPolynomial (Fin k) R) =
          MvPolynomial.aeval g p := by
        have hcomp : (Subalgebra.val (symmetricSubalgebra (Fin k) R)).comp
            (bottTuToSymSubalgebra R k m) = MvPolynomial.aeval g := by
          apply MvPolynomial.algHom_ext; rintro (i | l)
          · simp [bottTuToSymSubalgebra, g]
          · simp only [AlgHom.comp_apply, Subalgebra.val_apply, bottTuToSymSubalgebra, aeval_X,
              Sum.elim_inr, MvPolynomial.coe_hsymmSym, g]
            rw [show ((l.val : ℤ) + 1) = ((l.val + 1 : ℕ) : ℤ) by push_cast; rfl,
              TauCeti.hsymmInt_natCast]
        exact DFunLike.congr_fun hcomp p
      rw [hval]
      let _ := MvPolynomial.gradedAlgebra (σ := Fin k) (R := R)
      exact hp'.aeval_mem (𝒜 := MvPolynomial.homogeneousSubmodule (Fin k) R) fun v ↦ by
        rcases v with i | l
        · exact (MvPolynomial.homogeneousSubmodule (Fin k) R (i.val + 1)).smul_mem _
            (MvPolynomial.isHomogeneous_esymm (i.val + 1))
        · exact MvPolynomial.isHomogeneous_hsymm (l.val + 1)
    let q := bottTuToSymSubalgebra R k m p
    have hcomp_eq : q =
        ∑ μ ∈ ((MvPolynomial.schurSymBasis R k).repr q).support with μ.1.card = j,
          ((MvPolynomial.schurSymBasis R k).repr q) μ • MvPolynomial.schurSym R k μ.1 := by
      apply Subtype.ext
      have hsum : (q : MvPolynomial (Fin k) R) =
          ∑ μ ∈ ((MvPolynomial.schurSymBasis R k).repr q).support,
            ((MvPolynomial.schurSymBasis R k).repr q) μ • TauCeti.diagramSchurPoly k R μ.1 := by
        have hrepr := congrArg (Subalgebra.val (symmetricSubalgebra (Fin k) R))
          ((MvPolynomial.schurSymBasis R k).linearCombination_repr q).symm
        rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hrepr
        refine hrepr.trans (Finset.sum_congr rfl fun μ _ ↦ ?_)
        rw [map_smul, MvPolynomial.schurSymBasis_apply, Subalgebra.val_apply,
          MvPolynomial.coe_schurSym]
      rw [← MvPolynomial.homogeneousComponent_eq_self hsym_hom, hsum, map_sum,
        AddSubmonoidClass.coe_finsetSum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [map_smul, MvPolynomial.homogeneousComponent_of_mem TauCeti.isHomogeneous_diagramSchurPoly]
      by_cases hj : μ.1.card = j
      · simp [hj, SetLike.val_smul, MvPolynomial.coe_schurSym]
      · simp [hj, Ne.symm hj]
    have hq_eq : bottTuEquivSchubertRing R k m (Ideal.Quotient.mk (bottTuIdeal R k m) p) =
        Ideal.Quotient.mk (MvPolynomial.schubertIdeal R k m) q :=
      bottTuToSchubertAlgHom_mk R k m p
    rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply, hq_eq, hcomp_eq,
      ← Ideal.Quotient.mkₐ_eq_mk R, map_sum]
    refine Submodule.sum_mem _ fun μ hμ ↦ ?_
    rw [map_smul, Ideal.Quotient.mkₐ_eq_mk, ← MvPolynomial.schubertClass_def]
    by_cases hbox : μ.1.FitsInBox k m
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨μ.1, hbox⟩, (Finset.mem_filter.mp hμ).2, rfl⟩)
    · rw [MvPolynomial.schubertClass_eq_zero_of_not_fitsInBox hbox, smul_zero]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨lam, rfl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_map]
    refine ⟨(bottTuEquivSchubertRing R k m).symm (MvPolynomial.schubertClass R k m lam.1),
      ?_, AlgEquiv.apply_symm_apply _ _⟩
    rw [MvPolynomial.schubertClass_eq_det_specialSchubertClass R lam, Matrix.det_apply', map_sum]
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    rw [map_mul, map_intCast, ← zsmul_eq_mul]
    refine zsmul_mem ?_ _
    simp only [map_prod, Matrix.of_apply, bottTuEquivSchubertRing_symm_specialSchubertClass]
    by_cases hneg : ∃ a : Fin k, (lam.1.rowLen (σ a).val : ℤ) - (σ a : ℕ) + (a : ℕ) < 0
    · obtain ⟨a, ha⟩ := hneg
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (bottTuQuotClass_of_neg R k m ha)]
      exact Submodule.zero_mem _
    · push Not at hneg
      have hsum : ∑ a : Fin k, 2 * ((lam.1.rowLen (σ a).val : ℤ) - (σ a : ℕ) + (a : ℕ)).toNat =
          2 * lam.1.card := by
        have hz : (∑ a : Fin k, ((lam.1.rowLen (σ a).val : ℤ) - (σ a : ℕ) + (a : ℕ)).toNat : ℕ) =
            lam.1.card := by
          apply Int.natCast_inj.mp
          rw [Nat.cast_sum]
          simp_rw [Int.toNat_of_nonneg (hneg _)]
          have hσ : ∑ a : Fin k, ((σ a : ℕ) : ℤ) = ∑ a : Fin k, ((a : ℕ) : ℤ) :=
            Equiv.sum_comp σ fun x : Fin k ↦ ((x : ℕ) : ℤ)
          have hcard : ∑ a : Fin k, (lam.1.rowLen (σ a).val : ℤ) = (lam.1.card : ℤ) := by
            rw [Equiv.sum_comp σ fun x : Fin k ↦ (lam.1.rowLen x.val : ℤ)]
            norm_cast
            rw [YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le,
              ← Fin.sum_univ_eq_sum_range (fun a ↦ lam.1.rowLen a) k]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hσ, hcard, sub_add_cancel]
        rw [← Finset.mul_sum, hz]
      rw [← hsum]
      exact SetLike.prod_mem_graded _ _ _ fun a _ ↦
        bottTuQuotClass_mem_bottTuGradedPiece R k m (hneg a)

/-- Above top cohomological degree $2km$, `bottTuGradedPiece R k m d` vanishes. -/
theorem bottTuGradedPiece_eq_bot_of_gt (k m : ℕ) {d : ℕ} (hd : 2 * (k * m) < d) :
    bottTuGradedPiece R k m d = ⊥ := by
  rcases Nat.even_or_odd d with ⟨j, rfl⟩ | hodd
  · rw [← two_mul] at hd ⊢
    have hmap : (bottTuGradedPiece R k m (2 * j)).map (bottTuEquivSchubertRing R k m).toLinearMap =
        ⊥ := by
      rw [map_bottTuGradedPiece_bottTuEquivSchubertRing, Submodule.span_eq_bot]
      rintro _ ⟨lam, hcard, rfl⟩
      have hle : lam.1.card ≤ k * m := by
        calc lam.1.card ≤ (YoungDiagram.BoxDiagram.boxTop k m).1.card :=
            Finset.card_le_card lam.le_boxTop
          _ = k * m := YoungDiagram.BoxDiagram.card_boxTop k m
      omega
    rw [eq_bot_iff]; intro x hx
    have hx' : bottTuEquivSchubertRing R k m x ∈ (⊥ : Submodule R _) :=
      hmap ▸ Submodule.mem_map_of_mem hx
    rw [Submodule.mem_bot] at hx'
    exact ((bottTuEquivSchubertRing R k m).injective (hx'.trans (map_zero _).symm)).symm ▸
      Submodule.zero_mem _
  · exact bottTuGradedPiece_eq_bot_of_odd R k m hodd

/-- The Schubert $R$-module basis of `BottTuRing R k m`. -/
noncomputable def bottTuBasis (k m : ℕ) :
    Module.Basis (YoungDiagram.BoxDiagram k m) R (BottTuRing R k m) :=
  (MvPolynomial.schubertBasis R k m).map (bottTuEquivSchubertRing R k m).symm.toLinearEquiv

/-- Evaluates `bottTuBasis R k m` at `lam`. -/
@[simp]
theorem bottTuBasis_apply (k m : ℕ) (lam : YoungDiagram.BoxDiagram k m) :
    bottTuBasis R k m lam =
      (bottTuEquivSchubertRing R k m).symm (MvPolynomial.schubertClass R k m lam.1) := by
  simp [bottTuBasis]

instance instModuleFreeBottTuRing (k m : ℕ) : Module.Free R (BottTuRing R k m) :=
  Module.Free.of_basis (bottTuBasis R k m)

instance instModuleFiniteBottTuRing (k m : ℕ) : Module.Finite R (BottTuRing R k m) :=
  Module.Finite.of_basis (bottTuBasis R k m)

/-- Over any ring $R$ with `StrongRankCondition R`, `BottTuRing R k m` has rank $\binom{k+m}{k}$.
-/
theorem finrank_bottTuRing [StrongRankCondition R] (k m : ℕ) :
    Module.finrank R (BottTuRing R k m) = (k + m).choose k := by
  rw [Module.finrank_eq_card_basis (bottTuBasis R k m), YoungDiagram.BoxDiagram.card_boxDiagram]

/-- Over any nontrivial commutative ring $R$, `MvPolynomial.SchubertRing R k m` is nontrivial. -/
theorem nontrivial_schubertRing [Nontrivial R] (k m : ℕ) :
    Nontrivial (MvPolynomial.SchubertRing R k m) := by
  let botBox : YoungDiagram.BoxDiagram k m := ⟨⊥, YoungDiagram.fitsInBox_bot k m⟩
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have hcoord := congrArg (fun x ↦ (MvPolynomial.schubertBasis R k m).repr x botBox) h
  have h1 : (MvPolynomial.schubertBasis R k m).repr (1 : MvPolynomial.SchubertRing R k m)
      botBox = 1 := by
    have hbot : (1 : MvPolynomial.SchubertRing R k m) =
        MvPolynomial.schubertBasis R k m botBox := by
      rw [MvPolynomial.schubertBasis_apply]; simp [botBox]
    rw [hbot, Module.Basis.repr_self, Finsupp.single_eq_same]
  have h0 : (MvPolynomial.schubertBasis R k m).repr (0 : MvPolynomial.SchubertRing R k m)
      botBox = 0 := by rw [LinearEquiv.map_zero, Finsupp.zero_apply]
  rw [h1, h0] at hcoord
  exact one_ne_zero hcoord

/-- Over any nontrivial commutative ring $R$, `BottTuRing R k m` is nontrivial. -/
theorem nontrivial_bottTuRing [Nontrivial R] (k m : ℕ) : Nontrivial (BottTuRing R k m) :=
  let _ := nontrivial_schubertRing R k m
  (bottTuEquivSchubertRing R k m).symm.injective.nontrivial

end SchubertIsomorphism

/-! ### Section 5: Infinite-Ambient Limit Presentation from Symmetric Functions -/

section SymmetricLimit

variable (R : Type*) [CommRing R]

private lemma isSymmetric_specialization (k : ℕ) (f : TauCeti.SymmetricFunction R) :
    (TauCeti.SymmetricFunction.specialization R k f).IsSymmetric := by
  induction f using DirectSum.induction_on with
  | zero => rw [map_zero]; exact MvPolynomial.IsSymmetric.zero
  | of n g =>
    rw [TauCeti.SymmetricFunction.specialization_of]
    exact (TauCeti.mem_symmetricHomogeneousSubmodule.mp
      (TauCeti.stableSymmetricProj R n k g).2).1
  | add x y hx hy => rw [map_add]; exact hx.add hy

private noncomputable def specializationToSymSubalgebra (k : ℕ) :
    TauCeti.SymmetricFunction R →ₐ[R] symmetricSubalgebra (Fin k) R where
  toFun f := ⟨TauCeti.SymmetricFunction.specialization R k f, isSymmetric_specialization R k f⟩
  map_one' := Subtype.ext (map_one (TauCeti.SymmetricFunction.specialization R k))
  map_mul' _ _ := Subtype.ext (map_mul (TauCeti.SymmetricFunction.specialization R k) _ _)
  map_zero' := Subtype.ext (map_zero (TauCeti.SymmetricFunction.specialization R k))
  map_add' _ _ := Subtype.ext (map_add (TauCeti.SymmetricFunction.specialization R k) _ _)
  commutes' r := Subtype.ext ((TauCeti.SymmetricFunction.specialization R k).commutes r)

/-- The canonical $R$-algebra homomorphism $\Lambda_R \to \mathcal{S}_{k, m}(R)$ from symmetric
functions sending $h_{r+1} \mapsto \sigma_{r+1}$. -/
noncomputable def symmetricFunctionToSchubertRing (k m : ℕ) :
    TauCeti.SymmetricFunction R →ₐ[R] MvPolynomial.SchubertRing R k m :=
  (MvPolynomial.aeval fun r : ℕ ↦ MvPolynomial.specialSchubertClass R k m (r + 1)).comp
    (TauCeti.SymmetricFunction.hsymmAlgEquiv R).symm.toAlgHom

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.symmetricFunctionToSchubertRing`. -/
theorem symmetricFunctionToSchubertRing_def (k m : ℕ) :
    symmetricFunctionToSchubertRing R k m =
      (MvPolynomial.aeval fun r : ℕ ↦ MvPolynomial.specialSchubertClass R k m (r + 1)).comp
        (TauCeti.SymmetricFunction.hsymmAlgEquiv R).symm.toAlgHom := by rfl

private theorem symmetricFunctionToSchubertRing_eq_specialization (k m : ℕ) :
    symmetricFunctionToSchubertRing R k m =
      (Ideal.Quotient.mkₐ R (MvPolynomial.schubertIdeal R k m)).comp
        (specializationToSymSubalgebra R k) := by
  refine TauCeti.SymmetricFunction.algHom_ext_hsymm fun r ↦ ?_
  rw [symmetricFunctionToSchubertRing_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    TauCeti.SymmetricFunction.hsymmAlgEquiv_symm_of_stableHsymm, aeval_X,
    AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.specialSchubertClass_def]
  congr 1; apply Subtype.ext
  change _ = TauCeti.SymmetricFunction.specialization R k
    (DirectSum.of _ (r + 1) (TauCeti.stableHsymm R (r + 1)))
  rw [TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableHsymm,
    MvPolynomial.coe_hsymmSym, show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by push_cast; rfl,
    TauCeti.hsymmInt_natCast]

/-- `symmetricFunctionToSchubertRing` sends $h_d$ to $\sigma_d$. -/
@[simp]
theorem symmetricFunctionToSchubertRing_of_stableHsymm (k m d : ℕ) :
    symmetricFunctionToSchubertRing R k m (DirectSum.of _ d (TauCeti.stableHsymm R d)) =
      MvPolynomial.specialSchubertClass R k m d := by
  rw [symmetricFunctionToSchubertRing_eq_specialization, AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.specialSchubertClass_def]
  congr 1; apply Subtype.ext
  change TauCeti.SymmetricFunction.specialization R k
    (DirectSum.of _ d (TauCeti.stableHsymm R d)) = _
  rw [TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableHsymm,
    MvPolynomial.coe_hsymmSym, TauCeti.hsymmInt_natCast]

/-- `symmetricFunctionToSchubertRing` sends $e_r$ to $[e_r]$. -/
@[simp]
theorem symmetricFunctionToSchubertRing_of_stableEsymm (k m r : ℕ) :
    symmetricFunctionToSchubertRing R k m (DirectSum.of _ r (TauCeti.stableEsymm R r)) =
      Ideal.Quotient.mk (MvPolynomial.schubertIdeal R k m)
        ⟨MvPolynomial.esymm (Fin k) R r, MvPolynomial.esymm_isSymmetric (Fin k) R r⟩ := by
  rw [symmetricFunctionToSchubertRing_eq_specialization, AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk]
  congr 1; apply Subtype.ext
  change TauCeti.SymmetricFunction.specialization R k
    (DirectSum.of _ r (TauCeti.stableEsymm R r)) = _
  rw [TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableEsymm]

/-- `symmetricFunctionToSchubertRing` sends $s_\mu$ ($\mu \vdash n$) to $\sigma_\mu$. -/
@[simp]
theorem symmetricFunctionToSchubertRing_of_stableSchur (k m : ℕ) {n : ℕ} (μ : n.Partition) :
    symmetricFunctionToSchubertRing R k m (DirectSum.of _ n (TauCeti.stableSchur R μ)) =
      MvPolynomial.schubertClass R k m (YoungDiagram.ofPartition μ) := by
  rw [symmetricFunctionToSchubertRing_eq_specialization, AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.schubertClass_def]
  congr 1; apply Subtype.ext
  change TauCeti.SymmetricFunction.specialization R k
    (DirectSum.of _ n (TauCeti.stableSchur R μ)) = _
  rw [TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableSchur,
    MvPolynomial.coe_schurSym, TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]

/-- Surjectivity of `symmetricFunctionToSchubertRing R k m`. -/
theorem symmetricFunctionToSchubertRing_surjective (k m : ℕ) :
    Function.Surjective (symmetricFunctionToSchubertRing R k m) := by
  classical
  intro y
  let b := MvPolynomial.schubertBasis R k m
  refine ⟨∑ lam : YoungDiagram.BoxDiagram k m, b.repr y lam •
      DirectSum.of _ lam.1.card (TauCeti.stableSchur R (lam.1.toPartition rfl)), ?_⟩
  rw [map_sum]; conv_rhs => rw [← b.sum_repr y]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [map_smul, symmetricFunctionToSchubertRing_of_stableSchur,
    YoungDiagram.ofPartition_toPartition, MvPolynomial.schubertBasis_apply]

/-- The canonical surjective $R$-algebra homomorphism $\Lambda_R \to \mathrm{BottTuRing}\,R\,k\,m$.
-/
noncomputable def symmetricFunctionToBottTuRing (k m : ℕ) :
    TauCeti.SymmetricFunction R →ₐ[R] BottTuRing R k m :=
  (bottTuEquivSchubertRing R k m).symm.toAlgHom.comp (symmetricFunctionToSchubertRing R k m)

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.symmetricFunctionToBottTuRing`. -/
theorem symmetricFunctionToBottTuRing_def (k m : ℕ) :
    symmetricFunctionToBottTuRing R k m =
      (bottTuEquivSchubertRing R k m).symm.toAlgHom.comp
        (symmetricFunctionToSchubertRing R k m) := by rfl

/-- `symmetricFunctionToBottTuRing` sends $h_d$ to $c_d(\mathcal{Q})$. -/
@[simp]
theorem symmetricFunctionToBottTuRing_of_stableHsymm (k m d : ℕ) :
    symmetricFunctionToBottTuRing R k m (DirectSum.of _ d (TauCeti.stableHsymm R d)) =
      bottTuQuotClass R k m d := by
  rw [symmetricFunctionToBottTuRing_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    symmetricFunctionToSchubertRing_of_stableHsymm,
    bottTuEquivSchubertRing_symm_specialSchubertClass]

/-- `symmetricFunctionToBottTuRing` sends $e_{i+1}$ to $(-1)^{i+1} c_{i+1}(\mathcal{S})$. -/
@[simp]
theorem symmetricFunctionToBottTuRing_of_stableEsymm_coe_fin (k m : ℕ) (i : Fin k) :
    symmetricFunctionToBottTuRing R k m
        (DirectSum.of _ (i.val + 1) (TauCeti.stableEsymm R (i.val + 1))) =
      (-1 : R) ^ (i.val + 1) • bottTuSubClass R k m (i.val + 1) := by
  rw [symmetricFunctionToBottTuRing_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    symmetricFunctionToSchubertRing_of_stableEsymm, bottTuEquivSchubertRing_symm_mk_esymm]

/-- Surjectivity of `symmetricFunctionToBottTuRing R k m`. -/
theorem symmetricFunctionToBottTuRing_surjective (k m : ℕ) :
    Function.Surjective (symmetricFunctionToBottTuRing R k m) :=
  (bottTuEquivSchubertRing R k m).symm.surjective.comp
    (symmetricFunctionToSchubertRing_surjective R k m)

end SymmetricLimit

/-! ### Section 6: Unmarked Base-Case and Non-Vacuity Witnesses -/

section Witnesses

variable (R : Type*) [CommRing R]

private noncomputable def bottTuToProjPoly (m : ℕ) :
    MvPolynomial (Fin 1 ⊕ Fin m) R →ₐ[R]
      Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ (m + 1)} :=
  MvPolynomial.aeval <| Sum.elim
    (fun _ : Fin 1 ↦
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ (m + 1)}) (-Polynomial.X))
    (fun j : Fin m ↦
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ (m + 1)})
        (Polynomial.X ^ (j.val + 1)))

private lemma bottTuToProjPoly_subGen_one (m : ℕ) :
    bottTuToProjPoly R m (bottTuSubGen R 1 m 1) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ (m + 1)}) (-Polynomial.X) := by
  rw [show (1 : ℤ) = ((0 : Fin 1).val : ℤ) + 1 from rfl, bottTuSubGen_coe_fin,
    bottTuToProjPoly, aeval_X, Sum.elim_inl]

private lemma bottTuToProjPoly_quotGen (m d : ℕ) (hd : d ≤ m) :
    bottTuToProjPoly R m (bottTuQuotGen R 1 m d) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ (m + 1)})
        (Polynomial.X ^ d) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · let j : Fin m := ⟨d - 1, by omega⟩
    rw [show (d : ℤ) = (j.val : ℤ) + 1 from by simp [j]; omega, bottTuQuotGen_coe_fin,
      bottTuToProjPoly, aeval_X, Sum.elim_inr]
    simp [j, show d - 1 + 1 = d by omega]

private lemma neg_bottTuSubClass_one_pow (m d : ℕ) (hd : d ≤ m + 1) :
    (-bottTuSubClass R 1 m 1) ^ d = bottTuQuotClass R 1 m d := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hsum := sum_antidiagonal_bottTuSubClass_mul_bottTuQuotClass_eq_zero R 1 m
      (d := k + 1) (Nat.succ_pos k)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ bottTuSubClass R 1 m a * bottTuQuotClass R 1 m b),
      Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
    have hrest : ∑ x ∈ Finset.range k,
        bottTuSubClass R 1 m (x + 2 : ℕ) * bottTuQuotClass R 1 m (k + 1 - (x + 2) : ℕ) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [bottTuSubClass_of_gt R 1 m (by omega), zero_mul]
    rw [show ∑ x ∈ Finset.range k,
          bottTuSubClass R 1 m ↑(x + 1 + 1) * bottTuQuotClass R 1 m ↑(k + 1 - (x + 1 + 1)) =
        ∑ x ∈ Finset.range k,
          bottTuSubClass R 1 m (x + 2 : ℕ) * bottTuQuotClass R 1 m (k + 1 - (x + 2) : ℕ) from
        Finset.sum_congr rfl fun _ _ ↦ rfl, hrest, zero_add] at hsum
    simp only [Nat.cast_zero, bottTuSubClass_zero, Nat.sub_zero, one_mul,
      Nat.add_sub_add_right] at hsum
    have hgoal : bottTuQuotClass R 1 m (k + 1 : ℕ) =
        (-bottTuSubClass R 1 m 1) * bottTuQuotClass R 1 m k := by
      rw [neg_mul]; exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using hsum)
    rw [Nat.cast_add, Nat.cast_one] at hgoal
    rw [Nat.cast_add, Nat.cast_one, hgoal, pow_succ', ih (by omega)]

private noncomputable def bottTuToProjAlgHom (m : ℕ) :
    BottTuRing R 1 m →ₐ[R] Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ (m + 1)} :=
  liftBottTuAlgHom R (bottTuToProjPoly R m) fun d hd1 _ ↦ by
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    subst hk_eq
    rw [bottTuRel_def, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ bottTuSubGen R 1 m a * bottTuQuotGen R 1 m b),
      Finset.sum_range_succ', Finset.sum_range_succ', map_add, map_add, map_sum]
    have hrest : ∑ x ∈ Finset.range k,
        bottTuToProjPoly R m
          (bottTuSubGen R 1 m ↑(x + 1 + 1) * bottTuQuotGen R 1 m ↑(k + 1 - (x + 1 + 1))) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [map_mul, bottTuSubGen_of_gt R 1 m (by omega), map_zero, zero_mul]
    rw [show k.succ = k + 1 from rfl, hrest, zero_add, Nat.cast_zero, bottTuSubGen_zero, one_mul,
      Nat.sub_zero, Nat.add_sub_add_right, Nat.sub_zero, map_mul, Nat.cast_one,
      bottTuToProjPoly_subGen_one, bottTuToProjPoly_quotGen R m k (by omega)]
    by_cases hk : k + 1 ≤ m
    · rw [bottTuToProjPoly_quotGen R m (k + 1) hk, ← map_mul, ← map_add]
      have hpow : -(Polynomial.X : Polynomial R) * Polynomial.X ^ k +
          Polynomial.X ^ (k + 1) = 0 := by rw [pow_succ']; ring
      rw [hpow, map_zero]
    · have hkm : k = m := by omega
      rw [hkm, bottTuQuotGen_of_gt R 1 m (by omega), map_zero, add_zero, ← map_mul]
      have hneg : -(Polynomial.X : Polynomial R) * Polynomial.X ^ m = -(Polynomial.X ^ (m + 1)) :=
        by rw [pow_succ']; ring
      rw [hneg, map_neg, neg_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl

@[simp]
private lemma bottTuToProjAlgHom_mk (m : ℕ) (p : MvPolynomial (Fin 1 ⊕ Fin m) R) :
    bottTuToProjAlgHom R m (Ideal.Quotient.mk (bottTuIdeal R 1 m) p) =
      bottTuToProjPoly R m p := rfl

private noncomputable def projToBottTuAlgHom (m : ℕ) :
    Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ (m + 1)} →ₐ[R] BottTuRing R 1 m :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial R) ^ (m + 1)})
    (Polynomial.aeval (-bottTuSubClass R 1 m 1)) fun p hp ↦ by
      change Polynomial.aeval (-bottTuSubClass R 1 m 1) p = 0
      refine (Ideal.span_le (I := RingHom.ker
        (Polynomial.aeval (-bottTuSubClass R 1 m 1)).toRingHom)).mpr ?_ hp
      rintro _ rfl
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow,
        Polynomial.aeval_X, neg_bottTuSubClass_one_pow R m (m + 1) le_rfl]
      exact bottTuQuotClass_of_gt R 1 m (by omega)

@[simp]
private lemma projToBottTuAlgHom_mk (m : ℕ) (p : Polynomial R) :
    projToBottTuAlgHom R m
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ (m + 1)}) p) =
      Polynomial.aeval (-bottTuSubClass R 1 m 1) p := rfl

/-- **Projective-space base case ($k = 1$)**: `BottTuRing R 1 m ≃ₐ[R] R[X]/(X^{m+1})`. -/
noncomputable def bottTuRingEquivProjective (m : ℕ) :
    BottTuRing R 1 m ≃ₐ[R] Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ (m + 1)} :=
  let I := Ideal.span {(Polynomial.X : Polynomial R) ^ (m + 1)}
  AlgEquiv.ofAlgHom (bottTuToProjAlgHom R m) (projToBottTuAlgHom R m)
    (by
      ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [← Ideal.Quotient.mkₐ_eq_mk R]
      refine DFunLike.congr_fun (Polynomial.algHom_ext ?_ :
        ((bottTuToProjAlgHom R m).comp ((projToBottTuAlgHom R m).comp
          (Ideal.Quotient.mkₐ R I))) = Ideal.Quotient.mkₐ R I) p
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, projToBottTuAlgHom_mk,
        Polynomial.aeval_X, map_neg, bottTuSubClass_def, bottTuToProjAlgHom_mk,
        bottTuToProjPoly_subGen_one, map_neg, neg_neg])
    (bottTuRing_algHom_ext
      (fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        rw [AlgHom.comp_apply, AlgHom.id_apply, bottTuSubClass_def,
          show ((0 : Fin 1).val : ℤ) + 1 = 1 from rfl, bottTuToProjAlgHom_mk,
          bottTuToProjPoly_subGen_one]
        rw [map_neg (Ideal.Quotient.mk _), map_neg (projToBottTuAlgHom R m),
          projToBottTuAlgHom_mk, Polynomial.aeval_X, neg_neg, bottTuSubClass_def])
      (fun j ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, bottTuQuotClass_def, bottTuQuotGen_coe_fin,
          bottTuToProjAlgHom_mk, bottTuToProjPoly, aeval_X, Sum.elim_inr, projToBottTuAlgHom_mk,
          map_pow, Polynomial.aeval_X]
        simpa [Nat.cast_add, Nat.cast_one, bottTuQuotClass_def, bottTuQuotGen_coe_fin] using
          neg_bottTuSubClass_one_pow R m (j.val + 1) (by omega)))

/-- Forward action of `bottTuRingEquivProjective` on $c_1(\mathcal{S})$. -/
@[simp]
theorem bottTuRingEquivProjective_bottTuSubClass_one (m : ℕ) :
    bottTuRingEquivProjective R m (bottTuSubClass R 1 m 1) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ (m + 1)}) (-Polynomial.X) := by
  change bottTuToProjAlgHom R m (Ideal.Quotient.mk _ (bottTuSubGen R 1 m 1)) = _
  rw [bottTuToProjAlgHom_mk, bottTuToProjPoly_subGen_one]

/-- Forward action of `bottTuRingEquivProjective` on $c_{j+1}(\mathcal{Q})$. -/
@[simp]
theorem bottTuRingEquivProjective_bottTuQuotClass_coe_fin (m : ℕ) (j : Fin m) :
    bottTuRingEquivProjective R m (bottTuQuotClass R 1 m (j.val + 1)) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ (m + 1)})
        (Polynomial.X ^ (j.val + 1)) := by
  change bottTuToProjAlgHom R m (Ideal.Quotient.mk _ (bottTuQuotGen R 1 m (j.val + 1))) = _
  rw [bottTuQuotGen_coe_fin, bottTuToProjAlgHom_mk, bottTuToProjPoly, aeval_X, Sum.elim_inr]

/-- Inverse action of `bottTuRingEquivProjective` on $[X]$. -/
@[simp]
theorem bottTuRingEquivProjective_symm_mk_X (m : ℕ) :
    (bottTuRingEquivProjective R m).symm
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ (m + 1)}) Polynomial.X) =
      -bottTuSubClass R 1 m 1 := by
  rw [AlgEquiv.symm_apply_eq, map_neg, bottTuRingEquivProjective_bottTuSubClass_one, map_neg,
    neg_neg]

private noncomputable def bottTuZeroEval (k m : ℕ) : MvPolynomial (Fin k ⊕ Fin m) R →ₐ[R] R :=
  MvPolynomial.aeval fun _ ↦ (0 : R)

private noncomputable def bottTuPointAlgHom {k m : ℕ} (h : k = 0 ∨ m = 0) :
    BottTuRing R k m →ₐ[R] R :=
  liftBottTuAlgHom R (bottTuZeroEval R k m) fun d _ _ ↦ by
    rw [bottTuRel_def, map_sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
    rcases h with rfl | rfl
    · rcases eq_or_ne x.1 0 with hx1 | hx1
      · by_cases hm : x.2 ≤ m
        · rcases eq_or_ne x.2 0 with hx2 | _hx2
          · simp only [hx1, hx2, Nat.cast_zero, bottTuSubGen_zero, bottTuQuotGen_zero, mul_one,
              map_one]; omega
          · let j : Fin m := ⟨x.2 - 1, by omega⟩
            rw [map_mul, show (x.2 : ℤ) = (j.val : ℤ) + 1 from by simp [j]; omega,
              bottTuQuotGen_coe_fin, bottTuZeroEval, aeval_X, mul_zero]
        · rw [map_mul, bottTuQuotGen_of_gt R 0 m (by omega), map_zero, mul_zero]
      · rw [map_mul, bottTuSubGen_of_gt R 0 m (by omega), map_zero, zero_mul]
    · rcases eq_or_ne x.2 0 with hx2 | hx2
      · by_cases hk : x.1 ≤ k
        · rcases eq_or_ne x.1 0 with hx1 | _hx1
          · simp only [hx1, hx2, Nat.cast_zero, bottTuSubGen_zero, bottTuQuotGen_zero, mul_one,
              map_one]; omega
          · let i : Fin k := ⟨x.1 - 1, by omega⟩
            rw [map_mul, show (x.1 : ℤ) = (i.val : ℤ) + 1 from by simp [i]; omega,
              bottTuSubGen_coe_fin, bottTuZeroEval, aeval_X, zero_mul]
        · rw [map_mul, bottTuSubGen_of_gt R k 0 (by omega), map_zero, zero_mul]
      · rw [map_mul, bottTuQuotGen_of_gt R k 0 (by omega), map_zero, mul_zero]

/-- **Point base case ($k = 0$)**: `BottTuRing R 0 m ≃ₐ[R] R`. -/
noncomputable def bottTuRingEquivPoint (m : ℕ) : BottTuRing R 0 m ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom (bottTuPointAlgHom R (Or.inl rfl)) (Algebra.ofId R (BottTuRing R 0 m))
    (AlgHom.ext fun r ↦ by simp)
    (bottTuRing_algHom_ext (fun i ↦ i.elim0) fun j ↦ by
      have hrel := sum_antidiagonal_bottTuSubClass_mul_bottTuQuotClass_eq_zero R 0 m
        (d := j.val + 1) (Nat.succ_pos j.val)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ bottTuSubClass R 0 m a * bottTuQuotClass R 0 m b),
        Finset.sum_range_succ'] at hrel
      have hzero : ∑ x ∈ Finset.range (j.val + 1),
          bottTuSubClass R 0 m ↑(x + 1) * bottTuQuotClass R 0 m ↑(j.val + 1 - (x + 1)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [bottTuSubClass_of_gt R 0 m (by omega), zero_mul]
      rw [hzero, zero_add, Nat.cast_zero, bottTuSubClass_zero, Nat.sub_zero, one_mul,
        Nat.cast_add, Nat.cast_one] at hrel
      rw [AlgHom.comp_apply, AlgHom.id_apply, bottTuQuotClass_def]
      change (Algebra.ofId R (BottTuRing R 0 m))
        (bottTuPointAlgHom R (Or.inl rfl) (Ideal.Quotient.mk _ (bottTuQuotGen R 0 m (j.val + 1))))
        = _
      rw [bottTuQuotGen_coe_fin, bottTuPointAlgHom, liftBottTuAlgHom_mk, bottTuZeroEval,
        aeval_X, map_zero, ← bottTuQuotGen_coe_fin (R := R) (k := 0) j, ← bottTuQuotClass_def,
        hrel])

/-- **Top-rank point base case ($m = 0$)**: `BottTuRing R k 0 ≃ₐ[R] R`. -/
noncomputable def bottTuRingEquivTopPoint (k : ℕ) : BottTuRing R k 0 ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom (bottTuPointAlgHom R (Or.inr rfl)) (Algebra.ofId R (BottTuRing R k 0))
    (AlgHom.ext fun r ↦ by simp)
    (bottTuRing_algHom_ext (fun i ↦ by
      have hrel := sum_antidiagonal_bottTuSubClass_mul_bottTuQuotClass_eq_zero R k 0
        (d := i.val + 1) (Nat.succ_pos i.val)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ bottTuSubClass R k 0 a * bottTuQuotClass R k 0 b),
        Finset.sum_range_succ] at hrel
      have hzero : ∑ x ∈ Finset.range (i.val + 1),
          bottTuSubClass R k 0 ↑x * bottTuQuotClass R k 0 ↑(i.val + 1 - x) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hxlt : x < i.val + 1 := Finset.mem_range.mp hx
          rw [bottTuQuotClass_of_gt R k 0 (by omega), mul_zero]
      rw [hzero, zero_add, Nat.sub_self, Nat.cast_zero, bottTuQuotClass_zero, mul_one,
        Nat.cast_add, Nat.cast_one] at hrel
      rw [AlgHom.comp_apply, AlgHom.id_apply, bottTuSubClass_def]
      change (Algebra.ofId R (BottTuRing R k 0))
        (bottTuPointAlgHom R (Or.inr rfl) (Ideal.Quotient.mk _ (bottTuSubGen R k 0 (i.val + 1))))
        = _
      rw [bottTuSubGen_coe_fin, bottTuPointAlgHom, liftBottTuAlgHom_mk, bottTuZeroEval,
        aeval_X, map_zero, ← bottTuSubGen_coe_fin (R := R) (m := 0) i, ← bottTuSubClass_def,
        hrel])
      fun j ↦ j.elim0)

/-- For $k = 0$, the degree-$0$ graded piece `bottTuGradedPiece R 0 m 0` is `⊤`. -/
@[simp]
theorem bottTuGradedPiece_zero_left_zero (m : ℕ) : bottTuGradedPiece R 0 m 0 = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hx : x = (bottTuRingEquivPoint R m x) • (1 : BottTuRing R 0 m) := by
    apply (bottTuRingEquivPoint R m).injective; simp
  rw [hx]; exact Submodule.smul_mem _ _ SetLike.GradedOne.one_mem

/-- For $m = 0$, the degree-$0$ graded piece `bottTuGradedPiece R k 0 0` is `⊤`. -/
@[simp]
theorem bottTuGradedPiece_zero_right_zero (k : ℕ) : bottTuGradedPiece R k 0 0 = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hx : x = (bottTuRingEquivTopPoint R k x) • (1 : BottTuRing R k 0) := by
    apply (bottTuRingEquivTopPoint R k).injective; simp
  rw [hx]; exact Submodule.smul_mem _ _ SetLike.GradedOne.one_mem

/-- Concrete `[Nontrivial]` witness on `BottTuRing R 1 1`. -/
theorem nontrivial_bottTuRing_one_one [Nontrivial R] :
    Nontrivial (BottTuRing R 1 1) ∧
      bottTuSubClass R 1 1 1 ≠ 0 ∧
      bottTuQuotClass R 1 1 1 ≠ 0 ∧
      bottTuSubClass R 1 1 1 ^ 2 = 0 ∧
      bottTuGradedPiece R 1 1 0 ≠ ⊥ ∧
      bottTuGradedPiece R 1 1 2 ≠ ⊥ ∧
      bottTuGradedPiece R 1 1 1 = ⊥ ∧
      bottTuGradedPiece R 1 1 4 = ⊥ := by
  have hnt : Nontrivial (BottTuRing R 1 1) := nontrivial_bottTuRing R 1 1
  have hsub : bottTuSubClass R 1 1 1 ≠ 0 := fun h ↦ by
    have hmap := congrArg (bottTuEquivSchubertRing R 1 1) h
    rw [show (1 : ℤ) = ((0 : Fin 1).val : ℤ) + 1 from rfl,
      bottTuEquivSchubertRing_bottTuSubClass_coe_fin, map_zero] at hmap
    have hbox : MvPolynomial.schubertClass R 1 1 (YoungDiagram.BoxDiagram.boxTop 1 1).1 =
        MvPolynomial.specialSchubertClass R 1 1 1 := by
      rw [MvPolynomial.schubertClass_eq_det_specialSchubertClass R
        (YoungDiagram.BoxDiagram.boxTop 1 1), Matrix.det_fin_one]
      simp
    have hspec : MvPolynomial.specialSchubertClass R 1 1 1 =
        Ideal.Quotient.mk (MvPolynomial.schubertIdeal R 1 1)
          ⟨MvPolynomial.esymm (Fin 1) R 1, MvPolynomial.esymm_isSymmetric (Fin 1) R 1⟩ := by
      rw [MvPolynomial.specialSchubertClass_def]; congr 1; apply Subtype.ext
      simp [MvPolynomial.hsymm_one, MvPolynomial.esymm_one]
    simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, neg_eq_zero] at hmap
    rw [← hspec, ← hbox] at hmap
    exact (MvPolynomial.nontrivial_schubertRing_one_one R).2.2.1 hmap
  have hquot : bottTuQuotClass R 1 1 1 ≠ 0 := by
    rw [bottTuQuotClass_one_eq_neg_bottTuSubClass_one, neg_ne_zero]; exact hsub
  have hsq : bottTuSubClass R 1 1 1 ^ 2 = 0 := by
    have hneg := neg_bottTuSubClass_one_pow R 1 2 le_rfl
    rw [neg_sq] at hneg; rw [hneg, bottTuQuotClass_of_gt R 1 1 (by omega)]
  have hg0 : bottTuGradedPiece R 1 1 0 ≠ ⊥ := fun h ↦ by
    have h1 : (1 : BottTuRing R 1 1) ∈ bottTuGradedPiece R 1 1 0 := SetLike.GradedOne.one_mem
    rw [h, Submodule.mem_bot] at h1; exact one_ne_zero h1
  have hg2 : bottTuGradedPiece R 1 1 2 ≠ ⊥ := fun h ↦ by
    have hmem : bottTuSubClass R 1 1 1 ∈ bottTuGradedPiece R 1 1 2 := by
      simpa using bottTuSubClass_mem_bottTuGradedPiece R 1 1 (r := 1) (by omega)
    rw [h, Submodule.mem_bot] at hmem; exact hsub hmem
  exact ⟨hnt, hsub, hquot, hsq, hg0, hg2, bottTuGradedPiece_odd_eq_bot R 1 1 0,
    bottTuGradedPiece_eq_bot_of_gt R 1 1 (by omega)⟩

end Witnesses

end PaperLib.AlgebraicTopology
