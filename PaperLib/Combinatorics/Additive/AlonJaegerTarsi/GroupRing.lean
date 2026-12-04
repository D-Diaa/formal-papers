/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Additive.AlonJaegerTarsi.Basic
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Group-Ring Hyperplane Coverings and the Nagy–Pach Conjecture

Group-ring theory of hyperplane coverings over prime fields and the Nagy–Pach group-ring identity
conjecture: convolution and finite-difference formulas in `AddMonoidAlgebra R G`, divisibility of
`1 - single (m • e) 1` by `1 - single e 1`, torsion-free square-kernel rigidity for cyclic
differences, Szegedy's cyclotomic characterization of hyperplane coverings in
`AddMonoidAlgebra ℤ (ι → ZMod p)`, the group-ring characterization of nowhere-zero matrix images
over `ZMod p`, and the Nagy–Pach conjecture together with its low-dimensional base cases,
two-basis vector-space formulation, and sharpness counterexample at `p = 2`.

## Main definitions

* `PaperLib.Matrix.NagyPachGroupRingPropertyInDim`,
  `PaperLib.Matrix.NagyPachGroupRingProperty`: the Nagy–Pach group-ring property in dimension `n`
  and the global property across all dimensions.
* `PaperLib.Matrix.NagyPachConjecture`: the canonical open conjecture for primes `p > 3`.

## Main results

* `PaperLib.AddMonoidAlgebra.coeff_mul_fintype`,
  `PaperLib.AddMonoidAlgebra.coeff_mul_one_sub_single`,
  `PaperLib.AddMonoidAlgebra.coeff_mul_one_sub_single_sq`: convolution multiplication on finite
  additive abelian groups and first/second right-difference formulas for `1 - single e 1`.
* `PaperLib.AddMonoidAlgebra.one_sub_single_nsmul`,
  `PaperLib.AddMonoidAlgebra.one_sub_single_dvd_zsmul`,
  `PaperLib.AddMonoidAlgebra.one_sub_single_add`,
  `PaperLib.AddMonoidAlgebra.exists_one_sub_single_add_zmod_smul`: cyclic-difference telescoping,
  integer scalar-multiple divisibility, and `ZMod p`-module affine decomposition.
* `PaperLib.AddMonoidAlgebra.mul_one_sub_single_eq_zero_iff`,
  `PaperLib.AddMonoidAlgebra.mul_one_sub_single_sq_eq_zero_iff`: torsion-free cyclic-difference
  square-kernel rigidity for finite-order steps `e`.
* `PaperLib.AddMonoidAlgebra.prod_one_sub_single_int_eq_zero_iff`,
  `PaperLib.AddMonoidAlgebra.prod_one_sub_single_int_ne_zero_iff`: Szegedy's cyclotomic
  hyperplane-covering criterion in `AddMonoidAlgebra ℤ (ι → ZMod p)`.
* `PaperLib.Matrix.not_hasNowhereZeroImage_zmod_iff_prod_eq_zero`,
  `PaperLib.Matrix.hasNowhereZeroImage_zmod_iff_prod_ne_zero`,
  `PaperLib.Matrix.prod_one_sub_single_zmod_eq_zero_of_not_hasNowhereZeroImage`: group-ring
  characterization of `PaperLib.Matrix.HasNowhereZeroImage` over `ZMod p`.
* `PaperLib.Matrix.nagyPachGroupRingPropertyInDim_zero`,
  `PaperLib.Matrix.nagyPachGroupRingPropertyInDim_zero_of_prime`,
  `PaperLib.Matrix.nagyPachGroupRingProperty_iff_forall_pos`,
  `PaperLib.Matrix.nagyPachGroupRingPropertyInDim_one_of_three_le`,
  `PaperLib.Matrix.prod_one_sub_single_two_basis_int_eq_zero`,
  `PaperLib.Matrix.nagyPachGroupRingPropertyInDim_iff_two_basis`,
  `PaperLib.Matrix.prod_one_sub_single_sq_zmod_two_eq_zero`,
  `PaperLib.Matrix.prod_one_sub_single_sq_zmod_two_int_ne_zero`,
  `PaperLib.Matrix.not_nagyPachGroupRingPropertyInDim_two`,
  `PaperLib.Matrix.not_nagyPachGroupRingProperty_two`: unconditional `n = 0` and odd-prime `n = 1`
  base cases, coordinate-free two-basis invariance, and sharpness of `p > 3` at `p = 2` in every
  positive dimension.

## References

* N. Alon, "Combinatorial Nullstellensatz," *Combin. Probab. Comput.* 8 (1999), 7–29,
  DOI: 10.1017/s0963548398003411.
* N. Alon and Z. Füredi, "Covering the Cube by Affine Hyperplanes," *European J. Combin.* 14
  (1993), 79–83, DOI: 10.1006/eujc.1993.1011.
* N. Alon and M. Tarsi, "A nowhere-zero point in linear mappings," *Combinatorica* 9 (1989),
  393–395, DOI: 10.1007/bf02125351.
* S. Jukna, *Extremal Combinatorics*, Springer, 2011, DOI: 10.1007/978-3-642-17364-6.
* B. Szegedy, "Coverings of Abelian groups and vector spaces," *J. Combin. Theory Ser. A* 114
  (2006), 20–34, DOI: 10.1016/j.jcta.2005.10.007.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  DOI: 10.1017/cbo9780511755149.
-/

public section

/-! ### Convolution, Finite Differences, and Divisibility in Group Rings -/

namespace PaperLib.AddMonoidAlgebra

open _root_.AddMonoidAlgebra

/-- On a finite additive commutative group `G`, the `v`-coefficient of a product `x * y` in
`AddMonoidAlgebra R G` is given by the convolution sum `∑ w : G, x.coeff w * y.coeff (v - w)`. -/
theorem coeff_mul_fintype {R G : Type*} [Semiring R] [AddCommGroup G] [Fintype G]
    (x y : AddMonoidAlgebra R G) (v : G) :
    (x * y).coeff v = ∑ w : G, x.coeff w * y.coeff (v - w) := by
  rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [neg_add_eq_sub]

/-- Right-multiplying `q : AddMonoidAlgebra R G` by `1 - single e 1` takes the first right
difference `v ↦ q.coeff v - q.coeff (v - e)` of coefficients. -/
theorem coeff_mul_one_sub_single {R G : Type*} [Ring R] [AddGroup G]
    (q : AddMonoidAlgebra R G) (e v : G) :
    (q * (1 - single e 1)).coeff v = q.coeff v - q.coeff (v - e) := by
  rw [mul_sub, mul_one, coeff_sub, Finsupp.sub_apply, coeff_mul_single_apply, mul_one,
    ← sub_eq_add_neg]

/-- Right-multiplying `q : AddMonoidAlgebra R G` by `(1 - single e 1) ^ 2` over an additive
commutative group `G` takes the second right difference
`v ↦ q.coeff v - 2 * q.coeff (v - e) + q.coeff (v - 2 • e)` of coefficients. -/
theorem coeff_mul_one_sub_single_sq {R G : Type*} [Ring R] [AddCommGroup G]
    (q : AddMonoidAlgebra R G) (e v : G) :
    (q * (1 - single e 1) ^ 2).coeff v =
      q.coeff v - 2 * q.coeff (v - e) + q.coeff (v - 2 • e) := by
  rw [sq, ← mul_assoc, coeff_mul_one_sub_single, coeff_mul_one_sub_single,
    coeff_mul_one_sub_single, sub_sub (v) e e, ← two_nsmul, ← sub_add, sub_sub, ← two_mul]

/-- Telescoping factorization of `1 - single (m • e) 1` in `AddMonoidAlgebra R G` for natural
multiples `m : ℕ`. -/
theorem one_sub_single_nsmul {R G : Type*} [Ring R] [AddCommMonoid G] (e : G) (m : ℕ) :
    (1 : AddMonoidAlgebra R G) - single (m • e) 1 =
      (1 - single e 1) * ∑ r ∈ Finset.range m, single (r • e) 1 := by
  have htel := Finset.sum_range_sub' (fun r ↦ single (r • e) (1 : R)) m
  rw [zero_nsmul, ← one_def] at htel
  rw [← htel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sub_mul, one_mul, single_mul_single, one_mul, succ_nsmul']

/-- Over a commutative ring `R` and additive commutative group `G`, `1 - single e 1` divides
`1 - single (m • e) 1` in `AddMonoidAlgebra R G` for every integer `m : ℤ`. -/
theorem one_sub_single_dvd_zsmul {R G : Type*} [CommRing R] [AddCommGroup G] (e : G) (m : ℤ) :
    (1 - single e (1 : R)) ∣ (1 - single (m • e) 1) := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · rw [natCast_zsmul, one_sub_single_nsmul]
    exact dvd_mul_right _ _
  · rw [neg_zsmul, natCast_zsmul]
    refine ⟨-single (-(n • e)) (1 : R) * ∑ r ∈ Finset.range n, single (r • e) 1, ?_⟩
    rw [mul_left_comm, ← one_sub_single_nsmul, neg_mul, mul_sub, mul_one, single_mul_single,
      neg_add_cancel, one_mul, ← one_def, neg_sub]

/-- Additive shift identity `1 - single (a' + u) 1 = (1 - single a' 1) + single a' 1 *
(1 - single u 1)` in `AddMonoidAlgebra R G`. -/
theorem one_sub_single_add {R G : Type*} [Ring R] [AddMonoid G] (a' u : G) :
    (1 : AddMonoidAlgebra R G) - single (a' + u) 1 =
      (1 - single a' 1) + single a' 1 * (1 - single u 1) := by
  rw [mul_sub, mul_one, single_mul_single, one_mul, sub_add_sub_cancel]

/-- For any `ZMod p`-module `V`, commutative ring `R`, vectors `a', e : V`, and scalar
`c : ZMod p`, `1 - single (a' + c • e) 1` decomposes in `AddMonoidAlgebra R V` as `1 - single a' 1`
plus a multiple of `1 - single e 1`. -/
theorem exists_one_sub_single_add_zmod_smul {R V : Type*} {p : ℕ} [CommRing R]
    [AddCommGroup V] [Module (ZMod p) V] (a' e : V) (c : ZMod p) :
    ∃ y : AddMonoidAlgebra R V,
      (1 : AddMonoidAlgebra R V) - single (a' + c • e) 1 =
        (1 - single a' 1) + (1 - single e 1) * y := by
  have hc : c • e = c.valMinAbs • e := by
    conv_lhs => rw [← ZMod.coe_valMinAbs c, Int.cast_smul_eq_zsmul]
  obtain ⟨z, hz⟩ := one_sub_single_dvd_zsmul (R := R) e c.valMinAbs
  refine ⟨single a' 1 * z, ?_⟩
  rw [hc, one_sub_single_add, hz, mul_left_comm]

/-! ### Torsion-Free Cyclic-Difference Square-Kernel Rigidity -/

/-- Right-multiplying `q : AddMonoidAlgebra R G` by `1 - single e 1` gives zero if and only if the
coefficients of `q` are invariant under translation by `e`. -/
theorem mul_one_sub_single_eq_zero_iff {R G : Type*} [Ring R] [AddGroup G]
    {q : AddMonoidAlgebra R G} {e : G} :
    q * (1 - single e 1) = 0 ↔ ∀ v : G, q.coeff v = q.coeff (v - e) := by
  rw [← coeff_eq_zero, Finsupp.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [Finsupp.zero_apply, coeff_mul_one_sub_single, sub_eq_zero]

/-- Over an additively torsion-free commutative ring `R`, if `e : G` has finite additive order
(`m • e = 0` for some `m ≥ 1`), then `q * (1 - single e 1) ^ 2 = 0` in `AddMonoidAlgebra R G` if
and only if `q * (1 - single e 1) = 0`. -/
theorem mul_one_sub_single_sq_eq_zero_iff {R G : Type*} [CommRing R] [IsAddTorsionFree R]
    [AddCommGroup G] {q : AddMonoidAlgebra R G} {e : G}
    (he : ∃ m : ℕ, 1 ≤ m ∧ m • e = 0) :
    q * (1 - single e 1) ^ 2 = 0 ↔ q * (1 - single e 1) = 0 := by
  refine ⟨fun hsq ↦ ?_, fun h ↦ by rw [sq, ← mul_assoc, h, zero_mul]⟩
  obtain ⟨m, hm1, hme⟩ := he
  let q' : AddMonoidAlgebra R G := q * (1 - single e 1)
  have hq' : ∀ w : G, q'.coeff w = q'.coeff (w - e) :=
    mul_one_sub_single_eq_zero_iff.mp (by simpa [q', sq, mul_assoc] using hsq)
  have hconst : ∀ (v₀ : G) (k : ℕ), q'.coeff (v₀ + k • e) = q'.coeff v₀ := by
    intro v₀ k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hq' (v₀ + (k + 1) • e)
      have hsub : v₀ + (k + 1) • e - e = v₀ + k • e := by
        rw [succ_nsmul, ← add_assoc, add_sub_cancel_right]
      rw [hsub] at hstep
      exact hstep.trans ih
  rw [← coeff_eq_zero, Finsupp.ext_iff]
  intro v
  rw [Finsupp.zero_apply]
  have hsum : m • q'.coeff v = 0 := by
    calc
      m • q'.coeff v
        = ∑ k ∈ Finset.range m, q'.coeff ((v - e) + (k + 1) • e) := by
          conv_lhs => rw [← Finset.card_range m, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk := hconst v k
          rw [succ_nsmul', ← add_assoc, sub_add_cancel, hk]
      _ = ∑ k ∈ Finset.range m,
            (q.coeff ((v - e) + (k + 1) • e) - q.coeff ((v - e) + k • e)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hc : q'.coeff ((v - e) + (k + 1) • e) =
              q.coeff ((v - e) + (k + 1) • e) - q.coeff ((v - e) + (k + 1) • e - e) :=
            coeff_mul_one_sub_single q e ((v - e) + (k + 1) • e)
          have hsub : (v - e) + (k + 1) • e - e = (v - e) + k • e := by
            rw [succ_nsmul, ← add_assoc, add_sub_cancel_right]
          rwa [hsub] at hc
      _ = q.coeff ((v - e) + m • e) - q.coeff ((v - e) + 0 • e) :=
          Finset.sum_range_sub (fun k ↦ q.coeff ((v - e) + k • e)) m
      _ = 0 := by rw [hme, zero_nsmul, sub_self]
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (n := (m : ℤ)) (by omega)).mp
    (by rwa [natCast_zsmul])

/-! ### Szegedy's Cyclotomic Hyperplane-Covering Criterion -/

private noncomputable def zmodAddChar {p : ℕ} (hp : p.Prime) :
    Multiplicative (ZMod p) →* ℂ where
  toFun a := Complex.exp (2 * Real.pi * Complex.I / p) ^ a.toAdd.val
  map_one' := by
    have : NeZero p := ⟨hp.ne_zero⟩
    simp
  map_mul' a b := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
      Complex.isPrimitiveRoot_exp p hp.ne_zero
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    have hmod : ∀ n : ℕ, ζ ^ (n % p) = ζ ^ n := fun n ↦ by
      conv_rhs => rw [← Nat.div_add_mod n p]
      rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    rw [toAdd_mul, ZMod.val_add, hmod, pow_add]

private lemma zmodAddChar_ofAdd_eq_one_iff {p : ℕ} (hp : p.Prime) (c : ZMod p) :
    zmodAddChar hp (Multiplicative.ofAdd c) = 1 ↔ c = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp.ne_zero
  change Complex.exp (2 * Real.pi * Complex.I / p) ^ c.val = 1 ↔ c = 0
  rw [hζ.pow_eq_one_iff_dvd]
  refine ⟨fun hdvd ↦ ?_, fun hc ↦ by simp [hc]⟩
  exact (ZMod.val_eq_zero c).mp (Nat.eq_zero_of_dvd_of_lt hdvd c.val_lt)

private lemma sum_zmodAddChar_mul {p : ℕ} (hp : p.Prime) [Fact p.Prime] (d : ZMod p) :
    (∑ a : ZMod p, zmodAddChar hp (Multiplicative.ofAdd (a * d))) =
      if d = 0 then (p : ℂ) else 0 := by
  split_ifs with hd
  · subst hd
    simp
  · have hsum_all : (∑ b : ZMod p, zmodAddChar hp (Multiplicative.ofAdd b)) = 0 := by
      set S : ℂ := ∑ b : ZMod p, zmodAddChar hp (Multiplicative.ofAdd b)
      have hmul : zmodAddChar hp (Multiplicative.ofAdd 1) * S = S := by
        calc
          zmodAddChar hp (Multiplicative.ofAdd 1) * S
            = ∑ b : ZMod p, zmodAddChar hp (Multiplicative.ofAdd (1 + b)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [ofAdd_add, map_mul]
          _ = S := Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun _ ↦ rfl
      have hne1 : zmodAddChar hp (Multiplicative.ofAdd 1) ≠ 1 := by
        rw [Ne, zmodAddChar_ofAdd_eq_one_iff hp]
        exact one_ne_zero
      have hzero : (zmodAddChar hp (Multiplicative.ofAdd 1) - 1) * S = 0 := by
        rw [sub_mul, one_mul, hmul, sub_self]
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1)
    calc
      (∑ a : ZMod p, zmodAddChar hp (Multiplicative.ofAdd (a * d)))
        = ∑ b : ZMod p, zmodAddChar hp (Multiplicative.ofAdd b) :=
          Fintype.sum_equiv (Equiv.mulRight₀ d hd) _ _ fun _ ↦ rfl
      _ = 0 := hsum_all

private noncomputable def zmodPiChar {p : ℕ} (hp : p.Prime) {ι : Type*} [Fintype ι]
    (x : ι → ZMod p) : Multiplicative (ι → ZMod p) →* ℂ where
  toFun w := zmodAddChar hp (Multiplicative.ofAdd (dotProduct x w.toAdd))
  map_one' := by simp
  map_mul' u w := by rw [toAdd_mul, dotProduct_add, ofAdd_add, map_mul]

private lemma sum_zmodPiChar_sub {p : ℕ} (hp : p.Prime) [Fact p.Prime] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (u w : ι → ZMod p) :
    (∑ x : ι → ZMod p, zmodPiChar hp x (Multiplicative.ofAdd (u - w))) =
      if u = w then (p : ℂ) ^ Fintype.card ι else 0 := by
  have hfact :
      (∑ x : ι → ZMod p, zmodPiChar hp x (Multiplicative.ofAdd (u - w))) =
        ∏ i : ι, ∑ a : ZMod p, zmodAddChar hp (Multiplicative.ofAdd (a * (u i - w i))) := by
    rw [Fintype.prod_sum]
    refine Fintype.sum_congr _ _ fun x ↦ ?_
    simp [zmodPiChar, dotProduct]
  rw [hfact]
  split_ifs with huw
  · subst huw
    simp only [sub_self, sum_zmodAddChar_mul hp, ↓reduceIte, Finset.prod_const, Finset.card_univ]
  · have hne : ∃ i : ι, u i ≠ w i := Function.ne_iff.mp huw
    obtain ⟨i₀, hi₀⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [sum_zmodAddChar_mul hp, ite_eq_right (sub_ne_zero.mpr hi₀)]

/-- **Szegedy's cyclotomic hyperplane-covering criterion**: for any prime `p`, finite index types
`ι` and `J`, and family of vectors `v : J → ι → ZMod p`, the product
`∏ j : J, (1 - single (v j) 1)` vanishes in `AddMonoidAlgebra ℤ (ι → ZMod p)` if and only if the
hyperplanes `{x | dotProduct x (v j) = 0}` cover `ι → ZMod p` (Szegedy, *J. Combin. Theory Ser. A*
114 (2006), Lemma 17). -/
theorem prod_one_sub_single_int_eq_zero_iff {p : ℕ} (hp : p.Prime) {ι J : Type*}
    [Fintype ι] [Fintype J] (v : J → ι → ZMod p) :
    (∏ j : J, (1 - single (v j) (1 : ℤ))) = 0 ↔
      ∀ x : ι → ZMod p, ∃ j : J, dotProduct x (v j) = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let χHat : (ι → ZMod p) → AddMonoidAlgebra ℤ (ι → ZMod p) →+* ℂ := fun x ↦
    liftNCRingHom (Int.castRingHom ℂ) (zmodPiChar hp x) (fun _ _ ↦ Commute.all _ _)
  have hzero_iff : ∀ f : AddMonoidAlgebra ℤ (ι → ZMod p), f = 0 ↔ ∀ x, χHat x f = 0 := by
    intro f
    refine ⟨fun hf x ↦ by simp [hf], fun hf ↦ ?_⟩
    rw [← coeff_eq_zero, Finsupp.ext_iff]
    intro w
    rw [Finsupp.zero_apply]
    have hf_decomp : f = ∑ u : ι → ZMod p, single u (f.coeff u) := by
      conv_lhs => rw [← sum_coeff_single f]
      exact Finsupp.sum_fintype _ _ (fun _ ↦ single_zero _)
    have horth :
        (∑ x : ι → ZMod p, zmodPiChar hp x (Multiplicative.ofAdd (-w)) * χHat x f) =
          (f.coeff w : ℂ) * (p : ℂ) ^ Fintype.card ι := by
      calc
        (∑ x : ι → ZMod p, zmodPiChar hp x (Multiplicative.ofAdd (-w)) * χHat x f)
          = ∑ x : ι → ZMod p,
              ∑ u : ι → ZMod p,
                (f.coeff u : ℂ) * zmodPiChar hp x (Multiplicative.ofAdd (u - w)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            conv_lhs => rw [hf_decomp, map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp only [χHat, liftNCRingHom_single, Int.coe_castRingHom]
            rw [mul_left_comm, ← map_mul, ← ofAdd_add, add_comm (-w) u, ← sub_eq_add_neg]
        _ = ∑ u : ι → ZMod p,
              (f.coeff u : ℂ) *
                ∑ x : ι → ZMod p, zmodPiChar hp x (Multiplicative.ofAdd (u - w)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (f.coeff w : ℂ) * (p : ℂ) ^ Fintype.card ι := by
            simp only [sum_zmodPiChar_sub hp, mul_ite, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
    have hlhs :
        (∑ x : ι → ZMod p, zmodPiChar hp x (Multiplicative.ofAdd (-w)) * χHat x f) = 0 := by
      simp [hf]
    rw [hlhs] at horth
    have hp_ne : (p : ℂ) ^ Fintype.card ι ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hcoeff_c : (f.coeff w : ℂ) = 0 :=
      (mul_eq_zero.mp horth.symm).resolve_right hp_ne
    exact Int.cast_eq_zero.mp hcoeff_c
  rw [hzero_iff]
  refine forall_congr' fun x ↦ ?_
  have heval :
      χHat x (∏ j : J, (1 - single (v j) (1 : ℤ))) =
        ∏ j : J, (1 - zmodAddChar hp (Multiplicative.ofAdd (dotProduct x (v j)))) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [χHat, zmodPiChar]
  rw [heval, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨j, _, hj⟩ ↦ ⟨j, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_univ j, ?_⟩⟩
  · exact (zmodAddChar_ofAdd_eq_one_iff hp _).mp (sub_eq_zero.mp hj).symm
  · rw [hj, ofAdd_zero, map_one, sub_self]

/-- Contrapositive form of Szegedy's cyclotomic hyperplane-covering criterion: the product
`∏ j : J, (1 - single (v j) 1)` is nonzero in `AddMonoidAlgebra ℤ (ι → ZMod p)` if and only if
there exists `x : ι → ZMod p` having nonzero dot product with every `v j`. -/
theorem prod_one_sub_single_int_ne_zero_iff {p : ℕ} (hp : p.Prime) {ι J : Type*}
    [Fintype ι] [Fintype J] (v : J → ι → ZMod p) :
    (∏ j : J, (1 - single (v j) (1 : ℤ))) ≠ 0 ↔
      ∃ x : ι → ZMod p, ∀ j : J, dotProduct x (v j) ≠ 0 := by
  rw [Ne, prod_one_sub_single_int_eq_zero_iff hp]
  push Not
  rfl

end PaperLib.AddMonoidAlgebra

/-! ### Group-Ring Characterization of Nowhere-Zero Images and the Nagy–Pach Conjecture -/

namespace PaperLib.Matrix

open _root_.Matrix hiding single single_add single_zero
open _root_.AddMonoidAlgebra (single mapRingHom coeff_zero one_def coeff_sub coeff_single
  domCongr domCongr_single single_mul_single single_add single_zero coeff_one_zero)

/-- Over `ZMod p` (`p` prime), an `n × n` matrix `M` fails `PaperLib.Matrix.HasNowhereZeroImage`
if and only if `(∏ j, (1 - single (Pi.single j 1) 1)) * (∏ j, (1 - single (M j) 1)) = 0` in
`AddMonoidAlgebra ℤ (Fin n → ZMod p)`. -/
theorem not_hasNowhereZeroImage_zmod_iff_prod_eq_zero {p : ℕ} (hp : p.Prime) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    ¬ HasNowhereZeroImage M ↔
      (∏ j : Fin n, (1 - single (Pi.single j (1 : ZMod p)) (1 : ℤ))) *
        (∏ j : Fin n, (1 - single (M j) (1 : ℤ))) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let v : Fin n ⊕ Fin n → Fin n → ZMod p :=
    Sum.elim (fun j ↦ Pi.single j (1 : ZMod p)) (fun i ↦ M i)
  have hprod :
      (∏ s : Fin n ⊕ Fin n, (1 - single (v s) (1 : ℤ))) =
        (∏ j : Fin n, (1 - single (Pi.single j (1 : ZMod p)) (1 : ℤ))) *
          (∏ j : Fin n, (1 - single (M j) (1 : ℤ))) :=
    Fintype.prod_sum_type _
  rw [← hprod, PaperLib.AddMonoidAlgebra.prod_one_sub_single_int_eq_zero_iff hp,
    hasNowhereZeroImage_iff, not_exists]
  refine forall_congr' fun x ↦ ?_
  rw [not_and_or, Sum.exists]
  simp only [not_forall, Classical.not_not, v, Sum.elim_inl, Sum.elim_inr]
  exact or_congr (exists_congr fun j ↦ by rw [dotProduct_single, mul_one])
    (exists_congr fun i ↦ by rw [dotProduct_comm]; rfl)

/-- Over `ZMod p` (`p` prime), an `n × n` matrix `M` satisfies
`PaperLib.Matrix.HasNowhereZeroImage` if and only if
`(∏ j, (1 - single (Pi.single j 1) 1)) * (∏ j, (1 - single (M j) 1)) ≠ 0` in
`AddMonoidAlgebra ℤ (Fin n → ZMod p)`. -/
theorem hasNowhereZeroImage_zmod_iff_prod_ne_zero {p : ℕ} (hp : p.Prime) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    HasNowhereZeroImage M ↔
      (∏ j : Fin n, (1 - single (Pi.single j (1 : ZMod p)) (1 : ℤ))) *
        (∏ j : Fin n, (1 - single (M j) (1 : ℤ))) ≠ 0 := by
  rw [← not_iff_not, not_hasNowhereZeroImage_zmod_iff_prod_eq_zero hp, Classical.not_not]

/-- If `M : Matrix (Fin n) (Fin n) (ZMod p)` (`p` prime) fails
`PaperLib.Matrix.HasNowhereZeroImage`, then modulo-`p` coefficient reduction forces
`(∏ j, (1 - single (Pi.single j 1) 1)) * (∏ j, (1 - single (M j) 1)) = 0` in
`AddMonoidAlgebra (ZMod p) (Fin n → ZMod p)`. -/
theorem prod_one_sub_single_zmod_eq_zero_of_not_hasNowhereZeroImage {p : ℕ} (hp : p.Prime)
    {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod p)} (hM : ¬ HasNowhereZeroImage M) :
    (∏ j : Fin n, (1 - single (Pi.single j (1 : ZMod p)) (1 : ZMod p))) *
      (∏ j : Fin n, (1 - single (M j) (1 : ZMod p))) = 0 := by
  have hint := (not_hasNowhereZeroImage_zmod_iff_prod_eq_zero hp M).mp hM
  let ρ := mapRingHom (Fin n → ZMod p) (Int.castRingHom (ZMod p))
  have hmap := congrArg ρ hint
  simpa [ρ, map_mul, map_prod, map_sub, map_one] using hmap

/-- A modulus `p` satisfies the Nagy–Pach group-ring property in dimension `n` if for every
nonsingular matrix `M : Matrix (Fin n) (Fin n) (ZMod p)` (`M.det ≠ 0`), vanishing of the two-basis
product `(∏ i, (1 - single (Pi.single i 1) 1)) * (∏ i, (1 - single (M i) 1))` in
`AddMonoidAlgebra (ZMod p) (Fin n → ZMod p)` implies its vanishing in
`AddMonoidAlgebra ℤ (Fin n → ZMod p)`. -/
def NagyPachGroupRingPropertyInDim (p n : ℕ) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) (ZMod p), M.det ≠ 0 →
    (∏ i : Fin n, (1 - single (Pi.single i (1 : ZMod p)) (1 : ZMod p))) *
      (∏ i : Fin n, (1 - single (M i) (1 : ZMod p))) = 0 →
    (∏ i : Fin n, (1 - single (Pi.single i (1 : ZMod p)) (1 : ℤ))) *
      (∏ i : Fin n, (1 - single (M i) (1 : ℤ))) = 0

lemma nagyPachGroupRingPropertyInDim_def (p n : ℕ) :
    NagyPachGroupRingPropertyInDim p n =
      (∀ M : Matrix (Fin n) (Fin n) (ZMod p), M.det ≠ 0 →
        (∏ i : Fin n, (1 - single (Pi.single i (1 : ZMod p)) (1 : ZMod p))) *
          (∏ i : Fin n, (1 - single (M i) (1 : ZMod p))) = 0 →
        (∏ i : Fin n, (1 - single (Pi.single i (1 : ZMod p)) (1 : ℤ))) *
          (∏ i : Fin n, (1 - single (M i) (1 : ℤ))) = 0) :=
  (rfl)

@[grind =]
theorem nagyPachGroupRingPropertyInDim_iff {p n : ℕ} :
    NagyPachGroupRingPropertyInDim p n ↔
      ∀ M : Matrix (Fin n) (Fin n) (ZMod p), M.det ≠ 0 →
        (∏ i : Fin n, (1 - single (Pi.single i (1 : ZMod p)) (1 : ZMod p))) *
          (∏ i : Fin n, (1 - single (M i) (1 : ZMod p))) = 0 →
        (∏ i : Fin n, (1 - single (Pi.single i (1 : ZMod p)) (1 : ℤ))) *
          (∏ i : Fin n, (1 - single (M i) (1 : ℤ))) = 0 :=
  Iff.rfl

/-- A modulus `p` satisfies the global Nagy–Pach group-ring property if it satisfies
`PaperLib.Matrix.NagyPachGroupRingPropertyInDim p n` in every dimension `n : ℕ`. -/
def NagyPachGroupRingProperty (p : ℕ) : Prop :=
  ∀ n : ℕ, NagyPachGroupRingPropertyInDim p n

lemma nagyPachGroupRingProperty_def (p : ℕ) :
    NagyPachGroupRingProperty p = (∀ n : ℕ, NagyPachGroupRingPropertyInDim p n) :=
  (rfl)

@[grind =]
theorem nagyPachGroupRingProperty_iff {p : ℕ} :
    NagyPachGroupRingProperty p ↔ ∀ n : ℕ, NagyPachGroupRingPropertyInDim p n :=
  Iff.rfl

/-- **The Nagy–Pach Conjecture**: every prime `p > 3` satisfies
`PaperLib.Matrix.NagyPachGroupRingProperty`, meaning that for every `n : ℕ` and every nonsingular
matrix `M : Matrix (Fin n) (Fin n) (ZMod p)`, vanishing of
`(∏ i, (1 - single (Pi.single i 1) 1)) * (∏ i, (1 - single (M i) 1))` in
`AddMonoidAlgebra (ZMod p) (Fin n → ZMod p)` implies its vanishing in
`AddMonoidAlgebra ℤ (Fin n → ZMod p)`.

Formulated by J. Nagy and P. P. Pach, "The Alon–Jaeger–Tarsi conjecture via group ring
identities," *J. Eur. Math. Soc.* (proved there for all primes `p > 61` with `p ≠ 79`), and shown
to imply the Alon–Jaeger–Tarsi conjecture for all primes `p > 3` in J. Nagy and P. P. Pach, "On a
group ring identity related to the Alon–Jaeger–Tarsi conjecture," arXiv:2604.26320. -/
def NagyPachConjecture : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → NagyPachGroupRingProperty p

lemma nagyPachConjecture_def :
    NagyPachConjecture = (∀ p : ℕ, p.Prime → 3 < p → NagyPachGroupRingProperty p) :=
  (rfl)

theorem nagyPachConjecture_iff :
    NagyPachConjecture ↔ ∀ p : ℕ, p.Prime → 3 < p → NagyPachGroupRingProperty p :=
  Iff.rfl

/-! ### Dimension Equivalences, Two-Basis Invariance, and Sharpness at `p = 2` -/

/-- Whenever `1 ≠ 0` in `ZMod p`, `PaperLib.Matrix.NagyPachGroupRingPropertyInDim p 0` holds
unconditionally because the empty product equals `1 ≠ 0` in
`AddMonoidAlgebra (ZMod p) (Fin 0 → ZMod p)`. -/
@[simp]
theorem nagyPachGroupRingPropertyInDim_zero (p : ℕ) [NeZero (1 : ZMod p)] :
    NagyPachGroupRingPropertyInDim p 0 := by
  intro _ _ hmod
  have h0 := congrArg (fun f ↦ f.coeff 0) hmod
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    _root_.AddMonoidAlgebra.coeff_one_zero, coeff_zero, Finsupp.zero_apply] at h0
  exact False.elim (one_ne_zero h0)

/-- Every prime `p` satisfies `PaperLib.Matrix.NagyPachGroupRingPropertyInDim p 0`. -/
theorem nagyPachGroupRingPropertyInDim_zero_of_prime {p : ℕ} (hp : p.Prime) :
    NagyPachGroupRingPropertyInDim p 0 := by
  have : Fact p.Prime := ⟨hp⟩
  exact nagyPachGroupRingPropertyInDim_zero p

/-- For any prime `p`, `PaperLib.Matrix.NagyPachGroupRingProperty p` across all `n : ℕ` is
equivalent to `PaperLib.Matrix.NagyPachGroupRingPropertyInDim p n` for all positive dimensions
`n ≥ 1`. -/
theorem nagyPachGroupRingProperty_iff_forall_pos {p : ℕ} (hp : p.Prime) :
    NagyPachGroupRingProperty p ↔ ∀ n : ℕ, 1 ≤ n → NagyPachGroupRingPropertyInDim p n := by
  refine ⟨fun h n _ ↦ h n, fun h n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact nagyPachGroupRingPropertyInDim_zero_of_prime hp
  · exact h n hn

/-- Every odd prime `p ≥ 3` satisfies `PaperLib.Matrix.NagyPachGroupRingPropertyInDim p 1`
unconditionally. -/
theorem nagyPachGroupRingPropertyInDim_one_of_three_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    NagyPachGroupRingPropertyInDim p 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro M hdet hmod
  rw [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Finset.prod_singleton] at hmod
  set e₀ : Fin 1 → ZMod p := Pi.single 0 1
  set a₀ : Fin 1 → ZMod p := M 0
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [e₀] at h0
  have ha₀ : a₀ ≠ 0 := by
    intro h
    rw [det_fin_one] at hdet
    exact hdet (congr_fun h 0)
  have h0_ne_neg_a₀ : (0 : Fin 1 → ZMod p) ≠ -a₀ := fun h ↦ ha₀ (neg_eq_zero.mp h.symm)
  have hcoeff := congrArg (fun f ↦ f.coeff 0) hmod
  rw [PaperLib.AddMonoidAlgebra.coeff_mul_one_sub_single, zero_sub, coeff_zero,
    Finsupp.zero_apply, one_def, coeff_sub, Finsupp.sub_apply, Finsupp.sub_apply, coeff_single,
    coeff_single, Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right he₀, sub_zero,
    Finsupp.single_apply, ite_eq_right h0_ne_neg_a₀, zero_sub, sub_neg_eq_add,
    Finsupp.single_apply] at hcoeff
  by_cases hsum : e₀ = -a₀
  · rw [ite_eq_left hsum] at hcoeff
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by simpa [one_add_one_eq_two] using hcoeff
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  · rw [ite_eq_right hsum, add_zero] at hcoeff
    exact False.elim (one_ne_zero hcoeff)

private lemma domCongr_prod_one_sub_single {p n : ℕ} {ι V R : Type*} [Fintype ι] [AddCommGroup V]
    [CommRing R] (Φ : (Fin n → ZMod p) ≃+ V) (e : ι ≃ Fin n)
    (M : Matrix (Fin n) (Fin n) (ZMod p)) (B₁ B₂ : ι → V)
    (hB₁ : ∀ j : Fin n, Φ (Pi.single j 1) = B₁ (e.symm j))
    (hB₂ : ∀ j : Fin n, Φ (M j) = B₂ (e.symm j)) :
    (domCongr ℕ R Φ)
        ((∏ j : Fin n, (1 - single (Pi.single j 1 : Fin n → ZMod p) (1 : R))) *
          (∏ j : Fin n, (1 - single (M j) (1 : R)))) =
      (∏ i : ι, (1 - single (B₁ i) (1 : R))) *
        (∏ i : ι, (1 - single (B₂ i) (1 : R))) := by
  rw [map_mul, map_prod, map_prod]
  congr 1
  · simp only [map_sub, map_one, domCongr_single, hB₁]
    exact e.symm.prod_comp (fun i ↦ 1 - single (B₁ i) (1 : R))
  · simp only [map_sub, map_one, domCongr_single, hB₂]
    exact e.symm.prod_comp (fun i ↦ 1 - single (B₂ i) (1 : R))

/-- Direct two-basis transfer for `PaperLib.Matrix.NagyPachGroupRingPropertyInDim`: if `p` is
prime and satisfies `PaperLib.Matrix.NagyPachGroupRingPropertyInDim p (Fintype.card ι)`, then for
any two `ZMod p`-bases `B₁, B₂` of `V` indexed by `ι`, vanishing of
`(∏ i, (1 - single (B₁ i) 1)) * (∏ i, (1 - single (B₂ i) 1))` in `AddMonoidAlgebra (ZMod p) V`
implies its vanishing in `AddMonoidAlgebra ℤ V`. -/
theorem prod_one_sub_single_two_basis_int_eq_zero {p : ℕ} (hp : p.Prime) {ι V : Type*}
    [Fintype ι] [AddCommGroup V] [Module (ZMod p) V]
    (hNP : NagyPachGroupRingPropertyInDim p (Fintype.card ι))
    (B₁ B₂ : Module.Basis ι (ZMod p) V)
    (hmod : (∏ i : ι, (1 - single (B₁ i) (1 : ZMod p))) *
      (∏ i : ι, (1 - single (B₂ i) (1 : ZMod p))) = 0) :
    (∏ i : ι, (1 - single (B₁ i) (1 : ℤ))) *
      (∏ i : ι, (1 - single (B₂ i) (1 : ℤ))) = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let B₁' : Module.Basis (Fin n) (ZMod p) V := B₁.reindex e
  let B₂' : Module.Basis (Fin n) (ZMod p) V := B₂.reindex e
  let Φ : (Fin n → ZMod p) ≃ₗ[ZMod p] V := B₁'.equivFun.symm
  let M : Matrix (Fin n) (Fin n) (ZMod p) := _root_.Matrix.of fun j k ↦ B₁'.equivFun (B₂' j) k
  have hΦ_std : ∀ j : Fin n, Φ (Pi.single j 1) = B₁ (e.symm j) := by
    intro j
    simp [Φ, B₁', Module.Basis.equivFun_symm_apply, Pi.single_apply]
  have hΦ_row : ∀ j : Fin n, Φ (M j) = B₂ (e.symm j) := by
    intro j
    have hMj : M j = B₁'.equivFun (B₂' j) := rfl
    rw [hMj, LinearEquiv.symm_apply_apply]
    simp [B₂']
  have hMt_eq : Mᵀ = B₁'.toMatrix B₂' := by
    ext k j
    rfl
  have hdet : M.det ≠ 0 := by
    rw [← det_transpose, hMt_eq]
    have hmul : (B₁'.toMatrix B₂').det * (B₂'.toMatrix B₁').det = 1 := by
      rw [← det_mul, B₁'.toMatrix_mul_toMatrix_flip B₂', det_one]
    exact left_ne_zero_of_mul_eq_one hmul
  have hmod_M :
      (∏ j : Fin n, (1 - single (Pi.single j (1 : ZMod p)) (1 : ZMod p))) *
        (∏ j : Fin n, (1 - single (M j) (1 : ZMod p))) = 0 := by
    apply (domCongr ℕ (ZMod p) Φ.toAddEquiv).injective
    rw [domCongr_prod_one_sub_single Φ.toAddEquiv e M B₁ B₂ hΦ_std hΦ_row, map_zero, hmod]
  have hint_M := hNP M hdet hmod_M
  rw [← domCongr_prod_one_sub_single (R := ℤ) Φ.toAddEquiv e M B₁ B₂ hΦ_std hΦ_row, hint_M,
    map_zero]

/-- Two-basis characterization of `PaperLib.Matrix.NagyPachGroupRingPropertyInDim`: on any
`ZMod p`-module `V` (`p` prime) of `finrank` equal to `Fintype.card ι`,
`PaperLib.Matrix.NagyPachGroupRingPropertyInDim p (Fintype.card ι)` holds if and only if for every
pair of `ZMod p`-bases `B₁, B₂` of `V` indexed by `ι`, vanishing of
`(∏ i, (1 - single (B₁ i) 1)) * (∏ i, (1 - single (B₂ i) 1))` in `AddMonoidAlgebra (ZMod p) V`
implies its vanishing in `AddMonoidAlgebra ℤ V`. -/
theorem nagyPachGroupRingPropertyInDim_iff_two_basis {p : ℕ} (hp : p.Prime) {ι V : Type*}
    [Fintype ι] [AddCommGroup V] [Module (ZMod p) V]
    (hV : Module.finrank (ZMod p) V = Fintype.card ι) :
    NagyPachGroupRingPropertyInDim p (Fintype.card ι) ↔
      ∀ (B₁ B₂ : Module.Basis ι (ZMod p) V),
        (∏ i : ι, (1 - single (B₁ i) (1 : ZMod p))) *
          (∏ i : ι, (1 - single (B₂ i) (1 : ZMod p))) = 0 →
        (∏ i : ι, (1 - single (B₁ i) (1 : ℤ))) *
          (∏ i : ι, (1 - single (B₂ i) (1 : ℤ))) = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun hNP B₁ B₂ hmod ↦ prod_one_sub_single_two_basis_int_eq_zero hp hNP B₁ B₂ hmod,
    fun hBasis ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · rw [h0]
    exact nagyPachGroupRingPropertyInDim_zero_of_prime hp
  · set n := Fintype.card ι
    have hfin_pos : 0 < Module.finrank (ZMod p) V := hV ▸ hpos
    have : Module.Finite (ZMod p) V := Module.finite_of_finrank_pos hfin_pos
    have hfin_eq : Module.finrank (ZMod p) (Fin n → ZMod p) = Module.finrank (ZMod p) V := by
      rw [Module.finrank_fin_fun, hV]
    let Φ : (Fin n → ZMod p) ≃ₗ[ZMod p] V := LinearEquiv.ofFinrankEq _ _ hfin_eq
    let e : ι ≃ Fin n := Fintype.equivFin ι
    intro M hdet hmod
    let E₁ : Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p) := Pi.basisFun (ZMod p) (Fin n)
    have hMt : IsUnit Mᵀ.det := by
      rw [det_transpose]
      exact hdet.isUnit
    let E₂ : Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p) :=
      E₁.map (Mᵀ.toLinearEquiv E₁ hMt)
    let B₁ : Module.Basis ι (ZMod p) V := (E₁.map Φ).reindex e.symm
    let B₂ : Module.Basis ι (ZMod p) V := (E₂.map Φ).reindex e.symm
    have hB₁_apply : ∀ j : Fin n, Φ (Pi.single j 1) = B₁ (e.symm j) := by
      intro j
      simp [B₁, E₁]
    have hB₂_apply : ∀ j : Fin n, Φ (M j) = B₂ (e.symm j) := by
      intro j
      have hE₂ : E₂ j = M j := by
        ext k
        simp only [E₂, E₁, Module.Basis.map_apply, toLinearEquiv_apply, Pi.basisFun_apply,
          toLin_eq_toLin', toLin'_apply, mulVec_single_one, col_apply, transpose_apply]
      simp [B₂, hE₂]
    have hmod_B :
        (∏ i : ι, (1 - single (B₁ i) (1 : ZMod p))) *
          (∏ i : ι, (1 - single (B₂ i) (1 : ZMod p))) = 0 := by
      rw [← domCongr_prod_one_sub_single Φ.toAddEquiv e M B₁ B₂ hB₁_apply hB₂_apply, hmod,
        map_zero]
    have hint_B := hBasis B₁ B₂ hmod_B
    apply (domCongr ℕ ℤ Φ.toAddEquiv).injective
    rw [domCongr_prod_one_sub_single Φ.toAddEquiv e M B₁ B₂ hB₁_apply hB₂_apply, map_zero, hint_B]

/-- In positive dimension `n ≥ 1`, the standard-basis square product
`∏ j : Fin n, (1 - single (Pi.single j 1) 1) ^ 2` vanishes in
`AddMonoidAlgebra (ZMod 2) (Fin n → ZMod 2)`. -/
theorem prod_one_sub_single_sq_zmod_two_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    (∏ j : Fin n,
      (1 - single (Pi.single j 1 : Fin n → ZMod 2) (1 : ZMod 2)) ^ 2) = 0 := by
  let j₀ : Fin n := ⟨0, hn⟩
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  set e : Fin n → ZMod 2 := Pi.single j₀ 1
  have he2 : e + e = 0 := by
    ext k
    have hz : ∀ a : ZMod 2, a + a = 0 := by decide
    exact hz (e k)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [sq, sub_mul, one_mul, mul_sub, mul_one, single_mul_single, mul_one, he2,
    sub_sub, ← add_sub_assoc, ← single_add, h11, single_zero,
    zero_sub, sub_neg_eq_add, one_def, ← single_add, h11, single_zero]

/-- For every `n : ℕ`, the standard-basis square product
`∏ j : Fin n, (1 - single (Pi.single j 1) 1) ^ 2` is nonzero in
`AddMonoidAlgebra ℤ (Fin n → ZMod 2)`. -/
theorem prod_one_sub_single_sq_zmod_two_int_ne_zero (n : ℕ) :
    (∏ j : Fin n,
      (1 - single (Pi.single j 1 : Fin n → ZMod 2) (1 : ℤ)) ^ 2) ≠ 0 := by
  have hI : HasNowhereZeroImage (1 : Matrix (Fin n) (Fin n) (ZMod 2)) :=
    hasNowhereZeroImage_one (Fin n) (ZMod 2)
  have hne := (hasNowhereZeroImage_zmod_iff_prod_ne_zero Nat.prime_two
    (1 : Matrix (Fin n) (Fin n) (ZMod 2))).mp hI
  have hrow : ∀ j : Fin n, (1 : Matrix (Fin n) (Fin n) (ZMod 2)) j = Pi.single j 1 := by
    intro j
    ext k
    simp [_root_.Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [Finset.prod_pow, sq]
  simpa only [hrow] using hne

/-- Sharpness at `p = 2`: `PaperLib.Matrix.NagyPachGroupRingPropertyInDim 2 n` fails in every
positive dimension `n ≥ 1`, witnessed by the identity matrix `1 : Matrix (Fin n) (Fin n) (ZMod 2)`.
-/
theorem not_nagyPachGroupRingPropertyInDim_two {n : ℕ} (hn : 1 ≤ n) :
    ¬ NagyPachGroupRingPropertyInDim 2 n := by
  intro hNP
  have hrow : ∀ j : Fin n, (1 : Matrix (Fin n) (Fin n) (ZMod 2)) j = Pi.single j 1 := by
    intro j
    ext k
    simp [_root_.Matrix.one_apply, Pi.single_apply, eq_comm]
  have hdet : (1 : Matrix (Fin n) (Fin n) (ZMod 2)).det ≠ 0 := by
    rw [det_one]
    exact one_ne_zero
  have hmod :
      (∏ i : Fin n, (1 - single (Pi.single i (1 : ZMod 2)) (1 : ZMod 2))) *
        (∏ i : Fin n,
          (1 - single ((1 : Matrix (Fin n) (Fin n) (ZMod 2)) i) (1 : ZMod 2))) = 0 := by
    simpa only [hrow, ← sq, ← Finset.prod_pow] using
      prod_one_sub_single_sq_zmod_two_eq_zero hn
  have hint := hNP 1 hdet hmod
  have hint_sq :
      (∏ i : Fin n,
        (1 - single (Pi.single i 1 : Fin n → ZMod 2) (1 : ℤ)) ^ 2) = 0 := by
    rw [Finset.prod_pow, sq]
    simpa only [hrow] using hint
  exact prod_one_sub_single_sq_zmod_two_int_ne_zero n hint_sq

/-- Sharpness at `p = 2`: the global property `PaperLib.Matrix.NagyPachGroupRingProperty 2` is
false. -/
theorem not_nagyPachGroupRingProperty_two : ¬ NagyPachGroupRingProperty 2 :=
  fun h ↦ not_nagyPachGroupRingPropertyInDim_two (le_refl 1) (h 1)

end PaperLib.Matrix
