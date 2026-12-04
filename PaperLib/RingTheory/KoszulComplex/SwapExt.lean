module

public import PaperLib.AlgebraicGeometry.TangentPositivity.KoszulExt
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.Regular.RegularSequence

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Swap-Matrix Anticommutativity and Quotient-Ideal Annihilation for Koszul `Ext`

For a commutative ring `A` and a weakly regular sequence `f : Fin (p + 1) → A` generating
`I = ker(A → B)` with `A → B` surjective, this module extends
`PaperLib.AlgebraicGeometry.TangentPositivity.KoszulExt` with:

1. **Swap permutation matrix and determinant `-1`**: for distinct indices `i ≠ j` in `Fin n`,
   the transposition matrix `swapMatrix i j : Matrix (Fin n) (Fin n) A` has determinant `-1`
   (`det_swapMatrix`), squares to `1` (`swapMatrix_mul_self`), and acts on a tuple `f` by swapping
   the `i`-th and `j`-th entries (`sum_swapMatrix_mul`). In particular, for `p ≥ 1`, swapping
   the first (`0`) and last (`Fin.last p`) entries of a weakly regular sequence
   `f : Fin (p + 1) → A` negates the canonical top Koszul `Ext` class
   (`koszulExtTopEquiv_swap` and `koszulExtTopMap_swapFirstLast_add_eq_zero`), corresponding to
   the Griffiths–Harris Koszul comparison matrix `A₁` with `det A₁ = -1`.
2. **Ideal-multiple annihilation and denominator-difference invariance**: any element of `M` lying
   in `I • ⊤` (in particular, `f k • m` for any index `k`, such as `f (Fin.last p) • m`) maps to
   `0` under `koszulExtTopMap` (`koszulExtTopMap_eq_zero_of_mem_ker_smul_top`,
   `koszulExtTopMap_smul_entry_eq_zero`), and two elements whose difference lies in `I • ⊤` have
   identical images (`koszulExtTopMap_eq_of_sub_mem_ker_smul_top`).
3. **Localization fraction identity**: over a commutative ring `A` and a prime ideal
   `Q = (f₁, …, f_p)` with `b - s ∈ Q` and `b, s ∉ Q`, the fraction difference
   `a / b - a / s` in `Localization.AtPrime Q` lies in the extended ideal
   `Ideal.map (algebraMap A (Localization.AtPrime Q)) Q`, hence annihilates top Koszul `Ext`
   with coefficients in any `Localization.AtPrime Q`-module (`fraction_sub_mem_map_ideal`,
   `koszulExtTopMap_fraction_eq`).
4. **Concrete `[Nontrivial]` witnesses**: over `ℚ[X, Y]` with `(X, Y)` (case `p = 1`), swapping
   `X` and `Y` negates the nonzero top `Ext²` class of `1`, while `Y • 1` maps to `0`.

## Main declarations

- `AlgebraicGeometry.KoszulExt.swapMatrix`, `AlgebraicGeometry.KoszulExt.det_swapMatrix`,
  `AlgebraicGeometry.KoszulExt.swapMatrix_mul_self`,
  `AlgebraicGeometry.KoszulExt.sum_swapMatrix_mul`, `AlgebraicGeometry.KoszulExt.swapFirstLast`,
  `AlgebraicGeometry.KoszulExt.koszulExtTopEquiv_swap`,
  `AlgebraicGeometry.KoszulExt.koszulExtTopMap_swap_add_eq_zero`,
  `AlgebraicGeometry.KoszulExt.koszulExtTopMap_swapFirstLast_add_eq_zero`.
- `AlgebraicGeometry.KoszulExt.koszulExtTopMap_eq_zero_of_mem_ker_smul_top`,
  `AlgebraicGeometry.KoszulExt.koszulExtTopMap_smul_entry_eq_zero`,
  `AlgebraicGeometry.KoszulExt.koszulExtTopMap_eq_of_sub_mem_ker_smul_top`.
- `AlgebraicGeometry.KoszulExt.fraction_sub_mem_map_ideal`,
  `AlgebraicGeometry.KoszulExt.koszulExtTopMap_fraction_eq`.
- `AlgebraicGeometry.KoszulExt.isWeaklyRegular_mvPoly_finTwo`,
  `AlgebraicGeometry.KoszulExt.koszulExtTopMap_mvPoly_finTwo_ne_zero`,
  `AlgebraicGeometry.KoszulExt.koszulExtTopMap_mvPoly_finTwo_swap_add_eq_zero`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace AlgebraicGeometry.KoszulExt

universe u

section SwapTuple

/-- The tuple obtained from `f : Fin (p + 1) → α` by swapping the first (`0`) and last
(`Fin.last p`) entries. -/
def swapFirstLast {α : Type*} {p : ℕ} (f : Fin (p + 1) → α) : Fin (p + 1) → α :=
  f ∘ Equiv.swap 0 (Fin.last p)

/-- Equational unfolding of `AlgebraicGeometry.KoszulExt.swapFirstLast`. -/
theorem swapFirstLast_def {α : Type*} {p : ℕ} (f : Fin (p + 1) → α) :
    swapFirstLast f = f ∘ Equiv.swap 0 (Fin.last p) := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.KoszulExt.swapFirstLast`. -/
@[simp, grind =]
theorem swapFirstLast_apply {α : Type*} {p : ℕ} (f : Fin (p + 1) → α) (k : Fin (p + 1)) :
    swapFirstLast f k = f (Equiv.swap 0 (Fin.last p) k) := rfl

end SwapTuple

section SwapMatrix

variable {A : Type u} [CommRing A]

/-- The permutation matrix on `Fin n` swapping coordinates `i` and `j`, with entries in `A`. -/
def swapMatrix {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) A :=
  Equiv.Perm.permMatrix A (Equiv.swap i j)

/-- Equational unfolding of `AlgebraicGeometry.KoszulExt.swapMatrix`. -/
theorem swapMatrix_def {n : ℕ} (i j : Fin n) :
    (swapMatrix i j : Matrix (Fin n) (Fin n) A) = Equiv.Perm.permMatrix A (Equiv.swap i j) := rfl

/-- The determinant of the transposition matrix `swapMatrix i j` for `i ≠ j` is `-1`. -/
@[simp, grind =]
theorem det_swapMatrix {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (swapMatrix (A := A) i j).det = -1 := by
  rw [swapMatrix_def, Matrix.det_permutation, Equiv.Perm.sign_swap hij, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one]

/-- The transposition matrix `swapMatrix i j` is an involution. -/
@[simp]
theorem swapMatrix_mul_self {n : ℕ} (i j : Fin n) :
    swapMatrix (A := A) i j * swapMatrix (A := A) i j = 1 := by
  rw [swapMatrix_def, ← Matrix.permMatrix_mul, Equiv.swap_mul_self, Matrix.permMatrix_one]

/-- The column linear combination of `f` by `swapMatrix i j` swaps the `i`-th and `j`-th entries. -/
theorem sum_swapMatrix_mul {n : ℕ} (i j : Fin n) (f : Fin n → A) (k : Fin n) :
    ∑ l : Fin n, swapMatrix (A := A) i j l k * f l = f (Equiv.swap i j k) := by
  have h := congrFun (Matrix.vecMul_permMatrix (R := A) (σ := Equiv.swap i j) (v := f)) k
  simpa only [Matrix.vecMul, dotProduct, mul_comm, Function.comp_apply, Equiv.symm_swap,
    swapMatrix_def] using h

/-- Swapping two entries preserves the ideal generated by `f`. -/
theorem span_range_swap {n : ℕ} (i j : Fin n) (f : Fin n → A) :
    Ideal.span (Set.range (f ∘ Equiv.swap i j)) = Ideal.span (Set.range f) := by
  congr 1
  exact (Equiv.swap i j).surjective.range_comp f

/-- Swapping first and last entries preserves the ideal generated by `f`. -/
theorem span_range_swapFirstLast {p : ℕ} (f : Fin (p + 1) → A) :
    Ideal.span (Set.range (swapFirstLast f)) = Ideal.span (Set.range f) :=
  span_range_swap 0 (Fin.last p) f

end SwapMatrix

section KoszulSwapAndVanishing

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- Swapping two distinct entries `i ≠ j` of a weakly regular sequence `f` negates
`koszulExtTopEquiv` on every class `x : M ⧸ ker(A → B) • ⊤`. -/
theorem koszulExtTopEquiv_swap {r : ℕ} {i j : Fin r} (hij : i ≠ j) (f : Fin r → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (hreg' : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn (f ∘ Equiv.swap i j)))
    (hsurj : Function.Surjective (algebraMap A B))
    (hker : RingHom.ker (algebraMap A B) = Ideal.span (Set.range f))
    (M : ModuleCat.{u} A)
    (x : M ⧸ (RingHom.ker (algebraMap A B) • (⊤ : Submodule A M))) :
    koszulExtTopEquiv (B := B) f hreg hsurj hker M x =
      -koszulExtTopEquiv (B := B) (f ∘ Equiv.swap i j) hreg' hsurj
        (hker.trans (span_range_swap i j f).symm) M x := by
  have h := koszulExtTopEquiv_change_of_generators (B := B) f (f ∘ Equiv.swap i j)
    hreg hreg' hsurj hker (hker.trans (span_range_swap i j f).symm)
    (swapMatrix i j) (fun k ↦ (sum_swapMatrix_mul i j f k).symm) M x
  rw [det_swapMatrix hij, neg_one_smul] at h
  exact h

/-- Swapping two distinct entries `i ≠ j` of a weakly regular sequence `f` yields opposite top
Koszul `Ext` classes, so their sum vanishes in `Ext^r_A(B, M)`. -/
theorem koszulExtTopMap_swap_add_eq_zero {r : ℕ} {i j : Fin r} (hij : i ≠ j) (f : Fin r → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (hreg' : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn (f ∘ Equiv.swap i j)))
    (hsurj : Function.Surjective (algebraMap A B))
    (hker : RingHom.ker (algebraMap A B) = Ideal.span (Set.range f))
    (M : ModuleCat.{u} A) (m : M) :
    koszulExtTopMap (B := B) f hreg hsurj hker M m +
      koszulExtTopMap (B := B) (f ∘ Equiv.swap i j) hreg' hsurj
        (hker.trans (span_range_swap i j f).symm) M m = 0 := by
  have h := koszulExtTopEquiv_swap (B := B) hij f hreg hreg' hsurj hker M
    (Submodule.Quotient.mk m)
  rw [koszulExtTopEquiv_mk, koszulExtTopEquiv_mk] at h
  rw [h, neg_add_cancel]

/-- **Griffiths–Harris swap cancellation (`A₁` with `det A₁ = -1`)**: for `p ≥ 1`, swapping the
first (`0`) and last (`Fin.last p`) entries of a weakly regular sequence `f : Fin (p + 1) → A`
yields opposite top Koszul `Ext^{p+1}_A(B, M)` classes, whose sum is `0`. -/
theorem koszulExtTopMap_swapFirstLast_add_eq_zero {p : ℕ} (hp : 1 ≤ p) (f : Fin (p + 1) → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (hreg' : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn (swapFirstLast f)))
    (hsurj : Function.Surjective (algebraMap A B))
    (hker : RingHom.ker (algebraMap A B) = Ideal.span (Set.range f))
    (M : ModuleCat.{u} A) (m : M) :
    koszulExtTopMap (B := B) f hreg hsurj hker M m +
      koszulExtTopMap (B := B) (swapFirstLast f) hreg' hsurj
        (hker.trans (span_range_swapFirstLast f).symm) M m = 0 := by
  have hne : (0 : Fin (p + 1)) ≠ Fin.last p := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  exact koszulExtTopMap_swap_add_eq_zero (B := B) hne f hreg hreg' hsurj hker M m

/-- Any element `m ∈ ker(A → B) • ⊤` maps to `0` under `koszulExtTopMap`. -/
theorem koszulExtTopMap_eq_zero_of_mem_ker_smul_top {r : ℕ} (f : Fin r → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (hsurj : Function.Surjective (algebraMap A B))
    (hker : RingHom.ker (algebraMap A B) = Ideal.span (Set.range f))
    (M : ModuleCat.{u} A) {m : M}
    (hm : m ∈ (RingHom.ker (algebraMap A B) • (⊤ : Submodule A M))) :
    koszulExtTopMap (B := B) f hreg hsurj hker M m = 0 := by
  rw [← LinearMap.mem_ker, ker_koszulExtTopMap (B := B) f hreg hsurj hker M]
  exact hm

/-- Scalar multiplication by any generator `f k` of the regular sequence annihilates
`koszulExtTopMap`. -/
theorem koszulExtTopMap_smul_entry_eq_zero {r : ℕ} (f : Fin r → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (hsurj : Function.Surjective (algebraMap A B))
    (hker : RingHom.ker (algebraMap A B) = Ideal.span (Set.range f))
    (M : ModuleCat.{u} A) (k : Fin r) (m : M) :
    koszulExtTopMap (B := B) f hreg hsurj hker M (f k • m) = 0 :=
  koszulExtTopMap_eq_zero_of_mem_ker_smul_top (B := B) f hreg hsurj hker M <|
    Submodule.smul_mem_smul (hker.symm ▸ Ideal.subset_span ⟨k, rfl⟩) Submodule.mem_top

/-- Two elements `m₁, m₂ : M` whose difference lies in `ker(A → B) • ⊤` determine the same top
Koszul `Ext` class. -/
theorem koszulExtTopMap_eq_of_sub_mem_ker_smul_top {r : ℕ} (f : Fin r → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (hsurj : Function.Surjective (algebraMap A B))
    (hker : RingHom.ker (algebraMap A B) = Ideal.span (Set.range f))
    (M : ModuleCat.{u} A) {m₁ m₂ : M}
    (hdiff : m₁ - m₂ ∈ (RingHom.ker (algebraMap A B) • (⊤ : Submodule A M))) :
    koszulExtTopMap (B := B) f hreg hsurj hker M m₁ =
      koszulExtTopMap (B := B) f hreg hsurj hker M m₂ := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact koszulExtTopMap_eq_zero_of_mem_ker_smul_top (B := B) f hreg hsurj hker M hdiff

end KoszulSwapAndVanishing

section FractionDifference

variable {A : Type u} [CommRing A]

/-- If `b - s ∈ Q` for a prime ideal `Q : Ideal A` with `b ∉ Q` and `s ∉ Q`, then in the
localization `Localization.AtPrime Q`, the fraction difference `a / b - a / s` belongs to the
extended ideal `Q · A_Q`. -/
theorem fraction_sub_mem_map_ideal {Q : Ideal A} [Q.IsPrime] {a b s : A}
    (hb : b ∉ Q) (hs : s ∉ Q) (hsub : b - s ∈ Q) :
    IsLocalization.mk' (Localization.AtPrime Q) a (⟨b, hb⟩ : Q.primeCompl) -
      IsLocalization.mk' (Localization.AtPrime Q) a (⟨s, hs⟩ : Q.primeCompl) ∈
      Ideal.map (algebraMap A (Localization.AtPrime Q)) Q := by
  let sb : Q.primeCompl := ⟨b, hb⟩
  let ss : Q.primeCompl := ⟨s, hs⟩
  have heq : IsLocalization.mk' (Localization.AtPrime Q) a sb -
      IsLocalization.mk' (Localization.AtPrime Q) a ss =
      IsLocalization.mk' (Localization.AtPrime Q) (a * (s - b)) (sb * ss) := by
    apply IsLocalization.eq_mk'_iff_mul_eq.mpr
    rw [sub_mul]
    have hmul : algebraMap A (Localization.AtPrime Q) ((sb * ss : Q.primeCompl) : A) =
        algebraMap A (Localization.AtPrime Q) b * algebraMap A (Localization.AtPrime Q) s :=
      map_mul _ b s
    rw [hmul]
    have hb_eq : IsLocalization.mk' (Localization.AtPrime Q) a sb *
        algebraMap A (Localization.AtPrime Q) b = algebraMap A (Localization.AtPrime Q) a := by
      rw [mul_comm]
      exact IsLocalization.mk'_spec' (Localization.AtPrime Q) a sb
    have hs_eq : IsLocalization.mk' (Localization.AtPrime Q) a ss *
        algebraMap A (Localization.AtPrime Q) s = algebraMap A (Localization.AtPrime Q) a := by
      rw [mul_comm]
      exact IsLocalization.mk'_spec' (Localization.AtPrime Q) a ss
    calc IsLocalization.mk' (Localization.AtPrime Q) a sb *
            (algebraMap A (Localization.AtPrime Q) b * algebraMap A (Localization.AtPrime Q) s) -
          IsLocalization.mk' (Localization.AtPrime Q) a ss *
            (algebraMap A (Localization.AtPrime Q) b * algebraMap A (Localization.AtPrime Q) s)
        = (IsLocalization.mk' (Localization.AtPrime Q) a sb *
            algebraMap A (Localization.AtPrime Q) b) * algebraMap A (Localization.AtPrime Q) s -
          (IsLocalization.mk' (Localization.AtPrime Q) a ss *
            algebraMap A (Localization.AtPrime Q) s) * algebraMap A (Localization.AtPrime Q) b := by
          ring
      _ = algebraMap A (Localization.AtPrime Q) a * algebraMap A (Localization.AtPrime Q) s -
          algebraMap A (Localization.AtPrime Q) a * algebraMap A (Localization.AtPrime Q) b := by
          rw [hb_eq, hs_eq]
      _ = algebraMap A (Localization.AtPrime Q) (a * (s - b)) := by
          rw [map_mul, map_sub]; ring
  rw [heq]
  have hmem : a * (s - b) ∈ Q := by
    have hneg : s - b ∈ Q := by
      rw [show s - b = -(b - s) by ring]
      exact Q.neg_mem hsub
    exact Q.mul_mem_left a hneg
  have hmk : IsLocalization.mk' (Localization.AtPrime Q) (a * (s - b)) (sb * ss) =
      IsLocalization.mk' (Localization.AtPrime Q) 1 (sb * ss) *
        algebraMap A (Localization.AtPrime Q) (a * (s - b)) := by
    rw [IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
  rw [hmk]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hmem)

/-- In `Localization.AtPrime Q` for a prime ideal `Q = (f₁, …, f_p)`, if `b - s ∈ Q` with
`b, s ∉ Q`, then scaling a module element `ω` by `a / b` and by `a / s` yield the same class
under `koszulExtTopMap` for the extended regular sequence `f`. -/
theorem koszulExtTopMap_fraction_eq {Q : Ideal A} [Q.IsPrime] {B : Type u} [CommRing B]
    [Algebra (Localization.AtPrime Q) B] {r : ℕ} (f : Fin r → Localization.AtPrime Q)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime Q) (List.ofFn f))
    (hsurj : Function.Surjective (algebraMap (Localization.AtPrime Q) B))
    (hker : RingHom.ker (algebraMap (Localization.AtPrime Q) B) = Ideal.span (Set.range f))
    (hQ : Ideal.map (algebraMap A (Localization.AtPrime Q)) Q ≤
      RingHom.ker (algebraMap (Localization.AtPrime Q) B))
    (M : ModuleCat.{u} (Localization.AtPrime Q)) (ω : M) {a b s : A}
    (hb : b ∉ Q) (hs : s ∉ Q) (hsub : b - s ∈ Q) :
    koszulExtTopMap (B := B) f hreg hsurj hker M
        (IsLocalization.mk' (Localization.AtPrime Q) a (⟨b, hb⟩ : Q.primeCompl) • ω) =
      koszulExtTopMap (B := B) f hreg hsurj hker M
        (IsLocalization.mk' (Localization.AtPrime Q) a (⟨s, hs⟩ : Q.primeCompl) • ω) := by
  refine koszulExtTopMap_eq_of_sub_mem_ker_smul_top (B := B) f hreg hsurj hker M ?_
  rw [← sub_smul]
  exact Submodule.smul_mem_smul (hQ (fraction_sub_mem_map_ideal hb hs hsub)) Submodule.mem_top

end FractionDifference

section Witnesses

/-- Over `ℚ[X₀, X₁]`, the coordinate variables `(X₀, X₁)` form a weakly regular sequence. -/
theorem isWeaklyRegular_mvPoly_finTwo :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) ℚ)
      (List.ofFn (fun i : Fin 2 ↦ MvPolynomial.X (R := ℚ) i)) := by
  have heq : List.ofFn (fun i : Fin 2 ↦ MvPolynomial.X (R := ℚ) i) =
      [(0 : Fin 2), 1].map (MvPolynomial.X (R := ℚ)) := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    rfl
  rw [heq]
  exact MvPolynomial.isWeaklyRegular_map_X [(0 : Fin 2), 1] (by decide)

/-- Over `ℚ[X₀, X₁]`, the swapped coordinate sequence `(X₁, X₀)` is also weakly regular. -/
theorem isWeaklyRegular_mvPoly_finTwo_swap :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) ℚ)
      (List.ofFn (swapFirstLast (fun i : Fin 2 ↦ MvPolynomial.X (R := ℚ) i))) := by
  have heq : List.ofFn (swapFirstLast (fun i : Fin 2 ↦ MvPolynomial.X (R := ℚ) i)) =
      [(1 : Fin 2), 0].map (MvPolynomial.X (R := ℚ)) := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp [swapFirstLast_apply]
  rw [heq]
  exact MvPolynomial.isWeaklyRegular_map_X [(1 : Fin 2), 0] (by decide)

/-- **Non-triviality witness**: over `ℚ[X₀, X₁]`, the top Koszul `Ext²` class of `1` for `(X₀, X₁)`
is nonzero. -/
theorem koszulExtTopMap_mvPoly_finTwo_ne_zero :
    koszulExtTopMap
      (B := MvPolynomial (Fin 2) ℚ ⧸
        Ideal.span (Set.range (fun i : Fin 2 ↦ MvPolynomial.X (R := ℚ) i)))
      (fun i : Fin 2 ↦ MvPolynomial.X (R := ℚ) i)
      isWeaklyRegular_mvPoly_finTwo
      Ideal.Quotient.mk_surjective
      Ideal.mk_ker
      (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
      (1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
  intro h0
  have hmem : (1 : MvPolynomial (Fin 2) ℚ) ∈
      LinearMap.ker (koszulExtTopMap
        (B := MvPolynomial (Fin 2) ℚ ⧸
          Ideal.span (Set.range (fun i : Fin 2 ↦ MvPolynomial.X (R := ℚ) i)))
        (fun i : Fin 2 ↦ MvPolynomial.X (R := ℚ) i)
        isWeaklyRegular_mvPoly_finTwo
        Ideal.Quotient.mk_surjective
        Ideal.mk_ker
        (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))) := h0
  rw [ker_koszulExtTopMap, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker, smul_eq_mul,
    Ideal.mul_top] at hmem
  have hev : MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : ℚ)) (1 : MvPolynomial (Fin 2) ℚ) = 0 := by
    refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r _ _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hmem
    rintro _ ⟨i, rfl⟩
    simp
  simp at hev

/-- **Swap-cancellation witness**: over `ℚ[X₀, X₁]`, summing the top Koszul `Ext²` classes of `1`
for `(X₀, X₁)` and `(X₁, X₀)` gives `0`. -/
theorem koszulExtTopMap_mvPoly_finTwo_swap_add_eq_zero :
    koszulExtTopMap
      (B := MvPolynomial (Fin 2) ℚ ⧸
        Ideal.span (Set.range (fun i : Fin 2 ↦ MvPolynomial.X (R := ℚ) i)))
      (fun i : Fin 2 ↦ MvPolynomial.X (R := ℚ) i)
      isWeaklyRegular_mvPoly_finTwo
      Ideal.Quotient.mk_surjective
      Ideal.mk_ker
      (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
      (1 : MvPolynomial (Fin 2) ℚ) +
    koszulExtTopMap
      (B := MvPolynomial (Fin 2) ℚ ⧸
        Ideal.span (Set.range (fun i : Fin 2 ↦ MvPolynomial.X (R := ℚ) i)))
      (swapFirstLast (fun i : Fin 2 ↦ MvPolynomial.X (R := ℚ) i))
      isWeaklyRegular_mvPoly_finTwo_swap
      Ideal.Quotient.mk_surjective
      (Ideal.mk_ker.trans
        (span_range_swapFirstLast (fun i : Fin 2 ↦ MvPolynomial.X (R := ℚ) i)).symm)
      (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
      (1 : MvPolynomial (Fin 2) ℚ) = 0 :=
  koszulExtTopMap_swapFirstLast_add_eq_zero (le_refl 1) _ isWeaklyRegular_mvPoly_finTwo
    isWeaklyRegular_mvPoly_finTwo_swap Ideal.Quotient.mk_surjective Ideal.mk_ker _ 1

end Witnesses

end AlgebraicGeometry.KoszulExt

end
