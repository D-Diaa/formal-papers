module

public import PaperLib.Topology.LeibnizCohomology.CochainComplex.Functoriality
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.LinearAlgebra.Alternating.Basic

import TauCeti.LinearAlgebra.Alternating.Derivation

/-!
# Chevalley–Eilenberg Subcomplex, Lie-zation Comparison, and Low-Degree Comparison

This module constructs the canonical symmetric Leibniz bimodule of a Lie module, the full-degree
Chevalley–Eilenberg subcomplex inside the Loday–Pirashvili Leibniz cochain complex over an
arbitrary commutative ring `R` (without invertibility assumptions on `2`), `LieModule`-indexed
entry points, the universal Lie-zation comparison homomorphism, the low-degree comparison theorem
(`κ^0 ≃`, `κ^1 ≃`, `κ^2` injective and non-surjective), and the trivial Lie module wrapper
`LieModule.TrivialMod`:

1. **Symmetric Leibniz bimodule of a Lie module**:
   every Lie `G`-module `M` carries the canonical symmetric Leibniz bimodule structure
   `LeibnizBimodule.ofLieModule R G M` (`lact x m = ⁅x, m⁆`, `ract m x = -⁅x, m⁆`), agreeing with
   `LeibnizBimodule.trivial R G M` when `M` is a trivial Lie module.
2. **Characteristic-free alternating stability and Chevalley–Eilenberg subcomplex**:
   using Cartan calculus on multilinear cochains, we prove stability of
   `AlternatingMap R G M (Fin n)` under `LeibnizBimodule.coboundary` for any symmetric Leibniz
   bimodule `B` over `G` (`LeibnizBimodule.coboundary_toMultilinearMap_eq_zero_of_eq`), and
   construct `LeibnizBimodule.chevalleyCoboundary`, cocycles, coboundaries, concrete cohomology
   `LeibnizBimodule.chevalleyCohomology`, categorical `ModuleCat R` cochain complex and chain map
   `LeibnizBimodule.chevalleyToLeibnizCochainChainMap`, and the Loday–Pirashvili comparison
   homomorphism `LeibnizBimodule.chevalleyToLeibnizCohomology`.
3. **`LieModule` entry points and universal Lie-zation comparison**:
   `LieModule.chevalleyCoboundary`, `LieModule.chevalleyCocycles`,
   `LieModule.chevalleyCoboundaries`, `LieModule.chevalleyCohomology`,
   `LieModule.chevalleyCochainComplex`, `LieModule.chevalleyToLeibnizChainMap`,
   `LieModule.chevalleyToLeibnizCohomology`, and
   `LeftLeibnizAlgebra.liezationChevalleyToLeibnizCohomology`.
4. **Low-degree comparison theorem**:
   for any symmetric Leibniz bimodule `B` over `G` (and any Lie `G`-module `M`), the comparison
   maps in degrees `0` and `1` are `R`-linear isomorphisms, the degree-`2` comparison map is
   unconditionally injective, and over any nontrivial commutative ring `R` the abelian Lie algebra
   `R` with trivial coefficients `R` has `H^2_{\mathrm{CE}}(R; R) = 0` while `κ^2` is not
   surjective.
5. **Trivial Lie module wrapper**:
   `LieModule.TrivialMod G M` equips any `R`-module `M` with the trivial Lie `G`-module structure.

## Main definitions

- `LeibnizBimodule.ofLieModule`: canonical symmetric Leibniz bimodule of a Lie module.
- `LeibnizBimodule.chevalleyCoboundary`, `LeibnizBimodule.chevalleyCocycles`,
  `LeibnizBimodule.chevalleyCoboundaries`, `LeibnizBimodule.chevalleyCohomology`,
  `LeibnizBimodule.mkChevalleyCohomology`, `LeibnizBimodule.chevalleyCochainComplex`,
  `LeibnizBimodule.chevalleyToLeibnizCochainChainMap`,
  `LeibnizBimodule.chevalleyToLeibnizCohomology`: Chevalley–Eilenberg subcomplex and comparison
  homomorphism for a symmetric Leibniz bimodule.
- `LieModule.chevalleyCoboundary`, `LieModule.chevalleyCocycles`,
  `LieModule.chevalleyCoboundaries`, `LieModule.chevalleyCohomology`,
  `LieModule.chevalleyCochainComplex`, `LieModule.chevalleyToLeibnizChainMap`,
  `LieModule.chevalleyToLeibnizCohomology`,
  `LeftLeibnizAlgebra.liezationChevalleyToLeibnizCohomology`: `LieModule`-indexed entry points
  and universal Lie-zation comparison homomorphism.
- `LeibnizBimodule.altZeroEquivMultilinear`, `LeibnizBimodule.altOneEquivMultilinear`,
  `LeibnizBimodule.chevalleyToLeibnizCohomologyZeroEquiv`,
  `LeibnizBimodule.chevalleyToLeibnizCohomologyOneEquiv`,
  `LieModule.chevalleyToLeibnizCohomologyZeroEquiv`,
  `LieModule.chevalleyToLeibnizCohomologyOneEquiv`: low-degree cochain and cohomology
  equivalences.
- `LieModule.TrivialMod`: trivial Lie module wrapper.

## Main results

- `LeibnizBimodule.isSymmetric_ofLieModule`, `LeibnizBimodule.ofLieModule_eq_trivial`:
  symmetry and triviality compatibility of `LeibnizBimodule.ofLieModule`.
- `LeibnizBimodule.coboundary_toMultilinearMap_eq_zero_of_eq`: characteristic-free stability of
  alternating cochains under the Leibniz coboundary.
- `LeibnizBimodule.chevalleyCoboundary_comp_chevalleyCoboundary`,
  `LeibnizBimodule.chevalleyCoboundaries_le_chevalleyCocycles`,
  `LieModule.chevalleyCoboundary_comp_chevalleyCoboundary`: square-zero laws `d^2 = 0`.
- `LeibnizBimodule.chevalleyToLeibnizCohomology_two_injective`,
  `LeibnizBimodule.subsingleton_chevalleyCohomology_two_trivial`,
  `LeibnizBimodule.not_surjective_chevalleyToLeibnizCohomology_two_trivial`,
  `LieModule.chevalleyToLeibnizCohomology_two_injective`,
  `LieModule.subsingleton_chevalleyCohomology_two_ring`,
  `LieModule.not_surjective_chevalleyToLeibnizCohomology_two_ring`: degree-`2` injectivity and
  strict non-surjectivity over any nontrivial commutative ring.

## References

- Claude Chevalley and Samuel Eilenberg, *Cohomology theory of Lie groups and Lie algebras*,
  Trans. Amer. Math. Soc. **63** (1948), 85–124, `DOI:10.1090/s0002-9947-1948-0024908-8`.
- Jean-Louis Loday and Teimuraz Pirashvili, *Universal enveloping algebras of Leibniz algebras and
  (co)homology*, Math. Ann. **296** (1993), 139–158, `DOI:10.1007/bf01445099`.
- Teimuraz Pirashvili, *On Leibniz homology*, Ann. Inst. Fourier (Grenoble) **44** (1994),
  no. 2, 401–411, `DOI:10.5802/aif.1403`.
- Alice Fialowski, Louis Magnin, and Ashis Mandal, *About Leibniz cohomology and deformations of
  Lie algebras*, J. Algebra **383** (2013), 63–77, `DOI:10.1016/j.jalgebra.2013.02.024`.
-/

public section

open CategoryTheory

universe u v w

namespace LeibnizBimodule

/-! ### Symmetric Leibniz Bimodule of a Lie Module and Alternating Stability -/

section LieModuleBridge

variable (R : Type u) (G : Type v) (M : Type w) [CommRing R] [LieRing G] [LieAlgebra R G]
variable [AddCommGroup M] [Module R M] [LieRingModule G M] [LieModule R G M]

/-- Canonical symmetric Leibniz `G`-bimodule structure on a Lie `G`-module `M` over `R`, with left
action `lact x m = ⁅x, m⁆` and right action `ract m x = -⁅x, m⁆`. -/
@[expose]
def ofLieModule : LeibnizBimodule R G M :=
  let lactMap : G →ₗ[R] M →ₗ[R] M :=
    LinearMap.mk₂ R (fun x m ↦ ⁅x, m⁆) add_lie smul_lie lie_add lie_smul
  { lact := lactMap, ract := (-lactMap).flip, lact_lact := leibniz_lie
    lact_ract := fun x y m ↦ by
      simp only [lactMap, LinearMap.mk₂_apply, LinearMap.flip_apply, LinearMap.neg_apply,
        lie_neg, leibniz_lie x y m]; abel
    ract_lie := fun x y m ↦ by
      simp only [lactMap, LinearMap.mk₂_apply, LinearMap.flip_apply, LinearMap.neg_apply,
        lie_neg, leibniz_lie x y m]; abel }

variable {R G M}

@[simp, grind =]
theorem ofLieModule_lact_apply (x : G) (m : M) : (ofLieModule R G M).lact x m = ⁅x, m⁆ := rfl

@[simp, grind =]
theorem ofLieModule_ract_apply (m : M) (x : G) : (ofLieModule R G M).ract m x = -⁅x, m⁆ := rfl

variable (R G M)

/-- `ofLieModule R G M` is a symmetric Leibniz bimodule in arbitrary characteristic. -/
theorem isSymmetric_ofLieModule : (ofLieModule R G M).IsSymmetric :=
  fun x m ↦ add_neg_cancel ⁅x, m⁆

/-- For a trivial Lie module (`LieModule.IsTrivial G M`), `ofLieModule R G M = trivial R G M`. -/
theorem ofLieModule_eq_trivial [LieModule.IsTrivial G M] :
    ofLieModule R G M = trivial R G M := by ext x m <;> simp [trivial_lie_zero]

end LieModuleBridge

section AlternatingStability

variable {R : Type u} {G : Type v} {M : Type w} [CommRing R] [LieRing G] [LieAlgebra R G]
variable [AddCommGroup M] [Module R M]

/-- Characteristic-free alternating stability: for any symmetric Leibniz bimodule `B` over a Lie
`R`-algebra `G` and any alternating `n`-cochain `f`, `B.coboundary n f.toMultilinearMap` vanishes
on every `(n + 1)`-tuple with two equal entries at distinct indices. -/
theorem coboundary_toMultilinearMap_eq_zero_of_eq
    {B : LeibnizBimodule R G M} (hB : B.IsSymmetric) (n : ℕ) :
    ∀ (f : AlternatingMap R G M (Fin n)) (v : Fin (n + 1) → G) {a b : Fin (n + 1)},
      v a = v b → a ≠ b → B.coboundary n f.toMultilinearMap v = 0 := by
  induction n with
  | zero => intro _ _ a b _ hab; exact False.elim (hab (Fin.ext (by omega)))
  | succ n ih =>
    cases n with
    | zero =>
      intro f v a b hv hab
      have h01 : v 0 = v 1 := by
        fin_cases a <;> fin_cases b
        · exact False.elim (hab rfl)
        · exact hv
        · exact hv.symm
        · exact False.elim (hab rfl)
      rw [B.coboundary_one_apply, B.ract_eq_neg_lact_of_isSymmetric hB, h01, lie_self]
      have hz : (![(0 : G)] : Fin 1 → G) = 0 := by ext i; fin_cases i; rfl
      have hf0 : f.toMultilinearMap (![(0 : G)]) = 0 := by
        rw [hz]; exact f.toMultilinearMap.map_zero
      rw [hf0]; abel
    | succ m =>
      intro f v a b hv hab
      wlog hab_lt : a < b generalizing a b
      · exact this hv.symm hab.symm (lt_of_le_of_ne (le_of_not_gt hab_lt) hab.symm)
      have hCase1 : ∀ (x₀ : G) (w : Fin (m + 2) → G) {p q : Fin (m + 2)},
          p ≠ q → w p = w q → B.coboundary (m + 2) f.toMultilinearMap (Fin.cons x₀ w) = 0 := by
        intro x₀ w p q hpq hwpq
        change leibnizInterior R x₀ (B.coboundary (m + 2) f.toMultilinearMap) w = 0
        have hθ : B.coadjointLieDeriv (m + 2) x₀ f.toMultilinearMap w = 0 := by
          have hder := ((LeftLeibnizAlgebra.bracketBil R G x₀).alternatingDerivation f
            ).map_eq_zero_of_eq w hwpq hpq
          rw [B.coadjointLieDeriv_apply, AlternatingMap.coe_multilinearMap,
            f.map_eq_zero_of_eq w hwpq hpq, map_zero, zero_sub, neg_eq_zero]
          simpa [LinearMap.alternatingDerivation_apply] using hder
        rw [B.leibnizInterior_coboundary_succ (m + 1) x₀ f.toMultilinearMap, sub_apply, hθ]
        exact sub_eq_zero.mpr (ih (f.curryLeft x₀) w hwpq hpq).symm
      cases a using Fin.cases with
      | succ p =>
        cases b using Fin.cases with
        | zero => exact False.elim (Nat.not_lt_zero _ hab_lt)
        | succ q =>
          rw [← Fin.cons_self_tail v]
          exact hCase1 (v 0) (Fin.tail v) (fun h ↦ hab (congrArg Fin.succ h)) hv
      | zero =>
        cases b using Fin.cases with
        | zero => exact False.elim (hab rfl)
        | succ b' =>
          cases b' using Fin.cases with
          | zero =>
            set x := v 0; set u : Fin (m + 1) → G := Fin.tail (Fin.tail v)
            have hv_eq : v = Fin.cons x (Fin.cons x u) := by
              ext k; cases k using Fin.cases with
              | zero => rfl
              | succ k' =>
                cases k' using Fin.cases with
                | zero => exact hv.symm
                | succ _ => rfl
            rw [hv_eq]
            change leibnizInterior R x (leibnizInterior R x
              (B.coboundary (m + 2) f.toMultilinearMap)) u = 0
            rw [B.leibnizInterior_leibnizInterior_coboundary m x x f.toMultilinearMap]
            have hff : leibnizInterior R x (leibnizInterior R x f.toMultilinearMap) = 0 := by
              ext z; rw [leibnizInterior_apply, leibnizInterior_apply, zero_apply]
              exact f.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl Fin.zero_ne_one
            rw [lie_self, leibnizInterior_zero, hff, map_zero]; simp
          | succ r =>
            set x := v 0; set y := v 1; set u : Fin (m + 1) → G := Fin.tail (Fin.tail v)
            have hv_eq : v = Fin.cons x (Fin.cons y u) := by
              ext k; cases k using Fin.cases with
              | zero => rfl
              | succ k' => cases k' using Fin.cases <;> rfl
            rw [hv_eq]
            have hsum : leibnizInterior R y (leibnizInterior R x
                (B.coboundary (m + 2) f.toMultilinearMap)) +
              leibnizInterior R x (leibnizInterior R y
                (B.coboundary (m + 2) f.toMultilinearMap)) = 0 := by
              rw [B.leibnizInterior_leibnizInterior_coboundary m x y f.toMultilinearMap,
                B.leibnizInterior_leibnizInterior_coboundary m y x f.toMultilinearMap]
              have hxy_lie : leibnizInterior R ⁅x, y⁆ f.toMultilinearMap +
                  leibnizInterior R ⁅y, x⁆ f.toMultilinearMap = 0 := by
                rw [← leibnizInterior_add, ← lie_skew y x, add_neg_cancel, leibnizInterior_zero]
              have hxy_ins : leibnizInterior R y (leibnizInterior R x f.toMultilinearMap) +
                  leibnizInterior R x (leibnizInterior R y f.toMultilinearMap) = 0 := by
                ext z
                rw [add_apply, zero_apply, leibnizInterior_apply, leibnizInterior_apply,
                  leibnizInterior_apply, leibnizInterior_apply]
                change f (Matrix.vecCons x (Matrix.vecCons y z)) +
                  f (Matrix.vecCons y (Matrix.vecCons x z)) = 0
                rw [← Matrix.cons_cons_comp_swap_zero_one x y z]
                exact f.map_add_swap _ Fin.zero_ne_one
              have hcob_ins : B.coboundary m (leibnizInterior R y
                  (leibnizInterior R x f.toMultilinearMap)) +
                B.coboundary m (leibnizInterior R x
                  (leibnizInterior R y f.toMultilinearMap)) = 0 := by
                rw [← map_add, hxy_ins, map_zero]
              set dyx := B.coboundary m
                (leibnizInterior R y (leibnizInterior R x f.toMultilinearMap))
              set dxy := B.coboundary m
                (leibnizInterior R x (leibnizInterior R y f.toMultilinearMap))
              calc
                (B.coadjointLieDeriv (m + 1) x (leibnizInterior R y f.toMultilinearMap) -
                  leibnizInterior R ⁅x, y⁆ f.toMultilinearMap -
                  B.coadjointLieDeriv (m + 1) y (leibnizInterior R x f.toMultilinearMap) + dyx) +
                (B.coadjointLieDeriv (m + 1) y (leibnizInterior R x f.toMultilinearMap) -
                  leibnizInterior R ⁅y, x⁆ f.toMultilinearMap -
                  B.coadjointLieDeriv (m + 1) x (leibnizInterior R y f.toMultilinearMap) + dxy) =
                -(leibnizInterior R ⁅x, y⁆ f.toMultilinearMap +
                  leibnizInterior R ⁅y, x⁆ f.toMultilinearMap) + (dyx + dxy) := by abel
                _ = 0 := by rw [hxy_lie, hcob_ins, neg_zero, zero_add]
            have hswap_zero : B.coboundary (m + 2) f.toMultilinearMap
                (Fin.cons y (Fin.cons x u)) = 0 :=
              hCase1 y (Fin.cons x u) (p := 0) (q := r.succ) (Fin.succ_ne_zero r).symm hv
            have hsum_u := MultilinearMap.congr_fun hsum u
            simp only [add_apply, zero_apply, leibnizInterior_apply] at hsum_u
            rw [hswap_zero, add_zero] at hsum_u; exact hsum_u

/-- The degree-`n` Chevalley–Eilenberg coboundary homomorphism
`δ^n_{\mathrm{CE}} : Alt_R^n(G, M) →ₗ[R] Alt_R^{n+1}(G, M)` on a symmetric Leibniz bimodule `B`. -/
@[expose]
def chevalleyCoboundary {B : LeibnizBimodule R G M} (hB : B.IsSymmetric) (n : ℕ) :
    AlternatingMap R G M (Fin n) →ₗ[R] AlternatingMap R G M (Fin (n + 1)) where
  toFun f :=
    { B.coboundary n f.toMultilinearMap with
      map_eq_zero_of_eq' := fun v a b hv hab ↦
        B.coboundary_toMultilinearMap_eq_zero_of_eq hB n f v hv hab }
  map_add' f g := by
    ext v; exact MultilinearMap.congr_fun
      (map_add (B.coboundary n) f.toMultilinearMap g.toMultilinearMap) v
  map_smul' r f := by
    ext v; exact MultilinearMap.congr_fun (map_smul (B.coboundary n) r f.toMultilinearMap) v

/-- Underlying multilinear characterization of `B.chevalleyCoboundary hB n`. -/
@[simp]
theorem toMultilinearMap_chevalleyCoboundary {B : LeibnizBimodule R G M} (hB : B.IsSymmetric)
    (n : ℕ) (f : AlternatingMap R G M (Fin n)) :
    (B.chevalleyCoboundary hB n f).toMultilinearMap = B.coboundary n f.toMultilinearMap := rfl

@[simp, grind =]
theorem chevalleyCoboundary_apply {B : LeibnizBimodule R G M} (hB : B.IsSymmetric)
    (n : ℕ) (f : AlternatingMap R G M (Fin n)) (v : Fin (n + 1) → G) :
    B.chevalleyCoboundary hB n f v = B.coboundary n f.toMultilinearMap v := rfl

/-- Explicit degree-`0` evaluation formula for `B.chevalleyCoboundary hB 0`. -/
theorem chevalleyCoboundary_zero_apply {B : LeibnizBimodule R G M} (hB : B.IsSymmetric)
    (f : AlternatingMap R G M (Fin 0)) (x : Fin 1 → G) :
    B.chevalleyCoboundary hB 0 f x = B.lact (x 0) (f 0) := by
  rw [chevalleyCoboundary_apply, B.coboundary_zero_apply, B.ract_eq_neg_lact_of_isSymmetric hB,
    neg_neg]; rfl

/-- Explicit degree-`1` evaluation formula for `B.chevalleyCoboundary hB 1`. -/
theorem chevalleyCoboundary_one_apply {B : LeibnizBimodule R G M} (hB : B.IsSymmetric)
    (f : AlternatingMap R G M (Fin 1)) (x : Fin 2 → G) :
    B.chevalleyCoboundary hB 1 f x =
      B.lact (x 0) (f ![x 1]) - B.lact (x 1) (f ![x 0]) - f ![⁅x 0, x 1⁆] := by
  rw [chevalleyCoboundary_apply, B.coboundary_one_apply, B.ract_eq_neg_lact_of_isSymmetric hB]
  change B.lact (x 0) (f ![x 1]) + -B.lact (x 1) (f ![x 0]) - f ![⁅x 0, x 1⁆] = _; abel

/-- Explicit degree-`2` evaluation formula for `B.chevalleyCoboundary hB 2`. -/
theorem chevalleyCoboundary_two_apply {B : LeibnizBimodule R G M} (hB : B.IsSymmetric)
    (f : AlternatingMap R G M (Fin 2)) (x : Fin 3 → G) :
    B.chevalleyCoboundary hB 2 f x =
      B.lact (x 0) (f ![x 1, x 2]) - B.lact (x 1) (f ![x 0, x 2]) +
      B.lact (x 2) (f ![x 0, x 1]) - f ![⁅x 0, x 1⁆, x 2] +
      f ![x 0, ⁅x 1, x 2⁆] - f ![x 1, ⁅x 0, x 2⁆] := by
  rw [chevalleyCoboundary_apply, B.coboundary_two_apply, B.ract_eq_neg_lact_of_isSymmetric hB]
  change B.lact (x 0) (f ![x 1, x 2]) - B.lact (x 1) (f ![x 0, x 2]) -
      -B.lact (x 2) (f ![x 0, x 1]) - f ![⁅x 0, x 1⁆, x 2] +
      f ![x 0, ⁅x 1, x 2⁆] - f ![x 1, ⁅x 0, x 2⁆] = _; abel

/-- Explicit degree-`3` evaluation formula for `B.chevalleyCoboundary hB 3`. -/
theorem chevalleyCoboundary_three_apply {B : LeibnizBimodule R G M} (hB : B.IsSymmetric)
    (f : AlternatingMap R G M (Fin 3)) (x : Fin 4 → G) :
    B.chevalleyCoboundary hB 3 f x =
      B.lact (x 0) (f ![x 1, x 2, x 3]) - B.lact (x 1) (f ![x 0, x 2, x 3]) +
      B.lact (x 2) (f ![x 0, x 1, x 3]) - B.lact (x 3) (f ![x 0, x 1, x 2]) -
      f ![⁅x 0, x 1⁆, x 2, x 3] - f ![x 1, ⁅x 0, x 2⁆, x 3] -
      f ![x 1, x 2, ⁅x 0, x 3⁆] + f ![x 0, ⁅x 1, x 2⁆, x 3] +
      f ![x 0, x 2, ⁅x 1, x 3⁆] - f ![x 0, x 1, ⁅x 2, x 3⁆] := by
  rw [chevalleyCoboundary_apply, B.coboundary_three_apply, B.ract_eq_neg_lact_of_isSymmetric hB]
  change B.lact (x 0) (f ![x 1, x 2, x 3]) - B.lact (x 1) (f ![x 0, x 2, x 3]) +
      B.lact (x 2) (f ![x 0, x 1, x 3]) + -B.lact (x 3) (f ![x 0, x 1, x 2]) -
      f ![⁅x 0, x 1⁆, x 2, x 3] - f ![x 1, ⁅x 0, x 2⁆, x 3] -
      f ![x 1, x 2, ⁅x 0, x 3⁆] + f ![x 0, ⁅x 1, x 2⁆, x 3] +
      f ![x 0, x 2, ⁅x 1, x 3⁆] - f ![x 0, x 1, ⁅x 2, x 3⁆] = _; abel

@[simp]
theorem chevalleyCoboundary_chevalleyCoboundary_apply {B : LeibnizBimodule R G M}
    (hB : B.IsSymmetric) (n : ℕ) (f : AlternatingMap R G M (Fin n)) :
    B.chevalleyCoboundary hB (n + 1) (B.chevalleyCoboundary hB n f) = 0 :=
  AlternatingMap.coe_multilinearMap_injective (B.coboundary_coboundary_apply n f.toMultilinearMap)

@[simp]
theorem chevalleyCoboundary_comp_chevalleyCoboundary {B : LeibnizBimodule R G M}
    (hB : B.IsSymmetric) (n : ℕ) :
    (B.chevalleyCoboundary hB (n + 1)).comp (B.chevalleyCoboundary hB n) = 0 :=
  LinearMap.ext (B.chevalleyCoboundary_chevalleyCoboundary_apply hB n)

/-- Degree-`n` Chevalley–Eilenberg cocycles `Z^n_{\mathrm{CE}}(G; M) := ker δ^n_{\mathrm{CE}}`. -/
@[expose]
def chevalleyCocycles {B : LeibnizBimodule R G M} (hB : B.IsSymmetric) (n : ℕ) :
    Submodule R (AlternatingMap R G M (Fin n)) := LinearMap.ker (B.chevalleyCoboundary hB n)

/-- Definitional characterization of `B.chevalleyCocycles hB n`. -/
theorem chevalleyCocycles_def {B : LeibnizBimodule R G M} (hB : B.IsSymmetric) (n : ℕ) :
    B.chevalleyCocycles hB n = LinearMap.ker (B.chevalleyCoboundary hB n) := rfl

@[simp, grind =]
theorem mem_chevalleyCocycles_iff {B : LeibnizBimodule R G M} (hB : B.IsSymmetric) {n : ℕ}
    (f : AlternatingMap R G M (Fin n)) :
    f ∈ B.chevalleyCocycles hB n ↔ B.chevalleyCoboundary hB n f = 0 := LinearMap.mem_ker

/-- An alternating `n`-cochain is a Chevalley–Eilenberg cocycle iff it is a Leibniz cocycle. -/
theorem mem_chevalleyCocycles_iff_toMultilinearMap {B : LeibnizBimodule R G M}
    (hB : B.IsSymmetric) {n : ℕ} (f : AlternatingMap R G M (Fin n)) :
    f ∈ B.chevalleyCocycles hB n ↔ f.toMultilinearMap ∈ B.cocycles n := by
  rw [mem_chevalleyCocycles_iff, mem_cocycles_iff,
    ← AlternatingMap.coe_multilinearMap_injective.eq_iff, toMultilinearMap_chevalleyCoboundary,
    AlternatingMap.toMultilinearMap_zero]

/-- Degree-`n` Chevalley–Eilenberg coboundaries (`⊥` at `0`, `range δ^n_{\mathrm{CE}}` at `n+1`). -/
@[expose]
def chevalleyCoboundaries {B : LeibnizBimodule R G M} (hB : B.IsSymmetric) :
    (n : ℕ) → Submodule R (AlternatingMap R G M (Fin n))
  | 0 => ⊥
  | n + 1 => LinearMap.range (B.chevalleyCoboundary hB n)

@[simp]
theorem chevalleyCoboundaries_zero {B : LeibnizBimodule R G M} (hB : B.IsSymmetric) :
    B.chevalleyCoboundaries hB 0 = ⊥ := rfl

@[simp]
theorem chevalleyCoboundaries_succ {B : LeibnizBimodule R G M} (hB : B.IsSymmetric) (n : ℕ) :
    B.chevalleyCoboundaries hB (n + 1) = LinearMap.range (B.chevalleyCoboundary hB n) := rfl

/-- Membership characterization for `B.chevalleyCoboundaries hB (n + 1)`. -/
theorem mem_chevalleyCoboundaries_succ_iff {B : LeibnizBimodule R G M} (hB : B.IsSymmetric)
    (n : ℕ) (f : AlternatingMap R G M (Fin (n + 1))) :
    f ∈ B.chevalleyCoboundaries hB (n + 1) ↔
      ∃ g : AlternatingMap R G M (Fin n), B.chevalleyCoboundary hB n g = f := LinearMap.mem_range

/-- Every Chevalley–Eilenberg coboundary is a Chevalley–Eilenberg cocycle. -/
theorem chevalleyCoboundaries_le_chevalleyCocycles {B : LeibnizBimodule R G M}
    (hB : B.IsSymmetric) (n : ℕ) : B.chevalleyCoboundaries hB n ≤ B.chevalleyCocycles hB n := by
  cases n with
  | zero => simp
  | succ n =>
    exact LinearMap.range_le_ker_iff.mpr (B.chevalleyCoboundary_comp_chevalleyCoboundary hB n)

/-- Concrete degree-`n` Chevalley–Eilenberg cohomology `R`-module
`H^n_{\mathrm{CE}}(G; M) := Z^n_{\mathrm{CE}}(G; M) / B^n_{\mathrm{CE}}(G; M)`. -/
@[expose]
def chevalleyCohomology {B : LeibnizBimodule R G M} (hB : B.IsSymmetric) (n : ℕ) :
    Type (max v w) :=
  B.chevalleyCocycles hB n ⧸
    (B.chevalleyCoboundaries hB n).comap (B.chevalleyCocycles hB n).subtype

/-- Additive commutative group structure on `B.chevalleyCohomology hB n`. -/
instance instAddCommGroupChevalleyCohomology {B : LeibnizBimodule R G M}
    (hB : B.IsSymmetric) (n : ℕ) : AddCommGroup (B.chevalleyCohomology hB n) :=
  Submodule.Quotient.addCommGroup _

/-- `R`-module structure on `B.chevalleyCohomology hB n`. -/
instance instModuleChevalleyCohomology {B : LeibnizBimodule R G M}
    (hB : B.IsSymmetric) (n : ℕ) : Module R (B.chevalleyCohomology hB n) :=
  Submodule.Quotient.module _

/-- Quotient projection `Z^n_{\mathrm{CE}}(G; M) →ₗ[R] H^n_{\mathrm{CE}}(G; M)`. -/
@[expose]
def mkChevalleyCohomology {B : LeibnizBimodule R G M} (hB : B.IsSymmetric) (n : ℕ) :
    B.chevalleyCocycles hB n →ₗ[R] B.chevalleyCohomology hB n :=
  Submodule.mkQ ((B.chevalleyCoboundaries hB n).comap (B.chevalleyCocycles hB n).subtype)

/-- Definitional characterization of `B.mkChevalleyCohomology hB n`. -/
theorem mkChevalleyCohomology_def {B : LeibnizBimodule R G M} (hB : B.IsSymmetric) (n : ℕ) :
    B.mkChevalleyCohomology hB n =
      Submodule.mkQ ((B.chevalleyCoboundaries hB n).comap (B.chevalleyCocycles hB n).subtype) :=
  rfl

/-- Every Chevalley–Eilenberg cohomology class is represented by an alternating cocycle. -/
theorem mkChevalleyCohomology_surjective {B : LeibnizBimodule R G M} (hB : B.IsSymmetric)
    (n : ℕ) : Function.Surjective (B.mkChevalleyCohomology hB n) := Submodule.mkQ_surjective _

@[simp, grind =]
theorem mkChevalleyCohomology_eq_zero_iff {B : LeibnizBimodule R G M} (hB : B.IsSymmetric)
    (n : ℕ) (z : B.chevalleyCocycles hB n) :
    B.mkChevalleyCohomology hB n z = 0 ↔ z.1 ∈ B.chevalleyCoboundaries hB n :=
  Submodule.Quotient.mk_eq_zero _

/-- Equality criterion for Chevalley–Eilenberg cohomology classes. -/
theorem mkChevalleyCohomology_eq_iff {B : LeibnizBimodule R G M} (hB : B.IsSymmetric)
    (n : ℕ) (z w : B.chevalleyCocycles hB n) :
    B.mkChevalleyCohomology hB n z = B.mkChevalleyCohomology hB n w ↔
      (z - w).1 ∈ B.chevalleyCoboundaries hB n := by
  rw [← sub_eq_zero, ← map_sub, mkChevalleyCohomology_eq_zero_iff]

/-- The nonnegatively graded Chevalley–Eilenberg cochain complex in `ModuleCat R`. -/
@[expose]
noncomputable def chevalleyCochainComplex {B : LeibnizBimodule R G M} (hB : B.IsSymmetric) :
    CochainComplex (ModuleCat.{max v w} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (AlternatingMap R G M (Fin n)))
    (fun n ↦ ModuleCat.ofHom (B.chevalleyCoboundary hB n))
    (fun n ↦ ModuleCat.hom_ext (B.chevalleyCoboundary_comp_chevalleyCoboundary hB n))

/-- Identification of `(B.chevalleyCochainComplex hB).X n` with `AlternatingMap R G M (Fin n)`. -/
@[expose]
noncomputable def chevalleyCochainComplexXIso {B : LeibnizBimodule R G M} (hB : B.IsSymmetric)
    (n : ℕ) : (B.chevalleyCochainComplex hB).X n ≅ ModuleCat.of R (AlternatingMap R G M (Fin n)) :=
  by unfold chevalleyCochainComplex; exact Iso.refl _

/-- Under `B.chevalleyCochainComplexXIso`, the differential is `B.chevalleyCoboundary hB n`. -/
@[reassoc]
theorem chevalleyCochainComplex_d {B : LeibnizBimodule R G M} (hB : B.IsSymmetric) (n : ℕ) :
    (B.chevalleyCochainComplex hB).d n (n + 1) ≫
        (B.chevalleyCochainComplexXIso hB (n + 1)).hom =
      (B.chevalleyCochainComplexXIso hB n).hom ≫
        ModuleCat.ofHom (B.chevalleyCoboundary hB n) := by
  dsimp +instances [chevalleyCochainComplexXIso, chevalleyCochainComplex]; simp

/-- Cochain inclusion chain map `C^\bullet_{\mathrm{CE}}(G; M) ⟶ CL^\bullet(G; M)` in
`ModuleCat R` induced by forgetting alternation. -/
@[expose]
noncomputable def chevalleyToLeibnizCochainChainMap {B : LeibnizBimodule R G M}
    (hB : B.IsSymmetric) : B.chevalleyCochainComplex hB ⟶ B.cochainComplex :=
  CochainComplex.ofHom
    (fun n ↦ (B.chevalleyCochainComplexXIso hB n).hom ≫
      ModuleCat.ofHom (AlternatingMap.toMultilinearMapLM (S := R)) ≫ (B.cochainComplexXIso n).inv)
    (fun n ↦ by
      have hd1 := B.chevalleyCochainComplex_d hB n
      have hd2' : (B.cochainComplexXIso n).inv ≫ B.cochainComplex.d n (n + 1) =
          ModuleCat.ofHom (B.coboundary n) ≫ (B.cochainComplexXIso (n + 1)).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, ← B.cochainComplex_d n, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      have hcomm : ModuleCat.ofHom (AlternatingMap.toMultilinearMapLM (S := R)
          (M := G) (N := M) (ι := Fin n)) ≫ ModuleCat.ofHom (B.coboundary n) =
          ModuleCat.ofHom (B.chevalleyCoboundary hB n) ≫
            ModuleCat.ofHom (AlternatingMap.toMultilinearMapLM (S := R)) := by ext f; rfl
      calc
        ((B.chevalleyCochainComplexXIso hB n).hom ≫
            ModuleCat.ofHom (AlternatingMap.toMultilinearMapLM (S := R)) ≫
            (B.cochainComplexXIso n).inv) ≫ B.cochainComplex.d n (n + 1)
          = (B.chevalleyCochainComplexXIso hB n).hom ≫
              ModuleCat.ofHom (AlternatingMap.toMultilinearMapLM (S := R)) ≫
              ((B.cochainComplexXIso n).inv ≫ B.cochainComplex.d n (n + 1)) := by
              simp only [Category.assoc]
        _ = (B.chevalleyCochainComplexXIso hB n).hom ≫
              (ModuleCat.ofHom (AlternatingMap.toMultilinearMapLM (S := R)) ≫
                ModuleCat.ofHom (B.coboundary n)) ≫
              (B.cochainComplexXIso (n + 1)).inv := by rw [hd2', Category.assoc]
        _ = ((B.chevalleyCochainComplexXIso hB n).hom ≫
              ModuleCat.ofHom (B.chevalleyCoboundary hB n)) ≫
              ModuleCat.ofHom (AlternatingMap.toMultilinearMapLM (S := R)) ≫
              (B.cochainComplexXIso (n + 1)).inv := by rw [hcomm]; simp only [Category.assoc]
        _ = (B.chevalleyCochainComplex hB).d n (n + 1) ≫
              ((B.chevalleyCochainComplexXIso hB (n + 1)).hom ≫
                ModuleCat.ofHom (AlternatingMap.toMultilinearMapLM (S := R)) ≫
                (B.cochainComplexXIso (n + 1)).inv) := by rw [← hd1]; simp only [Category.assoc])

/-- Inclusion of alternating cocycles into multilinear Leibniz cocycles. -/
@[expose]
def chevalleyCocyclesToLeibniz {B : LeibnizBimodule R G M} (hB : B.IsSymmetric) (n : ℕ) :
    B.chevalleyCocycles hB n →ₗ[R] B.cocycles n :=
  (AlternatingMap.toMultilinearMapLM (S := R)).restrict fun f hf ↦
    (B.mem_chevalleyCocycles_iff_toMultilinearMap hB f).mp hf

@[simp]
theorem coe_chevalleyCocyclesToLeibniz {B : LeibnizBimodule R G M} (hB : B.IsSymmetric)
    (n : ℕ) (z : B.chevalleyCocycles hB n) :
    (B.chevalleyCocyclesToLeibniz hB n z).1 = z.1.toMultilinearMap := rfl

/-- The canonical Loday–Pirashvili `R`-linear comparison homomorphism
`κ^n : H^n_{\mathrm{CE}}(G; M) →ₗ[R] HL^n(G; M)` induced by cochain inclusion. -/
@[expose]
def chevalleyToLeibnizCohomology {B : LeibnizBimodule R G M} (hB : B.IsSymmetric) (n : ℕ) :
    B.chevalleyCohomology hB n →ₗ[R] B.cohomology n :=
  Submodule.mapQ
    ((B.chevalleyCoboundaries hB n).comap (B.chevalleyCocycles hB n).subtype)
    ((B.coboundaries n).comap (B.cocycles n).subtype)
    (B.chevalleyCocyclesToLeibniz hB n)
    (fun z hz ↦ by
      simp only [Submodule.mem_comap, Submodule.subtype_apply,
        coe_chevalleyCocyclesToLeibniz] at hz ⊢
      cases n with
      | zero =>
        rw [chevalleyCoboundaries_zero, Submodule.mem_bot] at hz
        rw [coboundaries_zero, Submodule.mem_bot, hz, AlternatingMap.toMultilinearMap_zero]
      | succ k =>
        rcases (B.mem_chevalleyCoboundaries_succ_iff hB k z.1).mp hz with ⟨g, hg⟩
        exact (B.mem_coboundaries_succ_iff k z.1.toMultilinearMap).mpr
          ⟨g.toMultilinearMap, by rw [← toMultilinearMap_chevalleyCoboundary hB, hg]⟩)

/-- Definitional characterization of `B.chevalleyToLeibnizCohomology hB n` on classes. -/
@[simp, grind =]
theorem chevalleyToLeibnizCohomology_mkChevalleyCohomology {B : LeibnizBimodule R G M}
    (hB : B.IsSymmetric) (n : ℕ) (z : B.chevalleyCocycles hB n) :
    B.chevalleyToLeibnizCohomology hB n (B.mkChevalleyCohomology hB n z) =
      B.mkCohomology n (B.chevalleyCocyclesToLeibniz hB n z) := rfl

end AlternatingStability

end LeibnizBimodule

/-! ### `LieModule` Entry Points and Universal Lie-zation Comparison -/

namespace LieModule

section ChevalleyComplex

variable (R : Type u) (G : Type v) (M : Type w) [CommRing R] [LieRing G] [LieAlgebra R G]
variable [AddCommGroup M] [Module R M] [LieRingModule G M] [LieModule R G M]

/-- Degree-`n` Chevalley–Eilenberg coboundary `Alt_R^n(G, M) →ₗ[R] Alt_R^{n+1}(G, M)` of a Lie
`G`-module `M`. -/
@[expose]
def chevalleyCoboundary (n : ℕ) :
    AlternatingMap R G M (Fin n) →ₗ[R] AlternatingMap R G M (Fin (n + 1)) :=
  (LeibnizBimodule.ofLieModule R G M).chevalleyCoboundary
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) n

/-- Characterization of `LieModule.chevalleyCoboundary` via `LeibnizBimodule.ofLieModule`. -/
theorem chevalleyCoboundary_def (n : ℕ) :
    chevalleyCoboundary R G M n =
      (LeibnizBimodule.ofLieModule R G M).chevalleyCoboundary
        (LeibnizBimodule.isSymmetric_ofLieModule R G M) n := rfl

variable {R G M}

@[simp]
theorem toMultilinearMap_chevalleyCoboundary (n : ℕ) (f : AlternatingMap R G M (Fin n)) :
    (chevalleyCoboundary R G M n f).toMultilinearMap =
      (LeibnizBimodule.ofLieModule R G M).coboundary n f.toMultilinearMap := rfl

@[simp, grind =]
theorem chevalleyCoboundary_apply (n : ℕ) (f : AlternatingMap R G M (Fin n))
    (v : Fin (n + 1) → G) :
    chevalleyCoboundary R G M n f v =
      (LeibnizBimodule.ofLieModule R G M).coboundary n f.toMultilinearMap v := rfl

/-- Explicit degree-`0` Chevalley–Eilenberg differential `(d f)(X) = ⁅X, f 0⁆`. -/
theorem chevalleyCoboundary_zero_apply (f : AlternatingMap R G M (Fin 0)) (x : Fin 1 → G) :
    chevalleyCoboundary R G M 0 f x = ⁅x 0, f 0⁆ :=
  (LeibnizBimodule.ofLieModule R G M).chevalleyCoboundary_zero_apply
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) f x

/-- Explicit degree-`1` Chevalley–Eilenberg differential
`(d α)(X, Y) = ⁅X, α(Y)⁆ - ⁅Y, α(X)⁆ - α(⁅X, Y⁆)`. -/
theorem chevalleyCoboundary_one_apply (f : AlternatingMap R G M (Fin 1)) (x : Fin 2 → G) :
    chevalleyCoboundary R G M 1 f x = ⁅x 0, f ![x 1]⁆ - ⁅x 1, f ![x 0]⁆ - f ![⁅x 0, x 1⁆] :=
  (LeibnizBimodule.ofLieModule R G M).chevalleyCoboundary_one_apply
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) f x

/-- Explicit degree-`2` Chevalley–Eilenberg differential
`(d ω)(X, Y, Z) = ⁅X, ω(Y, Z)⁆ - ⁅Y, ω(X, Z)⁆ + ⁅Z, ω(X, Y)⁆ - ω(⁅X, Y⁆, Z) + ω(X, ⁅Y, Z⁆)
  - ω(Y, ⁅X, Z⁆)`. -/
theorem chevalleyCoboundary_two_apply (f : AlternatingMap R G M (Fin 2)) (x : Fin 3 → G) :
    chevalleyCoboundary R G M 2 f x =
      ⁅x 0, f ![x 1, x 2]⁆ - ⁅x 1, f ![x 0, x 2]⁆ + ⁅x 2, f ![x 0, x 1]⁆ -
      f ![⁅x 0, x 1⁆, x 2] + f ![x 0, ⁅x 1, x 2⁆] - f ![x 1, ⁅x 0, x 2⁆] :=
  (LeibnizBimodule.ofLieModule R G M).chevalleyCoboundary_two_apply
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) f x

/-- Explicit degree-`3` Chevalley–Eilenberg differential on alternating `3`-cochains. -/
theorem chevalleyCoboundary_three_apply (f : AlternatingMap R G M (Fin 3)) (x : Fin 4 → G) :
    chevalleyCoboundary R G M 3 f x =
      ⁅x 0, f ![x 1, x 2, x 3]⁆ - ⁅x 1, f ![x 0, x 2, x 3]⁆ +
      ⁅x 2, f ![x 0, x 1, x 3]⁆ - ⁅x 3, f ![x 0, x 1, x 2]⁆ -
      f ![⁅x 0, x 1⁆, x 2, x 3] - f ![x 1, ⁅x 0, x 2⁆, x 3] -
      f ![x 1, x 2, ⁅x 0, x 3⁆] + f ![x 0, ⁅x 1, x 2⁆, x 3] +
      f ![x 0, x 2, ⁅x 1, x 3⁆] - f ![x 0, x 1, ⁅x 2, x 3⁆] :=
  (LeibnizBimodule.ofLieModule R G M).chevalleyCoboundary_three_apply
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) f x

@[simp]
theorem chevalleyCoboundary_chevalleyCoboundary_apply (n : ℕ) (f : AlternatingMap R G M (Fin n)) :
    chevalleyCoboundary R G M (n + 1) (chevalleyCoboundary R G M n f) = 0 :=
  (LeibnizBimodule.ofLieModule R G M).chevalleyCoboundary_chevalleyCoboundary_apply
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) n f

variable (R G M)

@[simp]
theorem chevalleyCoboundary_comp_chevalleyCoboundary (n : ℕ) :
    (chevalleyCoboundary R G M (n + 1)).comp (chevalleyCoboundary R G M n) = 0 :=
  (LeibnizBimodule.ofLieModule R G M).chevalleyCoboundary_comp_chevalleyCoboundary
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) n

/-- Degree-`n` Chevalley–Eilenberg cocycles `Z^n_{\mathrm{CE}}(G; M)` of a Lie `G`-module `M`. -/
@[expose]
def chevalleyCocycles (n : ℕ) : Submodule R (AlternatingMap R G M (Fin n)) :=
  (LeibnizBimodule.ofLieModule R G M).chevalleyCocycles
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) n

/-- Definitional characterization of `LieModule.chevalleyCocycles`. -/
theorem chevalleyCocycles_def (n : ℕ) :
    chevalleyCocycles R G M n = LinearMap.ker (chevalleyCoboundary R G M n) := rfl

@[simp, grind =]
theorem mem_chevalleyCocycles_iff {n : ℕ} (f : AlternatingMap R G M (Fin n)) :
    f ∈ chevalleyCocycles R G M n ↔ chevalleyCoboundary R G M n f = 0 := LinearMap.mem_ker

/-- Degree-`n` Chevalley–Eilenberg coboundaries `B^n_{\mathrm{CE}}(G; M)`. -/
@[expose]
def chevalleyCoboundaries (n : ℕ) : Submodule R (AlternatingMap R G M (Fin n)) :=
  (LeibnizBimodule.ofLieModule R G M).chevalleyCoboundaries
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) n

@[simp] theorem chevalleyCoboundaries_zero : chevalleyCoboundaries R G M 0 = ⊥ := rfl

@[simp]
theorem chevalleyCoboundaries_succ (n : ℕ) :
    chevalleyCoboundaries R G M (n + 1) = LinearMap.range (chevalleyCoboundary R G M n) := rfl

/-- Membership characterization for `LieModule.chevalleyCoboundaries R G M (n + 1)`. -/
theorem mem_chevalleyCoboundaries_succ_iff (n : ℕ) (f : AlternatingMap R G M (Fin (n + 1))) :
    f ∈ chevalleyCoboundaries R G M (n + 1) ↔
      ∃ g : AlternatingMap R G M (Fin n), chevalleyCoboundary R G M n g = f := LinearMap.mem_range

/-- Concrete degree-`n` Chevalley–Eilenberg cohomology `R`-module `H^n_{\mathrm{CE}}(G; M)`. -/
@[expose]
def chevalleyCohomology (n : ℕ) : Type (max v w) :=
  (LeibnizBimodule.ofLieModule R G M).chevalleyCohomology
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) n

/-- Additive commutative group structure on `LieModule.chevalleyCohomology R G M n`. -/
instance instAddCommGroupChevalleyCohomology (n : ℕ) :
    AddCommGroup (chevalleyCohomology R G M n) :=
  LeibnizBimodule.instAddCommGroupChevalleyCohomology
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) n

/-- `R`-module structure on `LieModule.chevalleyCohomology R G M n`. -/
instance instModuleChevalleyCohomology (n : ℕ) : Module R (chevalleyCohomology R G M n) :=
  LeibnizBimodule.instModuleChevalleyCohomology
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) n

/-- Quotient projection `Z^n_{\mathrm{CE}}(G; M) →ₗ[R] H^n_{\mathrm{CE}}(G; M)`. -/
@[expose]
def mkChevalleyCohomology (n : ℕ) :
    chevalleyCocycles R G M n →ₗ[R] chevalleyCohomology R G M n :=
  (LeibnizBimodule.ofLieModule R G M).mkChevalleyCohomology
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) n

/-- Definitional characterization of `LieModule.mkChevalleyCohomology`. -/
theorem mkChevalleyCohomology_def (n : ℕ) :
    mkChevalleyCohomology R G M n =
      (LeibnizBimodule.ofLieModule R G M).mkChevalleyCohomology
        (LeibnizBimodule.isSymmetric_ofLieModule R G M) n := rfl

/-- Surjectivity of `LieModule.mkChevalleyCohomology`. -/
theorem mkChevalleyCohomology_surjective (n : ℕ) :
    Function.Surjective (mkChevalleyCohomology R G M n) :=
  (LeibnizBimodule.ofLieModule R G M).mkChevalleyCohomology_surjective
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) n

@[simp, grind =]
theorem mkChevalleyCohomology_eq_zero_iff (n : ℕ) (z : chevalleyCocycles R G M n) :
    mkChevalleyCohomology R G M n z = 0 ↔ z.1 ∈ chevalleyCoboundaries R G M n :=
  (LeibnizBimodule.ofLieModule R G M).mkChevalleyCohomology_eq_zero_iff
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) n z

/-- Equality criterion for classes under `LieModule.mkChevalleyCohomology`. -/
theorem mkChevalleyCohomology_eq_iff (n : ℕ) (z w : chevalleyCocycles R G M n) :
    mkChevalleyCohomology R G M n z = mkChevalleyCohomology R G M n w ↔
      (z - w).1 ∈ chevalleyCoboundaries R G M n :=
  (LeibnizBimodule.ofLieModule R G M).mkChevalleyCohomology_eq_iff
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) n z w

/-- The Chevalley–Eilenberg cochain complex of a Lie `G`-module `M` in `ModuleCat R`. -/
@[expose]
noncomputable def chevalleyCochainComplex : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  (LeibnizBimodule.ofLieModule R G M).chevalleyCochainComplex
    (LeibnizBimodule.isSymmetric_ofLieModule R G M)

/-- Chain map from `chevalleyCochainComplex R G M` to `(ofLieModule R G M).cochainComplex`. -/
@[expose]
noncomputable def chevalleyToLeibnizChainMap :
    chevalleyCochainComplex R G M ⟶ (LeibnizBimodule.ofLieModule R G M).cochainComplex :=
  (LeibnizBimodule.ofLieModule R G M).chevalleyToLeibnizCochainChainMap
    (LeibnizBimodule.isSymmetric_ofLieModule R G M)

/-- The canonical Loday–Pirashvili comparison homomorphism
`κ^n : H^n_{\mathrm{CE}}(G; M) →ₗ[R] HL^n(G; M)` for a Lie `G`-module `M`. -/
@[expose]
def chevalleyToLeibnizCohomology (n : ℕ) :
    chevalleyCohomology R G M n →ₗ[R] (LeibnizBimodule.ofLieModule R G M).cohomology n :=
  (LeibnizBimodule.ofLieModule R G M).chevalleyToLeibnizCohomology
    (LeibnizBimodule.isSymmetric_ofLieModule R G M) n

/-- Definitional characterization of `LieModule.chevalleyToLeibnizCohomology`. -/
theorem chevalleyToLeibnizCohomology_def (n : ℕ) :
    chevalleyToLeibnizCohomology R G M n =
      (LeibnizBimodule.ofLieModule R G M).chevalleyToLeibnizCohomology
        (LeibnizBimodule.isSymmetric_ofLieModule R G M) n := rfl

@[simp, grind =]
theorem chevalleyToLeibnizCohomology_mkChevalleyCohomology (n : ℕ)
    (z : chevalleyCocycles R G M n) :
    chevalleyToLeibnizCohomology R G M n (mkChevalleyCohomology R G M n z) =
      (LeibnizBimodule.ofLieModule R G M).mkCohomology n
        ((LeibnizBimodule.ofLieModule R G M).chevalleyCocyclesToLeibniz
          (LeibnizBimodule.isSymmetric_ofLieModule R G M) n z) := rfl

end ChevalleyComplex

end LieModule

namespace LeftLeibnizAlgebra

section LiezationComparison

variable (R : Type u) (L : Type v) (M : Type w) [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup M] [Module R M]
variable [LieRingModule (Liezation R L) M] [LieModule R (Liezation R L) M]

/-- Universal Lie-zation comparison homomorphism
`π^* ∘ κ^n : H^n_{\mathrm{CE}}(Lie(L); M) →ₗ[R] HL^n(L; π^* M)`. -/
@[expose]
def liezationChevalleyToLeibnizCohomology (n : ℕ) :
    LieModule.chevalleyCohomology R (Liezation R L) M n →ₗ[R]
      ((LeibnizBimodule.ofLieModule R (Liezation R L) M).comap (mkLiezation R L)).cohomology n :=
  ((LeibnizBimodule.ofLieModule R (Liezation R L) M).cohomologyPullback (mkLiezation R L) n).comp
    (LieModule.chevalleyToLeibnizCohomology R (Liezation R L) M n)

/-- Factorization formula defining `liezationChevalleyToLeibnizCohomology`. -/
theorem liezationChevalleyToLeibnizCohomology_def (n : ℕ) :
    liezationChevalleyToLeibnizCohomology R L M n =
      ((LeibnizBimodule.ofLieModule R (Liezation R L) M).cohomologyPullback
        (mkLiezation R L) n).comp
        (LieModule.chevalleyToLeibnizCohomology R (Liezation R L) M n) := rfl

@[simp, grind =]
theorem liezationChevalleyToLeibnizCohomology_apply (n : ℕ)
    (c : LieModule.chevalleyCohomology R (Liezation R L) M n) :
    liezationChevalleyToLeibnizCohomology R L M n c =
      (LeibnizBimodule.ofLieModule R (Liezation R L) M).cohomologyPullback (mkLiezation R L) n
        (LieModule.chevalleyToLeibnizCohomology R (Liezation R L) M n c) := rfl

end LiezationComparison

end LeftLeibnizAlgebra

/-! ### Low-Degree Comparison Theorem (`κ^0 ≃`, `κ^1 ≃`, `κ^2` Injective, Witness) -/

namespace LeibnizBimodule

section LowDegreeComparison

variable {R : Type u} {G : Type v} {M : Type w} [CommRing R] [LieRing G] [LieAlgebra R G]
variable [AddCommGroup M] [Module R M]

variable (R G M) in
/-- In degree `0`, every `R`-multilinear map `(Fin 0 → G) →ₘₗ[R] M` is vacuously alternating. -/
@[expose]
def altZeroEquivMultilinear :
    AlternatingMap R G M (Fin 0) ≃ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ G) M where
  toFun := AlternatingMap.toMultilinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    { f with map_eq_zero_of_eq' := fun _ a b _ hab ↦ False.elim (hab (Fin.ext (by omega))) }
  left_inv _ := AlternatingMap.ext fun _ ↦ rfl
  right_inv _ := MultilinearMap.ext fun _ ↦ rfl

@[simp]
theorem altZeroEquivMultilinear_apply (f : AlternatingMap R G M (Fin 0)) :
    altZeroEquivMultilinear R G M f = f.toMultilinearMap := rfl

@[simp]
theorem altZeroEquivMultilinear_symm_apply (f : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ G) M)
    (v : Fin 0 → G) : (altZeroEquivMultilinear R G M).symm f v = f v := rfl

variable (R G M) in
/-- In degree `1`, every `R`-multilinear map `(Fin 1 → G) →ₘₗ[R] M` is vacuously alternating. -/
@[expose]
def altOneEquivMultilinear :
    AlternatingMap R G M (Fin 1) ≃ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ G) M where
  toFun := AlternatingMap.toMultilinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    { f with map_eq_zero_of_eq' := fun _ a b _ hab ↦ False.elim (hab (Fin.ext (by omega))) }
  left_inv _ := AlternatingMap.ext fun _ ↦ rfl
  right_inv _ := MultilinearMap.ext fun _ ↦ rfl

@[simp]
theorem altOneEquivMultilinear_apply (f : AlternatingMap R G M (Fin 1)) :
    altOneEquivMultilinear R G M f = f.toMultilinearMap := rfl

@[simp]
theorem altOneEquivMultilinear_symm_apply (f : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ G) M)
    (v : Fin 1 → G) : (altOneEquivMultilinear R G M).symm f v = f v := rfl

/-- Degree-`0` Loday–Pirashvili comparison isomorphism
`H^0_{\mathrm{CE}}(G; M) ≃ₗ[R] HL^0(G; M)` for any symmetric Leibniz bimodule `B`. -/
@[expose]
noncomputable def chevalleyToLeibnizCohomologyZeroEquiv {B : LeibnizBimodule R G M}
    (hB : B.IsSymmetric) : B.chevalleyCohomology hB 0 ≃ₗ[R] B.cohomology 0 :=
  LinearEquiv.ofBijective (B.chevalleyToLeibnizCohomology hB 0)
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
      rcases B.mkChevalleyCohomology_surjective hB 0 c with ⟨z, rfl⟩
      rw [LinearMap.mem_ker, chevalleyToLeibnizCohomology_mkChevalleyCohomology,
        mkCohomology_eq_zero_iff, coboundaries_zero, Submodule.mem_bot] at hc
      rw [mkChevalleyCohomology_eq_zero_iff, chevalleyCoboundaries_zero, Submodule.mem_bot]
      exact AlternatingMap.coe_multilinearMap_injective hc,
    fun c ↦ by
      rcases B.mkCohomology_surjective 0 c with ⟨z, rfl⟩
      let zAlt : AlternatingMap R G M (Fin 0) := (altZeroEquivMultilinear R G M).symm z.1
      have hzAlt_mult : zAlt.toMultilinearMap = z.1 :=
        (altZeroEquivMultilinear R G M).apply_symm_apply z.1
      have hzAlt : zAlt ∈ B.chevalleyCocycles hB 0 := by
        rw [B.mem_chevalleyCocycles_iff_toMultilinearMap hB, hzAlt_mult]; exact z.2
      refine ⟨B.mkChevalleyCohomology hB 0 ⟨zAlt, hzAlt⟩, ?_⟩
      rw [chevalleyToLeibnizCohomology_mkChevalleyCohomology]
      exact congrArg (B.mkCohomology 0) (Subtype.ext hzAlt_mult)⟩

@[simp]
theorem chevalleyToLeibnizCohomologyZeroEquiv_apply {B : LeibnizBimodule R G M}
    (hB : B.IsSymmetric) (c : B.chevalleyCohomology hB 0) :
    B.chevalleyToLeibnizCohomologyZeroEquiv hB c = B.chevalleyToLeibnizCohomology hB 0 c := rfl

/-- Degree-`1` Loday–Pirashvili comparison isomorphism
`H^1_{\mathrm{CE}}(G; M) ≃ₗ[R] HL^1(G; M)` for any symmetric Leibniz bimodule `B`. -/
@[expose]
noncomputable def chevalleyToLeibnizCohomologyOneEquiv {B : LeibnizBimodule R G M}
    (hB : B.IsSymmetric) : B.chevalleyCohomology hB 1 ≃ₗ[R] B.cohomology 1 :=
  LinearEquiv.ofBijective (B.chevalleyToLeibnizCohomology hB 1)
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
      rcases B.mkChevalleyCohomology_surjective hB 1 c with ⟨z, rfl⟩
      rw [LinearMap.mem_ker, chevalleyToLeibnizCohomology_mkChevalleyCohomology,
        mkCohomology_eq_zero_iff] at hc
      rcases (B.mem_coboundaries_succ_iff 0 z.1.toMultilinearMap).mp hc with ⟨g, hg⟩
      rw [mkChevalleyCohomology_eq_zero_iff, mem_chevalleyCoboundaries_succ_iff]
      refine ⟨(altZeroEquivMultilinear R G M).symm g,
        AlternatingMap.coe_multilinearMap_injective ?_⟩
      have hg_mult : ((altZeroEquivMultilinear R G M).symm g).toMultilinearMap = g :=
        (altZeroEquivMultilinear R G M).apply_symm_apply g
      rw [toMultilinearMap_chevalleyCoboundary, hg_mult, hg],
    fun c ↦ by
      rcases B.mkCohomology_surjective 1 c with ⟨z, rfl⟩
      let zAlt : AlternatingMap R G M (Fin 1) := (altOneEquivMultilinear R G M).symm z.1
      have hzAlt_mult : zAlt.toMultilinearMap = z.1 :=
        (altOneEquivMultilinear R G M).apply_symm_apply z.1
      have hzAlt : zAlt ∈ B.chevalleyCocycles hB 1 := by
        rw [B.mem_chevalleyCocycles_iff_toMultilinearMap hB, hzAlt_mult]; exact z.2
      refine ⟨B.mkChevalleyCohomology hB 1 ⟨zAlt, hzAlt⟩, ?_⟩
      rw [chevalleyToLeibnizCohomology_mkChevalleyCohomology]
      exact congrArg (B.mkCohomology 1) (Subtype.ext hzAlt_mult)⟩

@[simp]
theorem chevalleyToLeibnizCohomologyOneEquiv_apply {B : LeibnizBimodule R G M}
    (hB : B.IsSymmetric) (c : B.chevalleyCohomology hB 1) :
    B.chevalleyToLeibnizCohomologyOneEquiv hB c = B.chevalleyToLeibnizCohomology hB 1 c := rfl

/-- Unconditional injectivity of `κ^2 : H^2_{\mathrm{CE}}(G; M) →ₗ[R] HL^2(G; M)`. -/
theorem chevalleyToLeibnizCohomology_two_injective {B : LeibnizBimodule R G M}
    (hB : B.IsSymmetric) : Function.Injective (B.chevalleyToLeibnizCohomology hB 2) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
  rcases B.mkChevalleyCohomology_surjective hB 2 c with ⟨ω, rfl⟩
  rw [LinearMap.mem_ker, chevalleyToLeibnizCohomology_mkChevalleyCohomology,
    mkCohomology_eq_zero_iff] at hc
  rcases (B.mem_coboundaries_succ_iff 1 ω.1.toMultilinearMap).mp hc with ⟨h, hh⟩
  rw [mkChevalleyCohomology_eq_zero_iff, mem_chevalleyCoboundaries_succ_iff]
  refine ⟨(altOneEquivMultilinear R G M).symm h, AlternatingMap.coe_multilinearMap_injective ?_⟩
  have hh_mult : ((altOneEquivMultilinear R G M).symm h).toMultilinearMap = h :=
    (altOneEquivMultilinear R G M).apply_symm_apply h
  rw [toMultilinearMap_chevalleyCoboundary, hh_mult, hh]

end LowDegreeComparison

section DegreeTwoNonSurjectivity

variable {R : Type u} [CommRing R]

attribute [local instance] LieRing.ofAssociativeRing

/-- On the abelian Lie `R`-algebra `R` with trivial coefficients `R`, `H^2_{\mathrm{CE}}(R; R)` is
a `Subsingleton`. -/
theorem subsingleton_chevalleyCohomology_two_trivial :
    Subsingleton ((LeibnizBimodule.trivial R R R).chevalleyCohomology isSymmetric_trivial 2) := by
  refine ⟨fun x y ↦ ?_⟩
  rcases (LeibnizBimodule.trivial R R R).mkChevalleyCohomology_surjective
    isSymmetric_trivial 2 x with ⟨zx, rfl⟩
  rcases (LeibnizBimodule.trivial R R R).mkChevalleyCohomology_surjective
    isSymmetric_trivial 2 y with ⟨zy, rfl⟩
  exact congrArg ((LeibnizBimodule.trivial R R R).mkChevalleyCohomology isSymmetric_trivial 2)
    (Subtype.ext (Subsingleton.elim zx.1 zy.1))

/-- Over any nontrivial commutative ring `R`, `κ^2 : H^2_{\mathrm{CE}}(R; R) →ₗ[R] HL^2(R; R)` on
the abelian Lie algebra `R` with trivial bimodule `R` is not surjective. -/
theorem not_surjective_chevalleyToLeibnizCohomology_two_trivial [Nontrivial R] :
    ¬ Function.Surjective
      ((LeibnizBimodule.trivial R R R).chevalleyToLeibnizCohomology isSymmetric_trivial 2) := by
  intro hsurj
  have := subsingleton_chevalleyCohomology_two_trivial (R := R)
  have := hsurj.subsingleton
  have := nontrivial_cohomology_two_trivial (R := R)
  exact false_of_nontrivial_of_subsingleton ((LeibnizBimodule.trivial R R R).cohomology 2)

end DegreeTwoNonSurjectivity

end LeibnizBimodule

namespace LieModule

section LowDegreeComparison

variable (R : Type u) (G : Type v) (M : Type w) [CommRing R] [LieRing G] [LieAlgebra R G]
variable [AddCommGroup M] [Module R M] [LieRingModule G M] [LieModule R G M]

/-- Degree-`0` Loday–Pirashvili comparison isomorphism for a Lie `G`-module `M`. -/
@[expose]
noncomputable def chevalleyToLeibnizCohomologyZeroEquiv :
    chevalleyCohomology R G M 0 ≃ₗ[R] (LeibnizBimodule.ofLieModule R G M).cohomology 0 :=
  (LeibnizBimodule.ofLieModule R G M).chevalleyToLeibnizCohomologyZeroEquiv
    (LeibnizBimodule.isSymmetric_ofLieModule R G M)

@[simp]
theorem chevalleyToLeibnizCohomologyZeroEquiv_apply (c : chevalleyCohomology R G M 0) :
    chevalleyToLeibnizCohomologyZeroEquiv R G M c = chevalleyToLeibnizCohomology R G M 0 c := rfl

/-- Degree-`1` Loday–Pirashvili comparison isomorphism for a Lie `G`-module `M`. -/
@[expose]
noncomputable def chevalleyToLeibnizCohomologyOneEquiv :
    chevalleyCohomology R G M 1 ≃ₗ[R] (LeibnizBimodule.ofLieModule R G M).cohomology 1 :=
  (LeibnizBimodule.ofLieModule R G M).chevalleyToLeibnizCohomologyOneEquiv
    (LeibnizBimodule.isSymmetric_ofLieModule R G M)

@[simp]
theorem chevalleyToLeibnizCohomologyOneEquiv_apply (c : chevalleyCohomology R G M 1) :
    chevalleyToLeibnizCohomologyOneEquiv R G M c = chevalleyToLeibnizCohomology R G M 1 c := rfl

/-- Unconditional injectivity of `LieModule.chevalleyToLeibnizCohomology R G M 2`. -/
theorem chevalleyToLeibnizCohomology_two_injective :
    Function.Injective (chevalleyToLeibnizCohomology R G M 2) :=
  (LeibnizBimodule.ofLieModule R G M).chevalleyToLeibnizCohomology_two_injective
    (LeibnizBimodule.isSymmetric_ofLieModule R G M)

end LowDegreeComparison

section AbelianNonSurjectivity

variable (R : Type u) [CommRing R]

attribute [local instance] LieRing.ofAssociativeRing

/-- On the abelian Lie `R`-algebra `R` with trivial adjoint Lie module `R`,
`LieModule.chevalleyCohomology R R R 2` is a `Subsingleton`. -/
theorem subsingleton_chevalleyCohomology_two_ring :
    Subsingleton (chevalleyCohomology R R R 2) := by
  refine ⟨fun x y ↦ ?_⟩
  rcases mkChevalleyCohomology_surjective R R R 2 x with ⟨zx, rfl⟩
  rcases mkChevalleyCohomology_surjective R R R 2 y with ⟨zy, rfl⟩
  exact congrArg (mkChevalleyCohomology R R R 2) (Subtype.ext (Subsingleton.elim zx.1 zy.1))

/-- Over any nontrivial commutative ring `R`, `LieModule.chevalleyToLeibnizCohomology R R R 2` on
the abelian Lie algebra `R` is not surjective. -/
theorem not_surjective_chevalleyToLeibnizCohomology_two_ring [Nontrivial R] :
    ¬ Function.Surjective (chevalleyToLeibnizCohomology R R R 2) := by
  intro hsurj
  have : IsTrivial R R := isMulCommutative_iff_isLieAbelian.mp inferInstance
  have hB : LeibnizBimodule.ofLieModule R R R = LeibnizBimodule.trivial R R R :=
    LeibnizBimodule.ofLieModule_eq_trivial R R R
  have := subsingleton_chevalleyCohomology_two_ring R
  have := hsurj.subsingleton
  have : Nontrivial ((LeibnizBimodule.ofLieModule R R R).cohomology 2) := by
    rw [hB]; exact LeibnizBimodule.nontrivial_cohomology_two_trivial (R := R)
  exact false_of_nontrivial_of_subsingleton ((LeibnizBimodule.ofLieModule R R R).cohomology 2)

end AbelianNonSurjectivity

/-! ### Trivial Lie Module Wrapper `LieModule.TrivialMod` -/

/-- Type wrapper equipping any `R`-module `M` with the trivial Lie `G`-module structure
(`⁅x, m⁆ = 0`). -/
@[expose]
def TrivialMod : Type v → Type w → Type w := Function.const _ id

namespace TrivialMod

section Instances

variable {R : Type u} {G : Type v} {M : Type w} [CommRing R] [LieRing G] [LieAlgebra R G]
variable [AddCommGroup M] [Module R M]

/-- Additive commutative group structure on `LieModule.TrivialMod G M`. -/
instance instAddCommGroup : AddCommGroup (TrivialMod G M) := inferInstanceAs (AddCommGroup M)

/-- `R`-module structure on `LieModule.TrivialMod G M`. -/
instance instModule : Module R (TrivialMod G M) := inferInstanceAs (Module R M)

/-- Trivial `LieRingModule` structure (`⁅x, m⁆ = 0`) on `LieModule.TrivialMod G M`. -/
instance instLieRingModule : LieRingModule G (TrivialMod G M) where
  bracket _ _ := 0
  add_lie _ _ _ := (zero_add 0).symm
  lie_add _ _ _ := (zero_add 0).symm
  leibniz_lie _ _ _ := (zero_add 0).symm

/-- `LieModule R G` instance on `LieModule.TrivialMod G M`. -/
@[expose]
instance instLieModule : LieModule R G (TrivialMod G M) where
  smul_lie _ _ _ := (smul_zero _).symm
  lie_smul _ _ _ := (smul_zero _).symm

/-- `LieModule.IsTrivial` instance on `LieModule.TrivialMod G M`. -/
@[expose]
instance instIsTrivial : IsTrivial G (TrivialMod G M) := ⟨fun _ _ ↦ rfl⟩

@[simp]
theorem ofLieModule_eq_trivial :
    LeibnizBimodule.ofLieModule R G (TrivialMod G M) = LeibnizBimodule.trivial R G M :=
  LeibnizBimodule.ofLieModule_eq_trivial R G (TrivialMod G M)

end Instances

end TrivialMod

end LieModule
