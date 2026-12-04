module

public import PaperLib.Combinatorics.Enumerative.VectorPartition.GeneratingSeries
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Variable-Splitting Embeddings and Scaling Homomorphisms for Generating Series

This module constructs the algebraic ring homomorphisms on colexicographic Hahn-series fields and
rational function fields used in single-row variable elimination and column scaling for restricted
vector partitions:

1. **Powers of monomial units (`PaperLib.Combinatorics.single_one_zpow_colex`)**: evaluates integer
   powers of `HahnSeries.single g (1 : K)` in `HahnSeries (Colex (∀ i, α i)) K` under the scoped
   field structure `PaperLib.Pi.Colex.instFieldHahnSeries`.
2. **Variable-splitting embeddings (`PaperLib.Combinatorics.snocZeroAddHom`,
   `PaperLib.Combinatorics.snocZeroRingHom`, `PaperLib.Combinatorics.lastVar`,
   `PaperLib.Combinatorics.polyEvalLHom`, `PaperLib.Combinatorics.ratFuncEvalLHom`)**: embeds
   `F := K⟦Colex (Fin n → ℤ)⟧`, `F[X]`, and `RatFunc F` into `L := K⟦Colex (Fin (n + 1) → ℤ)⟧` by
   extending exponents with a zero last coordinate and mapping `X ↦ T^{e_last}`, together with
   exact coefficient extraction for fractions `A(X) / (1 - a * X^d)` when `A.degree < d`
   (`PaperLib.Combinatorics.coeff_ratFuncEvalLHom_div_one_sub_of_deg_lt`).
3. **Integer scaling homomorphisms and row divisibility (`PaperLib.Combinatorics.scaleIntRingHom`,
   `PaperLib.Combinatorics.scaleIntRingHom_vectorPartitionGF`,
   `PaperLib.Combinatorics.coeff_vectorPartitionGF_smul`,
   `PaperLib.Combinatorics.coeff_vectorPartitionGF_eq_div_of_dvd`,
   `PaperLib.Combinatorics.intVectorPartitionCount_div_row`)**: scales colexicographic exponents by
   a positive integer `d > 0`, showing invariance of `vectorPartitionGF` under matrix/target
   scaling and exact row-GCD reduction for `intVectorPartitionCount`.

## Main declarations

- `PaperLib.Combinatorics.single_one_zpow_colex`.
- `PaperLib.Combinatorics.snocZeroAddHom`, `PaperLib.Combinatorics.snocZeroRingHom`,
  `PaperLib.Combinatorics.lastVar`, `PaperLib.Combinatorics.polyEvalLHom`,
  `PaperLib.Combinatorics.ratFuncEvalLHom`.
- `PaperLib.Combinatorics.coeff_polyEvalLHom_snoc`,
  `PaperLib.Combinatorics.polyEvalLHom_injective`,
  `PaperLib.Combinatorics.coeff_ratFuncEvalLHom_div_one_sub_of_deg_lt`.
- `PaperLib.Combinatorics.scaleIntAddHom`, `PaperLib.Combinatorics.scaleIntRingHom`,
  `PaperLib.Combinatorics.scaleIntRingHom_vectorPartitionGF`,
  `PaperLib.Combinatorics.coeff_vectorPartitionGF_smul`,
  `PaperLib.Combinatorics.coeff_vectorPartitionGF_eq_zero_of_not_dvd`,
  `PaperLib.Combinatorics.coeff_vectorPartitionGF_eq_div_of_dvd`,
  `PaperLib.Combinatorics.intVectorPartitionCount_div_row`.
-/

public section

open scoped _root_.HahnSeries Polynomial PaperLib.Pi.Colex nonZeroDivisors

namespace PaperLib.Combinatorics

open Matrix PaperLib.Pi

section Powers

/-- In the colexicographic Hahn-series field `HahnSeries (Colex (∀ i, α i)) K`, any integer power
of `HahnSeries.single g 1` equals `HahnSeries.single (s • g) 1`. -/
@[scoped simp]
theorem single_one_zpow_colex {ι : Type*} {α : ι → Type*} [LinearOrder ι] [WellFoundedGT ι]
    [∀ i, AddCommGroup (α i)] [∀ i, LinearOrder (α i)] [∀ i, IsOrderedCancelAddMonoid (α i)]
    {K : Type*} [Field K] (g : Colex (∀ i, α i)) (s : ℤ) :
    (HahnSeries.single g (1 : K)) ^ s = HahnSeries.single (s • g) (1 : K) := by
  have hinv : ∀ a : Colex (∀ i, α i),
      (HahnSeries.single a (1 : K))⁻¹ = HahnSeries.single (-a) (1 : K) := by
    intro a
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [HahnSeries.single_mul_single, one_mul, neg_add_cancel, HahnSeries.single_zero_one]
  rcases Int.eq_nat_or_neg s with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, natCast_zsmul, HahnSeries.single_pow, one_pow]
  · rw [zpow_neg, zpow_natCast, HahnSeries.single_pow, one_pow, hinv, neg_smul, natCast_zsmul]

end Powers

section SplittingEmbeddings

private lemma fin_snoc_add {n : ℕ} (u v : Fin n → ℤ) (a b : ℤ) :
    (Fin.snoc (u + v) (a + b) : Fin (n + 1) → ℤ) =
      (Fin.snoc u a : Fin (n + 1) → ℤ) + (Fin.snoc v b : Fin (n + 1) → ℤ) := by
  ext i
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp

private lemma fin_snoc_zero {n : ℕ} :
    (Fin.snoc (0 : Fin n → ℤ) (0 : ℤ) : Fin (n + 1) → ℤ) = 0 := by
  ext i
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp

private lemma fin_snoc_injective_zero {n : ℕ} :
    Function.Injective (fun u : Fin n → ℤ ↦ (Fin.snoc u (0 : ℤ) : Fin (n + 1) → ℤ)) := by
  intro u v huv
  ext i
  simpa using congrFun huv i.castSucc

/-- The canonical additive order-embedding `Colex (Fin n → ℤ) →+ Colex (Fin (n + 1) → ℤ)`
appending a zero final coordinate. -/
def snocZeroAddHom (n : ℕ) : Colex (Fin n → ℤ) →+ Colex (Fin (n + 1) → ℤ) where
  toFun u := toColex (Fin.snoc (ofColex u) (0 : ℤ) : Fin (n + 1) → ℤ)
  map_zero' := by
    change toColex (Fin.snoc (0 : Fin n → ℤ) (0 : ℤ) : Fin (n + 1) → ℤ) = 0
    rw [fin_snoc_zero, toColex_zero]
  map_add' u v := by
    change toColex (Fin.snoc (ofColex (u + v)) (0 : ℤ) : Fin (n + 1) → ℤ) =
      toColex (Fin.snoc (ofColex u) (0 : ℤ) : Fin (n + 1) → ℤ) +
        toColex (Fin.snoc (ofColex v) (0 : ℤ) : Fin (n + 1) → ℤ)
    rw [ofColex_add, ← toColex_add, ← fin_snoc_add, add_zero]

/-- Evaluation of `PaperLib.Combinatorics.snocZeroAddHom` on `toColex u`. -/
@[simp, grind =]
theorem snocZeroAddHom_apply {n : ℕ} (u : Fin n → ℤ) :
    snocZeroAddHom n (toColex u) = toColex (Fin.snoc u (0 : ℤ) : Fin (n + 1) → ℤ) := by
  rfl

/-- `PaperLib.Combinatorics.snocZeroAddHom n` is injective. -/
theorem snocZeroAddHom_injective (n : ℕ) : Function.Injective (snocZeroAddHom n) := by
  intro u v huv
  apply ofColex.injective
  exact fin_snoc_injective_zero (toColex_inj.mp huv)

/-- `PaperLib.Combinatorics.snocZeroAddHom n` reflects and preserves order (`u ≤ v`). -/
theorem snocZeroAddHom_le_iff {n : ℕ} (u v : Colex (Fin n → ℤ)) :
    snocZeroAddHom n u ≤ snocZeroAddHom n v ↔ u ≤ v := by
  simpa [snocZeroAddHom] using
    PaperLib.Pi.toColex_snocZero_le_iff (u := ofColex u) (v := ofColex v)

/-- Ring homomorphism embedding `R⟦Colex (Fin n → ℤ)⟧` into `R⟦Colex (Fin (n + 1) → ℤ)⟧` by
appending a zero last coordinate to every exponent. -/
noncomputable def snocZeroRingHom (n : ℕ) (R : Type*) [CommRing R] :
    HahnSeries (Colex (Fin n → ℤ)) R →+* HahnSeries (Colex (Fin (n + 1) → ℤ)) R :=
  HahnSeries.embDomainRingHom (snocZeroAddHom n) (snocZeroAddHom_injective n)
    snocZeroAddHom_le_iff

/-- Definitional unfolding of `PaperLib.Combinatorics.snocZeroRingHom`. -/
theorem snocZeroRingHom_def (n : ℕ) (R : Type*) [CommRing R] :
    snocZeroRingHom n R = HahnSeries.embDomainRingHom (snocZeroAddHom n)
      (snocZeroAddHom_injective n) snocZeroAddHom_le_iff := by
  rfl

/-- Image of a monomial `HahnSeries.single (toColex u) r` under `snocZeroRingHom`. -/
@[simp, grind =]
theorem snocZeroRingHom_single {n : ℕ} {R : Type*} [CommRing R] (u : Fin n → ℤ) (r : R) :
    snocZeroRingHom n R (HahnSeries.single (toColex u) r) =
      HahnSeries.single (toColex (Fin.snoc u (0 : ℤ) : Fin (n + 1) → ℤ)) r := by
  rw [snocZeroRingHom_def, HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_single]
  rfl

/-- Coefficient of `snocZeroRingHom n R f` at `(Fin.snoc u m)`. -/
@[simp, grind =]
theorem coeff_snocZeroRingHom_snoc {n : ℕ} {R : Type*} [CommRing R]
    (f : HahnSeries (Colex (Fin n → ℤ)) R) (u : Fin n → ℤ) (m : ℤ) :
    (snocZeroRingHom n R f).coeff (toColex (Fin.snoc u m : Fin (n + 1) → ℤ)) =
      if m = 0 then f.coeff (toColex u) else 0 := by
  rw [snocZeroRingHom_def, HahnSeries.embDomainRingHom_apply]
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte]
    exact HahnSeries.embDomain_coeff (a := toColex u)
  · simp only [hm, ↓reduceIte]
    refine HahnSeries.embDomain_of_notMem_range ?_
    rintro ⟨g, hg⟩
    have hlast := congrArg (fun v : Colex (Fin (n + 1) → ℤ) ↦ ofColex v (Fin.last n)) hg
    simp only [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk, snocZeroAddHom,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, ofColex_toColex, Fin.snoc_last] at hlast
    exact hm hlast.symm

/-- `PaperLib.Combinatorics.snocZeroRingHom n R` is injective. -/
theorem snocZeroRingHom_injective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (snocZeroRingHom n R) := by
  exact HahnSeries.embDomain_injective

/-- The last-coordinate monomial variable `T^{e_last}` in `R⟦Colex (Fin (n + 1) → ℤ)⟧`. -/
noncomputable def lastVar (n : ℕ) (R : Type*) [CommRing R] :
    HahnSeries (Colex (Fin (n + 1) → ℤ)) R :=
  HahnSeries.single (toColex (Fin.snoc (0 : Fin n → ℤ) (1 : ℤ) : Fin (n + 1) → ℤ)) 1

/-- Definitional unfolding of `PaperLib.Combinatorics.lastVar`. -/
theorem lastVar_def (n : ℕ) (R : Type*) [CommRing R] :
    lastVar n R =
      HahnSeries.single (toColex (Fin.snoc (0 : Fin n → ℤ) (1 : ℤ) : Fin (n + 1) → ℤ)) 1 := by
  rfl

/-- Natural-number power `(lastVar n R) ^ k` is `T^{(0, k)}`. -/
@[simp, grind =]
theorem lastVar_pow (n : ℕ) (R : Type*) [CommRing R] (k : ℕ) :
    lastVar n R ^ k =
      HahnSeries.single (toColex (Fin.snoc (0 : Fin n → ℤ) (k : ℤ) : Fin (n + 1) → ℤ)) 1 := by
  rw [lastVar_def, HahnSeries.single_pow, one_pow, ← natCast_zsmul, ← toColex_smul]
  refine congrArg (fun g ↦ HahnSeries.single g (1 : R)) (congrArg toColex ?_)
  ext i
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp

/-- Coefficient of `snocZeroRingHom n R a * lastVar n R ^ k` at `(Fin.snoc u m)`. -/
theorem coeff_snocZeroRingHom_mul_lastVar_pow {n : ℕ} {R : Type*} [CommRing R]
    (a : HahnSeries (Colex (Fin n → ℤ)) R) (k : ℕ) (u : Fin n → ℤ) (m : ℤ) :
    (snocZeroRingHom n R a * lastVar n R ^ k).coeff
        (toColex (Fin.snoc u m : Fin (n + 1) → ℤ)) =
      if m = (k : ℤ) then a.coeff (toColex u) else 0 := by
  rw [lastVar_pow, HahnSeries.coeff_mul_single]
  have hsub :
      toColex (Fin.snoc u m : Fin (n + 1) → ℤ) -
          toColex (Fin.snoc (0 : Fin n → ℤ) (k : ℤ) : Fin (n + 1) → ℤ) =
        toColex (Fin.snoc u (m - (k : ℤ)) : Fin (n + 1) → ℤ) := by
    apply ofColex.injective
    rw [ofColex_sub, ofColex_toColex, ofColex_toColex, ofColex_toColex]
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  rw [hsub, coeff_snocZeroRingHom_snoc, mul_one]
  simp only [sub_eq_zero]

/-- Ring homomorphism evaluating polynomials in `(HahnSeries (Colex (Fin n → ℤ)) R)[X]` at
`lastVar n R` inside `HahnSeries (Colex (Fin (n + 1) → ℤ)) R`. -/
noncomputable def polyEvalLHom (n : ℕ) (R : Type*) [CommRing R] :
    Polynomial (HahnSeries (Colex (Fin n → ℤ)) R) →+*
      HahnSeries (Colex (Fin (n + 1) → ℤ)) R :=
  Polynomial.eval₂RingHom (snocZeroRingHom n R) (lastVar n R)

/-- Definitional unfolding of `PaperLib.Combinatorics.polyEvalLHom`. -/
theorem polyEvalLHom_def (n : ℕ) (R : Type*) [CommRing R] :
    polyEvalLHom n R = Polynomial.eval₂RingHom (snocZeroRingHom n R) (lastVar n R) := by
  rfl

/-- Value of `polyEvalLHom` on constant polynomials `Polynomial.C a`. -/
@[simp, grind =]
theorem polyEvalLHom_C {n : ℕ} {R : Type*} [CommRing R]
    (a : HahnSeries (Colex (Fin n → ℤ)) R) :
    polyEvalLHom n R (Polynomial.C a) = snocZeroRingHom n R a := by
  exact Polynomial.eval₂_C _ _

/-- Value of `polyEvalLHom` on the indeterminate `Polynomial.X`. -/
@[simp, grind =]
theorem polyEvalLHom_X (n : ℕ) (R : Type*) [CommRing R] :
    polyEvalLHom n R Polynomial.X = lastVar n R := by
  exact Polynomial.eval₂_X _ _

/-- Value of `polyEvalLHom` on monomials `Polynomial.monomial k a`. -/
@[simp, grind =]
theorem polyEvalLHom_monomial {n : ℕ} {R : Type*} [CommRing R] (k : ℕ)
    (a : HahnSeries (Colex (Fin n → ℤ)) R) :
    polyEvalLHom n R (Polynomial.monomial k a) = snocZeroRingHom n R a * lastVar n R ^ k := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyEvalLHom_C, polyEvalLHom_X]

/-- Coefficient of `polyEvalLHom n R p` at `(Fin.snoc u m)`. -/
@[simp, grind =]
theorem coeff_polyEvalLHom_snoc {n : ℕ} {R : Type*} [CommRing R]
    (p : Polynomial (HahnSeries (Colex (Fin n → ℤ)) R)) (u : Fin n → ℤ) (m : ℤ) :
    (polyEvalLHom n R p).coeff (toColex (Fin.snoc u m : Fin (n + 1) → ℤ)) =
      if 0 ≤ m then (p.coeff m.toNat).coeff (toColex u) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [(polyEvalLHom n R).map_add, HahnSeries.coeff_add, ihp, ihq, Polynomial.coeff_add,
      HahnSeries.coeff_add]
    split_ifs with hm <;> simp
  | monomial k a =>
    rw [polyEvalLHom_monomial, coeff_snocZeroRingHom_mul_lastVar_pow, Polynomial.coeff_monomial]
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte]
      by_cases hmk : m = (k : ℤ)
      · have htoNat : m.toNat = k := by omega
        simp [hmk]
      · have htoNat : k ≠ m.toNat := by omega
        simp [hmk, htoNat]
    · simp only [hm, ↓reduceIte]
      have hne : m ≠ (k : ℤ) := by omega
      simp [hne]

/-- `PaperLib.Combinatorics.polyEvalLHom n R` is injective. -/
theorem polyEvalLHom_injective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (polyEvalLHom n R) := by
  intro p q hpq
  ext k u
  have h0 := congrArg (fun f : HahnSeries (Colex (Fin (n + 1) → ℤ)) R ↦
    f.coeff (toColex (Fin.snoc (ofColex u) (k : ℤ) : Fin (n + 1) → ℤ))) hpq
  rw [coeff_polyEvalLHom_snoc, coeff_polyEvalLHom_snoc,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Int.natCast_nonneg k) h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Int.natCast_nonneg k) h),
    Int.toNat_natCast, toColex_ofColex] at h0
  exact h0

/-- `polyEvalLHom n K` maps nonzero divisors in `F[X]` into nonzero divisors of `L`. -/
theorem polyEvalLHom_mem_nonZeroDivisors {n : ℕ} {K : Type*} [Field K] :
    (Polynomial (HahnSeries (Colex (Fin n → ℤ)) K))⁰ ≤
      (HahnSeries (Colex (Fin (n + 1) → ℤ)) K)⁰.comap (polyEvalLHom n K) := by
  intro p hp
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  rw [mem_nonZeroDivisors_iff_ne_zero] at hp
  intro h0
  exact hp (polyEvalLHom_injective n K (h0.trans (polyEvalLHom n K).map_zero.symm))

/-- Ring homomorphism embedding `RatFunc (K⟦Colex (Fin n → ℤ)⟧)` into
`K⟦Colex (Fin (n + 1) → ℤ)⟧`, sending `X` to `lastVar n K` and scalars via `snocZeroRingHom`. -/
noncomputable def ratFuncEvalLHom (n : ℕ) (K : Type*) [Field K] :
    RatFunc (HahnSeries (Colex (Fin n → ℤ)) K) →+*
      HahnSeries (Colex (Fin (n + 1) → ℤ)) K :=
  RatFunc.liftRingHom (polyEvalLHom n K) polyEvalLHom_mem_nonZeroDivisors

/-- Definitional unfolding of `PaperLib.Combinatorics.ratFuncEvalLHom`. -/
theorem ratFuncEvalLHom_def (n : ℕ) (K : Type*) [Field K] :
    ratFuncEvalLHom n K = RatFunc.liftRingHom (polyEvalLHom n K) polyEvalLHom_mem_nonZeroDivisors :=
  by rfl

/-- Compatibility of `ratFuncEvalLHom` with `algebraMap F[X] (RatFunc F)`. -/
@[simp, grind =]
theorem ratFuncEvalLHom_algebraMap {n : ℕ} {K : Type*} [Field K]
    (p : Polynomial (HahnSeries (Colex (Fin n → ℤ)) K)) :
    ratFuncEvalLHom n K (algebraMap _ _ p) = polyEvalLHom n K p := by
  rw [ratFuncEvalLHom_def, RatFunc.liftRingHom_algebraMap]

/-- Value of `ratFuncEvalLHom` on constant rational functions `RatFunc.C a`. -/
@[simp, grind =]
theorem ratFuncEvalLHom_C {n : ℕ} {K : Type*} [Field K]
    (a : HahnSeries (Colex (Fin n → ℤ)) K) :
    ratFuncEvalLHom n K (RatFunc.C a) = snocZeroRingHom n K a := by
  rw [← RatFunc.algebraMap_C, ratFuncEvalLHom_algebraMap, polyEvalLHom_C]

/-- Value of `ratFuncEvalLHom` on `RatFunc.X`. -/
@[simp, grind =]
theorem ratFuncEvalLHom_X (n : ℕ) (K : Type*) [Field K] :
    ratFuncEvalLHom n K RatFunc.X = lastVar n K := by
  rw [← RatFunc.algebraMap_X, ratFuncEvalLHom_algebraMap, polyEvalLHom_X]

/-- **Exact rational-function coefficient extraction**: for `A : F[X]` with `A.degree < d` (`0 < d`)
and `a : F`, the coefficient of `T^s` in `ratFuncEvalLHom n K (A / (1 - C a * X^d))` vanishes
when `s (Fin.last n) < 0` and equals
`((A.coeff (s_last % d)) * a ^ (s_last / d)).coeff (Fin.init s)` when `0 ≤ s (Fin.last n)`. -/
theorem coeff_ratFuncEvalLHom_div_one_sub_of_deg_lt {n : ℕ} {K : Type*} [Field K]
    (a : HahnSeries (Colex (Fin n → ℤ)) K) {d : ℕ} (hd : 0 < d)
    {A : Polynomial (HahnSeries (Colex (Fin n → ℤ)) K)} (hdeg : A.degree < d)
    (s : Fin (n + 1) → ℤ) :
    (ratFuncEvalLHom n K
      (algebraMap _ (RatFunc (HahnSeries (Colex (Fin n → ℤ)) K)) A /
        algebraMap _ (RatFunc (HahnSeries (Colex (Fin n → ℤ)) K))
          (1 - Polynomial.C a * Polynomial.X ^ d))).coeff (toColex s) =
      if 0 ≤ s (Fin.last n) then
        (A.coeff ((s (Fin.last n)).toNat % d) *
          a ^ ((s (Fin.last n)).toNat / d)).coeff (toColex (Fin.init s))
      else 0 := by
  classical
  let _ := _root_.Pi.Colex.linearOrder (ι := Fin (n + 1)) (β := fun _ ↦ ℤ)
  let _ := (_root_.Pi.Colex.linearOrder (ι := Fin (n + 1)) (β := fun _ ↦ ℤ)).toPartialOrder
  let e := PaperLib.Pi.Colex.linearHahnEquiv (ι := Fin (n + 1)) (α := fun _ ↦ ℤ) K
  let x := polyEvalLHom n K (Polynomial.C a * Polynomial.X ^ d)
  let y := polyEvalLHom n K A
  have hx_pos : (0 : WithTop (Colex (Fin (n + 1) → ℤ))) < (e x).orderTop := by
    by_cases hx0 : e x = 0
    · rw [hx0, HahnSeries.orderTop_zero]
      exact WithTop.coe_lt_top _
    · rw [HahnSeries.zero_lt_orderTop_iff hx0]
      by_contra hle
      have hle_lin : (e x).order ≤ (0 : Colex (Fin (n + 1) → ℤ)) := not_lt.mp hle
      have hle_part :
          @LE.le _ (_root_.Pi.instPartialOrderColexForallOfLinearOrder (ι := Fin (n + 1))
              (β := fun _ ↦ ℤ)).toLE
            (e x).order 0 :=
        (PaperLib.Pi.Colex.linearOrder_le_iff_partialOrder_le (e x).order 0).mp hle_lin
      have hlast_le : ofColex (e x).order (Fin.last n) ≤ 0 := by
        rcases eq_or_lt_of_le hle_part with heq | hlt
        · rw [heq]; rfl
        · change toColex (ofColex (e x).order) < toColex (0 : Fin (n + 1) → ℤ) at hlt
          rcases PaperLib.Pi.toColex_lt_iff_snoc.mp hlt with h1 | ⟨h1, _⟩
          · exact le_of_lt h1
          · exact le_of_eq h1
      have hcoeff_zero : (e x).coeff (e x).order = 0 := by
        rw [PaperLib.Pi.Colex.linearHahnEquiv_coeff]
        have hsnoc : toColex (Fin.snoc (Fin.init (ofColex (e x).order))
            (ofColex (e x).order (Fin.last n)) : Fin (n + 1) → ℤ) = (e x).order := by
          apply ofColex.injective
          exact Fin.snoc_init_self _
        rw [← hsnoc]
        change (polyEvalLHom n K (Polynomial.C a * Polynomial.X ^ d)).coeff _ = 0
        rw [map_mul, map_pow, polyEvalLHom_C, polyEvalLHom_X,
          coeff_snocZeroRingHom_mul_lastVar_pow]
        exact ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))
      exact hx0 (HahnSeries.coeff_order_eq_zero.mp hcoeff_zero)
  have h1mx_inv : (1 - x)⁻¹ = e.symm (HahnSeries.SummableFamily.powers (e x)).hsum := by
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    apply e.injective
    rw [map_mul, map_sub, map_one, e.apply_symm_apply]
    exact HahnSeries.SummableFamily.one_sub_self_mul_hsum_powers hx_pos
  have hval :
      ratFuncEvalLHom n K
        (algebraMap _ (RatFunc (HahnSeries (Colex (Fin n → ℤ)) K)) A /
          algebraMap _ (RatFunc (HahnSeries (Colex (Fin n → ℤ)) K))
            (1 - Polynomial.C a * Polynomial.X ^ d)) =
        e.symm (e y • HahnSeries.SummableFamily.powers (e x)).hsum := by
    have hsub : polyEvalLHom n K (1 - Polynomial.C a * Polynomial.X ^ d) = 1 - x := by
      apply eq_sub_of_add_eq
      rw [← (polyEvalLHom n K).map_add, sub_add_cancel, (polyEvalLHom n K).map_one]
    rw [map_div₀, ratFuncEvalLHom_algebraMap, ratFuncEvalLHom_algebraMap, div_eq_mul_inv, hsub]
    change y * (1 - x)⁻¹ = e.symm (e y • HahnSeries.SummableFamily.powers (e x)).hsum
    rw [h1mx_inv, HahnSeries.SummableFamily.hsum_smul, ← e.symm_apply_apply y, ← map_mul,
      e.symm_apply_apply]
  rw [hval, PaperLib.Pi.Colex.linearHahnEquiv_symm_coeff, HahnSeries.SummableFamily.coeff_hsum]
  have hterm : ∀ p : ℕ,
      ((e y • HahnSeries.SummableFamily.powers (e x)) p).coeff (toColex s) =
        (polyEvalLHom n K (A * (Polynomial.C (a ^ p) * Polynomial.X ^ (p * d)))).coeff
          (toColex s) := by
    intro p
    rw [HahnSeries.SummableFamily.smul_apply, HahnSeries.of_symm_smul_of_eq_mul,
      HahnSeries.SummableFamily.powers_of_orderTop_pos hx_pos, ← map_pow, ← map_mul,
      PaperLib.Pi.Colex.linearHahnEquiv_coeff]
    congr 2
    have hpoly : (Polynomial.C a * Polynomial.X ^ d) ^ p =
        Polynomial.C (a ^ p) * Polynomial.X ^ (p * d) := by
      rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm d p]
    change y * x ^ p = polyEvalLHom n K (A * (Polynomial.C (a ^ p) * Polynomial.X ^ (p * d)))
    rw [← hpoly]
    simp [x, y]
  simp_rw [hterm]
  have hs_snoc : (Fin.snoc (Fin.init s) (s (Fin.last n)) : Fin (n + 1) → ℤ) = s :=
    Fin.snoc_init_self s
  have hterm2 : ∀ p : ℕ,
      (polyEvalLHom n K (A * (Polynomial.C (a ^ p) * Polynomial.X ^ (p * d)))).coeff
        (toColex s) =
        if 0 ≤ s (Fin.last n) then
          if p * d ≤ (s (Fin.last n)).toNat then
            (A.coeff ((s (Fin.last n)).toNat - p * d) * a ^ p).coeff (toColex (Fin.init s))
          else 0
        else 0 := by
    intro p
    conv_lhs => rw [← hs_snoc]
    rw [coeff_polyEvalLHom_snoc, ← mul_assoc]
    split_ifs with hs0 hle
    · rw [Polynomial.coeff_mul_X_pow', ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
        Polynomial.coeff_mul_C]
    · rw [Polynomial.coeff_mul_X_pow', ite_eq_right_iff.mpr (fun h ↦ absurd h hle),
        HahnSeries.coeff_zero]
    · rfl
  simp_rw [hterm2]
  by_cases hs0 : 0 ≤ s (Fin.last n)
  · simp only [hs0, ↓reduceIte]
    let p₀ := (s (Fin.last n)).toNat / d
    have hp₀_le : p₀ * d ≤ (s (Fin.last n)).toNat := by
      rw [mul_comm]
      exact Nat.mul_div_le _ d
    have hlt_mul : (s (Fin.last n)).toNat < (p₀ + 1) * d := by
      rw [add_mul, one_mul]
      simpa [p₀] using Nat.lt_div_mul_add hd
    have huniq : ∀ p : ℕ, p ≠ p₀ →
        (if p * d ≤ (s (Fin.last n)).toNat then
          (A.coeff ((s (Fin.last n)).toNat - p * d) * a ^ p).coeff (toColex (Fin.init s))
        else 0) = 0 := by
      intro p hp
      split_ifs with hle
      · rcases lt_or_gt_of_ne hp with hlt | hgt
        · have hsub_ge : d ≤ (s (Fin.last n)).toNat - p * d := by
            have : p + 1 ≤ p₀ := hlt
            have hmul : (p + 1) * d ≤ p₀ * d := Nat.mul_le_mul_right d this
            rw [add_mul, one_mul] at hmul
            omega
          have hA0 : A.coeff ((s (Fin.last n)).toNat - p * d) = 0 := by
            apply Polynomial.coeff_eq_zero_of_degree_lt
            exact lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr hsub_ge)
          simp [hA0]
        · exfalso
          have hmul : (p₀ + 1) * d ≤ p * d := Nat.mul_le_mul_right d hgt
          omega
      · rfl
    rw [finsum_eq_single _ p₀ huniq, ite_eq_left_iff.mpr (fun h ↦ absurd hp₀_le h)]
    have hdiv_mod : (s (Fin.last n)).toNat - p₀ * d = (s (Fin.last n)).toNat % d := by
      have hdm := Nat.div_add_mod (s (Fin.last n)).toNat d
      change d * p₀ + (s (Fin.last n)).toNat % d = (s (Fin.last n)).toNat at hdm
      rw [mul_comm d p₀] at hdm
      omega
    rw [hdiv_mod]
  · simp only [hs0, ↓reduceIte, finsum_zero]

end SplittingEmbeddings

section ScalingAndRowDiv

/-- Positive integer scaling additive order-embedding on `Colex (Fin l → ℤ)`. -/
def scaleIntAddHom (l : ℕ) (d : ℤ) : Colex (Fin l → ℤ) →+ Colex (Fin l → ℤ) where
  toFun u := toColex (d • ofColex u)
  map_zero' := by simp
  map_add' u v := by
    change toColex (d • ofColex (u + v)) = toColex (d • ofColex u) + toColex (d • ofColex v)
    rw [ofColex_add, smul_add, toColex_add]

/-- Evaluation of `PaperLib.Combinatorics.scaleIntAddHom` on `toColex u`. -/
@[simp, grind =]
theorem scaleIntAddHom_apply {l : ℕ} (d : ℤ) (u : Fin l → ℤ) :
    scaleIntAddHom l d (toColex u) = toColex (d • u) := by
  rfl

/-- `PaperLib.Combinatorics.scaleIntAddHom l d` is injective for `d ≠ 0`. -/
theorem scaleIntAddHom_injective {l : ℕ} {d : ℤ} (hd : d ≠ 0) :
    Function.Injective (scaleIntAddHom l d) := by
  intro u v huv
  apply ofColex.injective
  have h := toColex_inj.mp huv
  ext i
  exact mul_left_cancel₀ hd (congrFun h i)

/-- `PaperLib.Combinatorics.scaleIntAddHom l d` reflects and preserves order when `0 < d`. -/
theorem scaleIntAddHom_le_iff {l : ℕ} {d : ℤ} (hd : 0 < d) (u v : Colex (Fin l → ℤ)) :
    scaleIntAddHom l d u ≤ scaleIntAddHom l d v ↔ u ≤ v := by
  rcases eq_or_ne u v with rfl | huv
  · exact iff_of_true le_rfl le_rfl
  · constructor
    · intro hle
      by_contra hnot
      have hlt : v < u := lt_of_not_ge hnot
      rcases hlt with ⟨i, hi, hlt_i⟩
      have hgt : scaleIntAddHom l d v < scaleIntAddHom l d u := by
        refine ⟨i, fun j hj ↦ ?_, mul_lt_mul_of_pos_left hlt_i hd⟩
        change d * (ofColex v) j = d * (ofColex u) j
        have hij : ofColex v j = ofColex u j := hi j hj
        rw [hij]
      exact not_lt_of_ge hle hgt
    · intro hle
      rcases lt_or_eq_of_le hle with ⟨i, hi, hlt_i⟩ | rfl
      · exact le_of_lt ⟨i, fun j hj ↦ congrArg (d * ·) (hi j hj), mul_lt_mul_of_pos_left hlt_i hd⟩
      · exact le_rfl

/-- Ring homomorphism on `R⟦Colex (Fin l → ℤ)⟧` scaling every exponent by `d > 0`. -/
noncomputable def scaleIntRingHom (l : ℕ) (R : Type*) [CommRing R] (d : ℤ) (hd : 0 < d) :
    HahnSeries (Colex (Fin l → ℤ)) R →+* HahnSeries (Colex (Fin l → ℤ)) R :=
  HahnSeries.embDomainRingHom (scaleIntAddHom l d) (scaleIntAddHom_injective hd.ne')
    (scaleIntAddHom_le_iff hd)

/-- Definitional unfolding of `PaperLib.Combinatorics.scaleIntRingHom`. -/
theorem scaleIntRingHom_def (l : ℕ) (R : Type*) [CommRing R] (d : ℤ) (hd : 0 < d) :
    scaleIntRingHom l R d hd =
      HahnSeries.embDomainRingHom (scaleIntAddHom l d) (scaleIntAddHom_injective hd.ne')
        (scaleIntAddHom_le_iff hd) := by
  rfl

/-- Image of a monomial `HahnSeries.single (toColex u) r` under `scaleIntRingHom`. -/
@[simp, grind =]
theorem scaleIntRingHom_single {l : ℕ} {R : Type*} [CommRing R] (d : ℤ) (hd : 0 < d)
    (u : Fin l → ℤ) (r : R) :
    scaleIntRingHom l R d hd (HahnSeries.single (toColex u) r) =
      HahnSeries.single (toColex (d • u)) r := by
  rw [scaleIntRingHom_def, HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_single]
  rfl

/-- Coefficient of `scaleIntRingHom l R d hd f` at `toColex (d • u)`. -/
theorem coeff_scaleIntRingHom_smul {l : ℕ} {R : Type*} [CommRing R] (d : ℤ) (hd : 0 < d)
    (f : HahnSeries (Colex (Fin l → ℤ)) R) (u : Fin l → ℤ) :
    (scaleIntRingHom l R d hd f).coeff (toColex (d • u)) = f.coeff (toColex u) := by
  rw [scaleIntRingHom_def, HahnSeries.embDomainRingHom_apply]
  exact HahnSeries.embDomain_coeff (a := toColex u)

/-- Coefficient of `scaleIntRingHom l R d hd f` vanishes off `(d • ℤ^l)`. -/
theorem coeff_scaleIntRingHom_eq_zero_of_not_dvd {l : ℕ} {R : Type*} [CommRing R] (d : ℤ)
    (hd : 0 < d) (f : HahnSeries (Colex (Fin l → ℤ)) R) {s : Fin l → ℤ}
    (hs : ∃ i, ¬ d ∣ s i) :
    (scaleIntRingHom l R d hd f).coeff (toColex s) = 0 := by
  rw [scaleIntRingHom_def, HahnSeries.embDomainRingHom_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨u, hu⟩
  obtain ⟨i, hi⟩ := hs
  apply hi
  refine ⟨ofColex u i, ?_⟩
  exact (congrFun (toColex_inj.mp hu) i).symm

/-- Scaling every exponent of `vectorPartitionGF D K` by `d > 0` equals
`vectorPartitionGF (d • D) K`. -/
theorem scaleIntRingHom_vectorPartitionGF {l m : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin l) (Fin m) ℤ) (d : ℤ) (hd : 0 < d) :
    scaleIntRingHom l K d hd (vectorPartitionGF D K) = vectorPartitionGF (d • D) K := by
  rw [vectorPartitionGF_def, vectorPartitionGF_def, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_inv₀, map_sub, map_one, scaleIntRingHom_single]
  have hcol : d • D.col j = (d • D).col j := by
    ext i
    simp [Matrix.col_apply]
  rw [hcol]

/-- Scaling both matrix `D` and target `s` by `d > 0` preserves generating-series coefficients. -/
theorem coeff_vectorPartitionGF_smul {l m : ℕ} {K : Type*} [Field K] (s : Fin l → ℤ)
    (D : Matrix (Fin l) (Fin m) ℤ) (d : ℤ) (hd : 0 < d) :
    (vectorPartitionGF (d • D) K).coeff (toColex (d • s)) =
      (vectorPartitionGF D K).coeff (toColex s) := by
  rw [← scaleIntRingHom_vectorPartitionGF D d hd, coeff_scaleIntRingHom_smul]

/-- If every entry of `D` is divisible by `d > 0` and some entry of `s` is not divisible by `d`,
then `(vectorPartitionGF D K).coeff (toColex s) = 0`. -/
theorem coeff_vectorPartitionGF_eq_zero_of_not_dvd {l m : ℕ} {K : Type*} [Field K]
    (s : Fin l → ℤ) (D : Matrix (Fin l) (Fin m) ℤ) (d : ℤ) (hd : 0 < d)
    (hD : ∀ i j, d ∣ D i j) (hs : ∃ i, ¬ d ∣ s i) :
    (vectorPartitionGF D K).coeff (toColex s) = 0 := by
  let D' : Matrix (Fin l) (Fin m) ℤ := Matrix.of fun i j ↦ D i j / d
  have hD_eq : D = d • D' := by
    ext i j
    simp [D', Int.mul_ediv_cancel' (hD i j)]
  rw [hD_eq, ← scaleIntRingHom_vectorPartitionGF D' d hd]
  exact coeff_scaleIntRingHom_eq_zero_of_not_dvd d hd (vectorPartitionGF D' K) hs

/-- If every entry of `D` and every entry of `s` is divisible by `d > 0`, then
`(vectorPartitionGF D K).coeff (toColex s)` equals the coefficient of `s / d` in
`vectorPartitionGF (D / d) K`. -/
theorem coeff_vectorPartitionGF_eq_div_of_dvd {l m : ℕ} {K : Type*} [Field K]
    (s : Fin l → ℤ) (D : Matrix (Fin l) (Fin m) ℤ) (d : ℤ) (hd : 0 < d)
    (hD : ∀ i j, d ∣ D i j) (hs : ∀ i, d ∣ s i) :
    (vectorPartitionGF D K).coeff (toColex s) =
      (vectorPartitionGF (D.map (· / d)) K).coeff (toColex fun i ↦ s i / d) := by
  have hD_eq : D = d • D.map (· / d) := by
    ext i j
    simp [Int.mul_ediv_cancel' (hD i j)]
  have hs_eq : s = d • (fun i ↦ s i / d) := by
    ext i
    simp [Int.mul_ediv_cancel' (hs i)]
  conv_lhs => rw [hD_eq, hs_eq]
  exact coeff_vectorPartitionGF_smul (fun i ↦ s i / d) (D.map (· / d)) d hd

/-- Dividing row `r` of `(s, D)` by `g ≠ 0` when `g` divides every entry of row `r` of `D` leaves
`intVectorPartitionCount` unchanged if `g ∣ s r`, and yields `0` otherwise. -/
theorem intVectorPartitionCount_div_row {l m : ℕ} (s : Fin l → ℤ) (D : Matrix (Fin l) (Fin m) ℤ)
    (r : Fin l) {g : ℤ} (hg : g ≠ 0) (hD : ∀ j, g ∣ D r j) :
    intVectorPartitionCount s D =
      if g ∣ s r then
        intVectorPartitionCount (Function.update s r (s r / g))
          (Matrix.of fun i j ↦ if i = r then D i j / g else D i j)
      else 0 := by
  by_cases hs : g ∣ s r
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), intVectorPartitionCount_def,
      intVectorPartitionCount_def]
    congr 1
    have hset : vectorPartitionSolSet s D =
        vectorPartitionSolSet (Function.update s r (s r / g))
          (Matrix.of fun i j ↦ if i = r then D i j / g else D i j) := by
      ext x
      simp only [mem_vectorPartitionSolSet_iff, Matrix.of_apply]
      constructor
      · intro hx i
        by_cases hir : i = r
        · subst hir
          simp only [↓reduceIte, Function.update_self]
          apply mul_left_cancel₀ hg
          have hL : g * ∑ j : Fin m, (D i j / g) * (x j : ℤ) =
              ∑ j : Fin m, D i j * (x j : ℤ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← mul_assoc, Int.mul_ediv_cancel' (hD j)]
          rw [hL, hx i, Int.mul_ediv_cancel' hs]
        · simpa [hir, Function.update_of_ne hir] using hx i
      · intro hx i
        by_cases hir : i = r
        · subst hir
          have hxi := hx i
          simp only [↓reduceIte, Function.update_self] at hxi
          have hL : ∑ j : Fin m, D i j * (x j : ℤ) =
              g * ∑ j : Fin m, (D i j / g) * (x j : ℤ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← mul_assoc, Int.mul_ediv_cancel' (hD j)]
          rw [hL, hxi, Int.mul_ediv_cancel' hs]
        · simpa [hir, Function.update_of_ne hir] using hx i
    rw [hset]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs), intVectorPartitionCount_def]
    have hempty : vectorPartitionSolSet s D = ∅ := by
      ext x
      simp only [mem_vectorPartitionSolSet_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      apply hs
      rw [← hx r]
      exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (hD j) _
    rw [hempty]
    simp

end ScalingAndRowDiv

end PaperLib.Combinatorics
