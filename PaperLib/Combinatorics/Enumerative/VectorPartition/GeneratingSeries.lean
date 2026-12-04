module

public import PaperLib.Combinatorics.Enumerative.VectorPartition.Defs
public import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Formal Hahn-Series Generating Functions for Restricted Vector Partitions

This module equips `HahnSeries (Colex (∀ i, α i)) K` with a canonical `Field` instance and
develops multivariate generating functions of restricted vector and scalar partitions in
`HahnSeries (Colex (Fin l → ℤ)) R`:

1. **Field structure on colexicographic Hahn series (`PaperLib.Pi.Colex.instFieldHahnSeries`)**:
   bridges the canonical partial-order `HahnSeries` type with `Pi.Colex.linearOrder` via
   `PaperLib.Pi.Colex.linearHahnEquiv`.
2. **Geometric series reciprocals (`PaperLib.Combinatorics.geomSeries`)**: for any strictly
   colexicographically positive column `c : Fin l → ℤ` and commutative ring `R`, constructs
   `geomSeries R c = ∑_{k ≥ 0} T^{k c}` inverting `1 - T^c`, matching
   `(1 - HahnSeries.single (toColex c) 1)⁻¹` over any field.
3. **Vector partition generating functions (`PaperLib.Combinatorics.vectorPartitionGF`)**: proves
   the exact coefficient identity `[T^s] ∏ j, (1 - T^{c_j})⁻¹ = W(s, D)` whenever all columns of
   `D` are strictly colexicographically positive, together with the one-variable specialization for
   scalar partitions (`coeff_scalarPartitionGF_eq_intScalarPartitionCount`).
4. **Column sign inversion and signed partition counts
   (`PaperLib.Combinatorics.vectorPartitionGF_flip`,
   `PaperLib.Combinatorics.signedPartitionCount`)**: proves
   `(1 - T^c)⁻¹ = -T^{-c} (1 - T^{-c})⁻¹` for nonzero columns and defines the signed partition
   count matching `[T^u] G(T, M)` for arbitrary nonzero-column matrices
   (`coeff_vectorPartitionGF_eq_signedPartitionCount`, `signedPartitionCount_eq_flip_last_neg`,
   `signedPartitionCount_fin_one_eq_signedScalarPartitionCount`).
5. **Elimination recurrences and colexicographic vanishing**: proves the one-column deletion
   recurrence (`intVectorPartitionCount_sub_col_eq`), the finite cutoff along any
   colexicographically positive direction (`exists_bound_vectorPartitionSolSet_sub_nsmul`), and the
   telescoping sum identity (`sum_intVectorPartitionCount_sub_col_eq`).

## Main declarations

- `PaperLib.Pi.Colex.linearHahnEquiv`, `PaperLib.Pi.Colex.instFieldHahnSeries`.
- `PaperLib.Combinatorics.geomSeries`, `PaperLib.Combinatorics.one_sub_single_mul_geomSeries`,
  `PaperLib.Combinatorics.geomSeries_eq_inv`, `PaperLib.Combinatorics.coeff_geomSeries`.
- `PaperLib.Combinatorics.vectorPartitionGF`, `PaperLib.Combinatorics.coeff_prod_geomSeries`,
  `PaperLib.Combinatorics.coeff_vectorPartitionGF_eq_intVectorPartitionCount`,
  `PaperLib.Combinatorics.coeff_scalarPartitionGF_eq_intScalarPartitionCount`.
- `PaperLib.Combinatorics.one_sub_single_inv_eq_neg_single_mul_inv`,
  `PaperLib.Combinatorics.vectorPartitionGF_flip`,
  `PaperLib.Combinatorics.coeff_vectorPartitionGF_flip`,
  `PaperLib.Combinatorics.signedPartitionCount`,
  `PaperLib.Combinatorics.signedPartitionCount_eq_of_colex_pos`,
  `PaperLib.Combinatorics.coeff_vectorPartitionGF_eq_signedPartitionCount`,
  `PaperLib.Combinatorics.toColex_lt_zero_iff_last_neg_of_last_ne`,
  `PaperLib.Combinatorics.signedPartitionCount_eq_flip_last_neg`,
  `PaperLib.Combinatorics.signedPartitionCount_fin_one_eq_signedScalarPartitionCount`.
- `PaperLib.Combinatorics.intVectorPartitionCount_sub_col_eq`,
  `PaperLib.Combinatorics.intScalarPartitionCount_sub_eq`,
  `PaperLib.Combinatorics.exists_bound_vectorPartitionSolSet_sub_nsmul`,
  `PaperLib.Combinatorics.intVectorPartitionCount_sub_nsmul_eq_zero`,
  `PaperLib.Combinatorics.sum_intVectorPartitionCount_sub_col_eq`.
-/

public section

open scoped _root_.HahnSeries PaperLib.Pi.Colex

namespace PaperLib.Pi.Colex

/-- PWO equivalence between `Pi.Colex.linearOrder` and the default partial order on
`Colex (∀ i, α i)`. -/
theorem isPWO_linear_iff_partial {ι : Type*} {α : ι → Type*} [LinearOrder ι]
    [WellFoundedGT ι] [∀ i, LinearOrder (α i)] {s : Set (Colex (∀ i, α i))} :
    @Set.IsPWO _ (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPreorder s ↔ s.IsPWO := by
  have hle := linearOrder_le_iff_partialOrder_le (ι := ι) (α := α)
  constructor
  · intro hs t
    obtain ⟨m, n, hmn, hle_mn⟩ := @hs t
    exact ⟨m, n, hmn, (hle _ _).mp hle_mn⟩
  · intro hs t
    obtain ⟨m, n, hmn, hle_mn⟩ := hs t
    exact ⟨m, n, hmn, (hle _ _).mpr hle_mn⟩

/-- Ring isomorphism between `HahnSeries (Colex (∀ i, α i)) R` (using the default partial order)
and the linear-order `HahnSeries` equipped with `Pi.Colex.linearOrder`. -/
noncomputable def linearHahnEquiv {ι : Type*} {α : ι → Type*} [LinearOrder ι] [WellFoundedGT ι]
    [∀ i, AddCommMonoid (α i)] [∀ i, LinearOrder (α i)] [∀ i, IsOrderedCancelAddMonoid (α i)]
    (R : Type*) [CommRing R] :
    HahnSeries (Colex (∀ i, α i)) R ≃+*
      @HahnSeries (Colex (∀ i, α i)) R
        (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPartialOrder _ where
  toFun x := ⟨x.coeff, isPWO_linear_iff_partial.mpr x.isPWO_support⟩
  invFun x := ⟨x.coeff, isPWO_linear_iff_partial.mp x.isPWO_support⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    let _ := _root_.Pi.Colex.linearOrder (ι := ι) (β := α)
    ext g
    change (∑ ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support g,
        x.coeff ij.1 * y.coeff ij.2) =
      ∑ ij ∈ @Finset.antidiagonal _ _
          (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPartialOrder _
          _ _ (isPWO_linear_iff_partial.mpr x.isPWO_support)
          (isPWO_linear_iff_partial.mpr y.isPWO_support) g,
        x.coeff ij.1 * y.coeff ij.2
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ⟨a, b⟩
    simp only [Finset.mem_antidiagonal]
  map_add' _ _ := rfl

/-- Coefficient preservation under `PaperLib.Pi.Colex.linearHahnEquiv`. -/
@[simp]
theorem linearHahnEquiv_coeff {ι : Type*} {α : ι → Type*} [LinearOrder ι] [WellFoundedGT ι]
    [∀ i, AddCommMonoid (α i)] [∀ i, LinearOrder (α i)] [∀ i, IsOrderedCancelAddMonoid (α i)]
    (R : Type*) [CommRing R] (x : HahnSeries (Colex (∀ i, α i)) R)
    (g : Colex (∀ i, α i)) :
    (linearHahnEquiv R x).coeff g = x.coeff g := by
  rfl

/-- Coefficient preservation under `(PaperLib.Pi.Colex.linearHahnEquiv R).symm`. -/
@[simp]
theorem linearHahnEquiv_symm_coeff {ι : Type*} {α : ι → Type*} [LinearOrder ι] [WellFoundedGT ι]
    [∀ i, AddCommMonoid (α i)] [∀ i, LinearOrder (α i)] [∀ i, IsOrderedCancelAddMonoid (α i)]
    (R : Type*) [CommRing R]
    (x : @HahnSeries (Colex (∀ i, α i)) R
      (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPartialOrder _)
    (g : Colex (∀ i, α i)) :
    ((linearHahnEquiv R).symm x).coeff g = x.coeff g := by
  rfl

/-- `Field` instance on `HahnSeries (Colex (∀ i, α i)) K` transported along `linearHahnEquiv`. -/
noncomputable scoped instance instFieldHahnSeries {ι : Type*} {α : ι → Type*} [LinearOrder ι]
    [WellFoundedGT ι] [∀ i, AddCommGroup (α i)] [∀ i, LinearOrder (α i)]
    [∀ i, IsOrderedCancelAddMonoid (α i)] {K : Type*} [Field K] :
    Field (HahnSeries (Colex (∀ i, α i)) K) :=
  let _ := _root_.Pi.Colex.linearOrder (ι := ι) (β := α)
  let e := linearHahnEquiv (ι := ι) (α := α) K
  { inv x := e.symm (e x)⁻¹
    div x y := x * e.symm (e y)⁻¹
    div_eq_mul_inv _ _ := rfl
    inv_zero := by change e.symm (e 0)⁻¹ = 0; simp [map_zero]
    mul_inv_cancel x hx := by
      have hex : e x ≠ 0 := fun h ↦ hx (e.injective (h.trans (map_zero e).symm))
      change x * e.symm (e x)⁻¹ = 1
      apply e.injective
      rw [map_mul, e.apply_symm_apply, mul_inv_cancel₀ hex, map_one]
    nnqsmul := (· • ·)
    qsmul := (· • ·)
    nnqsmul_def q x := by
      ext g
      rw [← HahnSeries.single_zero_nnratCast]
      change q • x.coeff g = (HahnSeries.single (0 : Colex (∀ i, α i)) (q : K) * x).coeff g
      rw [HahnSeries.coeff_single_zero_mul, NNRat.smul_def]
    qsmul_def q x := by
      ext g
      rw [← HahnSeries.single_zero_ratCast]
      change q • x.coeff g = (HahnSeries.single (0 : Colex (∀ i, α i)) (q : K) * x).coeff g
      rw [HahnSeries.coeff_single_zero_mul, Rat.smul_def]
    nnratCast_def q := by
      apply e.injective
      change e (q : HahnSeries (Colex (∀ i, α i)) K) =
        e ((q.num : HahnSeries (Colex (∀ i, α i)) K) *
          e.symm (e (q.den : HahnSeries (Colex (∀ i, α i)) K))⁻¹)
      rw [map_mul, e.apply_symm_apply]
      have hq : e (q : HahnSeries (Colex (∀ i, α i)) K) =
          (q : @HahnSeries (Colex (∀ i, α i)) K
            (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPartialOrder _) := by
        ext g
        rw [linearHahnEquiv_coeff]
        change (HahnSeries.single (0 : Colex (∀ i, α i)) (q : K)).coeff g =
          (@HahnSeries.single (Colex (∀ i, α i)) K
            (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPartialOrder _ 0 (q : K)).coeff g
        rfl
      have hnum : e (q.num : HahnSeries (Colex (∀ i, α i)) K) =
          (q.num : @HahnSeries (Colex (∀ i, α i)) K
            (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPartialOrder _) := by
        ext g
        rw [linearHahnEquiv_coeff, ← HahnSeries.single_zero_natCast]
        change (HahnSeries.single (0 : Colex (∀ i, α i)) (q.num : K)).coeff g =
          (@HahnSeries.single (Colex (∀ i, α i)) K
            (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPartialOrder _ 0 (q.num : K)).coeff g
        rfl
      have hden : e (q.den : HahnSeries (Colex (∀ i, α i)) K) =
          (q.den : @HahnSeries (Colex (∀ i, α i)) K
            (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPartialOrder _) := by
        ext g
        rw [linearHahnEquiv_coeff, ← HahnSeries.single_zero_natCast]
        change (HahnSeries.single (0 : Colex (∀ i, α i)) (q.den : K)).coeff g =
          (@HahnSeries.single (Colex (∀ i, α i)) K
            (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPartialOrder _ 0 (q.den : K)).coeff g
        rfl
      rw [hq, hnum, hden, ← div_eq_mul_inv, NNRat.cast_def]
    ratCast_def q := by
      apply e.injective
      change e (q : HahnSeries (Colex (∀ i, α i)) K) =
        e ((q.num : HahnSeries (Colex (∀ i, α i)) K) *
          e.symm (e (q.den : HahnSeries (Colex (∀ i, α i)) K))⁻¹)
      rw [map_mul, e.apply_symm_apply]
      have hq : e (q : HahnSeries (Colex (∀ i, α i)) K) =
          (q : @HahnSeries (Colex (∀ i, α i)) K
            (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPartialOrder _) := by
        ext g
        rw [linearHahnEquiv_coeff]
        change (HahnSeries.single (0 : Colex (∀ i, α i)) (q : K)).coeff g =
          (@HahnSeries.single (Colex (∀ i, α i)) K
            (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPartialOrder _ 0 (q : K)).coeff g
        rfl
      have hnum : e (q.num : HahnSeries (Colex (∀ i, α i)) K) =
          (q.num : @HahnSeries (Colex (∀ i, α i)) K
            (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPartialOrder _) := by
        ext g
        rw [linearHahnEquiv_coeff, ← HahnSeries.single_zero_intCast]
        change (HahnSeries.single (0 : Colex (∀ i, α i)) (q.num : K)).coeff g =
          (@HahnSeries.single (Colex (∀ i, α i)) K
            (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPartialOrder _ 0 (q.num : K)).coeff g
        rfl
      have hden : e (q.den : HahnSeries (Colex (∀ i, α i)) K) =
          (q.den : @HahnSeries (Colex (∀ i, α i)) K
            (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPartialOrder _) := by
        ext g
        rw [linearHahnEquiv_coeff, ← HahnSeries.single_zero_natCast]
        change (HahnSeries.single (0 : Colex (∀ i, α i)) (q.den : K)).coeff g =
          (@HahnSeries.single (Colex (∀ i, α i)) K
            (_root_.Pi.Colex.linearOrder (ι := ι) (β := α)).toPartialOrder _ 0 (q.den : K)).coeff g
        rfl
      rw [hq, hnum, hden, ← div_eq_mul_inv, Rat.cast_def] }

end PaperLib.Pi.Colex

namespace PaperLib.Combinatorics

section GeometricSeries

private lemma orderTop_single_one_pos_linear {l : ℕ} {R : Type*} [CommRing R] {c : Fin l → ℤ}
    (hc : (0 : Colex (Fin l → ℤ)) < toColex c) :
    (0 : WithTop (Colex (Fin l → ℤ))) <
      (@HahnSeries.single (Colex (Fin l → ℤ)) R
        (_root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)).toPartialOrder _
        (toColex c) (1 : R)).orderTop := by
  let _ := _root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)
  let _ := (_root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)).toPartialOrder
  by_cases h1 : (1 : R) = 0
  · have hzero : (HahnSeries.single (toColex c) (1 : R)) = 0 := by simp [h1]
    rw [hzero, HahnSeries.orderTop_zero]
    exact WithTop.coe_lt_top _
  · rw [HahnSeries.orderTop_single h1]
    exact WithTop.coe_lt_coe.mpr hc

/-- The formal geometric series `∑_{k ≥ 0} T^{k • c}` in `HahnSeries (Colex (Fin l → ℤ)) R` for a
vector `c : Fin l → ℤ` (well-formed for `0 < toColex c`). -/
noncomputable def geomSeries {l : ℕ} (R : Type*) [CommRing R] (c : Fin l → ℤ) :
    HahnSeries (Colex (Fin l → ℤ)) R :=
  let _ := _root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)
  let _ := (_root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)).toPartialOrder
  (PaperLib.Pi.Colex.linearHahnEquiv (ι := Fin l) (α := fun _ ↦ ℤ) R).symm
    (HahnSeries.SummableFamily.powers (HahnSeries.single (toColex c) (1 : R))).hsum

/-- Definitional unfolding of `PaperLib.Combinatorics.geomSeries`. -/
theorem geomSeries_def {l : ℕ} (R : Type*) [CommRing R] (c : Fin l → ℤ) :
    geomSeries R c =
      let _ := _root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)
      let _ := (_root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)).toPartialOrder
      (PaperLib.Pi.Colex.linearHahnEquiv (ι := Fin l) (α := fun _ ↦ ℤ) R).symm
        (HahnSeries.SummableFamily.powers (HahnSeries.single (toColex c) (1 : R))).hsum := by
  rfl

/-- Left inverse identity `(1 - T^c) * geomSeries R c = 1` when `0 < toColex c`. -/
theorem one_sub_single_mul_geomSeries {l : ℕ} (R : Type*) [CommRing R] {c : Fin l → ℤ}
    (hc : (0 : Colex (Fin l → ℤ)) < toColex c) :
    (1 - HahnSeries.single (toColex c) (1 : R)) * geomSeries R c = 1 := by
  let _ := _root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)
  let e := PaperLib.Pi.Colex.linearHahnEquiv (ι := Fin l) (α := fun _ ↦ ℤ) R
  apply e.injective
  rw [map_mul, map_sub, map_one, geomSeries_def, e.apply_symm_apply]
  have hs : e (HahnSeries.single (toColex c) (1 : R)) =
      @HahnSeries.single (Colex (Fin l → ℤ)) R
        (_root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)).toPartialOrder _
        (toColex c) 1 := by
    ext g; rfl
  rw [hs]
  let _ := (_root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)).toPartialOrder
  exact HahnSeries.SummableFamily.one_sub_self_mul_hsum_powers
    (orderTop_single_one_pos_linear hc)

/-- Right inverse identity `geomSeries R c * (1 - T^c) = 1` when `0 < toColex c`. -/
theorem geomSeries_mul_one_sub_single {l : ℕ} (R : Type*) [CommRing R] {c : Fin l → ℤ}
    (hc : (0 : Colex (Fin l → ℤ)) < toColex c) :
    geomSeries R c * (1 - HahnSeries.single (toColex c) (1 : R)) = 1 :=
  (mul_comm _ _).trans (one_sub_single_mul_geomSeries R hc)

/-- Over any field `K`, `geomSeries K c = (1 - HahnSeries.single (toColex c) 1)⁻¹` when
`0 < toColex c`. -/
theorem geomSeries_eq_inv {l : ℕ} (K : Type*) [Field K] {c : Fin l → ℤ}
    (hc : (0 : Colex (Fin l → ℤ)) < toColex c) :
    geomSeries K c = (1 - HahnSeries.single (toColex c) (1 : K))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  exact geomSeries_mul_one_sub_single K hc

private lemma single_one_pow_linear {l : ℕ} (R : Type*) [CommRing R] (c : Fin l → ℤ) (k : ℕ) :
    (@HahnSeries.single (Colex (Fin l → ℤ)) R
        (_root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)).toPartialOrder _
        (toColex c) (1 : R)) ^ k =
      @HahnSeries.single (Colex (Fin l → ℤ)) R
        (_root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)).toPartialOrder _
        (k • toColex c) (1 : R) := by
  let _ := _root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)
  let _ := (_root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)).toPartialOrder
  induction k with
  | zero => rw [pow_zero, zero_smul]; exact HahnSeries.single_zero_one.symm
  | succ k ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, succ_nsmul]

/-- Explicit coefficient formula for `geomSeries R c` when `0 < toColex c`. -/
theorem coeff_geomSeries {l : ℕ} (R : Type*) [CommRing R] {c : Fin l → ℤ}
    (hc : (0 : Colex (Fin l → ℤ)) < toColex c) (s : Fin l → ℤ) :
    (geomSeries R c).coeff (toColex s) =
      Set.indicator (Set.range fun k : ℕ ↦ (k : ℤ) • c) (fun _ ↦ (1 : R)) s := by
  classical
  let _ := _root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)
  let _ := (_root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)).toPartialOrder
  rw [geomSeries_def, PaperLib.Pi.Colex.linearHahnEquiv_symm_coeff,
    HahnSeries.SummableFamily.coeff_hsum]
  have hterm : ∀ k : ℕ,
      (HahnSeries.SummableFamily.powers
        (@HahnSeries.single (Colex (Fin l → ℤ)) R
          (_root_.Pi.Colex.linearOrder (ι := Fin l) (β := fun _ ↦ ℤ)).toPartialOrder _
          (toColex c) (1 : R)) k).coeff (toColex s) =
        if (k : ℤ) • c = s then (1 : R) else 0 := by
    intro k
    rw [HahnSeries.SummableFamily.powers_of_orderTop_pos (orderTop_single_one_pos_linear hc),
      single_one_pow_linear, HahnSeries.coeff_single]
    have hiff : toColex s = k • toColex c ↔ (k : ℤ) • c = s := by
      rw [← natCast_zsmul, ← toColex_smul, toColex_inj, eq_comm]
    simp_rw [hiff]
  simp_rw [hterm]
  by_cases hex : ∃ k : ℕ, (k : ℤ) • c = s
  · obtain ⟨k₀, hk₀⟩ := hex
    have huniq : ∀ k : ℕ, k ≠ k₀ →
        (if (k : ℤ) • c = s then (1 : R) else 0) = 0 := by
      intro k hk
      rw [ite_eq_right_iff]
      intro hks
      exfalso
      apply hk
      have hcolex : k • toColex c = k₀ • toColex c := by
        rw [← natCast_zsmul, ← natCast_zsmul, ← toColex_smul, ← toColex_smul, hks, hk₀]
      rcases lt_trichotomy k k₀ with hlt | heq | hgt
      · exact False.elim ((nsmul_lt_nsmul_left hc hlt).ne hcolex)
      · exact heq
      · exact False.elim ((nsmul_lt_nsmul_left hc hgt).ne hcolex.symm)
    rw [finsum_eq_single _ k₀ huniq, ite_eq_left_iff.mpr (fun h ↦ absurd hk₀ h)]
    have hmem : s ∈ Set.range (fun k : ℕ ↦ (k : ℤ) • c) := ⟨k₀, hk₀⟩
    exact (Set.indicator_of_mem hmem (fun _ ↦ (1 : R))).symm
  · have hzero : (fun k : ℕ ↦ if (k : ℤ) • c = s then (1 : R) else 0) = fun _ ↦ 0 := by
      ext k
      rw [ite_eq_right_iff]
      intro hk
      exact False.elim (hex ⟨k, hk⟩)
    rw [hzero, finsum_zero, Set.indicator_of_notMem hex]

end GeometricSeries

section GeneratingFunctions

private noncomputable def partialSolSet {l m : ℕ} (F : Finset (Fin m)) (s : Fin l → ℤ)
    (D : Matrix (Fin l) (Fin m) ℤ) : Set (Fin m → ℕ) :=
  {x : Fin m → ℕ | (∀ j ∉ F, x j = 0) ∧ ∑ j ∈ F, (x j : ℤ) • D.col j = s}

private lemma partialSolSet_univ {l m : ℕ} (s : Fin l → ℤ) (D : Matrix (Fin l) (Fin m) ℤ) :
    partialSolSet Finset.univ s D = vectorPartitionSolSet s D := by
  ext x
  simp only [partialSolSet, Set.mem_ofPred_eq, Finset.mem_univ, not_true_eq_false,
    IsEmpty.forall_iff, mem_vectorPartitionSolSet_iff]
  constructor
  · intro hx i
    have hi := congrFun hx.2 i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hi
    simpa [mul_comm] using hi
  · intro hx
    refine ⟨fun _ ↦ trivial, funext fun i ↦ ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
    simpa [mul_comm] using hx i

private lemma finite_partialSolSet {l m : ℕ} (F : Finset (Fin m)) (s : Fin l → ℤ)
    (D : Matrix (Fin l) (Fin m) ℤ)
    (hpos : ∀ j : Fin m, (0 : Colex (Fin l → ℤ)) < toColex (D.col j)) :
    (partialSolSet F s D).Finite := by
  have hsub : partialSolSet F s D ⊆ vectorPartitionSolSet s D := by
    rintro x ⟨hx0, hxsum⟩
    rw [mem_vectorPartitionSolSet_iff]
    intro i
    have hterm : ∀ j : Fin m, D i j * (x j : ℤ) =
        if j ∈ F then ((x j : ℤ) • D.col j) i else 0 := by
      intro j
      by_cases hj : j ∈ F
      · simp [hj, Matrix.col_apply, mul_comm]
      · simp [hj, hx0 j hj]
    calc ∑ j : Fin m, D i j * (x j : ℤ)
        = ∑ j : Fin m, if j ∈ F then ((x j : ℤ) • D.col j) i else 0 :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = ∑ j ∈ F, ((x j : ℤ) • D.col j) i := by simp
      _ = s i := by simpa [Finset.sum_apply] using congrFun hxsum i
  exact (finite_vectorPartitionSolSet s D hpos).subset hsub

private lemma coeff_mul_of_support_subset {Γ R : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [NonUnitalNonAssocSemiring R] {x y : R⟦Γ⟧} {s t : Set Γ}
    (hs : s.IsPWO) (ht : t.IsPWO) (hxs : x.support ⊆ s) (hyt : y.support ⊆ t) (a : Γ) :
    (x * y).coeff a = ∑ ij ∈ Finset.antidiagonal hs ht a, x.coeff ij.1 * y.coeff ij.2 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_subset ?_ ?_
  · exact (Finset.antidiagonal_mono_left hxs).trans (Finset.antidiagonal_mono_right hyt)
  · intro ij hij hnot
    rw [Finset.mem_antidiagonal] at hij hnot
    by_cases hx0 : ij.1 ∈ x.support
    · have hy0 : ij.2 ∉ y.support := fun hy ↦ hnot ⟨hx0, hy, hij.2.2⟩
      have hy_coeff : y.coeff ij.2 = 0 := not_not.mp (mt (HahnSeries.mem_support y ij.2).mpr hy0)
      rw [hy_coeff, mul_zero]
    · have hx_coeff : x.coeff ij.1 = 0 := not_not.mp (mt (HahnSeries.mem_support x ij.1).mpr hx0)
      rw [hx_coeff, zero_mul]

private lemma coeff_partialProd_geomSeries {l m : ℕ} (R : Type*) [CommRing R]
    (D : Matrix (Fin l) (Fin m) ℤ)
    (hpos : ∀ j : Fin m, (0 : Colex (Fin l → ℤ)) < toColex (D.col j)) :
    ∀ (F : Finset (Fin m)) (s : Fin l → ℤ),
      (∏ j ∈ F, geomSeries R (D.col j)).coeff (toColex s) =
        (Nat.card (partialSolSet F s D) : R) := by
  classical
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro s
    rw [Finset.prod_empty, HahnSeries.coeff_one]
    by_cases hs : s = 0
    · subst hs
      simp only [toColex_zero, ↓reduceIte]
      have huniq : Unique (partialSolSet ∅ (0 : Fin l → ℤ) D) :=
        ⟨⟨⟨0, fun _ _ ↦ rfl, Finset.sum_empty⟩⟩, fun ⟨x, hx⟩ ↦
          Subtype.ext (funext fun j ↦ hx.1 j (Finset.notMem_empty j))⟩
      rw [Nat.card_unique, Nat.cast_one]
    · have hs_ne : toColex s ≠ (0 : Colex (Fin l → ℤ)) := fun h ↦ hs (by simpa using h)
      simp only [hs_ne, ↓reduceIte]
      have hempty : partialSolSet ∅ s D = ∅ := by
        ext x
        simp only [partialSolSet, Set.mem_ofPred_eq, Finset.sum_empty, Set.mem_empty_iff_false,
          iff_false]
        intro h
        exact hs h.2.symm
      rw [hempty]
      simp
  | @insert j F hj ih =>
    intro s
    rw [Finset.prod_insert hj]
    let G : HahnSeries (Colex (Fin l → ℤ)) R := geomSeries R (D.col j)
    let P : HahnSeries (Colex (Fin l → ℤ)) R := ∏ i ∈ F, geomSeries R (D.col i)
    let fG : ℕ → Colex (Fin l → ℤ) := fun k ↦ toColex ((k : ℤ) • D.col j)
    let S_G : Set (Colex (Fin l → ℤ)) := Set.range fG
    let fP : (Fin m → ℕ) → Colex (Fin l → ℤ) :=
      fun x ↦ toColex (∑ i ∈ F, (x i : ℤ) • D.col i)
    let S_P : Set (Colex (Fin l → ℤ)) := Set.range fP
    have hfG_mono : Monotone fG := by
      intro a b hab
      change toColex ((a : ℤ) • D.col j) ≤ toColex ((b : ℤ) • D.col j)
      have ha : toColex ((a : ℤ) • D.col j) = a • toColex (D.col j) := by
        rw [← natCast_zsmul, toColex_smul]
      have hb : toColex ((b : ℤ) • D.col j) = b • toColex (D.col j) := by
        rw [← natCast_zsmul, toColex_smul]
      rw [ha, hb]
      exact nsmul_le_nsmul_left (hpos j).le hab
    have hfP_mono : Monotone fP := by
      intro x y hxy
      change toColex (∑ i ∈ F, (x i : ℤ) • D.col i) ≤
        toColex (∑ i ∈ F, (y i : ℤ) • D.col i)
      have hconv : ∀ (T : Finset (Fin m)) (z : Fin m → ℕ),
          toColex (∑ i ∈ T, (z i : ℤ) • D.col i) = ∑ i ∈ T, z i • toColex (D.col i) := by
        intro T z
        induction T using Finset.induction_on with
        | empty => simp
        | @insert i T hi ihT =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, toColex_add, ihT,
            ← natCast_zsmul, toColex_smul]
      rw [hconv F x, hconv F y]
      exact Finset.sum_le_sum fun i _ ↦ nsmul_le_nsmul_left (hpos i).le (hxy i)
    have hsG : S_G.IsPWO := by
      rw [show S_G = fG '' Set.univ from (Set.image_univ).symm]
      exact (Set.isPWO_of_wellQuasiOrderedLE Set.univ).image_of_monotone hfG_mono
    have hsP : S_P.IsPWO := by
      rw [show S_P = fP '' Set.univ from (Set.image_univ).symm]
      exact (Set.isPWO_of_wellQuasiOrderedLE Set.univ).image_of_monotone hfP_mono
    have hG_sub : G.support ⊆ S_G := by
      intro a ha
      rw [HahnSeries.mem_support] at ha
      have ha' : (geomSeries R (D.col j)).coeff (toColex (ofColex a)) ≠ 0 := by
        simpa [G] using ha
      rw [coeff_geomSeries R (hpos j)] at ha'
      by_contra hnot
      have hnot' : ofColex a ∉ Set.range (fun k : ℕ ↦ (k : ℤ) • D.col j) := by
        rintro ⟨k, hk⟩
        apply hnot
        refine ⟨k, ?_⟩
        dsimp [fG]
        apply ofColex.injective
        simpa using hk
      exact ha' (Set.indicator_of_notMem hnot' _)
    have hP_sub : P.support ⊆ S_P := by
      intro b hb
      rw [HahnSeries.mem_support] at hb
      have hPb := ih (ofColex b)
      rw [toColex_ofColex] at hPb
      rw [hPb] at hb
      have hne : Nat.card (partialSolSet F (ofColex b) D) ≠ 0 := by
        intro h0
        simp [h0] at hb
      have hfin : Finite (partialSolSet F (ofColex b) D) :=
        (finite_partialSolSet F (ofColex b) D hpos).to_subtype
      obtain ⟨⟨y, hy⟩⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne) |>.1
      exact ⟨y, by dsimp only [fP]; rw [hy.2, toColex_ofColex]⟩
    change (G * P).coeff (toColex s) = (Nat.card (partialSolSet (insert j F) s D) : R)
    rw [coeff_mul_of_support_subset hsG hsP hG_sub hP_sub (toColex s)]
    let A := Finset.antidiagonal hsG hsP (toColex s)
    have hterm_eq : ∀ ab ∈ A,
        G.coeff ab.1 * P.coeff ab.2 =
          (Nat.card (partialSolSet F (s - ofColex ab.1) D) : R) := by
      intro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      obtain ⟨k, hk⟩ := hab.1
      have ha1 : G.coeff a = 1 := by
        have hc := coeff_geomSeries R (hpos j) (ofColex a)
        rw [toColex_ofColex] at hc
        have hk' : fG k = a := hk
        have hex : ofColex a ∈ Set.range (fun m : ℕ ↦ (m : ℤ) • D.col j) :=
          ⟨k, by dsimp [fG] at hk'; rw [← hk']; rfl⟩
        change (geomSeries R (D.col j)).coeff a = 1
        rw [hc, Set.indicator_of_mem hex]
      have hb_eq : b = toColex (s - ofColex a) := by
        apply ofColex.injective
        rw [ofColex_toColex]
        have := congrArg ofColex hab.2.2
        rw [ofColex_add, ofColex_toColex] at this
        exact eq_sub_of_add_eq' this
      rw [ha1, one_mul, hb_eq, ih (s - ofColex a)]
    rw [Finset.sum_congr rfl hterm_eq, ← Nat.cast_sum]
    congr 1
    have hfG_inj : Function.Injective fG := fun a b hab ↦ by
      have ha : fG a = a • toColex (D.col j) := by dsimp [fG]; rw [← natCast_zsmul]
      have hb : fG b = b • toColex (D.col j) := by dsimp [fG]; rw [← natCast_zsmul]
      have hcolex : a • toColex (D.col j) = b • toColex (D.col j) :=
        ha.symm.trans (hab.trans hb)
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact False.elim ((nsmul_lt_nsmul_left (hpos j) hlt).ne hcolex)
      · exact heq
      · exact False.elim ((nsmul_lt_nsmul_left (hpos j) hgt).ne hcolex.symm)
    let fiber : Colex (Fin l → ℤ) × Colex (Fin l → ℤ) → Type _ :=
      fun ab ↦ ↥(partialSolSet F (s - ofColex ab.1) D)
    have hbij : ↥(partialSolSet (insert j F) s D) ≃ Σ ab : A, fiber ab.1 :=
      { toFun x :=
          let k := x.1 j
          let y := Function.update x.1 j 0
          have hy_mem : y ∈ partialSolSet F (s - (k : ℤ) • D.col j) D := by
            refine ⟨fun i hi ↦ ?_, ?_⟩
            · by_cases hij : i = j
              · subst hij; simp [y]
              · dsimp only [y]
                rw [Function.update_of_ne hij]
                exact x.2.1 i fun hm ↦ hi ((Finset.mem_insert.mp hm).resolve_left hij)
            · have hsum := x.2.2
              rw [Finset.sum_insert hj] at hsum
              have hy_sum : (∑ i ∈ F, (y i : ℤ) • D.col i) =
                  ∑ i ∈ F, (x.1 i : ℤ) • D.col i :=
                Finset.sum_congr rfl fun i hi ↦ by
                  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
                  simp [y, Function.update_of_ne hij]
              rw [hy_sum]
              exact eq_sub_of_add_eq' hsum
          have hab_mem : (fG k, fP y) ∈ A := by
            rw [Finset.mem_antidiagonal]
            refine ⟨⟨k, rfl⟩, ⟨y, rfl⟩, ?_⟩
            apply ofColex.injective
            rw [ofColex_add, ofColex_toColex, ofColex_toColex, ofColex_toColex, hy_mem.2,
              add_sub_cancel]
          ⟨⟨(fG k, fP y), hab_mem⟩, ⟨y, by simpa [fiber, fG] using hy_mem⟩⟩
        invFun p := by
          let a := p.1.1.1
          have ha_mem : a ∈ S_G := (Finset.mem_antidiagonal.mp p.1.2).1
          let k := Classical.choose ha_mem
          have hk : fG k = a := Classical.choose_spec ha_mem
          let y := p.2.1
          have hy_mem : y ∈ partialSolSet F (s - ofColex a) D := p.2.2
          refine ⟨Function.update y j k, ⟨fun i hi ↦ ?_, ?_⟩⟩
          · have hij : i ≠ j := fun h ↦ hi (h ▸ Finset.mem_insert_self j F)
            have hiF : i ∉ F := fun h ↦ hi (Finset.mem_insert_of_mem h)
            rw [Function.update_of_ne hij]
            exact hy_mem.1 i hiF
          · rw [Finset.sum_insert hj, Function.update_self]
            have hsum_F : (∑ i ∈ F, ((Function.update y j k i : ℕ) : ℤ) • D.col i) =
                ∑ i ∈ F, (y i : ℤ) • D.col i :=
              Finset.sum_congr rfl fun i hi ↦ by
                have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
                rw [Function.update_of_ne hij]
            rw [hsum_F, hy_mem.2]
            change (k : ℤ) • D.col j + (s - ofColex a) = s
            rw [← hk]
            dsimp [fG]
            rw [add_sub_cancel]
        left_inv x := by
          apply Subtype.ext
          funext i
          dsimp only
          by_cases hij : i = j
          · subst hij
            rw [Function.update_self]
            exact hfG_inj (Classical.choose_spec (Set.mem_range_self (x.1 i)))
          · simp [Function.update_of_ne hij]
        right_inv p := by
          obtain ⟨⟨⟨a, b⟩, hab⟩, ⟨y, hy⟩⟩ := p
          have ha_mem : a ∈ S_G := (Finset.mem_antidiagonal.mp hab).1
          have hk : fG (Classical.choose ha_mem) = a := Classical.choose_spec ha_mem
          have hyj : y j = 0 := hy.1 j hj
          have hupd_eq : Function.update (Function.update y j (Classical.choose ha_mem)) j 0 =
              y := by
            ext i
            by_cases hij : i = j
            · subst hij; simp [hyj]
            · simp [Function.update_of_ne hij]
          have hb_eq : fP y = b := by
            have hab_sum := (Finset.mem_antidiagonal.mp hab).2.2
            have hy2 := hy.2
            dsimp only [fP]
            rw [hy2]
            apply ofColex.injective
            rw [ofColex_toColex]
            have h2 := congrArg ofColex hab_sum
            rw [ofColex_add] at h2
            exact (eq_sub_of_add_eq' h2).symm
          refine Sigma.ext ?_ ?_
          · apply Subtype.ext
            dsimp only
            rw [Function.update_self]
            refine Prod.ext hk ?_
            calc fP (Function.update (Function.update y j (Classical.choose _)) j 0)
                = fP y := congrArg fP hupd_eq
              _ = b := hb_eq
          · rw [Subtype.heq_iff_coe_eq (fun z ↦ ?_)]
            · exact hupd_eq
            · dsimp only [fiber]
              have hspec : ∀ h : a ∈ S_G, fG (Classical.choose h) = a := fun h ↦
                Classical.choose_spec h
              rw [Function.update_self, hspec] }
    have hfin_fiber : ∀ ab : A, Finite (fiber ab.1) := fun ab ↦
      (finite_partialSolSet F _ D hpos).to_subtype
    rw [Nat.card_congr hbij, Nat.card_sigma,
      ← Finset.sum_coe_sort A (fun ab ↦ Nat.card (fiber ab))]

/-- Over any commutative ring `R`, the full product of `geomSeries` recovers
`intVectorPartitionCount s D`. -/
theorem coeff_prod_geomSeries {l m : ℕ} (R : Type*) [CommRing R] (s : Fin l → ℤ)
    (D : Matrix (Fin l) (Fin m) ℤ)
    (hpos : ∀ j : Fin m, (0 : Colex (Fin l → ℤ)) < toColex (D.col j)) :
    (∏ j : Fin m, geomSeries R (D.col j)).coeff (toColex s) =
      (intVectorPartitionCount s D : R) := by
  rw [coeff_partialProd_geomSeries R D hpos Finset.univ s, partialSolSet_univ,
    intVectorPartitionCount_def]
  simp

/-- The formal rational generating function
`G(t, D) = ∏ j, (1 - t^{c_j})⁻¹` in `HahnSeries (Colex (Fin l → ℤ)) K` over a field `K`. -/
noncomputable def vectorPartitionGF {l m : ℕ} (D : Matrix (Fin l) (Fin m) ℤ) (K : Type*)
    [Field K] : HahnSeries (Colex (Fin l → ℤ)) K :=
  ∏ j : Fin m, (1 - HahnSeries.single (toColex (D.col j)) (1 : K))⁻¹

/-- Definitional unfolding of `PaperLib.Combinatorics.vectorPartitionGF`. -/
theorem vectorPartitionGF_def {l m : ℕ} (D : Matrix (Fin l) (Fin m) ℤ) (K : Type*) [Field K] :
    vectorPartitionGF D K =
      ∏ j : Fin m, (1 - HahnSeries.single (toColex (D.col j)) (1 : K))⁻¹ := by
  rfl

/-- Whenever every column of `D` is strictly colexicographically positive, the `toColex s`
coefficient of `vectorPartitionGF D K` equals `(intVectorPartitionCount s D : K)`. -/
theorem coeff_vectorPartitionGF_eq_intVectorPartitionCount {l m : ℕ} {K : Type*} [Field K]
    (s : Fin l → ℤ) (D : Matrix (Fin l) (Fin m) ℤ)
    (hpos : ∀ j : Fin m, (0 : Colex (Fin l → ℤ)) < toColex (D.col j)) :
    (vectorPartitionGF D K).coeff (toColex s) = (intVectorPartitionCount s D : K) := by
  rw [vectorPartitionGF_def]
  have hprod : (∏ j : Fin m, (1 - HahnSeries.single (toColex (D.col j)) (1 : K))⁻¹) =
      ∏ j : Fin m, geomSeries K (D.col j) :=
    Finset.prod_congr rfl fun j _ ↦ (geomSeries_eq_inv K (hpos j)).symm
  rw [hprod]
  exact coeff_prod_geomSeries K s D hpos

/-- Scalar partition specialization of `coeff_vectorPartitionGF_eq_intVectorPartitionCount`. -/
theorem coeff_scalarPartitionGF_eq_intScalarPartitionCount {m : ℕ} {K : Type*} [Field K]
    (s : ℤ) {d : Fin m → ℤ} (hd : ∀ j : Fin m, 0 < d j) :
    (vectorPartitionGF (Matrix.of fun (_ : Fin 1) j ↦ d j) K).coeff (toColex fun _ : Fin 1 ↦ s) =
      (intScalarPartitionCount s d : K) := by
  have hpos : ∀ j : Fin m,
      (0 : Colex (Fin 1 → ℤ)) < toColex ((Matrix.of fun (_ : Fin 1) k ↦ d k).col j) :=
    fun j ↦ PaperLib.Pi.toColex_pos_of_last_pos (by simpa [Matrix.col_apply] using hd j)
  rw [coeff_vectorPartitionGF_eq_intVectorPartitionCount (fun _ : Fin 1 ↦ s) _ hpos,
    intScalarPartitionCount_eq_intVectorPartitionCount]

end GeneratingFunctions

section SignFlip

/-- **Algebraic column sign inversion**: for any nonzero column `c : Fin l → ℤ` over a field `K`,
`(1 - T^c)⁻¹ = -(T^{-c} * (1 - T^{-c})⁻¹)`. -/
theorem one_sub_single_inv_eq_neg_single_mul_inv {l : ℕ} (K : Type*) [Field K]
    {c : Fin l → ℤ} (hc : c ≠ 0) :
    (1 - HahnSeries.single (toColex c) (1 : K))⁻¹ =
      -(HahnSeries.single (toColex (-c)) (1 : K) *
        (1 - HahnSeries.single (toColex (-c)) (1 : K))⁻¹) := by
  have hne1 : (1 - HahnSeries.single (toColex c) (1 : K)) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun x : HahnSeries (Colex (Fin l → ℤ)) K ↦ x.coeff (toColex c)) h0
    have hc_ne : toColex c ≠ (0 : Colex (Fin l → ℤ)) := fun h ↦ hc (by simpa using h)
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_one, HahnSeries.coeff_single_same,
      HahnSeries.coeff_zero, hc_ne, ↓reduceIte, zero_sub, neg_eq_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hne2 : (1 - HahnSeries.single (toColex (-c)) (1 : K)) ≠ 0 := by
    intro h0
    have hcoeff :=
      congrArg (fun x : HahnSeries (Colex (Fin l → ℤ)) K ↦ x.coeff (toColex (-c))) h0
    have hc_ne : toColex (-c) ≠ (0 : Colex (Fin l → ℤ)) := fun h ↦
      hc (neg_eq_zero.mp (by simpa using h))
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_one, HahnSeries.coeff_single_same,
      HahnSeries.coeff_zero, hc_ne, ↓reduceIte, zero_sub, neg_eq_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hid : -(HahnSeries.single (toColex (-c)) (1 : K)) *
      (1 - HahnSeries.single (toColex c) (1 : K)) =
      (1 - HahnSeries.single (toColex (-c)) (1 : K)) := by
    rw [neg_mul, mul_sub, mul_one, HahnSeries.single_mul_single, one_mul,
      ← toColex_add, neg_add_cancel, toColex_zero, HahnSeries.single_zero_one]
    ring
  refine (eq_inv_of_mul_eq_one_right ?_).symm
  calc (1 - HahnSeries.single (toColex c) (1 : K)) *
        -(HahnSeries.single (toColex (-c)) (1 : K) *
          (1 - HahnSeries.single (toColex (-c)) (1 : K))⁻¹)
      = (-(HahnSeries.single (toColex (-c)) (1 : K)) *
          (1 - HahnSeries.single (toColex c) (1 : K))) *
          (1 - HahnSeries.single (toColex (-c)) (1 : K))⁻¹ := by ring
    _ = (1 - HahnSeries.single (toColex (-c)) (1 : K)) *
          (1 - HahnSeries.single (toColex (-c)) (1 : K))⁻¹ := by rw [hid]
    _ = 1 := mul_inv_cancel₀ hne2

/-- Flipping any subset `S : Finset (Fin m)` of nonzero columns multiplies `vectorPartitionGF` by
`(-1)^(#S) * T^{-∑_{j ∈ S} c_j}`. -/
theorem vectorPartitionGF_flip {l m : ℕ} (K : Type*) [Field K] (D : Matrix (Fin l) (Fin m) ℤ)
    (S : Finset (Fin m)) (hS : ∀ j ∈ S, D.col j ≠ 0) :
    vectorPartitionGF D K =
      (-1 : K) ^ S.card • HahnSeries.single (toColex (-∑ j ∈ S, D.col j)) (1 : K) *
        vectorPartitionGF (Matrix.of fun i j ↦ if j ∈ S then -D i j else D i j) K := by
  let Dflip : Matrix (Fin l) (Fin m) ℤ := Matrix.of fun i j ↦ if j ∈ S then -D i j else D i j
  have hterm : ∀ j : Fin m,
      (1 - HahnSeries.single (toColex (D.col j)) (1 : K))⁻¹ =
        (if j ∈ S then (-HahnSeries.single (toColex (-D.col j)) (1 : K)) else 1) *
          (1 - HahnSeries.single (toColex (Dflip.col j)) (1 : K))⁻¹ := by
    intro j
    by_cases hj : j ∈ S
    · have hcol : Dflip.col j = -D.col j := by
        ext i; simp [Dflip, Matrix.col_apply, hj]
      simp only [hj, ↓reduceIte, hcol, neg_mul]
      exact one_sub_single_inv_eq_neg_single_mul_inv K (hS j hj)
    · have hcol : Dflip.col j = D.col j := by
        ext i; simp [Dflip, Matrix.col_apply, hj]
      simp [hj, hcol]
  rw [vectorPartitionGF_def, vectorPartitionGF_def,
    Finset.prod_congr rfl fun j _ ↦ hterm j, Finset.prod_mul_distrib]
  congr 1
  have hsplit : (∏ j : Fin m, if j ∈ S then -HahnSeries.single (toColex (-D.col j)) (1 : K)
      else 1) = ∏ j ∈ S, (-HahnSeries.single (toColex (-D.col j)) (1 : K)) := by
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp
  rw [hsplit]
  have hneg : ∀ T : Finset (Fin m),
      (∏ j ∈ T, -HahnSeries.single (toColex (-D.col j)) (1 : K)) =
        (-1 : K) ^ T.card • ∏ j ∈ T, HahnSeries.single (toColex (-D.col j)) (1 : K) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j F hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj, ih,
        pow_succ']
      simp [neg_smul]
  rw [hneg S]
  congr 1
  have hprod_single : ∀ T : Finset (Fin m),
      (∏ j ∈ T, HahnSeries.single (toColex (-D.col j)) (1 : K)) =
        HahnSeries.single (toColex (-∑ j ∈ T, D.col j)) (1 : K) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j F hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, neg_add, toColex_add, ih,
        HahnSeries.single_mul_single, one_mul]
  exact hprod_single S

/-- **Global sign-inversion coefficient formula**: when every column of `D` is nonzero and `S` is
the set of strictly colexicographically negative columns, flipping `S` produces `Dflip` with
strictly colexicographically positive columns and multiplies the `toColex s` coefficient of
`vectorPartitionGF D K` by `(-1)^(#S)` with shifted target `sflip = s + ∑ j ∈ S, D.col j`. -/
theorem coeff_vectorPartitionGF_flip {l m : ℕ} {K : Type*} [Field K]
    (s : Fin l → ℤ) (D : Matrix (Fin l) (Fin m) ℤ) (hnez : ∀ j : Fin m, D.col j ≠ 0)
    (S : Finset (Fin m)) (hS : ∀ j, j ∈ S ↔ toColex (D.col j) < 0) :
    let Dflip : Matrix (Fin l) (Fin m) ℤ := Matrix.of fun i j ↦ if j ∈ S then -D i j else D i j
    let sflip : Fin l → ℤ := s + ∑ j ∈ S, D.col j
    (vectorPartitionGF D K).coeff (toColex s) =
      (-1 : K) ^ S.card * (intVectorPartitionCount sflip Dflip : K) := by
  intro Dflip sflip
  have hS_nez : ∀ j ∈ S, D.col j ≠ 0 := fun j _ ↦ hnez j
  have hDflip_pos : ∀ j : Fin m, (0 : Colex (Fin l → ℤ)) < toColex (Dflip.col j) := by
    intro j
    by_cases hj : j ∈ S
    · have hlt : toColex (D.col j) < 0 := (hS j).mp hj
      have hcol : Dflip.col j = -D.col j := by ext i; simp [Dflip, Matrix.col_apply, hj]
      rw [hcol, toColex_neg]
      exact neg_pos.mpr hlt
    · have hnlt : ¬ toColex (D.col j) < 0 := fun hlt ↦ hj ((hS j).mpr hlt)
      have hne0 : toColex (D.col j) ≠ 0 := fun h0 ↦ hnez j (by simpa using h0)
      have hcol : Dflip.col j = D.col j := by ext i; simp [Dflip, Matrix.col_apply, hj]
      rw [hcol]
      exact lt_of_le_of_ne (not_lt.mp hnlt) hne0.symm
  rw [vectorPartitionGF_flip K D S hS_nez]
  change (((-1 : K) ^ S.card • HahnSeries.single (toColex (-∑ j ∈ S, D.col j)) (1 : K)) *
      vectorPartitionGF Dflip K).coeff (toColex s) = _
  rw [smul_mul_assoc, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_single_mul,
    one_mul, ← toColex_sub, sub_neg_eq_add,
    coeff_vectorPartitionGF_eq_intVectorPartitionCount sflip Dflip hDflip_pos]


private lemma toColex_col_lt_zero_iff {l m : ℕ} (M : Matrix (Fin l) (Fin m) ℤ) (j : Fin m) :
    toColex (M.col j) < (0 : Colex (Fin l → ℤ)) ↔
      ∃ r : Fin l, (∀ k : Fin l, r < k → M k j = 0) ∧ M r j < 0 := by
  rfl

/-- Signed vector partition count for matrices with nonzero columns, obtained by flipping all
colexicographically negative columns:
`(-1)^(#S) * intVectorPartitionCount (u + ∑ j ∈ S, c_j) M^S`, where `S = {j | toColex c_j < 0}`.
-/
noncomputable def signedPartitionCount {l m : ℕ} (u : Fin l → ℤ)
    (M : Matrix (Fin l) (Fin m) ℤ) : ℤ :=
  let S : Finset (Fin m) :=
    Finset.univ.filter fun j ↦ ∃ r : Fin l, (∀ k : Fin l, r < k → M k j = 0) ∧ M r j < 0
  (-1 : ℤ) ^ S.card *
    intVectorPartitionCount (u + ∑ j ∈ S, M.col j)
      (Matrix.of fun r j ↦ if j ∈ S then -M r j else M r j)

/-- Definitional unfolding of `PaperLib.Combinatorics.signedPartitionCount`. -/
theorem signedPartitionCount_def {l m : ℕ} (u : Fin l → ℤ) (M : Matrix (Fin l) (Fin m) ℤ) :
    signedPartitionCount u M =
      let S : Finset (Fin m) :=
        Finset.univ.filter fun j ↦ ∃ r : Fin l, (∀ k : Fin l, r < k → M k j = 0) ∧ M r j < 0
      (-1 : ℤ) ^ S.card *
        intVectorPartitionCount (u + ∑ j ∈ S, M.col j)
          (Matrix.of fun r j ↦ if j ∈ S then -M r j else M r j) := by
  rfl

/-- When every column of `M` is strictly colexicographically positive, `signedPartitionCount u M`
agrees with `intVectorPartitionCount u M`. -/
theorem signedPartitionCount_eq_of_colex_pos {l m : ℕ} (u : Fin l → ℤ)
    (M : Matrix (Fin l) (Fin m) ℤ)
    (hpos : ∀ j : Fin m, (0 : Colex (Fin l → ℤ)) < toColex (M.col j)) :
    signedPartitionCount u M = intVectorPartitionCount u M := by
  have hS :
      (Finset.univ.filter fun j : Fin m ↦
          ∃ r : Fin l, (∀ k : Fin l, r < k → M k j = 0) ∧ M r j < 0) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rw [← toColex_col_lt_zero_iff]
    exact not_lt_of_ge (hpos j).le
  rw [signedPartitionCount_def]
  dsimp only
  rw [hS, Finset.sum_empty, add_zero, Finset.card_empty, pow_zero, one_mul]
  have hM : (Matrix.of fun r (j : Fin m) ↦ if j ∈ (∅ : Finset (Fin m)) then -M r j else M r j) =
      M := by
    ext r j; simp
  rw [hM]

/-- Over any field `K`, if every column of `M` is nonzero, then the `toColex u` coefficient of
`vectorPartitionGF M K` equals `(signedPartitionCount u M : K)`. -/
theorem coeff_vectorPartitionGF_eq_signedPartitionCount {l m : ℕ} {K : Type*} [Field K]
    (u : Fin l → ℤ) (M : Matrix (Fin l) (Fin m) ℤ) (hnez : ∀ j : Fin m, M.col j ≠ 0) :
    (vectorPartitionGF M K).coeff (toColex u) = (signedPartitionCount u M : K) := by
  let S : Finset (Fin m) :=
    Finset.univ.filter fun j ↦ ∃ r : Fin l, (∀ k : Fin l, r < k → M k j = 0) ∧ M r j < 0
  have hS : ∀ j : Fin m, j ∈ S ↔ toColex (M.col j) < 0 := fun j ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (toColex_col_lt_zero_iff M j).symm
  rw [coeff_vectorPartitionGF_flip u M hnez S hS, signedPartitionCount_def]
  push_cast
  rfl

/-- For `v : Fin (n + 1) → ℤ` with `v (Fin.last n) ≠ 0`, `toColex v < 0 ↔ v (Fin.last n) < 0`. -/
theorem toColex_lt_zero_iff_last_neg_of_last_ne {n : ℕ} {v : Fin (n + 1) → ℤ}
    (hv : v (Fin.last n) ≠ 0) :
    toColex v < (0 : Colex (Fin (n + 1) → ℤ)) ↔ v (Fin.last n) < 0 := by
  change toColex v < toColex (0 : Fin (n + 1) → ℤ) ↔ v (Fin.last n) < 0
  rw [PaperLib.Pi.toColex_lt_iff_snoc]
  simp only [Pi.zero_apply]
  exact ⟨fun h ↦ h.elim id fun h' ↦ False.elim (hv h'.1), Or.inl⟩

/-- When every column of `M : Matrix (Fin (n + 1)) (Fin m) ℤ` has nonzero last entry,
`signedPartitionCount u M` simplifies to flipping strictly negative last-row columns with a
Heaviside guard on row `Fin.last n`. -/
theorem signedPartitionCount_eq_flip_last_neg {n m : ℕ} (u : Fin (n + 1) → ℤ)
    (M : Matrix (Fin (n + 1)) (Fin m) ℤ) (hnez : ∀ j : Fin m, M (Fin.last n) j ≠ 0) :
    let S : Finset (Fin m) := Finset.univ.filter fun j ↦ M (Fin.last n) j < 0
    signedPartitionCount u M =
      (-1 : ℤ) ^ S.card * heaviside ((u + ∑ j ∈ S, M.col j) (Fin.last n)) *
        intVectorPartitionCount (u + ∑ j ∈ S, M.col j)
          (Matrix.of fun r j ↦ if j ∈ S then -M r j else M r j) := by
  intro S
  have hS_eq :
      (Finset.univ.filter fun j : Fin m ↦
          ∃ r : Fin (n + 1), (∀ k : Fin (n + 1), r < k → M k j = 0) ∧ M r j < 0) = S := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    rw [← toColex_col_lt_zero_iff]
    exact toColex_lt_zero_iff_last_neg_of_last_ne (by simpa [Matrix.col_apply] using hnez j)
  rw [signedPartitionCount_def]
  dsimp only
  rw [hS_eq]
  have hrow : ∀ j : Fin m,
      0 ≤ (Matrix.of fun r k ↦ if k ∈ S then -M r k else M r k) (Fin.last n) j := by
    intro j
    by_cases hj : j ∈ S
    · have hj_lt : M (Fin.last n) j < 0 := (Finset.mem_filter.mp hj).2
      simp only [Matrix.of_apply, hj, ↓reduceIte]
      omega
    · have hj_le : ¬ M (Fin.last n) j < 0 :=
        fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      simp only [Matrix.of_apply, hj, ↓reduceIte]
      omega
  rw [mul_assoc, heaviside_mul_intVectorPartitionCount_of_row_nonneg _ _ (Fin.last n) hrow]

/-- Compatibility between `1`-row `PaperLib.Combinatorics.signedPartitionCount` and
`PaperLib.Combinatorics.signedScalarPartitionCount` for nonzero integer generators. -/
theorem signedPartitionCount_fin_one_eq_signedScalarPartitionCount {m : ℕ} (L : ℤ)
    {d : Fin m → ℤ} (hd : ∀ k : Fin m, d k ≠ 0) :
    signedPartitionCount (fun _ : Fin 1 ↦ L) (Matrix.of fun (_ : Fin 1) k ↦ d k) =
      signedScalarPartitionCount d L := by
  let M : Matrix (Fin 1) (Fin m) ℤ := Matrix.of fun _ k ↦ d k
  have hnez : ∀ j : Fin m, M (Fin.last 0) j ≠ 0 := fun j ↦ by
    simpa [M, Matrix.of_apply] using hd j
  rw [signedPartitionCount_eq_flip_last_neg (fun _ : Fin 1 ↦ L) M hnez,
    signedScalarPartitionCount_eq_signed_shift hd L]
  have hS : (Finset.univ.filter fun j : Fin m ↦ M (Fin.last 0) j < 0) =
      Finset.univ.filter fun j : Fin m ↦ d j < 0 := by
    ext j
    simp [M, Matrix.of_apply]
  rw [hS]
  set S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ d j < 0
  have hu : ((fun _ : Fin 1 ↦ L) + ∑ j ∈ S, M.col j) =
      fun _ : Fin 1 ↦ (L + ∑ j ∈ S, d j) := by
    ext r
    simp [M]
  have hM : (Matrix.of fun (_ : Fin 1) j ↦
      if j ∈ S then -M 0 j else M 0 j) =
      Matrix.of fun (_ : Fin 1) j ↦ ((d j).natAbs : ℤ) := by
    ext _ j
    by_cases hj : j ∈ S
    · have hlt : d j < 0 := (Finset.mem_filter.mp hj).2
      simp only [M, Matrix.of_apply, hj, ↓reduceIte]
      omega
    · have hge : ¬ d j < 0 := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      simp only [M, Matrix.of_apply, hj, ↓reduceIte]
      omega
  have hM' : (Matrix.of fun (r : Fin 1) j ↦
      if j ∈ S then -M r j else M r j) =
      Matrix.of fun (_ : Fin 1) j ↦ ((d j).natAbs : ℤ) := by
    ext r j
    fin_cases r
    exact congrFun (congrFun hM 0) j
  rw [hu, hM']
  rw [← intScalarPartitionCount_eq_intVectorPartitionCount,
    intScalarPartitionCount_eq_natCast_scalarPartitionCount _ (fun j ↦ Int.natAbs_pos.mpr (hd j))]
  by_cases hs : 0 ≤ L + ∑ j ∈ S, d j
  · rw [heaviside_of_nonneg hs, mul_one]
  · have hlt : L + ∑ j ∈ S, d j < 0 := lt_of_not_ge hs
    rw [heaviside_of_neg hlt, scalarPartitionCount_of_neg _ hlt]
    simp

end SignFlip

section RecurrenceAndTelescope

/-- **Column-deletion recurrence**: when every column of `D : Matrix (Fin l) (Fin (m + 1)) ℤ`
is strictly colexicographically positive, deleting column `k` yields
`W(s, D) - W(s - c_k, D) = W(s, D_{\k})`. -/
theorem intVectorPartitionCount_sub_col_eq {l m : ℕ} (s : Fin l → ℤ)
    (D : Matrix (Fin l) (Fin (m + 1)) ℤ)
    (hpos : ∀ j : Fin (m + 1), (0 : Colex (Fin l → ℤ)) < toColex (D.col j))
    (k : Fin (m + 1)) :
    intVectorPartitionCount s D - intVectorPartitionCount (s - D.col k) D =
      intVectorPartitionCount s (D.submatrix id k.succAbove) := by
  have hpos' : ∀ j : Fin m,
      (0 : Colex (Fin l → ℤ)) < toColex ((D.submatrix id k.succAbove).col j) :=
    fun j ↦ hpos (k.succAbove j)
  have hfin := finite_vectorPartitionSolSet s D hpos
  let S₀ : Finset (Fin (m + 1) → ℕ) := hfin.toFinset.filter fun x ↦ x k = 0
  let S₁ : Finset (Fin (m + 1) → ℕ) := hfin.toFinset.filter fun x ↦ 0 < x k
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
  have hunion : S₀ ∪ S₁ = hfin.toFinset := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, S₀, S₁]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      by_cases h0 : x k = 0
      · exact Or.inl ⟨hx, h0⟩
      · exact Or.inr ⟨hx, Nat.pos_of_ne_zero h0⟩
  have hcard_split : hfin.toFinset.card = S₀.card + S₁.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hfin_sub := finite_vectorPartitionSolSet (s - D.col k) D hpos
  have hbij₁ : S₁.card = hfin_sub.toFinset.card := by
    refine Finset.card_bij (fun x _ ↦ Function.update x k (x k - 1)) ?_ ?_ ?_
    · intro x hx
      simp only [S₁, Finset.mem_filter, Set.Finite.mem_toFinset,
        mem_vectorPartitionSolSet_iff] at hx
      rw [Set.Finite.mem_toFinset, mem_vectorPartitionSolSet_iff]
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
        Nat.cast_sub hx.2, Nat.cast_one, mul_sub_left_distrib, mul_one]
      have hrest : (∑ j ∈ Finset.univ.erase k, D i j * (Function.update x k (x k - 1) j : ℤ)) =
          ∑ j ∈ Finset.univ.erase k, D i j * (x j : ℤ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hrest]
      have hx_i := hx.1 i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hx_i
      simp only [Matrix.col_apply, Pi.sub_apply]
      linarith
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [S₁, Finset.mem_filter] at hx₁ hx₂
      funext j
      by_cases hjk : j = k
      · subst hjk
        have hk := congrFun heq j
        simp only [Function.update_self] at hk
        omega
      · have hj := congrFun heq j
        simpa [Function.update_of_ne hjk] using hj
    · intro y hy
      rw [Set.Finite.mem_toFinset, mem_vectorPartitionSolSet_iff] at hy
      refine ⟨Function.update y k (y k + 1), ?_, ?_⟩
      · simp only [S₁, Finset.mem_filter, Set.Finite.mem_toFinset,
          mem_vectorPartitionSolSet_iff]
        refine ⟨fun i ↦ ?_, by simp⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
          Nat.cast_add, Nat.cast_one, mul_add_one]
        have hrest : (∑ j ∈ Finset.univ.erase k, D i j * (Function.update y k (y k + 1) j : ℤ)) =
            ∑ j ∈ Finset.univ.erase k, D i j * (y j : ℤ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hrest]
        have hy_i := hy i
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hy_i
        simp only [Pi.sub_apply, Matrix.col_apply] at hy_i
        linarith
      · ext j
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [Function.update_of_ne hjk]
  have hfin_del := finite_vectorPartitionSolSet s (D.submatrix id k.succAbove) hpos'
  have hbij₀ : S₀.card = hfin_del.toFinset.card := by
    refine Finset.card_bij (fun x _ j ↦ x (k.succAbove j)) ?_ ?_ ?_
    · intro x hx
      simp only [S₀, Finset.mem_filter, Set.Finite.mem_toFinset,
        mem_vectorPartitionSolSet_iff] at hx
      rw [Set.Finite.mem_toFinset, mem_vectorPartitionSolSet_iff]
      intro i
      have hx_i := hx.1 i
      rw [Fin.sum_univ_succAbove (fun j ↦ D i j * (x j : ℤ)) k, hx.2, Nat.cast_zero, mul_zero,
        zero_add] at hx_i
      simpa [Matrix.submatrix_apply] using hx_i
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [S₀, Finset.mem_filter] at hx₁ hx₂
      exact funext_iff.mpr ((Fin.forall_iff_succAbove k).mpr
        ⟨hx₁.2.trans hx₂.2.symm, fun j ↦ congrFun heq j⟩)
    · intro y hy
      rw [Set.Finite.mem_toFinset, mem_vectorPartitionSolSet_iff] at hy
      let z : Fin (m + 1) → ℕ := Fin.insertNth k 0 y
      refine ⟨z, ?_, ?_⟩
      · simp only [S₀, Finset.mem_filter, Set.Finite.mem_toFinset,
          mem_vectorPartitionSolSet_iff]
        refine ⟨fun i ↦ ?_, by simp [z]⟩
        rw [Fin.sum_univ_succAbove (fun j ↦ D i j * (z j : ℤ)) k]
        dsimp only [z]
        rw [Fin.insertNth_apply_same, Nat.cast_zero, mul_zero, zero_add]
        simp only [Fin.insertNth_apply_succAbove]
        simpa [Matrix.submatrix_apply] using hy i
      · ext j
        simp [z]
  rw [intVectorPartitionCount_eq_finset_card s D hpos,
    intVectorPartitionCount_eq_finset_card (s - D.col k) D hpos,
    intVectorPartitionCount_eq_finset_card s (D.submatrix id k.succAbove) hpos',
    hcard_split, hbij₀, hbij₁]
  omega

/-- Scalar partition specialization of the column-deletion recurrence. -/
theorem intScalarPartitionCount_sub_eq {m : ℕ} (s : ℤ) (d : Fin (m + 1) → ℤ)
    (hd : ∀ j : Fin (m + 1), 0 < d j) (k : Fin (m + 1)) :
    intScalarPartitionCount s d - intScalarPartitionCount (s - d k) d =
      intScalarPartitionCount s (fun j : Fin m ↦ d (k.succAbove j)) := by
  have hpos : ∀ j : Fin (m + 1),
      (0 : Colex (Fin 1 → ℤ)) < toColex ((Matrix.of fun (_ : Fin 1) i ↦ d i).col j) :=
    fun j ↦ PaperLib.Pi.toColex_pos_of_last_pos (by simpa [Matrix.col_apply] using hd j)
  rw [intScalarPartitionCount_eq_intVectorPartitionCount,
    intScalarPartitionCount_eq_intVectorPartitionCount (s - d k),
    intScalarPartitionCount_eq_intVectorPartitionCount]
  have hcol : (fun _ : Fin 1 ↦ s - d k) =
      (fun _ : Fin 1 ↦ s) - (Matrix.of fun (_ : Fin 1) i ↦ d i).col k := by
    ext _; simp
  have hsub : Matrix.of (fun (_ : Fin 1) (j : Fin m) ↦ d (k.succAbove j)) =
      (Matrix.of fun (_ : Fin 1) i ↦ d i).submatrix id k.succAbove := by
    ext _ _; simp
  rw [hcol, hsub]
  exact intVectorPartitionCount_sub_col_eq _ _ hpos k

/-- **Finite cutoff along a colexicographically positive direction**: whenever every column of `D`
and direction vector `c` are strictly colexicographically positive, there exists `K : ℕ` such that
`vectorPartitionSolSet (s - (k : ℤ) • c) D = ∅` for all `k ≥ K`. -/
theorem exists_bound_vectorPartitionSolSet_sub_nsmul :
    ∀ {l m : ℕ} (s : Fin l → ℤ) (D : Matrix (Fin l) (Fin m) ℤ) (c : Fin l → ℤ),
      (∀ j : Fin m, (0 : Colex (Fin l → ℤ)) < toColex (D.col j)) →
      (0 : Colex (Fin l → ℤ)) < toColex c →
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k → vectorPartitionSolSet (s - (k : ℤ) • c) D = ∅
  | 0, _, _, _, c, _, hc => by
    exfalso
    have hc0 : c = 0 := Subsingleton.elim c 0
    rw [hc0, toColex_zero] at hc
    exact lt_irrefl _ hc
  | n + 1, m, s, D, c, hD, hc => by
    classical
    rcases PaperLib.Pi.toColex_lt_iff_snoc.mp hc with hlast_pos | ⟨hlast_zero, hinit_pos⟩
    · refine ⟨(s (Fin.last n)).toNat + 1, fun k hk ↦ ?_⟩
      ext x
      simp only [mem_vectorPartitionSolSet_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx_last := hx (Fin.last n)
      have hnonneg : 0 ≤ ∑ j : Fin m, D (Fin.last n) j * (x j : ℤ) :=
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg (PaperLib.Pi.last_nonneg_of_zero_lt_toColex (hD j)) (Int.natCast_nonneg _)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx_last
      have hkc : ((s (Fin.last n)).toNat : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast hk
      have hs_lt : s (Fin.last n) < (k : ℤ) := by omega
      have hc1 : (1 : ℤ) ≤ c (Fin.last n) := hlast_pos
      have hk_pos : (0 : ℤ) < k := by omega
      nlinarith
    · have hc_last : c (Fin.last n) = 0 := hlast_zero.symm
      have h0_init : (0 : Colex (Fin n → ℤ)) = toColex (Fin.init (0 : Fin (n + 1) → ℤ)) := rfl
      have hinit_pos' : (0 : Colex (Fin n → ℤ)) < toColex (Fin.init c) :=
        h0_init ▸ hinit_pos
      let Jpos : Finset (Fin m) := Finset.univ.filter fun j ↦ 0 < D (Fin.last n) j
      let Jzero : Finset (Fin m) := Finset.univ.filter fun j ↦ D (Fin.last n) j = 0
      have hpart : ∀ j : Fin m, j ∈ Jpos ∨ j ∈ Jzero := fun j ↦ by
        have hnn := PaperLib.Pi.last_nonneg_of_zero_lt_toColex (hD j)
        rcases lt_or_eq_of_le hnn with hpos | h0
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0.symm⟩)
      let B : ℕ := (s (Fin.last n)).toNat
      let Y : Finset (Fin m → ℕ) :=
        Fintype.piFinset fun j : Fin m ↦ if j ∈ Jpos then Finset.Iic B else {0}
      let m₀ := Jzero.card
      let e : Fin m₀ ≃ Jzero := (Fintype.equivFinOfCardEq (Fintype.card_coe Jzero)).symm
      let D₀ : Matrix (Fin n) (Fin m₀) ℤ := Matrix.of fun i j ↦ D i.castSucc (e j).1
      have hD₀ : ∀ j : Fin m₀, (0 : Colex (Fin n → ℤ)) < toColex (D₀.col j) := by
        intro j
        have hj0 : (e j).1 ∈ Jzero := (e j).2
        have hlast0 : D.col (e j).1 (Fin.last n) = 0 := (Finset.mem_filter.mp hj0).2
        rcases PaperLib.Pi.toColex_lt_iff_snoc.mp (hD (e j).1) with hlt | ⟨_, hinit⟩
        · rw [Matrix.col_apply] at hlast0 hlt; omega
        · have hcol : D₀.col j = Fin.init (D.col (e j).1) := by
            ext i; simp [D₀, Matrix.col_apply, Fin.init_def]
          rw [hcol, h0_init]
          exact hinit
      have hbound : ∀ y ∈ Y, ∃ Ky : ℕ, ∀ k : ℕ, Ky ≤ k →
          vectorPartitionSolSet
            (Fin.init s - ∑ j ∈ Jpos, (y j : ℤ) • Fin.init (D.col j) -
              (k : ℤ) • Fin.init c) D₀ = ∅ := by
        intro y _
        exact exists_bound_vectorPartitionSolSet_sub_nsmul
          (Fin.init s - ∑ j ∈ Jpos, (y j : ℤ) • Fin.init (D.col j)) D₀
          (Fin.init c) hD₀ hinit_pos'
      choose K_y hK_y using hbound
      refine ⟨Y.attach.sup (fun y ↦ K_y y.1 y.2) + 1, fun k hk ↦ ?_⟩
      ext x
      simp only [mem_vectorPartitionSolSet_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hs_nn : 0 ≤ s (Fin.last n) := by
        have hx_last := hx (Fin.last n)
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc_last, mul_zero, sub_zero]
          at hx_last
        have hnn : 0 ≤ ∑ j : Fin m, D (Fin.last n) j * (x j : ℤ) :=
          Finset.sum_nonneg fun j _ ↦
            mul_nonneg (PaperLib.Pi.last_nonneg_of_zero_lt_toColex (hD j)) (Int.natCast_nonneg _)
        linarith
      let y : Fin m → ℕ := fun j ↦ if j ∈ Jpos then x j else 0
      have hy_mem : y ∈ Y := by
        rw [Fintype.mem_piFinset]
        intro j
        by_cases hj : j ∈ Jpos
        · simp only [hj, ↓reduceIte, Finset.mem_Iic, y]
          have hDj_pos : (1 : ℤ) ≤ D (Fin.last n) j := by
            have := (Finset.mem_filter.mp hj).2; omega
          have hx_last := hx (Fin.last n)
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc_last, mul_zero, sub_zero]
            at hx_last
          have hle_sum : D (Fin.last n) j * (x j : ℤ) ≤ s (Fin.last n) := by
            rw [← hx_last]
            exact Finset.single_le_sum (f := fun i ↦ D (Fin.last n) i * (x i : ℤ))
              (fun i _ ↦ mul_nonneg (PaperLib.Pi.last_nonneg_of_zero_lt_toColex (hD i))
                (Int.natCast_nonneg _)) (Finset.mem_univ j)
          have hle_x : (x j : ℤ) ≤ s (Fin.last n) := by nlinarith
          have : (x j : ℤ) ≤ (B : ℤ) := by
            rw [show (B : ℤ) = s (Fin.last n) from Int.toNat_of_nonneg hs_nn]
            exact hle_x
          exact_mod_cast this
        · simp [y, hj]
      have hky_le : K_y y hy_mem ≤ k := by
        have hsup := Finset.le_sup (f := fun z : {z // z ∈ Y} ↦ K_y z.1 z.2)
          (Finset.mem_attach Y ⟨y, hy_mem⟩)
        dsimp at hsup
        omega
      let x₀ : Fin m₀ → ℕ := fun j ↦ x (e j).1
      have hx₀ : x₀ ∈ vectorPartitionSolSet
          (Fin.init s - ∑ j ∈ Jpos, (y j : ℤ) • Fin.init (D.col j) -
            (k : ℤ) • Fin.init c) D₀ := by
        rw [mem_vectorPartitionSolSet_iff]
        intro i
        have hdisj_pj : Disjoint Jpos Jzero := Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by omega
        have hunion_pj : Jpos ∪ Jzero = Finset.univ := by
          ext j
          simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          exact hpart j
        have hsum_all : (∑ j : Fin m, D i.castSucc j * (x j : ℤ)) =
            (∑ j ∈ Jpos, D i.castSucc j * (x j : ℤ)) +
              ∑ j ∈ Jzero, D i.castSucc j * (x j : ℤ) := by
          rw [← hunion_pj, Finset.sum_union hdisj_pj]
        have hx_i := hx i.castSucc
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.init_def, Finset.sum_apply,
          Matrix.col_apply] at hx_i ⊢
        have hJzero : (∑ j : Fin m₀, D₀ i j * (x₀ j : ℤ)) =
            ∑ j ∈ Jzero, D i.castSucc j * (x j : ℤ) := by
          simp only [D₀, x₀, Matrix.of_apply]
          exact (Equiv.sum_comp e (fun z : Jzero ↦ D i.castSucc z.1 * (x z.1 : ℤ))).trans
            (Finset.sum_coe_sort Jzero (fun z ↦ D i.castSucc z * (x z : ℤ)))
        have hJpos : (∑ j ∈ Jpos, (y j : ℤ) * D i.castSucc j) =
            ∑ j ∈ Jpos, D i.castSucc j * (x j : ℤ) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [y, hj, mul_comm]
        rw [hJzero, hJpos]
        linarith
      have hempty := hK_y y hy_mem k hky_le
      rw [hempty] at hx₀
      exact hx₀

/-- Whenever every column of `D` and direction `c` are strictly colexicographically positive,
`intVectorPartitionCount (s - k • c) D = 0` for all sufficiently large `k`. -/
theorem intVectorPartitionCount_sub_nsmul_eq_zero {l m : ℕ} (s : Fin l → ℤ)
    (D : Matrix (Fin l) (Fin m) ℤ) (c : Fin l → ℤ)
    (hD : ∀ j : Fin m, (0 : Colex (Fin l → ℤ)) < toColex (D.col j))
    (hc : (0 : Colex (Fin l → ℤ)) < toColex c) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → intVectorPartitionCount (s - (k : ℤ) • c) D = 0 := by
  obtain ⟨K, hK⟩ := exists_bound_vectorPartitionSolSet_sub_nsmul s D c hD hc
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [intVectorPartitionCount_def, hK k hk]
  simp

/-- **Telescoping column elimination**: when every column of `D` is strictly
colexicographically positive and `K` bounds `intVectorPartitionCount (s - t • c_k) D = 0` for
`K ≤ t`, summing `W(s - t • c_k, D_{\k})` over `t ∈ Finset.range K` recovers `W(s, D)`. -/
theorem sum_intVectorPartitionCount_sub_col_eq {l m : ℕ} (s : Fin l → ℤ)
    (D : Matrix (Fin l) (Fin (m + 1)) ℤ)
    (hpos : ∀ j : Fin (m + 1), (0 : Colex (Fin l → ℤ)) < toColex (D.col j))
    (k : Fin (m + 1)) {K : ℕ}
    (hK : ∀ t : ℕ, K ≤ t → intVectorPartitionCount (s - (t : ℤ) • D.col k) D = 0) :
    (∑ t ∈ Finset.range K,
        intVectorPartitionCount (s - (t : ℤ) • D.col k) (D.submatrix id k.succAbove)) =
      intVectorPartitionCount s D := by
  have hterm : ∀ t : ℕ,
      intVectorPartitionCount (s - (t : ℤ) • D.col k) (D.submatrix id k.succAbove) =
        intVectorPartitionCount (s - (t : ℤ) • D.col k) D -
          intVectorPartitionCount (s - ((t + 1 : ℕ) : ℤ) • D.col k) D := by
    intro t
    have heq : s - ((t + 1 : ℕ) : ℤ) • D.col k =
        (s - (t : ℤ) • D.col k) - D.col k := by
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
    rw [heq]
    exact (intVectorPartitionCount_sub_col_eq (s - (t : ℤ) • D.col k) D hpos k).symm
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun t : ℕ ↦ intVectorPartitionCount (s - (t : ℤ) • D.col k) D) K,
    Nat.cast_zero, zero_smul, sub_zero, hK K le_rfl, sub_zero]

end RecurrenceAndTelescope

end PaperLib.Combinatorics
