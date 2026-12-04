module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# Coordinate Blowups and Proper Transforms for Multivariate Power Series

This module develops the formal coordinate blowup chart homomorphisms and proper transforms of
multivariate formal power series `MvPowerSeries σ R` over arbitrary index types `σ` and semirings
(specialized to rings/fields where appropriate), building on the total-degree order API of
`Mathlib.RingTheory.MvPowerSeries.Order` and `TauCeti.RingTheory.MvPowerSeries.Order`.

* **Minimal-degree multi-index witnesses**: For a nonzero `f : MvPowerSeries σ R`, `f.order` is
  finite (`f.order = f.order.toNat`), realized by a multi-index `I : σ →₀ ℕ` of minimal total
  degree `I.degree = f.order.toNat` with `coeff I f ≠ 0`
  (`MvPowerSeries.exists_coeff_ne_zero_and_degree_eq_toNat`,
  `MvPowerSeries.order_eq_degree_iff_minimal`,
  `MvPowerSeries.order_eq_zero_iff_constantCoeff_ne_zero`).
* **Coordinate blowup chart homomorphisms**: For each coordinate `i : σ`, the blowup exponent
  homomorphism `MvPowerSeries.blowupExp i : (σ →₀ ℕ) →+ (σ →₀ ℕ)` sends
  `d ↦ d + single i (d.erase i).degree`, inducing the injective ring homomorphism
  `MvPowerSeries.coordBlowupHom i : MvPowerSeries σ R →+* MvPowerSeries σ R` (and `R`-algebra
  homomorphism `MvPowerSeries.coordBlowupAlgHom i` when `R` is a commutative semiring) sending
  `X i ↦ X i` and `X j ↦ X i * X j` for `j ≠ i`, with exact closed-form coefficients
  (`MvPowerSeries.coeff_coordBlowupHom`, `MvPowerSeries.coeff_coordBlowupHom_eq_sum`) and
  identification with formal substitution over commutative rings
  (`MvPowerSeries.coordBlowupHom_eq_subst`).
* **Proper transforms and the order-drop theorem**: Dividing `coordBlowupHom i f` by `(X i) ^ d`
  yields `MvPowerSeries.properTransform i d f`, satisfying
  `(X i) ^ d * properTransform i d f = coordBlowupHom i f` whenever `(d : ℕ∞) ≤ f.order`
  (`MvPowerSeries.X_pow_mul_properTransform_eq_coordBlowupHom`). When `I` achieves minimal total
  degree with `coeff I f ≠ 0` and `0 < I i`, the order drops strictly:
  `coeff (I.update i 0) (properTransform i I.degree f) = coeff I f ≠ 0`,
  `properTransform i I.degree f ≠ 0`,
  `(properTransform i I.degree f).order ≤ I.degree - I i < f.order`,
  and `¬ (X i ∣ properTransform i I.degree f)` (`MvPowerSeries.coeff_update_zero_properTransform`,
  `MvPowerSeries.properTransform_ne_zero`, `MvPowerSeries.properTransform_order_le_sub`,
  `MvPowerSeries.properTransform_order_lt`, `MvPowerSeries.not_X_dvd_properTransform`).
* **Iterated coordinate blowup termination and witnesses**: Repeating minimal-order coordinate
  blowups along a list of directions (`MvPowerSeries.iteratedProperTransform`) links to the
  composite chart homomorphism `MvPowerSeries.iteratedCoordBlowupHom` via a monomial factor
  (`MvPowerSeries.exists_monomial_mul_iteratedProperTransform_eq`) and terminates at a nonzero
  series with nonzero constant coefficient
  (`MvPowerSeries.exists_properTransform_constantCoeff_ne_zero`),
  hence of order `0` and a unit over any field (`MvPowerSeries.exists_properTransform_isUnit`). We
  also record concrete positive and sharpness witnesses over `MvPowerSeries (Fin 2) ℤ` for
  `X 0 * X 1`, `X 1` blown up along `0` (`I 0 = 0`), and `0`.

## Main declarations

* `MvPowerSeries.order_eq_zero_iff_constantCoeff_ne_zero`,
  `MvPowerSeries.order_eq_degree_iff_minimal`,
  `MvPowerSeries.exists_coeff_ne_zero_and_degree_eq_toNat`
* `MvPowerSeries.blowupExp`, `MvPowerSeries.blowupExp_apply`,
  `MvPowerSeries.blowupExp_injective`, `MvPowerSeries.mem_range_blowupExp_iff`
* `MvPowerSeries.coordBlowupHom`, `MvPowerSeries.coeff_coordBlowupHom`,
  `MvPowerSeries.coeff_coordBlowupHom_eq_sum`, `MvPowerSeries.coeff_coordBlowupHom_blowupExp`,
  `MvPowerSeries.coordBlowupHom_C`, `MvPowerSeries.coordBlowupHom_X_self`,
  `MvPowerSeries.coordBlowupHom_X_of_ne`, `MvPowerSeries.coordBlowupHom_X`,
  `MvPowerSeries.coordBlowupHom_monomial`, `MvPowerSeries.injective_coordBlowupHom`,
  `MvPowerSeries.coordBlowupHom_inj`, `MvPowerSeries.coordBlowupHom_eq_zero_iff`,
  `MvPowerSeries.coordBlowupAlgHom`, `MvPowerSeries.coordBlowupHom_eq_subst`
* `MvPowerSeries.properTransform`, `MvPowerSeries.properTransform_def`,
  `MvPowerSeries.coeff_properTransform`, `MvPowerSeries.properTransform_monomial_degree`,
  `MvPowerSeries.X_pow_mul_properTransform_eq_coordBlowupHom`, `MvPowerSeries.properTransform_mul`,
  `MvPowerSeries.properTransform_ne_zero`, `MvPowerSeries.coeff_update_zero_properTransform`,
  `MvPowerSeries.properTransform_order_le_sub`, `MvPowerSeries.properTransform_order_lt`,
  `MvPowerSeries.not_X_dvd_properTransform`
* `MvPowerSeries.iteratedCoordBlowupHom`, `MvPowerSeries.injective_iteratedCoordBlowupHom`,
  `MvPowerSeries.iteratedProperTransform`, `MvPowerSeries.iteratedProperTransform_ne_zero`,
  `MvPowerSeries.exists_monomial_mul_iteratedProperTransform_eq`,
  `MvPowerSeries.exists_properTransform_constantCoeff_ne_zero`,
  `MvPowerSeries.exists_properTransform_isUnit`
* `MvPowerSeries.properTransform_X_mul_X_int`, `MvPowerSeries.properTransform_X_mul_X_order_lt_int`,
  `MvPowerSeries.iteratedProperTransform_X_mul_X_int`,
  `MvPowerSeries.properTransform_X_one_along_zero_int`,
  `MvPowerSeries.iteratedProperTransform_zero_int`
-/

@[expose] public section

namespace MvPowerSeries

open Finsupp

/-! ### Minimal-degree multi-index witnesses -/

section MinDegree

variable {σ R : Type*} [Semiring R]

/-- A power series has order `0` if and only if its constant coefficient is nonzero. -/
theorem order_eq_zero_iff_constantCoeff_ne_zero {f : MvPowerSeries σ R} :
    f.order = 0 ↔ f.constantCoeff ≠ 0 := by
  simpa only [ne_eq, not_not] using (order_ne_zero_iff_constCoeff_eq_zero (f := f)).not

/-- When `coeff I f ≠ 0`, `f.order = I.degree` if and only if `I.degree ≤ J.degree` for every
multi-index `J` with `coeff J f ≠ 0`. -/
theorem order_eq_degree_iff_minimal {f : MvPowerSeries σ R} {I : σ →₀ ℕ} (hI : coeff I f ≠ 0) :
    f.order = I.degree ↔ ∀ J : σ →₀ ℕ, coeff J f ≠ 0 → I.degree ≤ J.degree := by
  constructor
  · intro h J hJ
    have hle : (I.degree : ℕ∞) ≤ J.degree := h ▸ order_le hJ
    exact Nat.cast_le.mp hle
  · intro h
    refine le_antisymm (order_le hI) (nat_le_order fun J hJ ↦ ?_)
    by_contra hJc
    exact Nat.not_lt_of_ge (h J hJc) hJ

/-- Every nonzero power series admits a multi-index `I` with `coeff I f ≠ 0`,
`I.degree = f.order.toNat`, and minimal total degree among all multi-indices with nonzero
coefficient. -/
theorem exists_coeff_ne_zero_and_degree_eq_toNat {f : MvPowerSeries σ R} (hf : f ≠ 0) :
    ∃ I : σ →₀ ℕ, coeff I f ≠ 0 ∧ I.degree = f.order.toNat ∧
      ∀ J : σ →₀ ℕ, coeff J f ≠ 0 → I.degree ≤ J.degree := by
  have hfin : f.order.toNat = f.order := ne_zero_iff_order_finite.mp hf
  obtain ⟨I, hI, hdeg⟩ := exists_coeff_ne_zero_and_order hfin
  have htoNat : I.degree = f.order.toNat := Nat.cast_injective (hdeg.trans hfin.symm)
  have hord : f.order = I.degree := hdeg.symm
  exact ⟨I, hI, htoNat, (order_eq_degree_iff_minimal hI).mp hord⟩

end MinDegree

/-! ### Blowup exponent map and coordinate blowup chart homomorphism -/

section BlowupExp

variable {σ : Type*}

private theorem degree_erase_add_apply (e : σ →₀ ℕ) (i : σ) :
    (e.erase i).degree + e i = e.degree := by
  rw [← Finsupp.degree_single i (e i), ← map_add, Finsupp.erase_add_single]

private theorem degree_erase_eq_sum [DecidableEq σ] (e : σ →₀ ℕ) (i : σ) :
    (e.erase i).degree = e.sum fun j n ↦ if j = i then 0 else n := by
  have h := congrArg (Finsupp.sum · fun j n ↦ if j = i then 0 else n)
    (Finsupp.erase_add_single i e)
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp)] at h
  rw [Finsupp.sum_single_index (by simp), ite_eq_left rfl, add_zero] at h
  rw [← h, Finsupp.degree_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := fun hjeq ↦ by simp [hjeq] at hj
  simp [hji]

/-- The additive monoid homomorphism on multi-indices induced by the `i`-th coordinate blowup
`X i ↦ X i`, `X j ↦ X i * X j` (`j ≠ i`), mapping `d` to `d + single i (d.erase i).degree`. -/
noncomputable def blowupExp (i : σ) : (σ →₀ ℕ) →+ (σ →₀ ℕ) where
  toFun d := d + Finsupp.single i (d.erase i).degree
  map_zero' := by simp
  map_add' d₁ d₂ := by
    have herase : (d₁ + d₂).erase i = d₁.erase i + d₂.erase i := by
      ext j
      classical
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [Finsupp.erase_ne hji]
    rw [herase, map_add, Finsupp.single_add]
    abel

/-- Explicit formula for `MvPowerSeries.blowupExp`. -/
theorem blowupExp_apply (i : σ) (d : σ →₀ ℕ) :
    blowupExp i d = d + Finsupp.single i (d.erase i).degree := rfl

@[simp]
theorem blowupExp_self (i : σ) (d : σ →₀ ℕ) : blowupExp i d i = d.degree := by
  rw [blowupExp_apply, Finsupp.add_apply, Finsupp.single_eq_same, add_comm,
    degree_erase_add_apply]

@[simp]
theorem blowupExp_of_ne {i j : σ} (h : j ≠ i) (d : σ →₀ ℕ) : blowupExp i d j = d j := by
  rw [blowupExp_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne h, add_zero]

@[simp]
theorem erase_blowupExp (i : σ) (d : σ →₀ ℕ) : (blowupExp i d).erase i = d.erase i := by
  ext j
  classical
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp [Finsupp.erase_ne hji, blowupExp_of_ne hji]

@[simp]
theorem blowupExp_single_self (i : σ) (n : ℕ) :
    blowupExp i (Finsupp.single i n) = Finsupp.single i n := by
  simp [blowupExp_apply]

@[simp]
theorem blowupExp_single_of_ne {i j : σ} (h : j ≠ i) (n : ℕ) :
    blowupExp i (Finsupp.single j n) = Finsupp.single j n + Finsupp.single i n := by
  simp [blowupExp_apply, Finsupp.erase_single_ne h.symm]

/-- The blowup exponent map `MvPowerSeries.blowupExp i` is injective. -/
theorem blowupExp_injective (i : σ) : Function.Injective (blowupExp i) := by
  intro d₁ d₂ h
  have he : d₁.erase i = d₂.erase i := by
    rw [← erase_blowupExp i d₁, h, erase_blowupExp]
  rw [blowupExp_apply, blowupExp_apply, he] at h
  exact add_right_cancel h

private theorem update_sub_blowupExp (i : σ) (d : σ →₀ ℕ) :
    let e := blowupExp i d
    e.update i (e i - (e.erase i).degree) = d := by
  intro e
  ext j
  classical
  rcases eq_or_ne j i with rfl | hji
  · rw [Finsupp.update_apply, ite_eq_left rfl, blowupExp_self, erase_blowupExp,
      ← degree_erase_add_apply d j, Nat.add_sub_cancel_left]
  · rw [Finsupp.update_apply, ite_eq_right hji, blowupExp_of_ne hji]

private theorem blowupExp_update_sub {i : σ} {e : σ →₀ ℕ} (h : (e.erase i).degree ≤ e i) :
    blowupExp i (e.update i (e i - (e.erase i).degree)) = e := by
  ext j
  classical
  rcases eq_or_ne j i with rfl | hji
  · rw [blowupExp_self, ← degree_erase_add_apply (e.update j _), Finsupp.erase_update_eq_erase,
      Finsupp.update_apply, ite_eq_left rfl, Nat.add_sub_of_le h]
  · rw [blowupExp_of_ne hji, Finsupp.update_apply, ite_eq_right hji]

/-- A multi-index `e` lies in the range of `MvPowerSeries.blowupExp i` if and only if
`(e.erase i).degree ≤ e i`. -/
theorem mem_range_blowupExp_iff (i : σ) (e : σ →₀ ℕ) :
    e ∈ Set.range (blowupExp i) ↔ (e.erase i).degree ≤ e i := by
  constructor
  · rintro ⟨d, rfl⟩
    rw [blowupExp_self, erase_blowupExp, ← degree_erase_add_apply d i]
    exact Nat.le_add_right _ _
  · intro h
    exact ⟨e.update i (e i - (e.erase i).degree), blowupExp_update_sub h⟩

end BlowupExp

section CoordBlowupHom

variable {σ R : Type*}

section Semiring

variable [Semiring R]

private theorem update_sub_eq_zero_iff {i : σ} {e : σ →₀ ℕ} (h : (e.erase i).degree ≤ e i) :
    e.update i (e i - (e.erase i).degree) = 0 ↔ e = 0 := by
  constructor
  · intro hz
    have := congrArg (blowupExp i) hz
    rwa [blowupExp_update_sub h, map_zero] at this
  · rintro rfl
    simp

/-- The coordinate blowup chart ring homomorphism `MvPowerSeries σ R →+* MvPowerSeries σ R`
along coordinate `i`, sending `X i ↦ X i` and `X j ↦ X i * X j` for `j ≠ i`. -/
noncomputable def coordBlowupHom (i : σ) : MvPowerSeries σ R →+* MvPowerSeries σ R where
  toFun f e :=
    if (e.erase i).degree ≤ e i then coeff (e.update i (e i - (e.erase i).degree)) f else 0
  map_zero' := by
    ext e
    change (if (e.erase i).degree ≤ e i then
      coeff (e.update i (e i - (e.erase i).degree)) (0 : MvPowerSeries σ R) else 0) = 0
    simp
  map_one' := by
    ext e
    classical
    change (if (e.erase i).degree ≤ e i then
      coeff (e.update i (e i - (e.erase i).degree)) (1 : MvPowerSeries σ R) else 0) =
      coeff e (1 : MvPowerSeries σ R)
    rw [coeff_one, coeff_one]
    split_ifs with h₁ <;> simp_all [update_sub_eq_zero_iff]
  map_add' f g := by
    ext e
    change (if (e.erase i).degree ≤ e i then
      coeff (e.update i (e i - (e.erase i).degree)) (f + g) else 0) =
      coeff e ((fun e ↦ if (e.erase i).degree ≤ e i then
        coeff (e.update i (e i - (e.erase i).degree)) f else 0 : MvPowerSeries σ R) +
        (fun e ↦ if (e.erase i).degree ≤ e i then
          coeff (e.update i (e i - (e.erase i).degree)) g else 0 : MvPowerSeries σ R))
    rw [map_add]
    change (if (e.erase i).degree ≤ e i then coeff _ (f + g) else 0) =
      (if (e.erase i).degree ≤ e i then coeff _ f else 0) +
        (if (e.erase i).degree ≤ e i then coeff _ g else 0)
    rw [map_add]
    split_ifs <;> simp
  map_mul' f g := by
    ext e
    classical
    let F : MvPowerSeries σ R → MvPowerSeries σ R := fun h e ↦
      if (e.erase i).degree ≤ e i then coeff (e.update i (e i - (e.erase i).degree)) h else 0
    change coeff e (F (f * g)) = coeff e (F f * F g)
    have hF (h : MvPowerSeries σ R) (x : σ →₀ ℕ) :
        coeff x (F h) = if (x.erase i).degree ≤ x i then
          coeff (x.update i (x i - (x.erase i).degree)) h else 0 := rfl
    rw [hF, coeff_mul]
    split_ifs with he
    · set d := e.update i (e i - (e.erase i).degree)
      have hed : blowupExp i d = e := blowupExp_update_sub he
      rw [coeff_mul]
      let S := (Finset.antidiagonal e).filter
        fun p ↦ (p.1.erase i).degree ≤ p.1 i ∧ (p.2.erase i).degree ≤ p.2 i
      have hsub : ∀ p ∈ Finset.antidiagonal e, p ∉ S →
          coeff p.1 (F f) * coeff p.2 (F g) = 0 := by
        intro p hp hpS
        simp only [S, Finset.mem_filter, hp, true_and, not_and] at hpS
        rw [hF, hF]
        by_cases hp1 : (p.1.erase i).degree ≤ p.1 i
        · simp [hp1, hpS hp1]
        · simp [hp1]
      rw [← Finset.sum_subset (Finset.filter_subset _ (Finset.antidiagonal e)) hsub]
      refine Finset.sum_nbij'
        (fun q ↦ (blowupExp i q.1, blowupExp i q.2))
        (fun p ↦ (p.1.update i (p.1 i - (p.1.erase i).degree),
          p.2.update i (p.2 i - (p.2.erase i).degree)))
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ hab
        rw [Finset.mem_antidiagonal] at hab
        simp only [Finset.mem_filter, Finset.mem_antidiagonal]
        refine ⟨?_, (mem_range_blowupExp_iff i _).mp ⟨a, rfl⟩,
          (mem_range_blowupExp_iff i _).mp ⟨b, rfl⟩⟩
        rw [← map_add, hab, hed]
      · rintro ⟨u, v⟩ huv
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at huv
        rw [Finset.mem_antidiagonal]
        apply blowupExp_injective i
        rw [map_add, blowupExp_update_sub huv.2.1, blowupExp_update_sub huv.2.2, huv.1, hed]
      · rintro ⟨a, b⟩ _
        ext1 <;> exact update_sub_blowupExp i _
      · rintro ⟨u, v⟩ huv
        simp only [Finset.mem_filter] at huv
        ext1
        · exact blowupExp_update_sub huv.2.1
        · exact blowupExp_update_sub huv.2.2
      · rintro ⟨a, b⟩ _
        have ha : ((blowupExp i a).erase i).degree ≤ blowupExp i a i :=
          (mem_range_blowupExp_iff i _).mp ⟨a, rfl⟩
        have hb : ((blowupExp i b).erase i).degree ≤ blowupExp i b i :=
          (mem_range_blowupExp_iff i _).mp ⟨b, rfl⟩
        rw [hF, hF, ite_eq_left ha, ite_eq_left hb, update_sub_blowupExp, update_sub_blowupExp]
    · symm
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [hF, hF]
      by_cases hp1 : (p.1.erase i).degree ≤ p.1 i
      · by_cases hp2 : (p.2.erase i).degree ≤ p.2 i
        · exfalso
          apply he
          obtain ⟨a, ha⟩ := (mem_range_blowupExp_iff i p.1).mpr hp1
          obtain ⟨b, hb⟩ := (mem_range_blowupExp_iff i p.2).mpr hp2
          refine (mem_range_blowupExp_iff i e).mp ⟨a + b, ?_⟩
          rw [map_add, ha, hb, hp]
        · simp [hp2]
      · simp [hp1]

/-- Closed-form coefficient formula for `MvPowerSeries.coordBlowupHom`. -/
@[simp]
theorem coeff_coordBlowupHom (i : σ) (e : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff e (coordBlowupHom i f) =
      if (e.erase i).degree ≤ e i then coeff (e.update i (e i - (e.erase i).degree)) f else 0 :=
  rfl

/-- Closed-form coefficient formula for `MvPowerSeries.coordBlowupHom` written directly with
`Finsupp.sum`. -/
theorem coeff_coordBlowupHom_eq_sum [DecidableEq σ] (i : σ) (e : σ →₀ ℕ)
    (f : MvPowerSeries σ R) :
    coeff e (coordBlowupHom i f) =
      if (e.sum fun j n ↦ if j = i then 0 else n) ≤ e i then
        coeff (e.update i (e i - e.sum fun j n ↦ if j = i then 0 else n)) f
      else 0 := by
  rw [coeff_coordBlowupHom, degree_erase_eq_sum]

/-- Evaluating `coordBlowupHom i f` at the blowup exponent `blowupExp i d` recovers `coeff d f`. -/
theorem coeff_coordBlowupHom_blowupExp (i : σ) (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff (blowupExp i d) (coordBlowupHom i f) = coeff d f := by
  have h : ((blowupExp i d).erase i).degree ≤ blowupExp i d i :=
    (mem_range_blowupExp_iff i _).mp ⟨d, rfl⟩
  rw [coeff_coordBlowupHom, ite_eq_left h, update_sub_blowupExp]

/-- Action of `MvPowerSeries.coordBlowupHom` on a monomial. -/
@[simp]
theorem coordBlowupHom_monomial (i : σ) (d : σ →₀ ℕ) (r : R) :
    coordBlowupHom i (monomial d r) = monomial (blowupExp i d) r := by
  classical
  ext e
  rw [coeff_coordBlowupHom, coeff_monomial]
  split_ifs with h₁ h₂
  · rw [coeff_monomial, ite_eq_left]
    rw [← h₂, blowupExp_update_sub h₁]
  · rw [coeff_monomial, ite_eq_right]
    intro heq
    apply h₂
    rw [heq, update_sub_blowupExp]
  · simp only [coeff_monomial]
    rw [ite_eq_right]
    intro heq
    apply h₁
    exact (mem_range_blowupExp_iff i e).mp ⟨d, heq.symm⟩

/-- `MvPowerSeries.coordBlowupHom` fixes constant power series. -/
@[simp]
theorem coordBlowupHom_C (i : σ) (r : R) :
    coordBlowupHom i (C r : MvPowerSeries σ R) = C r := by
  rw [← monomial_zero_eq_C_apply, coordBlowupHom_monomial, map_zero]

/-- `MvPowerSeries.coordBlowupHom i` fixes `X i`. -/
@[simp]
theorem coordBlowupHom_X_self (i : σ) :
    coordBlowupHom i (X i : MvPowerSeries σ R) = X i := by
  rw [X_def, coordBlowupHom_monomial, blowupExp_single_self]

/-- `MvPowerSeries.coordBlowupHom i` sends `X j` (`j ≠ i`) to `X i * X j`. -/
@[simp]
theorem coordBlowupHom_X_of_ne {i j : σ} (h : j ≠ i) :
    coordBlowupHom i (X j : MvPowerSeries σ R) = X i * X j := by
  simp only [X_def, coordBlowupHom_monomial, blowupExp_single_of_ne h, add_comm,
    monomial_mul_monomial, mul_one]

/-- Combined action of `MvPowerSeries.coordBlowupHom i` on any variable `X j`. -/
theorem coordBlowupHom_X (i j : σ) [Decidable (j = i)] :
    coordBlowupHom i (X j : MvPowerSeries σ R) = if j = i then X i else X i * X j := by
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp [hji]

/-- The coordinate blowup chart homomorphism `MvPowerSeries.coordBlowupHom i` is injective. -/
theorem injective_coordBlowupHom (i : σ) :
    Function.Injective (coordBlowupHom (R := R) i) := by
  intro f g hfg
  ext d
  have h := congrArg (coeff (blowupExp i d)) hfg
  rwa [coeff_coordBlowupHom_blowupExp, coeff_coordBlowupHom_blowupExp] at h

/-- Extensionality-style injectivity of `MvPowerSeries.coordBlowupHom i`. -/
@[simp]
theorem coordBlowupHom_inj (i : σ) {f g : MvPowerSeries σ R} :
    coordBlowupHom i f = coordBlowupHom i g ↔ f = g :=
  (injective_coordBlowupHom i).eq_iff

/-- `coordBlowupHom i f = 0` if and only if `f = 0`. -/
@[simp]
theorem coordBlowupHom_eq_zero_iff (i : σ) {f : MvPowerSeries σ R} :
    coordBlowupHom i f = 0 ↔ f = 0 :=
  map_eq_zero_iff (coordBlowupHom i) (injective_coordBlowupHom i)

end Semiring

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- The `R`-algebra endomorphism of `MvPowerSeries σ R` given by
`MvPowerSeries.coordBlowupHom i`. -/
noncomputable def coordBlowupAlgHom (i : σ) :
    MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R where
  toRingHom := coordBlowupHom i
  commutes' r := coordBlowupHom_C i r

@[simp]
theorem coe_coordBlowupAlgHom (i : σ) :
    (coordBlowupAlgHom (R := R) i : MvPowerSeries σ R →+* MvPowerSeries σ R) =
      coordBlowupHom i := rfl

end CommSemiring

section CommRing

variable {σ R : Type*} [CommRing R]

private theorem hasSubst_coordBlowup [DecidableEq σ] (i : σ) :
    HasSubst (fun j : σ ↦ if j = i then (X i : MvPowerSeries σ R) else X i * X j) := by
  refine ⟨fun j ↦ by split_ifs <;> simp, fun e ↦ ?_⟩
  refine ((Finset.finite_toSet ({i} : Finset σ)).union e.support.finite_toSet).subset
    fun j hj ↦ ?_
  simp only [Set.mem_ofPred_eq] at hj
  by_cases hji : j = i
  · exact Or.inl (by simp [hji])
  · right
    rw [ite_eq_right hji, X_def, X_def, monomial_mul_monomial, mul_one, coeff_monomial] at hj
    split_ifs at hj with he
    · subst he
      simp [hji]
    · exact (hj rfl).elim

/-- Over a commutative ring, `MvPowerSeries.coordBlowupHom i` coincides with formal substitution of
`X i ↦ X i` and `X j ↦ X i * X j` (`j ≠ i`). -/
theorem coordBlowupHom_eq_subst [DecidableEq σ] (i : σ) (f : MvPowerSeries σ R) :
    coordBlowupHom i f =
      f.subst (fun j ↦ if j = i then (X i : MvPowerSeries σ R) else X i * X j) := by
  let a : σ → MvPowerSeries σ R := fun j ↦ if j = i then X i else X i * X j
  have ha : HasSubst a := hasSubst_coordBlowup (R := R) i
  have hprod (d : σ →₀ ℕ) : (d.prod fun j k ↦ a j ^ k) = monomial (blowupExp i d) 1 := by
    have hmon : (d.prod fun j k ↦ a j ^ k) = coordBlowupHom i (monomial d 1) := by
      rw [Finsupp.prod]
      have hmap : ∀ j ∈ d.support, a j ^ d j = coordBlowupHom i (X j ^ d j) := by
        intro j _
        rw [map_pow, coordBlowupHom_X]
      rw [Finset.prod_congr rfl hmap, ← map_prod]
      congr 1
      simp only [X_pow_eq]
      rw [prod_monomial, Finset.prod_const_one]
      change monomial (d.sum Finsupp.single) 1 = monomial d 1
      rw [Finsupp.sum_single]
    rwa [coordBlowupHom_monomial] at hmon
  ext e
  rw [coeff_subst ha, coeff_coordBlowupHom]
  simp_rw [hprod, smul_eq_mul, coeff_monomial]
  split_ifs with he
  · set d₀ := e.update i (e i - (e.erase i).degree)
    have hd₀ : blowupExp i d₀ = e := blowupExp_update_sub he
    rw [finsum_eq_single _ d₀]
    · simp [hd₀]
    · intro d hd
      have hne : e ≠ blowupExp i d := fun h ↦ hd (blowupExp_injective i (hd₀.trans h)).symm
      simp [hne]
  · refine (finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_).symm
    have hne : e ≠ blowupExp i d := fun h ↦ he ((mem_range_blowupExp_iff i e).mp ⟨d, h.symm⟩)
    simp [hne]

end CommRing

end CoordBlowupHom

/-! ### Proper transforms and the order-drop theorem -/

section ProperTransform

variable {σ R : Type*}

section Semiring

variable [Semiring R]

/-- The proper transform of `f : MvPowerSeries σ R` along the `i`-th coordinate blowup with
multiplicity shift `d : ℕ`, obtained by dividing `coordBlowupHom i f` by `(X i) ^ d`. -/
noncomputable def properTransform (i : σ) (d : ℕ) (f : MvPowerSeries σ R) :
    MvPowerSeries σ R :=
  fun e ↦ coeff (e + Finsupp.single i d) (coordBlowupHom i f)

/-- Definitional formula for `MvPowerSeries.properTransform`. -/
theorem properTransform_def (i : σ) (d : ℕ) (f : MvPowerSeries σ R) :
    properTransform i d f = fun e ↦ coeff (e + Finsupp.single i d) (coordBlowupHom i f) := rfl

private theorem coeff_properTransform_eq (i : σ) (d : ℕ) (e : σ →₀ ℕ)
    (f : MvPowerSeries σ R) :
    coeff e (properTransform i d f) = coeff (e + Finsupp.single i d) (coordBlowupHom i f) := rfl

/-- Closed-form coefficient formula for `MvPowerSeries.properTransform`. -/
@[simp]
theorem coeff_properTransform (i : σ) (d : ℕ) (e : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff e (properTransform i d f) =
      if (e.erase i).degree ≤ e i + d then
        coeff (e.update i (e i + d - (e.erase i).degree)) f
      else 0 := by
  classical
  rw [coeff_properTransform_eq, coeff_coordBlowupHom]
  have herase : (e + Finsupp.single i d).erase i = e.erase i := by
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [Finsupp.erase_ne hji]
  have hval : (e + Finsupp.single i d) i = e i + d := by simp
  have hupd : (e + Finsupp.single i d).update i (e i + d - (e.erase i).degree) =
      e.update i (e i + d - (e.erase i).degree) := by
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [Finsupp.update_apply, hji]
  rw [herase, hval, hupd]

@[simp]
theorem properTransform_zero (i : σ) (d : ℕ) :
    properTransform i d (0 : MvPowerSeries σ R) = 0 := by
  ext e; simp

@[simp]
theorem properTransform_add (i : σ) (d : ℕ) (f g : MvPowerSeries σ R) :
    properTransform i d (f + g) = properTransform i d f + properTransform i d g := by
  ext e
  simp only [coeff_properTransform_eq, map_add]

@[simp]
theorem properTransform_smul (i : σ) (d : ℕ) (r : R) (f : MvPowerSeries σ R) :
    properTransform i d (r • f) = r • properTransform i d f := by
  ext e
  simp only [coeff_properTransform_eq, smul_eq_C_mul, map_mul, coordBlowupHom_C, coeff_C_mul]

@[simp]
theorem properTransform_zero_deg (i : σ) (f : MvPowerSeries σ R) :
    properTransform i 0 f = coordBlowupHom i f := by
  ext e
  simp only [coeff_properTransform_eq, Finsupp.single_zero, add_zero]

/-- Action of `properTransform i d.degree` on a monomial `monomial d r` shifts `d` to
`d.erase i`. -/
@[simp]
theorem properTransform_monomial_degree (i : σ) (d : σ →₀ ℕ) (r : R) :
    properTransform i d.degree (monomial d r) = monomial (d.erase i) r := by
  classical
  ext e
  rw [coeff_properTransform, coeff_monomial]
  split_ifs with h₁ h₂
  · rw [coeff_monomial, ite_eq_left]
    have hd : (d.erase i).degree + d i = d.degree := degree_erase_add_apply d i
    have her : e.erase i = d.erase i := by
      rw [← h₂, Finsupp.erase_update_eq_erase]
    have hei : e i + d.degree - (e.erase i).degree = d i := by
      simpa using congrFun (congrArg DFunLike.coe h₂) i
    have hez : e i = 0 := by
      rw [her] at hei
      omega
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp [hez]
    · have hj := congrFun (congrArg DFunLike.coe her) j
      simpa [Finsupp.erase_ne hji] using hj
  · rw [coeff_monomial, ite_eq_right]
    intro heq
    apply h₂
    ext j
    rcases eq_or_ne j i with rfl | hji
    · have hej : e j = 0 := by rw [heq, Finsupp.erase_same]
      have her : e.erase j = d.erase j := by rw [heq, Finsupp.erase_idem]
      have hd : (d.erase j).degree + d j = d.degree := degree_erase_add_apply d j
      rw [Finsupp.update_apply, ite_eq_left rfl, hej, her, zero_add]
      omega
    · have hej : e j = d j := by
        rw [heq, Finsupp.erase_ne hji]
      rw [Finsupp.update_apply, ite_eq_right hji, hej]
  · simp only [coeff_monomial]
    rw [ite_eq_right]
    intro heq
    apply h₁
    have hle : (d.erase i).degree ≤ d.degree := by
      rw [← degree_erase_add_apply d i]
      exact Nat.le_add_right _ _
    rw [heq, Finsupp.erase_idem]
    exact hle.trans (Nat.le_add_left _ _)

/-- Whenever `d ≤ f.order`, multiplying `properTransform i d f` by `(X i) ^ d` recovers
`coordBlowupHom i f`. -/
theorem X_pow_mul_properTransform_eq_coordBlowupHom {i : σ} {d : ℕ} {f : MvPowerSeries σ R}
    (hd : (d : ℕ∞) ≤ f.order) :
    (X i : MvPowerSeries σ R) ^ d * properTransform i d f = coordBlowupHom i f := by
  ext m
  rw [X_pow_eq, coeff_monomial_mul]
  split_ifs with hm
  · have hadd : m - Finsupp.single i d + Finsupp.single i d = m := by
      ext j
      classical
      rcases eq_or_ne j i with rfl | hji
      · simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
          Finsupp.single_eq_same]
        exact Nat.sub_add_cancel (by simpa using hm j)
      · simp [Finsupp.single_eq_of_ne hji]
    rw [coeff_properTransform_eq, one_mul, hadd]
  · symm
    rw [coeff_coordBlowupHom]
    split_ifs with hdeg
    · refine (le_order_iff.mp hd) _ ?_
      have hmi : m i < d := by
        by_contra hle
        apply hm
        intro j
        classical
        rcases eq_or_ne j i with rfl | hji
        · simpa using not_lt.mp hle
        · simp [Finsupp.single_eq_of_ne hji]
      have hudeg : (m.update i (m i - (m.erase i).degree)).degree = m i := by
        rw [← degree_erase_add_apply (m.update i _), Finsupp.erase_update_eq_erase]
        classical
        rw [Finsupp.update_apply, ite_eq_left rfl, Nat.add_sub_of_le hdeg]
      rw [hudeg]
      exact Nat.cast_lt.mpr hmi
    · rfl

/-- Proper transform is multiplicative for compatible order shifts. -/
theorem properTransform_mul {i : σ} {d₁ d₂ : ℕ} {f g : MvPowerSeries σ R}
    (hf : (d₁ : ℕ∞) ≤ f.order) (hg : (d₂ : ℕ∞) ≤ g.order) :
    properTransform i (d₁ + d₂) (f * g) = properTransform i d₁ f * properTransform i d₂ g := by
  have hfg : ((d₁ + d₂ : ℕ) : ℕ∞) ≤ (f * g).order := by
    push_cast
    exact (add_le_add hf hg).trans le_order_mul
  have hmul :
      (X i : MvPowerSeries σ R) ^ (d₁ + d₂) * properTransform i (d₁ + d₂) (f * g) =
        (X i : MvPowerSeries σ R) ^ (d₁ + d₂) *
          (properTransform i d₁ f * properTransform i d₂ g) := by
    rw [X_pow_mul_properTransform_eq_coordBlowupHom hfg, map_mul,
      ← X_pow_mul_properTransform_eq_coordBlowupHom hf,
      ← X_pow_mul_properTransform_eq_coordBlowupHom hg, pow_add]
    calc
      (X i ^ d₁ * properTransform i d₁ f) * (X i ^ d₂ * properTransform i d₂ g)
          = X i ^ d₁ * (properTransform i d₁ f * X i ^ d₂) * properTransform i d₂ g := by
            simp only [mul_assoc]
      _ = X i ^ d₁ * (X i ^ d₂ * properTransform i d₁ f) * properTransform i d₂ g := by
            rw [← X_pow_mul]
      _ = X i ^ d₁ * X i ^ d₂ * (properTransform i d₁ f * properTransform i d₂ g) := by
            simp only [mul_assoc]
  ext e
  have hcoeff := congrArg (coeff (e + Finsupp.single i (d₁ + d₂))) hmul
  simpa only [X_pow_eq, coeff_monomial_mul, show Finsupp.single i (d₁ + d₂) ≤
    e + Finsupp.single i (d₁ + d₂) from le_add_self, ite_true, add_tsub_cancel_right,
    one_mul] using hcoeff

/-- If `f ≠ 0` and `(d : ℕ∞) ≤ f.order`, then `properTransform i d f ≠ 0`. -/
theorem properTransform_ne_zero {i : σ} {d : ℕ} {f : MvPowerSeries σ R}
    (hf : f ≠ 0) (hd : (d : ℕ∞) ≤ f.order) : properTransform i d f ≠ 0 := by
  intro hzero
  have h := X_pow_mul_properTransform_eq_coordBlowupHom (i := i) hd
  rw [hzero, mul_zero, eq_comm, coordBlowupHom_eq_zero_iff] at h
  exact hf h

/-- Shifting by `I.degree` turns the `I`-th coefficient of `f` into the `(I.update i 0)`-th
coefficient of `properTransform i I.degree f`. -/
theorem coeff_update_zero_properTransform (i : σ) (I : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff (I.update i 0) (properTransform i I.degree f) = coeff I f := by
  rw [coeff_properTransform]
  classical
  have hI : (I.erase i).degree + I i = I.degree := degree_erase_add_apply I i
  have hcond : ((I.update i 0).erase i).degree ≤ (I.update i 0) i + I.degree := by
    rw [Finsupp.erase_update_eq_erase, Finsupp.update_apply, ite_eq_left rfl, zero_add, ← hI]
    exact Nat.le_add_right _ _
  rw [ite_eq_left hcond]
  congr 2
  rw [Finsupp.erase_update_eq_erase, Finsupp.update_idem, Finsupp.update_apply, ite_eq_left rfl,
    zero_add, ← hI, Nat.add_sub_cancel_left]
  exact Finsupp.update_self I i

/-- If `coeff I f ≠ 0`, then `(properTransform i I.degree f).order ≤ I.degree - I i`. -/
theorem properTransform_order_le_sub {i : σ} {I : σ →₀ ℕ} {f : MvPowerSeries σ R}
    (hI : coeff I f ≠ 0) :
    (properTransform i I.degree f).order ≤ ((I.degree - I i : ℕ) : ℕ∞) := by
  have hc : coeff (I.update i 0) (properTransform i I.degree f) ≠ 0 := by
    rwa [coeff_update_zero_properTransform]
  have hdeg : (I.update i 0).degree = I.degree - I i := by
    rw [← Finsupp.erase_eq_update_zero, ← degree_erase_add_apply I i, Nat.add_sub_cancel_right]
  simpa [hdeg] using order_le hc

/-- **Order-Drop Theorem for proper transforms.** If `I` realizes the minimal total degree of `f`
(`coeff I f ≠ 0` and `(I.degree : ℕ∞) ≤ f.order`) and `0 < I i`, then the proper transform
`properTransform i I.degree f` has strictly smaller order than `f`. -/
theorem properTransform_order_lt {i : σ} {I : σ →₀ ℕ} {f : MvPowerSeries σ R}
    (hI : coeff I f ≠ 0) (hmin : (I.degree : ℕ∞) ≤ f.order) (hi : 0 < I i) :
    (properTransform i I.degree f).order < f.order := by
  have hle : (properTransform i I.degree f).order ≤ ((I.degree - I i : ℕ) : ℕ∞) :=
    properTransform_order_le_sub hI
  have hile : I i ≤ I.degree := Finsupp.le_degree i I
  have hlt : ((I.degree - I i : ℕ) : ℕ∞) < (I.degree : ℕ∞) :=
    Nat.cast_lt.mpr (Nat.sub_lt (lt_of_lt_of_le hi hile) hi)
  exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt hmin)

/-- Whenever `coeff I f ≠ 0`, `X i` does not divide `properTransform i I.degree f`. -/
theorem not_X_dvd_properTransform {i : σ} {I : σ →₀ ℕ} {f : MvPowerSeries σ R}
    (hI : coeff I f ≠ 0) :
    ¬ ((X i : MvPowerSeries σ R) ∣ properTransform i I.degree f) := by
  rw [X_dvd_iff]
  push Not
  refine ⟨I.update i 0, ?_, ?_⟩
  · classical
    simp [Finsupp.update_apply]
  · rwa [coeff_update_zero_properTransform]

end Semiring

section Ring

variable [Ring R]

@[simp]
theorem properTransform_neg (i : σ) (d : ℕ) (f : MvPowerSeries σ R) :
    properTransform i d (-f) = -properTransform i d f := by
  ext e
  simp only [coeff_properTransform_eq, map_neg]

@[simp]
theorem properTransform_sub (i : σ) (d : ℕ) (f g : MvPowerSeries σ R) :
    properTransform i d (f - g) = properTransform i d f - properTransform i d g := by
  ext e
  simp only [coeff_properTransform_eq, map_sub]

end Ring

end ProperTransform

/-! ### Iterated coordinate blowups and termination -/

section IteratedBlowup

variable {σ R : Type*}

section Semiring

variable [Semiring R]

/-- Composite coordinate blowup ring homomorphism along a list of coordinate directions `is`. -/
noncomputable def iteratedCoordBlowupHom :
    List σ → (MvPowerSeries σ R →+* MvPowerSeries σ R)
  | [] => RingHom.id _
  | i :: is => (iteratedCoordBlowupHom is).comp (coordBlowupHom i)

@[simp]
theorem iteratedCoordBlowupHom_nil :
    iteratedCoordBlowupHom (σ := σ) (R := R) [] = RingHom.id _ := rfl

@[simp]
theorem iteratedCoordBlowupHom_cons (i : σ) (is : List σ) :
    iteratedCoordBlowupHom (σ := σ) (R := R) (i :: is) =
      (iteratedCoordBlowupHom is).comp (coordBlowupHom i) := rfl

@[simp]
theorem iteratedCoordBlowupHom_append (is₁ is₂ : List σ) :
    iteratedCoordBlowupHom (σ := σ) (R := R) (is₁ ++ is₂) =
      (iteratedCoordBlowupHom is₂).comp (iteratedCoordBlowupHom is₁) := by
  induction is₁ with
  | nil => simp
  | cons i is₁ ih =>
    simp [List.cons_append, ih, RingHom.comp_assoc]

/-- The iterated coordinate blowup chart homomorphism is injective. -/
theorem injective_iteratedCoordBlowupHom (is : List σ) :
    Function.Injective (iteratedCoordBlowupHom (σ := σ) (R := R) is) := by
  induction is with
  | nil => exact Function.injective_id
  | cons i is ih => exact ih.comp (injective_coordBlowupHom i)

/-- Iterated proper transform along a list of coordinate directions, shifting at each step by the
current total order `f.order.toNat`. -/
noncomputable def iteratedProperTransform :
    List σ → MvPowerSeries σ R → MvPowerSeries σ R
  | [], f => f
  | i :: is, f => iteratedProperTransform is (properTransform i f.order.toNat f)

@[simp]
theorem iteratedProperTransform_nil (f : MvPowerSeries σ R) :
    iteratedProperTransform [] f = f := rfl

@[simp]
theorem iteratedProperTransform_cons (i : σ) (is : List σ) (f : MvPowerSeries σ R) :
    iteratedProperTransform (i :: is) f =
      iteratedProperTransform is (properTransform i f.order.toNat f) := rfl

@[simp]
theorem iteratedProperTransform_zero (is : List σ) :
    iteratedProperTransform is (0 : MvPowerSeries σ R) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [ih]

theorem iteratedProperTransform_append (is₁ is₂ : List σ) (f : MvPowerSeries σ R) :
    iteratedProperTransform (is₁ ++ is₂) f =
      iteratedProperTransform is₂ (iteratedProperTransform is₁ f) := by
  induction is₁ generalizing f with
  | nil => rfl
  | cons i is₁ ih => simp [ih]

/-- Iterated proper transforms of a nonzero series remain nonzero. -/
theorem iteratedProperTransform_ne_zero {f : MvPowerSeries σ R} (hf : f ≠ 0) (is : List σ) :
    iteratedProperTransform is f ≠ 0 := by
  induction is generalizing f with
  | nil => exact hf
  | cons i is ih =>
    have hle : (f.order.toNat : ℕ∞) ≤ f.order := (ne_zero_iff_order_finite.mp hf).le
    exact ih (properTransform_ne_zero hf hle)

private theorem iteratedCoordBlowupHom_monomial (is : List σ) (d : σ →₀ ℕ) (r : R) :
    ∃ e : σ →₀ ℕ, iteratedCoordBlowupHom is (monomial d r) = monomial e r := by
  induction is generalizing d with
  | nil => exact ⟨d, rfl⟩
  | cons i is ih =>
    obtain ⟨e, he⟩ := ih (blowupExp i d)
    exact ⟨e, by simpa using he⟩

/-- Multiplying `iteratedProperTransform is f` by a suitable monomial equals
`iteratedCoordBlowupHom is f`. -/
theorem exists_monomial_mul_iteratedProperTransform_eq (is : List σ) (f : MvPowerSeries σ R) :
    ∃ e : σ →₀ ℕ,
      monomial e 1 * iteratedProperTransform is f = iteratedCoordBlowupHom is f := by
  induction is generalizing f with
  | nil =>
    exact ⟨0, by simp [monomial_zero_one]⟩
  | cons i is ih =>
    by_cases hf : f = 0
    · subst hf
      exact ⟨0, by simp⟩
    · have hle : (f.order.toNat : ℕ∞) ≤ f.order := (ne_zero_iff_order_finite.mp hf).le
      have hstep := X_pow_mul_properTransform_eq_coordBlowupHom (i := i) hle
      obtain ⟨e₁, he₁⟩ := ih (properTransform i f.order.toNat f)
      obtain ⟨e₀, he₀⟩ :=
        iteratedCoordBlowupHom_monomial is (Finsupp.single i f.order.toNat) (1 : R)
      refine ⟨e₀ + e₁, ?_⟩
      calc
        monomial (e₀ + e₁) (1 : R) *
            iteratedProperTransform is (properTransform i f.order.toNat f)
            = monomial e₀ (1 : R) * (monomial e₁ (1 : R) *
                iteratedProperTransform is (properTransform i f.order.toNat f)) := by
              rw [← mul_assoc, monomial_mul_monomial, one_mul]
        _ = iteratedCoordBlowupHom is (monomial (Finsupp.single i f.order.toNat) 1) *
              iteratedCoordBlowupHom is (properTransform i f.order.toNat f) := by
              rw [he₀, he₁]
        _ = iteratedCoordBlowupHom is ((X i : MvPowerSeries σ R) ^ f.order.toNat *
              properTransform i f.order.toNat f) := by
              rw [← map_mul, X_pow_eq]
        _ = iteratedCoordBlowupHom (i :: is) f := by
              rw [hstep]; rfl

/-- **Iterated Coordinate Blowup Termination Theorem.** For every nonzero `f : MvPowerSeries σ R`,
there exists a finite sequence of coordinate blowups reaching a nonzero series `g` with
`constantCoeff g ≠ 0` (equivalently `g.order = 0`). -/
theorem exists_properTransform_constantCoeff_ne_zero {f : MvPowerSeries σ R} (hf : f ≠ 0) :
    ∃ is : List σ,
      iteratedProperTransform is f ≠ 0 ∧ constantCoeff (iteratedProperTransform is f) ≠ 0 := by
  suffices h : ∀ n : ℕ, ∀ f : MvPowerSeries σ R, f ≠ 0 → f.order.toNat = n →
      ∃ is : List σ,
        iteratedProperTransform is f ≠ 0 ∧ constantCoeff (iteratedProperTransform is f) ≠ 0 from
    h f.order.toNat f hf rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hf hn
    by_cases hc : constantCoeff f ≠ 0
    · exact ⟨[], hf, hc⟩
    · have hne0 : f.order ≠ 0 := order_ne_zero_iff_constCoeff_eq_zero.mpr (not_not.mp hc)
      have hfin : f.order.toNat = f.order := ne_zero_iff_order_finite.mp hf
      have hn_pos : 0 < n := by
        rw [← hn]
        by_contra h0
        have hz : f.order.toNat = 0 := Nat.eq_zero_of_not_pos h0
        apply hne0
        rw [← hfin, hz, Nat.cast_zero]
      obtain ⟨I, hI, hIdeg, _⟩ := exists_coeff_ne_zero_and_degree_eq_toNat hf
      have hIpos : 0 < I.degree := by omega
      have hIsupp : I.support.Nonempty := by
        rw [Finsupp.support_nonempty_iff]
        intro hI0
        simp [hI0] at hIpos
      obtain ⟨i, hi_mem⟩ := hIsupp
      have hi : 0 < I i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_mem)
      let g := properTransform i f.order.toNat f
      have hg_ne : g ≠ 0 := properTransform_ne_zero hf hfin.le
      have hlt_ord : g.order < f.order := by
        simpa only [g, ← hIdeg] using
          properTransform_order_lt hI (by rw [hIdeg]; exact hfin.le) hi
      have hg_fin : g.order.toNat = g.order := ne_zero_iff_order_finite.mp hg_ne
      have hg_lt : g.order.toNat < n := by
        rw [← hn]
        exact Nat.cast_lt.mp (by rw [hg_fin, hfin]; exact hlt_ord)
      obtain ⟨is, his_ne, his_c⟩ := ih g.order.toNat hg_lt g hg_ne rfl
      exact ⟨i :: is, his_ne, his_c⟩

end Semiring

section Field

variable {σ k : Type*} [Field k]

/-- Over a field, every nonzero multivariate power series reaches a unit after finitely many
coordinate blowups. -/
theorem exists_properTransform_isUnit {f : MvPowerSeries σ k} (hf : f ≠ 0) :
    ∃ is : List σ, IsUnit (iteratedProperTransform is f) := by
  obtain ⟨is, _, hc⟩ := exists_properTransform_constantCoeff_ne_zero hf
  exact ⟨is, isUnit_iff_constantCoeff.mpr (Ne.isUnit hc)⟩

end Field

end IteratedBlowup

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Positive two-step blowup witness on `f = X 0 * X 1` over `ℤ`: blowing up along `0` at total
order `2` yields `X 1`. -/
theorem properTransform_X_mul_X_int :
    properTransform (0 : Fin 2) 2 ((X 0 * X 1 : MvPowerSeries (Fin 2) ℤ)) = X 1 := by
  have hmul : (X 0 * X 1 : MvPowerSeries (Fin 2) ℤ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X_def, X_def, monomial_mul_monomial, mul_one]
  have hdeg : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).degree = 2 := by
    simp [map_add]
  have herase : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).erase 0 =
      Finsupp.single 1 1 := by
    ext j
    fin_cases j <;> simp
  have hpt := properTransform_monomial_degree (0 : Fin 2)
    (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℤ)
  rw [hdeg] at hpt
  rw [hmul, hpt, herase, X_def]

/-- On `f = X 0 * X 1` over `ℤ`, the proper transform along `0` drops the order from `2` to `1`. -/
theorem properTransform_X_mul_X_order_lt_int :
    (properTransform (0 : Fin 2) 2 (X 0 * X 1 : MvPowerSeries (Fin 2) ℤ)).order <
      (X 0 * X 1 : MvPowerSeries (Fin 2) ℤ).order := by
  have hmul : (X 0 * X 1 : MvPowerSeries (Fin 2) ℤ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X_def, X_def, monomial_mul_monomial, mul_one]
  rw [properTransform_X_mul_X_int, hmul, X_def, order_monomial_of_ne_zero one_ne_zero,
    order_monomial_of_ne_zero one_ne_zero]
  simp [map_add]

/-- Iterating coordinate blowups `[0, 1]` on `X 0 * X 1` over `ℤ` reaches `1` (constant coefficient
`1 ≠ 0`, order `0`). -/
theorem iteratedProperTransform_X_mul_X_int :
    iteratedProperTransform [0, 1] (X 0 * X 1 : MvPowerSeries (Fin 2) ℤ) = 1 := by
  have hord2 : (X 0 * X 1 : MvPowerSeries (Fin 2) ℤ).order = (2 : ℕ∞) := by
    rw [X_def, X_def, monomial_mul_monomial, mul_one, order_monomial_of_ne_zero one_ne_zero]
    simp [map_add]
  have hord1 : (X 1 : MvPowerSeries (Fin 2) ℤ).order = (1 : ℕ∞) := by
    rw [X_def, order_monomial_of_ne_zero one_ne_zero]
    simp
  simp only [iteratedProperTransform_cons, iteratedProperTransform_nil, hord2, ENat.toNat_ofNat,
    properTransform_X_mul_X_int, hord1]
  have h1 : properTransform (1 : Fin 2) (Finsupp.single (1 : Fin 2) 1).degree
      (monomial (Finsupp.single 1 1) (1 : ℤ)) =
      monomial ((Finsupp.single (1 : Fin 2) 1).erase 1) 1 :=
    properTransform_monomial_degree 1 (Finsupp.single 1 1) 1
  simpa [X_def, monomial_zero_one] using h1

/-- **Sharpness of `0 < I i`**: blowing up `f = X 1` over `ℤ` along direction `0` (where the unique
minimal-degree multi-index `single 1 1` has `0`-exponent `0`) leaves `X 1` unchanged and preserves
order `1`. -/
theorem properTransform_X_one_along_zero_int :
    properTransform (0 : Fin 2) 1 (X 1 : MvPowerSeries (Fin 2) ℤ) = X 1 ∧
      (properTransform (0 : Fin 2) 1 (X 1 : MvPowerSeries (Fin 2) ℤ)).order =
        (X 1 : MvPowerSeries (Fin 2) ℤ).order := by
  have hdeg : (Finsupp.single (1 : Fin 2) 1).degree = 1 := by simp
  have hpt : properTransform (0 : Fin 2) 1 (X 1 : MvPowerSeries (Fin 2) ℤ) = X 1 := by
    have h := properTransform_monomial_degree (0 : Fin 2) (Finsupp.single (1 : Fin 2) 1) (1 : ℤ)
    rw [hdeg] at h
    rw [X_def, h, Finsupp.erase_single_ne (by decide : (0 : Fin 2) ≠ 1)]
  exact ⟨hpt, by rw [hpt]⟩

/-- **Sharpness of `f ≠ 0`**: every iterated proper transform of `0` remains `0` and has zero
constant coefficient. -/
theorem iteratedProperTransform_zero_int (is : List (Fin 2)) :
    iteratedProperTransform is (0 : MvPowerSeries (Fin 2) ℤ) = 0 ∧
      constantCoeff (iteratedProperTransform is (0 : MvPowerSeries (Fin 2) ℤ)) = 0 := by
  simp

end Witnesses

end MvPowerSeries
