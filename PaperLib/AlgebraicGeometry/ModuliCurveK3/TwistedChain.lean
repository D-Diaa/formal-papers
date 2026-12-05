module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CompleteBaseChange
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Regular

/-!
# Power-Series Substitution and Node Pullback for Twisted Chains

For a positive integer `e ≥ 1` and a power-series unit `u₀ : (PowerSeries K)ˣ`, this file builds
the substitution maps and node-subring pullback along `π ↦ u₀(T) * T ^ e`.

## Main definitions

* `AlgebraicGeometry.substUnitPow`: ring homomorphism `PowerSeries R →+* PowerSeries R` sending
  `X ↦ u₀(X) * X ^ e` and fixing `R`, for any `K`-algebra `R`.
* `AlgebraicGeometry.laurentSubst`: ring homomorphism `LaurentSeries R →+* LaurentSeries R`
  extending `substUnitPow` to Laurent series over any `K`-algebra field `R`.
* `AlgebraicGeometry.nodePullback`: ring homomorphism `nodeSubring K 1 →+* nodeSubring K e`
  pulling back `A_0` node series along `π ↦ u₀(T) * T ^ e` to `A_{e-1}` node series.

## Main results

* `AlgebraicGeometry.injective_substUnitPow`, `AlgebraicGeometry.order_substUnitPow`: injectivity
  and order scaling by `e` for `substUnitPow` over a `K`-algebra field `R`.
* `AlgebraicGeometry.laurentMap_laurentSubst`: compatibility of `laurentSubst` with `laurentMap`.
* `AlgebraicGeometry.twistedNodeToLeft_nodePullback`,
  `AlgebraicGeometry.twistedNodeToRight_nodePullback`: `nodePullback` intertwines `nodeToLeft 1`
  and `nodeToRight 1` with `twistedNodeToLeft e u₀` and `twistedNodeToRight e u₀` via
  `substUnitPow`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry IntermediateField

namespace AlgebraicGeometry

universe u

section SubstitutionAndPullback

variable {K : Type u} [Field K]

/-- For `q = u₀ * X ^ e` (`1 ≤ e`), `coeff n (q ^ k) = 0` whenever `n < k * e`. -/
private theorem coeff_unit_mul_X_pow_eq_zero {e : ℕ} (u₀ : (PowerSeries K)ˣ)
    {n k : ℕ} (h : n < k * e) :
    PowerSeries.coeff n ((u₀.1 * PowerSeries.X ^ e) ^ k) = 0 := by
  rw [mul_pow, ← pow_mul, mul_comm e k, PowerSeries.coeff_mul_X_pow']
  simp [show ¬ (k * e ≤ n) by omega]

/-- Explicit coefficient formula for `(u₀ * X ^ e) ^ k`: shifted by `k * e`. -/
private theorem coeff_unit_mul_X_pow {e : ℕ} (u₀ : (PowerSeries K)ˣ) (n k : ℕ) :
    PowerSeries.coeff n ((u₀.1 * PowerSeries.X ^ e) ^ k) =
      if k * e ≤ n then PowerSeries.coeff (n - k * e) (u₀.1 ^ k) else 0 := by
  rw [mul_pow, ← pow_mul, mul_comm e k, PowerSeries.coeff_mul_X_pow']

/-- Substitution ring homomorphism `R⟦π⟧ →+* R⟦T⟧` sending `π ↦ u₀(T) * T ^ e` and fixing `R`,
for any `K`-algebra `R` and unit `u₀ : K⟦T⟧ˣ` with `1 ≤ e`. -/
noncomputable def substUnitPow {R : Type*} [CommRing R] [Algebra K R]
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) : PowerSeries R →+* PowerSeries R where
  toFun f := PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1),
      algebraMap K R (PowerSeries.coeff n ((u₀.1 * PowerSeries.X ^ e) ^ k)) * PowerSeries.coeff k f
  map_zero' := by
    ext n; simp
  map_one' := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        algebraMap K R (PowerSeries.coeff n ((u₀.1 * PowerSeries.X ^ e) ^ k)) *
            (if k = 0 then (1 : R) else 0) =
          if k = 0 then (if n = 0 then (1 : R) else 0) else 0 := by
      intro k _
      by_cases hk : k = 0
      · subst hk; simp [PowerSeries.coeff_one]
      · simp [hk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
  map_add' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add, mul_add, Finset.sum_add_distrib]
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    set q : PowerSeries K := u₀.1 * PowerSeries.X ^ e
    have hq0 : ∀ m k : ℕ, m < k → PowerSeries.coeff m (q ^ k) = 0 := fun m k hmk ↦
      coeff_unit_mul_X_pow_eq_zero u₀ (lt_of_lt_of_le hmk (Nat.le_mul_of_pos_right k (by omega)))
    have hLHS :
        ∑ k ∈ Finset.range (n + 1),
          algebraMap K R (PowerSeries.coeff n (q ^ k)) *
            ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
              PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g =
        ∑ nn ∈ Finset.HasAntidiagonal.antidiagonal n,
          ∑ a ∈ Finset.range (n + 1),
            ∑ b ∈ Finset.range (n + 1),
              (algebraMap K R (PowerSeries.coeff nn.1 (q ^ a)) * PowerSeries.coeff a f) *
                (algebraMap K R (PowerSeries.coeff nn.2 (q ^ b)) * PowerSeries.coeff b g) := by
      have h1 :
          ∑ k ∈ Finset.range (n + 1),
            algebraMap K R (PowerSeries.coeff n (q ^ k)) *
              ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
                PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g =
          ∑ k ∈ Finset.range (n + 1),
            ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
              ∑ nn ∈ Finset.HasAntidiagonal.antidiagonal n,
                (algebraMap K R (PowerSeries.coeff nn.1 (q ^ ab.1)) *
                    PowerSeries.coeff ab.1 f) *
                  (algebraMap K R (PowerSeries.coeff nn.2 (q ^ ab.2)) *
                    PowerSeries.coeff ab.2 g) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        rw [← hab, pow_add, PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun nn _ ↦ ?_
        rw [map_mul]
        ring
      rw [h1]
      trans ∑ nn ∈ Finset.HasAntidiagonal.antidiagonal n,
          ∑ k ∈ Finset.range (n + 1),
            ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
              (algebraMap K R (PowerSeries.coeff nn.1 (q ^ ab.1)) * PowerSeries.coeff ab.1 f) *
                (algebraMap K R (PowerSeries.coeff nn.2 (q ^ ab.2)) * PowerSeries.coeff ab.2 g)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      refine Finset.sum_congr rfl fun ⟨n₁, n₂⟩ hnn ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hnn
      symm
      rw [← Finset.sum_product']
      let P := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun ab ↦ ab.1 + ab.2 ≤ n
      have hfilt :
          ∑ ab ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
            (algebraMap K R (PowerSeries.coeff n₁ (q ^ ab.1)) * PowerSeries.coeff ab.1 f) *
              (algebraMap K R (PowerSeries.coeff n₂ (q ^ ab.2)) * PowerSeries.coeff ab.2 g) =
          ∑ ab ∈ P,
            (algebraMap K R (PowerSeries.coeff n₁ (q ^ ab.1)) * PowerSeries.coeff ab.1 f) *
              (algebraMap K R (PowerSeries.coeff n₂ (q ^ ab.2)) * PowerSeries.coeff ab.2 g) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨a, b⟩ _ hnot ↦ ?_
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hnot
        by_cases h1a : n₁ < a
        · rw [hq0 n₁ a h1a, map_zero, zero_mul, zero_mul]
        · have h2b : n₂ < b := by
            by_contra hle; exact hnot ⟨⟨by omega, by omega⟩, by omega⟩
          rw [hq0 n₂ b h2b, map_zero, zero_mul, mul_zero]
      rw [hfilt, Finset.sum_sigma']
      refine Finset.sum_bij'
        (fun ab _ ↦ ⟨ab.1 + ab.2, ab⟩)
        (fun s _ ↦ s.2)
        ?_ ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hab
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by omega, trivial⟩
      · intro ⟨k, ⟨a, b⟩⟩ hs
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
          at hs
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
      · intro ⟨k, ⟨a, b⟩⟩ hs
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hs
        cases hs.2; rfl
      · intro _ _; rfl
    rw [hLHS]
    refine Finset.sum_congr rfl fun ⟨n₁, n₂⟩ hnn ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hnn
    rw [Finset.sum_mul]
    have hstep1 :
        ∑ a ∈ Finset.range (n + 1),
          ∑ b ∈ Finset.range (n + 1),
            (algebraMap K R (PowerSeries.coeff n₁ (q ^ a)) * PowerSeries.coeff a f) *
              (algebraMap K R (PowerSeries.coeff n₂ (q ^ b)) * PowerSeries.coeff b g) =
        ∑ a ∈ Finset.range (n₁ + 1),
          ∑ b ∈ Finset.range (n + 1),
            (algebraMap K R (PowerSeries.coeff n₁ (q ^ a)) * PowerSeries.coeff a f) *
              (algebraMap K R (PowerSeries.coeff n₂ (q ^ b)) * PowerSeries.coeff b g) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun a _ hnot ↦ ?_
      rw [Finset.mem_range] at hnot
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [hq0 n₁ a (by omega), map_zero, zero_mul, zero_mul]
    rw [hstep1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun b _ hnot ↦ ?_
    rw [Finset.mem_range] at hnot
    rw [hq0 n₂ b (by omega), map_zero, zero_mul, mul_zero]

/-- Coefficient formula for `substUnitPow`. -/
@[simp]
theorem coeff_substUnitPow {R : Type*} [CommRing R] [Algebra K R]
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (substUnitPow he u₀ f) =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap K R (PowerSeries.coeff n ((u₀.1 * PowerSeries.X ^ e) ^ k)) *
          PowerSeries.coeff k f := by
  simp [substUnitPow]

/-- `substUnitPow` fixes constant power series. -/
@[simp]
theorem substUnitPow_C {R : Type*} [CommRing R] [Algebra K R]
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (r : R) :
    substUnitPow he u₀ (PowerSeries.C r) = PowerSeries.C r := by
  ext n
  rw [coeff_substUnitPow, PowerSeries.coeff_C]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      algebraMap K R (PowerSeries.coeff n ((u₀.1 * PowerSeries.X ^ e) ^ k)) *
          PowerSeries.coeff k (PowerSeries.C r) =
        if k = 0 then (if n = 0 then r else 0) else 0 := by
    intro k _
    by_cases hk : k = 0
    · subst hk; simp [PowerSeries.coeff_one]
    · simp [PowerSeries.coeff_C, hk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

/-- `substUnitPow` sends `X` to `u₀(X) * X ^ e`. -/
@[simp]
theorem substUnitPow_X {R : Type*} [CommRing R] [Algebra K R]
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) :
    substUnitPow he u₀ (PowerSeries.X : PowerSeries R) =
      PowerSeries.map (algebraMap K R) (u₀.1 * PowerSeries.X ^ e) := by
  ext n
  rw [coeff_substUnitPow, PowerSeries.coeff_map]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      algebraMap K R (PowerSeries.coeff n ((u₀.1 * PowerSeries.X ^ e) ^ k)) *
          PowerSeries.coeff k (PowerSeries.X : PowerSeries R) =
        if k = 1 then algebraMap K R (PowerSeries.coeff n (u₀.1 * PowerSeries.X ^ e)) else 0 := by
    intro k _
    by_cases hk : k = 1
    · subst hk; simp
    · simp [PowerSeries.coeff_X, hk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hn : n = 0
  · subst hn
    have h0 : PowerSeries.coeff 0 (u₀.1 * PowerSeries.X ^ e) = 0 := by
      have := coeff_unit_mul_X_pow_eq_zero (e := e) u₀ (n := 0) (k := 1) (by omega)
      simpa using this
    simp [h0]
  · simp [show 1 < n + 1 by omega]

/-- `substUnitPow` preserves the constant coefficient. -/
@[simp]
theorem constantCoeff_substUnitPow {R : Type*} [CommRing R] [Algebra K R]
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (f : PowerSeries R) :
    PowerSeries.constantCoeff (substUnitPow he u₀ f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_substUnitPow]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

/-- `substUnitPow` commutes with `PowerSeries.map` of any `K`-algebra homomorphism. -/
theorem map_substUnitPow {R S : Type*} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (f : PowerSeries R) :
    PowerSeries.map φ.toRingHom (substUnitPow he u₀ f) =
      substUnitPow he u₀ (PowerSeries.map φ.toRingHom f) := by
  ext n
  simp only [PowerSeries.coeff_map, coeff_substUnitPow, map_sum, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, AlgHom.commutes]

/-- For a field `R` over `K` and nonzero `f : R⟦π⟧`, `substUnitPow he u₀ f` has leading
coefficient at `e * f.order.toNat` equal to `(u₀(0) ^ f.order.toNat) • lead(f) ≠ 0`, hence
has order `e * f.order` and is nonzero. -/
theorem coeff_mul_order_substUnitPow {R : Type*} [Field R] [Algebra K R]
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {f : PowerSeries R} (hf : f ≠ 0) :
    PowerSeries.coeff (f.order.toNat * e) (substUnitPow he u₀ f) =
      algebraMap K R (PowerSeries.constantCoeff u₀.1 ^ f.order.toNat) *
        PowerSeries.coeff f.order.toNat f := by
  set N := f.order.toNat
  have hN : f.order = (N : ℕ∞) :=
    (ENat.natCast_toNat_eq_self.mpr (PowerSeries.order_eq_top.not.mpr hf)).symm
  rw [coeff_substUnitPow]
  have hterm : ∀ k ∈ Finset.range (N * e + 1),
      algebraMap K R (PowerSeries.coeff (N * e) ((u₀.1 * PowerSeries.X ^ e) ^ k)) *
          PowerSeries.coeff k f =
        if k = N then
          algebraMap K R (PowerSeries.constantCoeff u₀.1 ^ N) * PowerSeries.coeff N f
        else 0 := by
    intro k _
    by_cases hk : k = N
    · subst hk
      rw [coeff_unit_mul_X_pow]
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    · simp only [hk, ↓reduceIte]
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · have hlt' : (k : ℕ∞) < f.order := by rw [hN]; exact_mod_cast hlt
        rw [PowerSeries.coeff_of_lt_order k hlt', mul_zero]
      · have hlt_e : N * e < k * e := Nat.mul_lt_mul_of_pos_right hgt (by omega)
        rw [coeff_unit_mul_X_pow_eq_zero u₀ hlt_e, map_zero, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hle : N ≤ N * e := Nat.le_mul_of_pos_right N (by omega)
  simp [show N < N * e + 1 by omega]

/-- Over a `K`-algebra field `R`, `substUnitPow` is injective. -/
theorem injective_substUnitPow {R : Type*} [Field R] [Algebra K R]
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) :
    Function.Injective (substUnitPow (R := R) he u₀) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  have hlead := coeff_mul_order_substUnitPow he u₀ hne
  rw [hf, map_zero] at hlead
  have hu0 : PowerSeries.constantCoeff u₀.1 ≠ 0 :=
    (PowerSeries.isUnit_iff_constantCoeff.mp u₀.isUnit).ne_zero
  have hf_lead : PowerSeries.coeff f.order.toNat f ≠ 0 := PowerSeries.coeff_order hne
  have hmul_ne : algebraMap K R (PowerSeries.constantCoeff u₀.1 ^ f.order.toNat) *
      PowerSeries.coeff f.order.toNat f ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr (pow_ne_zero _ hu0)) hf_lead
  exact hmul_ne hlead.symm

/-- Order of `substUnitPow he u₀ f` for nonzero `f : R⟦π⟧` over a `K`-algebra field `R`. -/
theorem order_substUnitPow {R : Type*} [Field R] [Algebra K R]
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {f : PowerSeries R} (hf : f ≠ 0) :
    (substUnitPow he u₀ f).order = ((f.order.toNat * e : ℕ) : ℕ∞) := by
  set N := f.order.toNat
  have hN : f.order = (N : ℕ∞) :=
    (ENat.natCast_toNat_eq_self.mpr (PowerSeries.order_eq_top.not.mpr hf)).symm
  apply le_antisymm
  · refine PowerSeries.order_le _ ?_
    rw [coeff_mul_order_substUnitPow he u₀ hf]
    have hu0 : PowerSeries.constantCoeff u₀.1 ≠ 0 :=
      (PowerSeries.isUnit_iff_constantCoeff.mp u₀.isUnit).ne_zero
    exact mul_ne_zero ((map_ne_zero _).mpr (pow_ne_zero _ hu0)) (PowerSeries.coeff_order hf)
  · refine PowerSeries.le_order _ (N * e) fun m hm ↦ ?_
    have hm' : m < N * e := Nat.cast_lt.mp hm
    rw [coeff_substUnitPow]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k < N
    · have hlt : (k : ℕ∞) < f.order := by rw [hN]; exact_mod_cast hk
      rw [PowerSeries.coeff_of_lt_order k hlt, mul_zero]
    · have hlt_e : m < k * e := lt_of_lt_of_le hm' (Nat.mul_le_mul_right e (by omega))
      rw [coeff_unit_mul_X_pow_eq_zero u₀ hlt_e, map_zero, zero_mul]

/-- Laurent-series substitution `R⸨π⸩ →+* R⸨T⸩` extending `substUnitPow he u₀` via localization
at `PowerSeries R`. -/
noncomputable def laurentSubst {R : Type*} [Field R] [Algebra K R]
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) : LaurentSeries R →+* LaurentSeries R :=
  IsFractionRing.lift (A := PowerSeries R) (K := LaurentSeries R)
    (g := (HahnSeries.ofPowerSeries ℤ R).comp (substUnitPow he u₀))
    ((IsFractionRing.injective (PowerSeries R) (LaurentSeries R)).comp
      (injective_substUnitPow he u₀))

/-- `laurentSubst` extends `substUnitPow` on power series. -/
@[simp]
theorem laurentSubst_ofPowerSeries {R : Type*} [Field R] [Algebra K R]
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (f : PowerSeries R) :
    laurentSubst he u₀ (HahnSeries.ofPowerSeries ℤ R f) =
      HahnSeries.ofPowerSeries ℤ R (substUnitPow he u₀ f) :=
  IsFractionRing.lift_algebraMap _ f

/-- `laurentSubst` fixes constant Laurent series. -/
theorem laurentSubst_C {R : Type*} [Field R] [Algebra K R]
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (r : R) :
    laurentSubst he u₀ (HahnSeries.C r) = HahnSeries.C r := by
  have h := laurentSubst_ofPowerSeries he u₀ (PowerSeries.C r)
  simpa [HahnSeries.ofPowerSeries_C, substUnitPow_C] using h

/-- `laurentSubst` sends the uniformizer `π = single 1 1` to `u₀(T) * T ^ e`. -/
@[simp]
theorem laurentSubst_single_one {R : Type*} [Field R] [Algebra K R]
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) :
    laurentSubst he u₀ (HahnSeries.single 1 (1 : R)) =
      HahnSeries.ofPowerSeries ℤ R
        (PowerSeries.map (algebraMap K R) (u₀.1 * PowerSeries.X ^ e)) := by
  rw [← HahnSeries.ofPowerSeries_X, laurentSubst_ofPowerSeries, substUnitPow_X]

/-- `laurentSubst` commutes with `laurentMap` of any `K`-algebra homomorphism between fields. -/
theorem laurentMap_laurentSubst {R S : Type*} [Field R] [Field S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (x : LaurentSeries R) :
    laurentMap φ.toRingHom (laurentSubst he u₀ x) =
      laurentSubst he u₀ (laurentMap φ.toRingHom x) := by
  obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries R)) x
  have hb0 : (b : PowerSeries R) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hb_ne : laurentSubst he u₀ (laurentMap φ.toRingHom
      (HahnSeries.ofPowerSeries ℤ R (b : PowerSeries R))) ≠ 0 := by
    rw [laurentMap_ofPowerSeries, laurentSubst_ofPowerSeries]
    intro h0
    have h1 := IsFractionRing.injective (PowerSeries S) (LaurentSeries S)
      (h0.trans (map_zero _).symm)
    have h2 := injective_substUnitPow he u₀ (h1.trans (map_zero _).symm)
    exact hb0 (by
      ext n
      have := congrArg (PowerSeries.coeff n) h2
      rw [PowerSeries.coeff_map, map_zero] at this
      exact φ.toRingHom.injective (this.trans (map_zero _).symm))
  apply mul_right_cancel₀ hb_ne
  have hcomm_ps : ∀ f : PowerSeries R,
      laurentMap φ.toRingHom (laurentSubst he u₀ (HahnSeries.ofPowerSeries ℤ R f)) =
        laurentSubst he u₀ (laurentMap φ.toRingHom (HahnSeries.ofPowerSeries ℤ R f)) := fun f ↦ by
    rw [laurentSubst_ofPowerSeries, laurentMap_ofPowerSeries, laurentMap_ofPowerSeries,
      laurentSubst_ofPowerSeries, map_substUnitPow]
  have hLHS :
      laurentMap φ.toRingHom (laurentSubst he u₀ x) *
        laurentSubst he u₀ (laurentMap φ.toRingHom (HahnSeries.ofPowerSeries ℤ R b)) =
      laurentMap φ.toRingHom (laurentSubst he u₀ (x * HahnSeries.ofPowerSeries ℤ R b)) := by
    rw [← hcomm_ps b, ← map_mul, ← map_mul]
  have hRHS :
      laurentSubst he u₀ (laurentMap φ.toRingHom x) *
        laurentSubst he u₀ (laurentMap φ.toRingHom (HahnSeries.ofPowerSeries ℤ R b)) =
      laurentSubst he u₀ (laurentMap φ.toRingHom (x * HahnSeries.ofPowerSeries ℤ R b)) := by
    rw [← map_mul, ← map_mul]
  rw [hLHS, hRHS]
  change laurentMap φ.toRingHom (laurentSubst he u₀ (x * algebraMap (PowerSeries R) _ b)) =
    laurentSubst he u₀ (laurentMap φ.toRingHom (x * algebraMap (PowerSeries R) _ b))
  rw [hx]
  exact hcomm_ps a

/-- Raw bivariate series formula for pulling back an `A_0` node series (`u v = π`) along
`π ↦ u₀(T) * T ^ e` to an `A_{e-1}` node series (`X_e^e Y_e^e = T^e`). -/
noncomputable def nodePullbackRaw (e : ℕ) (u₀ : (PowerSeries K)ˣ)
    (h : PowerSeries (PowerSeries K)) : PowerSeries (PowerSeries K) :=
  PowerSeries.mk fun b ↦ PowerSeries.mk fun a ↦
    if (e : ℤ) ∣ (a : ℤ) - (b : ℤ) then
      ∑ j ∈ Finset.range (b / e + 1),
        if 0 ≤ (a : ℤ) - (b : ℤ) + (e : ℤ) * (j : ℤ) then
          PowerSeries.coeff (b - e * j) (u₀.1 ^ j) *
            PowerSeries.coeff (((a : ℤ) - (b : ℤ) + (e : ℤ) * (j : ℤ)) / (e : ℤ)).toNat
              (PowerSeries.coeff j h)
        else 0
    else 0

/-- Multiplication by `algebraMap K (LaurentSeries K) c` acts coefficientwise. -/
private theorem coeff_algebraMap_mul_laurentSeries (c : K) (s : LaurentSeries K) (m : ℤ) :
    (algebraMap K (LaurentSeries K) c * s).coeff m = c * s.coeff m := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

/-- Membership of `nodePullbackRaw` in `nodeSubring K e`. -/
theorem nodePullbackRaw_mem (e : ℕ) (u₀ : (PowerSeries K)ˣ)
    (h : PowerSeries (PowerSeries K)) :
    nodePullbackRaw e u₀ h ∈ nodeSubring K e := by
  intro a b hne
  simp only [nodePullbackRaw, PowerSeries.coeff_mk] at hne
  by_contra hndvd
  exact hne (by simp [hndvd])

/-- Left-branch compatibility of `nodePullbackRaw`: `nodeToLeft e ∘ nodePullbackRaw =
substUnitPow ∘ nodeToLeft 1`. -/
private theorem nodeToLeft_nodePullbackRaw {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (h : nodeSubring K 1) :
    twistedNodeToLeft K he u₀ ⟨nodePullbackRaw e u₀ h.1, nodePullbackRaw_mem e u₀ h.1⟩ =
      substUnitPow he u₀ (nodeToLeft K le_rfl h) := by
  ext n m
  rw [twistedNodeToLeft_def, coeff_coeff_nodeToLeft, coeff_substUnitPow, HahnSeries.coeff_sum]
  have hRHS :
      ∑ k ∈ Finset.range (n + 1),
        (algebraMap K (LaurentSeries K) (PowerSeries.coeff n ((u₀.1 * PowerSeries.X ^ e) ^ k)) *
          PowerSeries.coeff k (nodeToLeft K le_rfl h)).coeff m =
      ∑ k ∈ Finset.range (n / e + 1),
        if 0 ≤ m + (k : ℤ) then
          PowerSeries.coeff (n - e * k) (u₀.1 ^ k) *
            PowerSeries.coeff (m + (k : ℤ)).toNat (PowerSeries.coeff k h.1)
        else 0 := by
    have hsub : Finset.range (n / e + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (by have := Nat.div_le_self n e; omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hke : k * e ≤ n := by
        have hmul := Nat.mul_le_mul_right e (Nat.lt_succ_iff.mp hk)
        exact le_trans hmul (Nat.div_mul_le_self n e)
      rw [coeff_algebraMap_mul_laurentSeries, coeff_unit_mul_X_pow]
      simp only [hke, ↓reduceIte]
      simp only [coeff_coeff_nodeToLeft, Nat.cast_one, one_mul, mul_comm k e]
      split_ifs <;> simp
    · intro k _ hnot
      rw [Finset.mem_range] at hnot
      have hlt : n < k * e := by
        have h1 : n / e + 1 ≤ k := by omega
        have h2 := Nat.mul_le_mul_right e h1
        have h3 := Nat.lt_div_mul_add (a := n) (b := e) (by omega)
        nlinarith
      rw [coeff_algebraMap_mul_laurentSeries, coeff_unit_mul_X_pow_eq_zero u₀ hlt, zero_mul]
  rw [hRHS]
  by_cases hnn : 0 ≤ (e : ℤ) * m + (n : ℤ)
  · simp only [hnn, ↓reduceIte, nodePullbackRaw, PowerSeries.coeff_mk]
    have hdiff : (((((e : ℤ) * m + (n : ℤ)).toNat : ℕ) : ℤ) - (n : ℤ)) = (e : ℤ) * m := by
      omega
    simp only [hdiff, dvd_mul_right, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (e : ℤ) * m + (e : ℤ) * (j : ℤ) = (e : ℤ) * (m + (j : ℤ)) := by ring
    have hepos : (0 : ℤ) < (e : ℤ) := by omega
    rw [heq, Int.mul_ediv_cancel_left _ (by omega)]
    by_cases hmj : 0 ≤ m + (j : ℤ)
    · have hmj' : 0 ≤ (e : ℤ) * (m + (j : ℤ)) := by nlinarith
      simp [hmj, hmj']
    · have hmj' : ¬ (0 ≤ (e : ℤ) * (m + (j : ℤ))) := by nlinarith
      simp [hmj, hmj']
  · simp only [hnn, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hke : k * e ≤ n := le_trans (Nat.mul_le_mul_right e (Nat.lt_succ_iff.mp hk))
      (Nat.div_mul_le_self n e)
    have hneg : ¬ (0 ≤ m + (k : ℤ)) := by nlinarith
    simp [hneg]

/-- Right-branch compatibility of `nodePullbackRaw`: `twistedNodeToRight e u₀ ∘ nodePullbackRaw =
substUnitPow ∘ nodeToRight 1`. -/
private theorem twistedNodeToRight_nodePullbackRaw {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (h : nodeSubring K 1) :
    twistedNodeToRight K he u₀ ⟨nodePullbackRaw e u₀ h.1, nodePullbackRaw_mem e u₀ h.1⟩ =
      substUnitPow he u₀ (nodeToRight K le_rfl h) := by
  ext n m
  change (PowerSeries.coeff n (twistSeries u₀ (nodeToRight K he
      ⟨nodePullbackRaw e u₀ h.1, nodePullbackRaw_mem e u₀ h.1⟩))).coeff m = _
  rw [coeff_coeff_twistSeries, coeff_substUnitPow, HahnSeries.coeff_sum]
  have hR_inner : ∀ r : ℕ,
      (PowerSeries.coeff r (nodeToRight K he
          ⟨nodePullbackRaw e u₀ h.1, nodePullbackRaw_mem e u₀ h.1⟩)).coeff m =
        ∑ i ∈ Finset.range (r / e + 1),
          if 0 ≤ (i : ℤ) + m then
            PowerSeries.coeff (r - e * i)
                (((u₀ ^ ((i : ℤ) + m) : (PowerSeries K)ˣ) : PowerSeries K)) *
              PowerSeries.coeff i (PowerSeries.coeff ((i : ℤ) + m).toNat h.1)
          else 0 := by
    intro r
    rw [coeff_coeff_nodeToRight]
    by_cases hnn : 0 ≤ (e : ℤ) * m + (r : ℤ)
    · simp only [hnn, ↓reduceIte]
      set b : ℕ := ((e : ℤ) * m + (r : ℤ)).toNat
      have hb : (b : ℤ) = (e : ℤ) * m + (r : ℤ) := Int.toNat_of_nonneg hnn
      have hdiff : (r : ℤ) - (b : ℤ) = -(e : ℤ) * m := by linarith
      have hdvd : (e : ℤ) ∣ -(e : ℤ) * m := ⟨-m, by ring⟩
      change PowerSeries.coeff r (PowerSeries.coeff b (nodePullbackRaw e u₀ h.1)) = _
      simp only [nodePullbackRaw, PowerSeries.coeff_mk, hdiff, hdvd, ↓reduceIte]
      let S₁ : Finset ℕ := (Finset.range (b / e + 1)).filter fun j : ℕ ↦
        0 ≤ -(e : ℤ) * m + (e : ℤ) * (j : ℤ)
      let S₂ : Finset ℕ := (Finset.range (r / e + 1)).filter fun i : ℕ ↦
        0 ≤ (i : ℤ) + m
      have h1 :
          ∑ j ∈ Finset.range (b / e + 1),
            (if 0 ≤ -(e : ℤ) * m + (e : ℤ) * (j : ℤ) then
              PowerSeries.coeff (b - e * j) (u₀.1 ^ j) *
                PowerSeries.coeff ((-(e : ℤ) * m + (e : ℤ) * (j : ℤ)) / (e : ℤ)).toNat
                  (PowerSeries.coeff j h.1)
            else 0) =
          ∑ j ∈ S₁,
            PowerSeries.coeff (b - e * j) (u₀.1 ^ j) *
              PowerSeries.coeff ((-(e : ℤ) * m + (e : ℤ) * (j : ℤ)) / (e : ℤ)).toNat
                (PowerSeries.coeff j h.1) := by
        rw [Finset.sum_filter]
      have h2 :
          ∑ i ∈ Finset.range (r / e + 1),
            (if 0 ≤ (i : ℤ) + m then
              PowerSeries.coeff (r - e * i)
                  (((u₀ ^ ((i : ℤ) + m) : (PowerSeries K)ˣ) : PowerSeries K)) *
                PowerSeries.coeff i (PowerSeries.coeff ((i : ℤ) + m).toNat h.1)
            else 0) =
          ∑ i ∈ S₂,
            PowerSeries.coeff (r - e * i)
                (((u₀ ^ ((i : ℤ) + m) : (PowerSeries K)ˣ) : PowerSeries K)) *
              PowerSeries.coeff i (PowerSeries.coeff ((i : ℤ) + m).toNat h.1) := by
        rw [Finset.sum_filter]
      rw [h1, h2]
      refine Finset.sum_bij'
        (fun j _ ↦ ((j : ℤ) - m).toNat)
        (fun i _ ↦ ((i : ℤ) + m).toNat)
        ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [S₁, Finset.mem_filter, Finset.mem_range] at hj
        simp only [S₂, Finset.mem_filter, Finset.mem_range]
        have hmj : m ≤ (j : ℤ) := by nlinarith
        have hje : e * j ≤ b := by
          have := Nat.mul_le_mul_left e (Nat.lt_succ_iff.mp hj.1)
          exact le_trans this (by rw [mul_comm]; exact Nat.div_mul_le_self b e)
        have hjm_eq : ((((j : ℤ) - m).toNat : ℕ) : ℤ) = (j : ℤ) - m := by omega
        have hie : e * ((j : ℤ) - m).toNat ≤ r := by
          have : (e : ℤ) * (((j : ℤ) - m).toNat : ℤ) ≤ (r : ℤ) := by nlinarith
          exact_mod_cast this
        exact ⟨Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)), by omega⟩
      · intro i hi
        simp only [S₂, Finset.mem_filter, Finset.mem_range] at hi
        simp only [S₁, Finset.mem_filter, Finset.mem_range]
        have hie : e * i ≤ r := by
          have := Nat.mul_le_mul_left e (Nat.lt_succ_iff.mp hi.1)
          exact le_trans this (by rw [mul_comm]; exact Nat.div_mul_le_self r e)
        have him_eq : ((((i : ℤ) + m).toNat : ℕ) : ℤ) = (i : ℤ) + m := by omega
        have hje : e * ((i : ℤ) + m).toNat ≤ b := by
          have : (e : ℤ) * (((i : ℤ) + m).toNat : ℤ) ≤ (b : ℤ) := by nlinarith
          exact_mod_cast this
        exact ⟨Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)),
          by nlinarith⟩
      · intro j hj
        simp only [S₁, Finset.mem_filter, Finset.mem_range] at hj
        have hmj : m ≤ (j : ℤ) := by nlinarith
        omega
      · intro i hi
        simp only [S₂, Finset.mem_filter, Finset.mem_range] at hi
        omega
      · intro j hj
        simp only [S₁, Finset.mem_filter, Finset.mem_range] at hj
        have hmj : m ≤ (j : ℤ) := by nlinarith
        have hjm_eq : ((((j : ℤ) - m).toNat : ℕ) : ℤ) = (j : ℤ) - m := by omega
        have hje : e * j ≤ b := by
          have := Nat.mul_le_mul_left e (Nat.lt_succ_iff.mp hj.1)
          exact le_trans this (by rw [mul_comm]; exact Nat.div_mul_le_self b e)
        have hdiv : (-(e : ℤ) * m + (e : ℤ) * (j : ℤ)) / (e : ℤ) = (j : ℤ) - m := by
          have : -(e : ℤ) * m + (e : ℤ) * (j : ℤ) = (e : ℤ) * ((j : ℤ) - m) := by ring
          rw [this, Int.mul_ediv_cancel_left _ (by omega)]
        have hsub_eq : b - e * j = r - e * ((j : ℤ) - m).toNat := by
          have : ((b - e * j : ℕ) : ℤ) = ((r - e * ((j : ℤ) - m).toNat : ℕ) : ℤ) := by
            have hie : e * ((j : ℤ) - m).toNat ≤ r := by
              have : (e : ℤ) * (((j : ℤ) - m).toNat : ℤ) ≤ (r : ℤ) := by nlinarith
              exact_mod_cast this
            rw [Int.ofNat_sub hje, Int.ofNat_sub hie]
            push_cast
            nlinarith
          exact_mod_cast this
        have hpow_eq : ((u₀ ^ (((((j : ℤ) - m).toNat : ℕ) : ℤ) + m) : (PowerSeries K)ˣ) :
            PowerSeries K) = u₀.1 ^ j := by
          have hexp : (((((j : ℤ) - m).toNat : ℕ) : ℤ) + m) = (j : ℤ) := by omega
          rw [hexp, zpow_natCast, Units.val_pow_eq_pow_val]
        have htoNat : (((((j : ℤ) - m).toNat : ℕ) : ℤ) + m).toNat = j := by omega
        rw [hdiv, hsub_eq, hpow_eq, htoNat]
    · simp only [hnn, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hie : e * i ≤ r := le_trans (Nat.mul_le_mul_left e (Nat.lt_succ_iff.mp hi))
        (by rw [mul_comm]; exact Nat.div_mul_le_self r e)
      have hneg : ¬ (0 ≤ (i : ℤ) + m) := by nlinarith
      simp [hneg]
  have hLHS :
      ∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff jj.1 ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
          (PowerSeries.coeff jj.2 (nodeToRight K he
            ⟨nodePullbackRaw e u₀ h.1, nodePullbackRaw_mem e u₀ h.1⟩)).coeff m =
      ∑ i ∈ Finset.range (n / e + 1),
        if 0 ≤ (i : ℤ) + m then
          PowerSeries.coeff (n - e * i) (u₀.1 ^ i) *
            PowerSeries.coeff i (PowerSeries.coeff ((i : ℤ) + m).toNat h.1)
        else 0 := by
    have hstep1 :
        ∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff jj.1 ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
            (PowerSeries.coeff jj.2 (nodeToRight K he
              ⟨nodePullbackRaw e u₀ h.1, nodePullbackRaw_mem e u₀ h.1⟩)).coeff m =
        ∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
          ∑ i ∈ Finset.range (n / e + 1),
            if e * i ≤ jj.2 ∧ 0 ≤ (i : ℤ) + m then
              PowerSeries.coeff jj.1 ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
                (PowerSeries.coeff (jj.2 - e * i)
                  (((u₀ ^ ((i : ℤ) + m) : (PowerSeries K)ˣ) : PowerSeries K)) *
                  PowerSeries.coeff i (PowerSeries.coeff ((i : ℤ) + m).toNat h.1))
            else 0 := by
      refine Finset.sum_congr rfl fun ⟨k, r⟩ hkr ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkr
      rw [hR_inner r, Finset.mul_sum]
      have hsub : Finset.range (r / e + 1) ⊆ Finset.range (n / e + 1) :=
        Finset.range_mono (Nat.succ_le_succ (Nat.div_le_div_right (by omega)))
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hie : e * i ≤ r := le_trans (Nat.mul_le_mul_left e (Nat.lt_succ_iff.mp hi))
          (by rw [mul_comm]; exact Nat.div_mul_le_self r e)
        by_cases him : 0 ≤ (i : ℤ) + m
        · simp [hie, him]
        · simp [him]
      · intro i _ hnot
        rw [Finset.mem_range] at hnot
        have hgt : ¬ (e * i ≤ r) := by
          intro hle
          have := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith : i * e ≤ r)
          omega
        simp [hgt]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hie_n : e * i ≤ n := le_trans (Nat.mul_le_mul_left e (Nat.lt_succ_iff.mp hi))
      (by rw [mul_comm]; exact Nat.div_mul_le_self n e)
    by_cases him : 0 ≤ (i : ℤ) + m
    · simp only [him, and_true, ↓reduceIte]
      have hconv :
          ∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
            (if e * i ≤ jj.2 then
              PowerSeries.coeff jj.1 ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
                (PowerSeries.coeff (jj.2 - e * i)
                  (((u₀ ^ ((i : ℤ) + m) : (PowerSeries K)ˣ) : PowerSeries K)) *
                  PowerSeries.coeff i (PowerSeries.coeff ((i : ℤ) + m).toNat h.1))
            else 0) =
          (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (n - e * i),
            PowerSeries.coeff ab.1 ((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K) *
              PowerSeries.coeff ab.2
                (((u₀ ^ ((i : ℤ) + m) : (PowerSeries K)ˣ) : PowerSeries K))) *
            PowerSeries.coeff i (PowerSeries.coeff ((i : ℤ) + m).toNat h.1) := by
        rw [Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_bij'
          (fun jj _ ↦ (jj.1, jj.2 - e * i))
          (fun ab _ ↦ (ab.1, ab.2 + e * i))
          ?_ ?_ ?_ ?_ ?_
        · intro ⟨k, r⟩ hkr
          simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hkr ⊢
          omega
        · intro ⟨a, b⟩ hab
          simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hab ⊢
          omega
        · intro ⟨k, r⟩ hkr
          simp only [Finset.mem_filter] at hkr
          ext; · dsimp
          · dsimp; omega
        · intro ⟨a, b⟩ _
          ext; · dsimp
          · dsimp; omega
        · intro ⟨k, r⟩ _; ring
      rw [hconv, ← PowerSeries.coeff_mul, ← Units.val_mul, inv_zpow, ← zpow_neg, ← zpow_add,
        show -m + ((i : ℤ) + m) = (i : ℤ) by ring, zpow_natCast, Units.val_pow_eq_pow_val]
    · simp [him]
  rw [hLHS]
  have hsub : Finset.range (n / e + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by have := Nat.div_le_self n e; omega)
  symm
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hie : i * e ≤ n := le_trans (Nat.mul_le_mul_right e (Nat.lt_succ_iff.mp hi))
      (Nat.div_mul_le_self n e)
    rw [coeff_algebraMap_mul_laurentSeries, coeff_unit_mul_X_pow]
    simp only [hie, ↓reduceIte]
    simp only [coeff_coeff_nodeToRight, Nat.cast_one, one_mul, mul_comm i e,
      add_comm m (i : ℤ)]
    split_ifs <;> simp
  · intro i _ hnot
    rw [Finset.mem_range] at hnot
    have hlt : n < i * e := by
      have h1 : n / e + 1 ≤ i := by omega
      have h2 := Nat.mul_le_mul_right e h1
      have h3 := Nat.lt_div_mul_add (a := n) (b := e) (by omega)
      nlinarith
    rw [coeff_algebraMap_mul_laurentSeries, coeff_unit_mul_X_pow_eq_zero u₀ hlt, zero_mul]

/-- Pullback ring homomorphism `nodeSubring K 1 →+* nodeSubring K e` along `π ↦ u₀(T) * T ^ e`,
intertwining `nodeToLeft 1` / `nodeToRight 1` with `twistedNodeToLeft e u₀` /
`twistedNodeToRight e u₀`. -/
noncomputable def nodePullback {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) :
    nodeSubring K 1 →+* nodeSubring K e where
  toFun h := ⟨nodePullbackRaw e u₀ h.1, nodePullbackRaw_mem e u₀ h.1⟩
  map_zero' := injective_twistedNodeToLeft he u₀ <| by
    rw [nodeToLeft_nodePullbackRaw, map_zero, map_zero, map_zero]
  map_one' := injective_twistedNodeToLeft he u₀ <| by
    rw [nodeToLeft_nodePullbackRaw, map_one, map_one, map_one]
  map_add' a b := injective_twistedNodeToLeft he u₀ <| by
    rw [nodeToLeft_nodePullbackRaw, map_add, map_add, map_add,
      nodeToLeft_nodePullbackRaw, nodeToLeft_nodePullbackRaw]
  map_mul' a b := injective_twistedNodeToLeft he u₀ <| by
    rw [nodeToLeft_nodePullbackRaw, map_mul, map_mul, map_mul,
      nodeToLeft_nodePullbackRaw, nodeToLeft_nodePullbackRaw]

/-- `nodePullback` intertwines `nodeToLeft 1` with `twistedNodeToLeft e u₀`. -/
@[simp]
theorem twistedNodeToLeft_nodePullback {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (h : nodeSubring K 1) :
    twistedNodeToLeft K he u₀ (nodePullback he u₀ h) =
      substUnitPow he u₀ (nodeToLeft K le_rfl h) :=
  nodeToLeft_nodePullbackRaw he u₀ h

/-- `nodePullback` intertwines `nodeToRight 1` with `twistedNodeToRight e u₀`. -/
@[simp]
theorem twistedNodeToRight_nodePullback {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (h : nodeSubring K 1) :
    twistedNodeToRight K he u₀ (nodePullback he u₀ h) =
      substUnitPow he u₀ (nodeToRight K le_rfl h) :=
  twistedNodeToRight_nodePullbackRaw he u₀ h

end SubstitutionAndPullback


end AlgebraicGeometry
