module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ChainField
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring

/-!
# Power-Series and Node-Ring Integrality Criteria

Auxiliary integrality results for bivariate formal power series, `A_{e-1}` plumbing node rings,
and Riemann–Roch spaces of multiples of a pole divisor:

* `AlgebraicGeometry.mem_range_ofPowerSeries_of_isIntegral`
* `AlgebraicGeometry.placeIntegersToPowerSeries`, `AlgebraicGeometry.placePowerSeriesHom`
* `AlgebraicGeometry.coeff_mem_integers_of_isIntegral_powerSeries`
* `AlgebraicGeometry.node_glue_of_isIntegral`
* `AlgebraicGeometry.mem_riemannRochSpace_nsmul_poles_iff_isIntegral`
* `AlgebraicGeometry.exists_pow_pi_mul_isIntegral_of_isIntegral_adjoin`
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

section PowerSeriesIntegrality

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]

/-- Any `z : LaurentSeries E` integral over `PowerSeries E` (embedded via `ofPowerSeries ℤ E`)
already lies in the range of `ofPowerSeries ℤ E`. -/
theorem mem_range_ofPowerSeries_of_isIntegral {z : LaurentSeries E}
    {P : Polynomial (PowerSeries E)} (hP : P.Monic)
    (hPeval : Polynomial.eval₂ (HahnSeries.ofPowerSeries ℤ E) z P = 0) :
    ∃ s : PowerSeries E, HahnSeries.ofPowerSeries ℤ E s = z := by
  by_cases hz0 : z = 0
  · exact ⟨0, by rw [map_zero, hz0]⟩
  have hord_nn : 0 ≤ z.order := by
    by_contra hneg
    push Not at hneg
    let n := P.natDegree
    have hn_pos : 0 < n := by
      by_contra hn0
      have hdeg0 : P.natDegree = 0 := by omega
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP hdeg0
      rw [hP1, Polynomial.eval₂_one] at hPeval
      exact one_ne_zero hPeval
    have hsplit : z ^ n + ∑ j ∈ Finset.range n,
        HahnSeries.ofPowerSeries ℤ E (P.coeff j) * z ^ j = 0 := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one,
        one_mul, add_comm] at hPeval
      exact hPeval
    have hpow_ord : ∀ k : ℕ, (z ^ k).order = (k : ℤ) * z.order := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, HahnSeries.order_mul (pow_ne_zero k hz0) hz0, ih]
        push_cast; ring
    have hcoeff_zero := congrArg (fun f : LaurentSeries E ↦ f.coeff ((n : ℤ) * z.order)) hsplit
    rw [HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hcoeff_zero
    have hsum_zero : ∑ j ∈ Finset.range n,
        (HahnSeries.ofPowerSeries ℤ E (P.coeff j) * z ^ j).coeff ((n : ℤ) * z.order) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      by_cases hcj : P.coeff j = 0
      · simp [hcj]
      · have hmap_ne : HahnSeries.ofPowerSeries ℤ E (P.coeff j) ≠ 0 := fun h0 ↦
          hcj (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))
        have hmap_nn : 0 ≤ (HahnSeries.ofPowerSeries ℤ E (P.coeff j)).order := by
          by_contra hlt; push Not at hlt
          exact HahnSeries.coeff_order_eq_zero.not.mpr hmap_ne
            (ofPowerSeries_coeff_of_neg (P.coeff j) hlt)
        have hprod_ord : (HahnSeries.ofPowerSeries ℤ E (P.coeff j) * z ^ j).order =
            (HahnSeries.ofPowerSeries ℤ E (P.coeff j)).order + (j : ℤ) * z.order := by
          rw [HahnSeries.order_mul hmap_ne (pow_ne_zero j hz0), hpow_ord j]
        have hlt_ord : (n : ℤ) * z.order <
            (HahnSeries.ofPowerSeries ℤ E (P.coeff j) * z ^ j).order := by
          rw [hprod_ord]; nlinarith
        exact HahnSeries.coeff_eq_zero_of_lt_order hlt_ord
    rw [hsum_zero, add_zero] at hcoeff_zero
    have hzn_ne : (z ^ n).coeff (z ^ n).order ≠ 0 :=
      HahnSeries.coeff_order_eq_zero.not.mpr (pow_ne_zero n hz0)
    rw [hpow_ord n] at hzn_ne
    exact hzn_ne hcoeff_zero
  refine ⟨PowerSeries.mk fun n ↦ z.coeff (n : ℤ), ?_⟩
  ext m
  by_cases hm : 0 ≤ m
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  · push Not at hm
    rw [ofPowerSeries_coeff_of_neg _ hm]
    exact (HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hm hord_nn)).symm

/-- Embedding `v.integers →+* PowerSeries K` induced by `placeLaurentHom hE v hv`. -/
noncomputable def placeIntegersToPowerSeries (hE : IsFunctionField K E) (v : Place K E) {u : E}
    (hv : v.ord u = 1) : v.integers →+* PowerSeries K :=
  let toF : v.integers → PowerSeries K :=
    fun x ↦ PowerSeries.mk fun m ↦ (placeLaurentHom hE v hv x.1).coeff (m : ℤ)
  have hof : ∀ x : v.integers,
      HahnSeries.ofPowerSeries ℤ K (toF x) = placeLaurentHom hE v hv x.1 := by
    intro x
    ext m
    by_cases hm : 0 ≤ m
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
    · push Not at hm
      rw [ofPowerSeries_coeff_of_neg _ hm]
      by_cases hx0 : x.1 = 0
      · simp [hx0]
      · exact (coeff_placeLaurentHom_eq_zero_of_lt_ord hE v hv hx0
          (lt_of_lt_of_le hm (v.mem_integers_iff_ord_nonneg.mp x.2))).symm
  { toFun := toF
    map_one' := HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      (by rw [hof, map_one]; exact map_one _)
    map_mul' := fun a b ↦ HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      (by rw [map_mul, hof, hof, hof]; exact map_mul _ a.1 b.1)
    map_zero' := HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      (by rw [hof, map_zero]; exact map_zero _)
    map_add' := fun a b ↦ HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      (by rw [map_add, hof, hof, hof]; exact map_add _ a.1 b.1) }

@[simp]
theorem ofPowerSeries_placeIntegersToPowerSeries (hE : IsFunctionField K E) (v : Place K E)
    {u : E} (hv : v.ord u = 1) (x : v.integers) :
    HahnSeries.ofPowerSeries ℤ K (placeIntegersToPowerSeries hE v hv x) =
      placeLaurentHom hE v hv x.1 := by
  ext m
  by_cases hm : 0 ≤ m
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [HahnSeries.ofPowerSeries_apply_coeff]
    simp [placeIntegersToPowerSeries]
  · push Not at hm
    rw [ofPowerSeries_coeff_of_neg _ hm]
    by_cases hx0 : x.1 = 0
    · simp [hx0]
    · exact (coeff_placeLaurentHom_eq_zero_of_lt_ord hE v hv hx0
        (lt_of_lt_of_le hm (v.mem_integers_iff_ord_nonneg.mp x.2))).symm

/-- `placeIntegersToPowerSeries` is injective. -/
theorem injective_placeIntegersToPowerSeries (hE : IsFunctionField K E) (v : Place K E) {u : E}
    (hv : v.ord u = 1) : Function.Injective (placeIntegersToPowerSeries hE v hv) := by
  intro a b hab
  apply Subtype.ext
  apply injective_placeLaurentHom hE v hv
  rw [← ofPowerSeries_placeIntegersToPowerSeries hE v hv a,
    ← ofPowerSeries_placeIntegersToPowerSeries hE v hv b, hab]

/-- Pushforward `PowerSeries v.integers →+* PowerSeries (PowerSeries K)`. -/
noncomputable def placePowerSeriesHom (hE : IsFunctionField K E) (v : Place K E) {u : E}
    (hv : v.ord u = 1) : PowerSeries v.integers →+* PowerSeries (PowerSeries K) :=
  PowerSeries.map (placeIntegersToPowerSeries hE v hv)

theorem injective_placePowerSeriesHom (hE : IsFunctionField K E) (v : Place K E) {u : E}
    (hv : v.ord u = 1) : Function.Injective (placePowerSeriesHom hE v hv) := by
  intro a b hab
  refine PowerSeries.ext fun n ↦ injective_placeIntegersToPowerSeries hE v hv ?_
  have := congrArg (PowerSeries.coeff n) hab
  simpa only [placePowerSeriesHom, PowerSeries.coeff_map] using this

/-- **Integral closure criterion for `PowerSeries v.integers` inside `PowerSeries E`**:
if `w ∈ PowerSeries E` satisfies `b * w = a` with `a, b ∈ PowerSeries v.integers` (`b ≠ 0`) and is
integral over `PowerSeries v.integers`, then every coefficient of `w` lies in `v.integers`. -/
theorem coeff_mem_integers_of_isIntegral_powerSeries (hE : IsFunctionField K E) (v : Place K E)
    {u : E} (hv : v.ord u = 1) {a b : PowerSeries v.integers} (hb : b ≠ 0)
    {w : PowerSeries E}
    (hbw : PowerSeries.map v.integers.subtype b * w = PowerSeries.map v.integers.subtype a)
    {P : Polynomial (PowerSeries v.integers)} (hP : P.Monic)
    (hPeval : Polynomial.eval₂ (PowerSeries.map v.integers.subtype) w P = 0) :
    ∀ n : ℕ, PowerSeries.coeff n w ∈ v.integers := by
  let R₂ := PowerSeries (PowerSeries K)
  let φ : PowerSeries v.integers →+* R₂ := placePowerSeriesHom hE v hv
  let ψ : R₂ →+* PowerSeries (LaurentSeries K) := PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)
  let ιE : PowerSeries E →+* PowerSeries (LaurentSeries K) :=
    PowerSeries.map (placeLaurentHom hE v hv)
  have hcomp : ψ.comp φ = ιE.comp (PowerSeries.map v.integers.subtype) := by
    refine RingHom.ext fun x ↦ PowerSeries.ext fun n ↦ ?_
    simp only [RingHom.comp_apply, ψ, φ, ιE, placePowerSeriesHom, PowerSeries.coeff_map]
    exact ofPowerSeries_placeIntegersToPowerSeries hE v hv (PowerSeries.coeff n x)
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    refine PowerSeries.ext fun n ↦ HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_
    have h1 := congrArg (PowerSeries.coeff n) hxy
    dsimp only [ψ] at h1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at h1
    exact h1
  have hb₂_ne : φ b ≠ 0 :=
    fun h0 ↦ hb (injective_placePowerSeriesHom hE v hv (h0.trans (map_zero _).symm))
  let a₂ : R₂ := φ a
  let b₂ : R₂ := φ b
  let fracX : FractionRing R₂ :=
    algebraMap R₂ (FractionRing R₂) a₂ / algebraMap R₂ (FractionRing R₂) b₂
  have hψb_ne : ψ b₂ ≠ 0 := fun h0 ↦ hb₂_ne (hψ_inj (by rwa [map_zero]))
  have hψ_bw : ψ b₂ * ιE w = ψ a₂ := by
    have h1 := congrArg ιE hbw
    rw [map_mul] at h1
    have h2 : ιE (PowerSeries.map v.integers.subtype b) = ψ b₂ := by
      change (ιE.comp (PowerSeries.map v.integers.subtype)) b = (ψ.comp φ) b
      rw [hcomp]
    have h3 : ιE (PowerSeries.map v.integers.subtype a) = ψ a₂ := by
      change (ιE.comp (PowerSeries.map v.integers.subtype)) a = (ψ.comp φ) a
      rw [hcomp]
    rwa [h2, h3] at h1
  have hfrac_int : IsIntegral R₂ fracX := by
    refine ⟨P.map φ, hP.map φ, ?_⟩
    have hb₂_alg_ne : algebraMap R₂ (FractionRing R₂) b₂ ≠ 0 := fun h0 ↦
      hb₂_ne (IsFractionRing.injective R₂ (FractionRing R₂) (by rwa [map_zero]))
    let d := (P.map φ).natDegree
    have hd : d = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (injective_placePowerSeriesHom hE v hv) P
    have hclear : algebraMap R₂ (FractionRing R₂) b₂ ^ d *
        Polynomial.eval₂ (algebraMap R₂ (FractionRing R₂)) fracX (P.map φ) = 0 := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range (d + 1),
          algebraMap R₂ (FractionRing R₂) b₂ ^ d *
            (algebraMap R₂ (FractionRing R₂) ((P.map φ).coeff j) * fracX ^ j) =
          algebraMap R₂ (FractionRing R₂)
            (φ (P.coeff j) * a₂ ^ j * b₂ ^ (d - j)) := by
        intro j hj
        have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Polynomial.coeff_map, map_mul, map_mul, map_pow, map_pow]
        simp only [fracX, div_pow]
        have hpow : algebraMap R₂ (FractionRing R₂) b₂ ^ d =
            algebraMap R₂ (FractionRing R₂) b₂ ^ (d - j) *
              algebraMap R₂ (FractionRing R₂) b₂ ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjle]
        rw [hpow]
        field_simp [hb₂_alg_ne]
      rw [Finset.sum_congr rfl hterm, ← map_sum]
      have hsum0 : ∑ j ∈ Finset.range (d + 1), φ (P.coeff j) * a₂ ^ j * b₂ ^ (d - j) = 0 := by
        apply hψ_inj
        rw [map_zero, map_sum]
        have hψ_eval : ∑ j ∈ Finset.range (d + 1),
            ψ (φ (P.coeff j) * a₂ ^ j * b₂ ^ (d - j)) =
            ψ b₂ ^ d * ιE (Polynomial.eval₂ (PowerSeries.map v.integers.subtype) w P) := by
          rw [Polynomial.eval₂_eq_sum_range, map_sum, Finset.mul_sum, ← hd]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp only [map_mul, map_pow]
          have hc : ιE (PowerSeries.map v.integers.subtype (P.coeff j)) = ψ (φ (P.coeff j)) := by
            change (ιE.comp (PowerSeries.map v.integers.subtype)) (P.coeff j) =
              (ψ.comp φ) (P.coeff j)
            rw [hcomp]
          rw [hc]
          have hpow : ψ b₂ ^ d = ψ b₂ ^ (d - j) * ψ b₂ ^ j := by
            rw [← pow_add, Nat.sub_add_cancel hjle]
          rw [hpow, ← hψ_bw, mul_pow]
          ring
        rw [hψ_eval, hPeval, map_zero, mul_zero]
      rw [hsum0, map_zero]
    exact (mul_eq_zero.mp hclear).resolve_left (pow_ne_zero d hb₂_alg_ne)
  obtain ⟨z₂, hz₂⟩ := ((isIntegrallyClosed_iff (FractionRing R₂)).mp
    (isIntegrallyClosed_iteratedPowerSeries K)) hfrac_int
  have hbz₂ : b₂ * z₂ = a₂ := by
    apply IsFractionRing.injective R₂ (FractionRing R₂)
    rw [map_mul, hz₂]
    simp only [fracX]
    have hb₂_alg_ne : algebraMap R₂ (FractionRing R₂) b₂ ≠ 0 := fun h0 ↦
      hb₂_ne (IsFractionRing.injective R₂ (FractionRing R₂) (by rwa [map_zero]))
    exact mul_div_cancel₀ _ hb₂_alg_ne
  have hw_eq : ιE w = ψ z₂ := by
    have hmul : ψ b₂ * ιE w = ψ b₂ * ψ z₂ := by rw [hψ_bw, ← map_mul, hbz₂]
    exact mul_left_cancel₀ hψb_ne hmul
  intro n
  rw [v.mem_integers_iff_ord_nonneg]
  by_cases hwn : PowerSeries.coeff n w = 0
  · simp [hwn]
  · refine le_ord_of_forall_coeff_placeLaurentHom_eq_zero hE v hv hwn 0 fun m hm ↦ ?_
    have hn : placeLaurentHom hE v hv (PowerSeries.coeff n w) =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.coeff n z₂) := by
      have h1 := congrArg (PowerSeries.coeff n) hw_eq
      dsimp only [ιE, ψ] at h1
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at h1
      exact h1
    rw [hn]
    exact ofPowerSeries_coeff_of_neg (PowerSeries.coeff n z₂) hm

end PowerSeriesIntegrality

section NodeAndPolesIntegrality

variable {K : Type u} [Field K]

/-- **Integral closure criterion for `nodeSubring K e`**: if `wL, wR`
satisfy `nodeToLeft b * wL = nodeToLeft a` and `nodeToRight b * wR = nodeToRight a` with
`a, b ∈ nodeSubring K e` (`b ≠ 0`) and `wL` is integral over `nodeSubring K e`, then there exists
`h ∈ nodeSubring K e` with `nodeToLeft h = wL` and `nodeToRight h = wR`. -/
theorem node_glue_of_isIntegral {e : ℕ} (he : 1 ≤ e) {a b : nodeSubring K e} (hb : b ≠ 0)
    {wL wR : PowerSeries (LaurentSeries K)}
    (hL : nodeToLeft K he b * wL = nodeToLeft K he a)
    (hR : nodeToRight K he b * wR = nodeToRight K he a)
    {P : Polynomial (nodeSubring K e)} (hP : P.Monic)
    (hPeval : Polynomial.eval₂ (nodeToLeft K he) wL P = 0) :
    ∃ h : nodeSubring K e, nodeToLeft K he h = wL ∧ nodeToRight K he h = wR := by
  let A := nodeSubring K e
  let fracX : FractionRing A :=
    algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b
  have hb_alg_ne : algebraMap A (FractionRing A) b ≠ 0 := fun h0 ↦
    hb (IsFractionRing.injective A (FractionRing A) (by rwa [map_zero]))
  have hL_b_ne : nodeToLeft K he b ≠ 0 := fun h0 ↦
    hb (injective_nodeToLeft K he (by rwa [map_zero]))
  have hR_b_ne : nodeToRight K he b ≠ 0 := fun h0 ↦
    hb (injective_nodeToRight K he (by rwa [map_zero]))
  have hfrac_int : IsIntegral A fracX := by
    refine ⟨P, hP, ?_⟩
    let d := P.natDegree
    have hclear : algebraMap A (FractionRing A) b ^ d *
        Polynomial.eval₂ (algebraMap A (FractionRing A)) fracX P = 0 := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range (d + 1),
          algebraMap A (FractionRing A) b ^ d *
            (algebraMap A (FractionRing A) (P.coeff j) * fracX ^ j) =
          algebraMap A (FractionRing A) (P.coeff j * a ^ j * b ^ (d - j)) := by
        intro j hj
        have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [map_mul, map_mul, map_pow, map_pow]
        simp only [fracX, div_pow]
        have hpow : algebraMap A (FractionRing A) b ^ d =
            algebraMap A (FractionRing A) b ^ (d - j) * algebraMap A (FractionRing A) b ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjle]
        rw [hpow]
        field_simp [hb_alg_ne]
      rw [Finset.sum_congr rfl hterm, ← map_sum]
      have hsum0 : ∑ j ∈ Finset.range (d + 1), P.coeff j * a ^ j * b ^ (d - j) = 0 := by
        apply injective_nodeToLeft K he
        rw [map_zero, map_sum]
        have hL_eval : ∑ j ∈ Finset.range (d + 1),
            nodeToLeft K he (P.coeff j * a ^ j * b ^ (d - j)) =
            nodeToLeft K he b ^ d * Polynomial.eval₂ (nodeToLeft K he) wL P := by
          rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp only [map_mul, map_pow]
          have hpow : nodeToLeft K he b ^ d =
              nodeToLeft K he b ^ (d - j) * nodeToLeft K he b ^ j := by
            rw [← pow_add, Nat.sub_add_cancel hjle]
          rw [hpow, ← hL, mul_pow]
          ring
        rw [hL_eval, hPeval, mul_zero]
      rw [hsum0, map_zero]
    exact (mul_eq_zero.mp hclear).resolve_left (pow_ne_zero d hb_alg_ne)
  obtain ⟨h, hh⟩ := ((isIntegrallyClosed_iff (FractionRing A)).mp
    (isIntegrallyClosed_nodeSubring K e)) hfrac_int
  have hbh : b * h = a := by
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_mul, hh]
    exact mul_div_cancel₀ _ hb_alg_ne
  refine ⟨h, ?_, ?_⟩
  · apply mul_left_cancel₀ hL_b_ne
    rw [← map_mul, hbh, hL]
  · apply mul_left_cancel₀ hR_b_ne
    rw [← map_mul, hbh, hR]

/-- Characterization of `riemannRochSpace (m • poles x)` via integrality over `k[x]` and
`k[x⁻¹]`. -/
theorem mem_riemannRochSpace_nsmul_poles_iff_isIntegral {k F : Type u} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (m : ℕ) (z : F) :
    z ∈ riemannRochSpace (m • Divisor.poles hF (Units.mk0 x hx)) ↔
      IsIntegral (Algebra.adjoin k ({x} : Set F)) z ∧
      IsIntegral (Algebra.adjoin k ({x⁻¹} : Set F)) (z * (x⁻¹) ^ m) := by
  let B := Divisor.poles hF (Units.mk0 x hx)
  have hB : ∀ P : Place k F, B.coeff P = max 0 (-P.ord x) := fun P ↦ by
    simp only [B, Divisor.coeff_poles, Units.val_mk0, max_comm]
  have hmem_iff : z ∈ riemannRochSpace (m • B) ↔
      ∀ P : Place k F, z = 0 ∨ -((m : ℤ) * B.coeff P) ≤ P.ord z := by
    by_cases hz0 : z = 0
    · subst hz0; simp
    · rw [mem_riemannRochSpace_iff_neg_le_ord hz0]
      refine forall_congr' fun P ↦ ?_
      simp [hz0, WeilDivisor.coeff_nsmul]
  have hint_iff : ∀ (y w : F),
      IsIntegral (Algebra.adjoin k ({y} : Set F)) w ↔
        ∀ P : Place k F, 0 ≤ P.ord y → 0 ≤ P.ord w := by
    intro y w
    constructor
    · intro hw P hPy
      rw [← P.mem_integers_iff_ord_nonneg]
      refine P.mem_integers_of_isIntegral (fun a ↦ ?_) hw
      refine Algebra.adjoin_induction (p := fun u _ ↦ u ∈ P.integers)
        (fun u hu ↦ by
          rcases Set.mem_singleton_iff.mp hu with rfl
          exact P.mem_integers_iff_ord_nonneg.mpr hPy)
        (fun c ↦ P.mem_integers_iff_ord_nonneg.mpr (le_of_eq (P.ord_algebraMap c).symm))
        (fun _ _ _ _ ha hb ↦ P.integers.toSubring.add_mem ha hb)
        (fun _ _ _ _ ha hb ↦ P.integers.toSubring.mul_mem ha hb)
        a.2
    · intro hord
      by_contra hnot
      have hwB : w ∉ (integralClosure (Algebra.adjoin k ({y} : Set F)) F).toSubring := hnot
      obtain ⟨V, hBV, hwV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hwB
      have hkV : ∀ c : k, algebraMap k F c ∈ V := fun c ↦
        hBV (isIntegral_algebraMap (x := algebraMap k (Algebra.adjoin k ({y} : Set F)) c))
      have hVtop : V ≠ ⊤ := fun htop ↦ hwV (htop ▸ ValuationSubring.mem_top _)
      let P := Place.ofValuationSubring hF hkV hVtop
      have hPy : 0 ≤ P.ord y := by
        rw [← P.mem_integers_iff_ord_nonneg, Place.integers_ofValuationSubring]
        exact hBV (isIntegral_algebraMap (x := (⟨y, Algebra.subset_adjoin rfl⟩ :
          Algebra.adjoin k ({y} : Set F))))
      have hPw : 0 ≤ P.ord w := hord P hPy
      rw [← P.mem_integers_iff_ord_nonneg, Place.integers_ofValuationSubring] at hPw
      exact hwV hPw
  rw [hmem_iff, hint_iff x z, hint_iff x⁻¹ (z * (x⁻¹) ^ m)]
  constructor
  · intro h
    refine ⟨fun P hPx ↦ ?_, fun P hPxinv ↦ ?_⟩
    · rcases h P with rfl | hP
      · simp
      · have hBP : B.coeff P = 0 := by rw [hB]; omega
        rw [hBP, mul_zero, neg_zero] at hP
        exact hP
    · rcases h P with rfl | hP
      · simp
      · by_cases hz0 : z = 0
        · simp [hz0]
        · have hPx_le : P.ord x ≤ 0 := by
            rw [P.ord_inv] at hPxinv; omega
          have hBP : B.coeff P = -P.ord x := by rw [hB]; omega
          rw [hBP] at hP
          rw [P.ord_mul hz0 (pow_ne_zero m (inv_ne_zero hx)),
            P.ord_pow x⁻¹ m, P.ord_inv]
          linarith
  · rintro ⟨h1, h2⟩ P
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      by_cases hPx : 0 ≤ P.ord x
      · have hBP : B.coeff P = 0 := by rw [hB]; omega
        rw [hBP, mul_zero, neg_zero]
        exact h1 P hPx
      · push Not at hPx
        have hPxinv : 0 ≤ P.ord x⁻¹ := by rw [P.ord_inv]; omega
        have hP2 := h2 P hPxinv
        rw [P.ord_mul hz0 (pow_ne_zero m (inv_ne_zero hx)),
          P.ord_pow x⁻¹ m, P.ord_inv] at hP2
        have hBP : B.coeff P = -P.ord x := by rw [hB]; omega
        rw [hBP]
        linarith

/-- Clearing `LaurentSeries K`-denominators in a monic integrality relation over `L[y]`:
if `z` is integral over `Algebra.adjoin (LaurentSeries K) {y}` inside `F`, then for some `k : ℕ`,
`π^k • z` is integral over the subring generated by `ofPowerSeries (PowerSeries K)` and `y`. -/
theorem exists_pow_pi_mul_isIntegral_of_isIntegral_adjoin {F : Type u} [Field F]
    [Algebra (LaurentSeries K) F] {y z : F}
    (hz : IsIntegral (Algebra.adjoin (LaurentSeries K) ({y} : Set F)) z) :
    ∃ k : ℕ,
      let R₀ : Subring F :=
        Subring.closure
          (Set.range (fun p : PowerSeries K ↦
              algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p)) ∪ {y})
      IsIntegral R₀
        (algebraMap (LaurentSeries K) F (HahnSeries.single (k : ℤ) 1) * z) := by
  let R₀ : Subring F :=
    Subring.closure
      (Set.range (fun p : PowerSeries K ↦
          algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p)) ∪ {y})
  obtain ⟨P, hPmon, hPeval⟩ := hz
  let n := P.natDegree
  -- Express each coefficient `P.coeff j` (`j < n`) as `Polynomial.aeval y (q j)` for `q j : L[X]`.
  have hpoly : ∀ j : Fin n, ∃ q : Polynomial (LaurentSeries K),
      Polynomial.aeval y q = (P.coeff j.1 : F) := fun j ↦ by
    have hmem : (P.coeff j.1 : F) ∈ (Polynomial.aeval (R := LaurentSeries K) y).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact (P.coeff j.1).2
    exact hmem
  let q : Fin n → Polynomial (LaurentSeries K) := fun j ↦ Classical.choose (hpoly j)
  have hq : ∀ j : Fin n, Polynomial.aeval y (q j) = (P.coeff j.1 : F) := fun j ↦
    Classical.choose_spec (hpoly j)
  -- Pick `k : ℕ` so that `single k 1 * (q j).coeff r` has `order ≥ 0` for all `j : Fin n`, `r`.
  let k : ℕ :=
    Finset.univ.sup fun j : Fin n ↦
      (q j).support.sup fun r ↦ (-((q j).coeff r).order).toNat
  have hk_mem : ∀ (j : Fin n) (m : ℕ) (hm : k ≤ m) (r : ℕ),
      algebraMap (LaurentSeries K) F
        (HahnSeries.single (m : ℤ) 1 * (q j).coeff r) ∈ R₀ := by
    intro j m hm r
    by_cases hcr : (q j).coeff r = 0
    · rw [hcr, mul_zero, map_zero]; exact R₀.zero_mem
    · have hr_supp : r ∈ (q j).support := Polynomial.mem_support_iff.mpr hcr
      have hle_j : (-((q j).coeff r).order).toNat ≤
          (q j).support.sup (fun r' ↦ (-((q j).coeff r').order).toNat) :=
        Finset.le_sup (f := fun r' ↦ (-((q j).coeff r').order).toNat) hr_supp
      have hle_k : (-((q j).coeff r).order).toNat ≤ k :=
        hle_j.trans (Finset.le_sup (f := fun j' : Fin n ↦
          (q j').support.sup (fun r' ↦ (-((q j').coeff r').order).toNat)) (Finset.mem_univ j))
      have hord_nn : 0 ≤ (HahnSeries.single (m : ℤ) (1 : K) * (q j).coeff r).order := by
        have hne1 : HahnSeries.single (m : ℤ) (1 : K) ≠ 0 := by
          intro h0
          have := congrArg (fun f : LaurentSeries K ↦ f.coeff (m : ℤ)) h0
          simp at this
        rw [HahnSeries.order_mul hne1 hcr, HahnSeries.order_single one_ne_zero]
        omega
      let p : PowerSeries K := PowerSeries.mk fun t ↦
        (HahnSeries.single (m : ℤ) (1 : K) * (q j).coeff r).coeff (t : ℤ)
      have hp_eq : HahnSeries.ofPowerSeries ℤ K p =
          HahnSeries.single (m : ℤ) (1 : K) * (q j).coeff r := by
        ext t
        by_cases ht : 0 ≤ t
        · obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le ht
          rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
        · push Not at ht
          rw [ofPowerSeries_coeff_of_neg _ ht]
          exact (HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le ht hord_nn)).symm
      rw [← hp_eq]
      exact Subring.subset_closure (Or.inl ⟨p, rfl⟩)
  have hyR₀ : y ∈ R₀ := Subring.subset_closure (Or.inr rfl)
  have hcoeff_mem : ∀ (j : Fin n),
      algebraMap (LaurentSeries K) F (HahnSeries.single (((n - j.1) * k : ℕ) : ℤ) 1) *
        (P.coeff j.1 : F) ∈ R₀ := by
    intro j
    rw [← hq j, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine R₀.sum_mem fun r _ ↦ ?_
    rw [← mul_assoc, ← map_mul]
    have hge : k ≤ (n - j.1) * k := by
      have : 1 ≤ n - j.1 := by omega
      exact Nat.le_mul_of_pos_left k (by omega)
    exact R₀.mul_mem (hk_mem j ((n - j.1) * k) hge r) (R₀.pow_mem hyR₀ r)
  let cR : Fin n → R₀ := fun j ↦
    ⟨algebraMap (LaurentSeries K) F
      (HahnSeries.single (((n - j.1) * k : ℕ) : ℤ) 1) * (P.coeff j.1 : F),
      hcoeff_mem j⟩
  let Q : Polynomial R₀ :=
    Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (cR j) * Polynomial.X ^ j.1
  have hQmon : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hdeg_lt : (∑ j : Fin n, Polynomial.C (cR j) * Polynomial.X ^ j.1).degree <
        (Polynomial.X ^ n : Polynomial R₀).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦ ?_
      exact (Polynomial.degree_C_mul_X_pow_le j.1 _).trans_lt (WithBot.coe_lt_coe.mpr j.2)
    have hdegQ : Q.natDegree = n := by
      have h1 : Q.degree = (Polynomial.X ^ n : Polynomial R₀).degree :=
        Polynomial.degree_add_eq_left_of_degree_lt hdeg_lt
      rw [Polynomial.degree_X_pow] at h1
      exact Polynomial.natDegree_eq_of_degree_eq_some h1
    rw [hdegQ, Polynomial.coeff_add, Polynomial.coeff_X_pow_self]
    have h0 : (∑ j : Fin n, Polynomial.C (cR j) * Polynomial.X ^ j.1).coeff n = 0 := by
      change Polynomial.lcoeff R₀ n (∑ j : Fin n, Polynomial.C (cR j) * Polynomial.X ^ j.1) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      change (Polynomial.C (cR j) * Polynomial.X ^ j.1).coeff n = 0
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
      intro hEq; exact absurd hEq (Nat.ne_of_gt j.2)
    rw [h0, add_zero]
  refine ⟨k, Q, hQmon, ?_⟩
  let piK : F := algebraMap (LaurentSeries K) F (HahnSeries.single (k : ℤ) 1)
  have hpi_pow : ∀ m : ℕ, piK ^ m =
      algebraMap (LaurentSeries K) F (HahnSeries.single ((m * k : ℕ) : ℤ) 1) := fun m ↦ by
    induction m with
    | zero => simp [piK]
    | succ m ih =>
      rw [pow_succ, ih, ← map_mul]
      congr 1
      rw [HahnSeries.single_mul_single, one_mul]
      have hidx : ((m * k : ℕ) : ℤ) + (k : ℤ) = (((m + 1) * k : ℕ) : ℤ) := by
        rw [Nat.add_mul, one_mul, Nat.cast_add]
      rw [hidx]
  have hevalQ : Polynomial.eval₂ R₀.subtype (piK * z) Q =
      piK ^ n * Polynomial.eval₂ (algebraMap (Algebra.adjoin (LaurentSeries K) ({y} : Set F)) F)
        z P := by
    have hQsum : Polynomial.eval₂ R₀.subtype (piK * z) Q =
        (piK * z) ^ n + ∑ j : Fin n, (cR j : F) * (piK * z) ^ j.1 := by
      change Polynomial.eval₂RingHom R₀.subtype (piK * z) Q = _
      simp only [Q, map_add, map_pow, map_sum, map_mul, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      rfl
    rw [hQsum, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hPmon.coeff_natDegree,
      map_one, one_mul, add_comm, mul_add, mul_pow]
    congr 1
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦
      algebraMap (LaurentSeries K) F (HahnSeries.single (((n - j) * k : ℕ) : ℤ) 1) *
        (P.coeff j : F) * (piK * z) ^ j)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.le_of_lt (Finset.mem_range.mp hj)
    rw [mul_pow, ← hpi_pow (n - j)]
    have hpow : piK ^ n = piK ^ (n - j) * piK ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    rw [hpow]
    change piK ^ (n - j) * (P.coeff j : F) * (piK ^ j * z ^ j) =
      piK ^ (n - j) * piK ^ j * ((P.coeff j : F) * z ^ j)
    ring
  change Polynomial.eval₂ R₀.subtype (piK * z) Q = 0
  rw [hevalQ, hPeval, mul_zero]

end NodeAndPolesIntegrality

end AlgebraicGeometry
