/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.SmoothFinDiv

/-!
# Local Formal Charts and Krull Divisibility at Smooth Infinity Points

This module constructs local formal power-series charts `smoothInfLocHom : D.infChart →+*
PowerSeries (PowerSeries K)` at every infinity point `(i, O)` of a twisted elliptic chain
`D : TwistedChainSpec K E`, verifies compatibility with `placeSpecRes`, and instantiates
`AlgebraicGeometry.bivar_krull_div` at every infinity point.

## Main declarations

* `AlgebraicGeometry.TwistedChainSpec.smoothInfLocHom`: local formal power-series chart at `(i, O)`.
* `AlgebraicGeometry.TwistedChainSpec.smoothInfEv`: residue map `D.infChart →+* K` at `(i, O)`.
* `AlgebraicGeometry.TwistedChainSpec.placeSpecRes_inf_of_spec_inf`: specialization residue
  compatibility on `D.infChart` when `D.spec Q = .smooth i D.O`.
* `AlgebraicGeometry.TwistedChainSpec.smooth_inf_krull_div`: Krull-intersection divisibility on
  `D.infChart` at `(i, O)`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

section InfHelpers

variable {K : Type u} [Field K]

/-- Convert a power series `f : PowerSeries (LaurentSeries K)` whose coefficients all vanish at
negative exponents into `PowerSeries (PowerSeries K)`. -/
noncomputable def seriesLaurentToBivar (f : PowerSeries (LaurentSeries K)) :
    PowerSeries (PowerSeries K) :=
  PowerSeries.mk fun n ↦ PowerSeries.mk fun k ↦ (PowerSeries.coeff n f).coeff (k : ℤ)

/-- Compatibility of `seriesLaurentToBivar` with `ofPowerSeries`. -/
theorem map_ofPowerSeries_seriesLaurentToBivar {f : PowerSeries (LaurentSeries K)}
    (hnn : ∀ (n : ℕ) (t : ℤ), t < 0 → (PowerSeries.coeff n f).coeff t = 0) :
    PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (seriesLaurentToBivar f) = f := by
  ext n t
  simp only [PowerSeries.coeff_map, seriesLaurentToBivar, PowerSeries.coeff_mk]
  cases t with
  | ofNat k => simp
  | negSucc k =>
    rw [ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero k), hnn n _ (Int.negSucc_lt_zero k)]

end InfHelpers

namespace TwistedChainSpec

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (D : TwistedChainSpec K E)

section SmoothInfDiv

/-- Scalars in `PowerSeries K` lie in `twistedChainSectionSpace` of pole degree `0`. -/
theorem algebraMap_mem_twistedChainSectionSpace_zero (c : PowerSeries K) :
    (algebraMap (PowerSeries K) (twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g) c).1 ∈
      twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g 0 := by
  have h1 := (twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g 0).smul_mem c
    (PaperLib.AlgebraicGeometry.one_mem_twistedChainSectionSpace
      D.hE D.O D.hup D.huq D.he D.u₀ D.g)
  have heq : c • (1 : Fin D.g → PowerSeries E) =
      (algebraMap (PowerSeries K)
        (twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g) c).1 := by
    funext k
    change PowerSeries.map (algebraMap K E) c * 1 = PowerSeries.map (algebraMap K E) c
    rw [mul_one]
  rwa [heq] at h1

/-- Normalized `O`-expansion of `D.xChain i` in `PowerSeries (PowerSeries K)`, multiplied by
`z^{d₀}` so its `(0, 0)`-coefficient is nonzero. -/
noncomputable def xInfNorm (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1) :
    PowerSeries (PowerSeries K) :=
  seriesLaurentToBivar
    (PowerSeries.C (HahnSeries.single (ellipticPoleDegree K : ℤ) (1 : K)) *
      PowerSeries.map (placeLaurentHom D.hE D.O huO) (D.xChain i))

/-- Compatibility of `xInfNorm` with `ofPowerSeries`. -/
theorem map_ofPowerSeries_xInfNorm (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1) :
    PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (D.xInfNorm i huO) =
      PowerSeries.C (HahnSeries.single (ellipticPoleDegree K : ℤ) (1 : K)) *
        PowerSeries.map (placeLaurentHom D.hE D.O huO) (D.xChain i) := by
  refine map_ofPowerSeries_seriesLaurentToBivar fun n t ht ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, HahnSeries.coeff_single_mul, one_mul]
  by_cases hc0 : PowerSeries.coeff n (D.xChain i) = 0
  · simp [hc0]
  · have hord := (D.xChain_mem.1 i n D.O hc0).1 rfl
    exact coeff_placeLaurentHom_eq_zero_of_lt_ord D.hE D.O huO hc0
      (by push_cast at hord ⊢; linarith)

/-- `xInfNorm` is a unit in `PowerSeries (PowerSeries K)`. -/
theorem isUnit_xInfNorm (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1) :
    IsUnit (D.xInfNorm i huO) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [xInfNorm, seriesLaurentToBivar, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, D.xChain_const i,
    HahnSeries.coeff_single_mul, Nat.cast_zero, zero_sub]
  have hfE_ne : D.fE ≠ 0 := fun h0 ↦ by
    have := D.hfE_ord; rw [h0, Place.ord_zero] at this
    have := four_le_ellipticPoleDegree K; omega
  have hord := order_placeLaurentHom D.hE D.O huO hfE_ne
  rw [D.hfE_ord] at hord
  have hne : placeLaurentHom D.hE D.O huO D.fE ≠ 0 :=
    fun h0 ↦ hfE_ne ((placeLaurentHom D.hE D.O huO).injective (h0.trans (map_zero _).symm))
  have hlead : (placeLaurentHom D.hE D.O huO D.fE).coeff (-(ellipticPoleDegree K : ℤ)) ≠ 0 := by
    rw [← hord]; exact HahnSeries.coeff_order_eq_zero.not.mpr hne
  exact isUnit_iff_ne_zero.mpr (by simpa using hlead)

/-- Normalized `O`-expansion of a degree-`m` section `s ∈ twistedChainSectionSpace ... m` on
component `i`, multiplied by `z^{d₀ m}` to land in `PowerSeries (PowerSeries K)`. -/
noncomputable def secInfNorm (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1)
    (m : ℕ) (s : Fin D.g → PowerSeries E) : PowerSeries (PowerSeries K) :=
  seriesLaurentToBivar
    (PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * m : ℕ) : ℤ) (1 : K)) *
      PowerSeries.map (placeLaurentHom D.hE D.O huO) (s i))

/-- Compatibility of `secInfNorm` with `ofPowerSeries`. -/
theorem map_ofPowerSeries_secInfNorm (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1)
    {m : ℕ} {s : Fin D.g → PowerSeries E}
    (hs : s ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m) :
    PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (D.secInfNorm i huO m s) =
      PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * m : ℕ) : ℤ) (1 : K)) *
        PowerSeries.map (placeLaurentHom D.hE D.O huO) (s i) := by
  refine map_ofPowerSeries_seriesLaurentToBivar fun n t ht ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, HahnSeries.coeff_single_mul, one_mul]
  by_cases hc0 : PowerSeries.coeff n (s i) = 0
  · simp [hc0]
  · have hord := (hs.1 i n D.O hc0).1 rfl
    exact coeff_placeLaurentHom_eq_zero_of_lt_ord D.hE D.O huO hc0
      (by push_cast at hord ⊢; linarith)

omit [IsAlgClosed K] in
private theorem hpow_single_pole (k : ℕ) :
    (HahnSeries.single (ellipticPoleDegree K : ℤ) (1 : K)) ^ k =
      HahnSeries.single ((ellipticPoleDegree K * k : ℕ) : ℤ) (1 : K) := by
  induction k with
  | zero => simp [HahnSeries.single_zero_one]
  | succ k ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
    have : ((ellipticPoleDegree K * (k + 1) : ℕ) : ℤ) =
        ((ellipticPoleDegree K * k : ℕ) : ℤ) + (ellipticPoleDegree K : ℤ) := by
      push_cast; ring
    rw [this]

private theorem smoothInfLocHom_well (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1)
    (r : D.F) (m₁ m₂ : ℕ) (s₁ s₂ : Fin D.g → PowerSeries E)
    (hs₁ : s₁ ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m₁)
    (hs₂ : s₂ ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m₂)
    (hr₁ : r * D.xF ^ m₁ = D.toF ⟨s₁, ⟨m₁, hs₁⟩⟩)
    (hr₂ : r * D.xF ^ m₂ = D.toF ⟨s₂, ⟨m₂, hs₂⟩⟩) :
    D.secInfNorm i huO m₁ s₁ * ((D.isUnit_xInfNorm i huO).unit⁻¹ :
        (PowerSeries (PowerSeries K))ˣ).1 ^ m₁ =
      D.secInfNorm i huO m₂ s₂ * ((D.isUnit_xInfNorm i huO).unit⁻¹ :
        (PowerSeries (PowerSeries K))ˣ).1 ^ m₂ := by
  let xU : (PowerSeries (PowerSeries K))ˣ := (D.isUnit_xInfNorm i huO).unit
  have hxU_val : xU.1 = D.xInfNorm i huO := IsUnit.unit_spec _
  have heqF : D.toF (⟨s₁, ⟨m₁, hs₁⟩⟩ * ⟨D.xChain, ⟨1, D.xChain_mem⟩⟩ ^ m₂) =
      D.toF (⟨s₂, ⟨m₂, hs₂⟩⟩ * ⟨D.xChain, ⟨1, D.xChain_mem⟩⟩ ^ m₁) := by
    rw [RingHom.map_mul, RingHom.map_pow, RingHom.map_mul, RingHom.map_pow]
    change D.toF ⟨s₁, ⟨m₁, hs₁⟩⟩ * D.xF ^ m₂ = D.toF ⟨s₂, ⟨m₂, hs₂⟩⟩ * D.xF ^ m₁
    rw [← hr₁, ← hr₂]; ring
  have heqR := injective_twistedChainRingToField D.hE D.O D.hup D.huq D.he D.u₀ heqF
  have hcomp : s₁ i * (D.xChain i) ^ m₂ = s₂ i * (D.xChain i) ^ m₁ := by
    simpa using congrFun (congrArg Subtype.val heqR) i
  have hmul_eq : D.secInfNorm i huO m₁ s₁ * D.xInfNorm i huO ^ m₂ =
      D.secInfNorm i huO m₂ s₂ * D.xInfNorm i huO ^ m₁ := by
    apply PowerSeries.map_injective (HahnSeries.ofPowerSeries ℤ K)
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
    rw [map_mul, map_pow, map_mul, map_pow, D.map_ofPowerSeries_secInfNorm i huO hs₁,
      D.map_ofPowerSeries_secInfNorm i huO hs₂, D.map_ofPowerSeries_xInfNorm i huO,
      mul_pow, mul_pow, ← RingHom.map_pow PowerSeries.C, ← RingHom.map_pow PowerSeries.C,
      hpow_single_pole (K := K) m₂, hpow_single_pole (K := K) m₁]
    have hC_sing : ∀ a b : ℕ,
        PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * a : ℕ) : ℤ) (1 : K)) *
          PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * b : ℕ) : ℤ) (1 : K)) =
        PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * (a + b) : ℕ) : ℤ) (1 : K)) :=
      fun a b ↦ by
        rw [← map_mul, HahnSeries.single_mul_single, one_mul]
        have : ((ellipticPoleDegree K * (a + b) : ℕ) : ℤ) =
            ((ellipticPoleDegree K * a : ℕ) : ℤ) + ((ellipticPoleDegree K * b : ℕ) : ℤ) := by
          push_cast; ring
        rw [this]
    calc PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * m₁ : ℕ) : ℤ) (1 : K)) *
          PowerSeries.map (placeLaurentHom D.hE D.O huO) (s₁ i) *
          (PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * m₂ : ℕ) : ℤ) (1 : K)) *
            PowerSeries.map (placeLaurentHom D.hE D.O huO) (D.xChain i) ^ m₂)
        = (PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * m₁ : ℕ) : ℤ) (1 : K)) *
            PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * m₂ : ℕ) : ℤ) (1 : K))) *
            PowerSeries.map (placeLaurentHom D.hE D.O huO) (s₁ i * (D.xChain i) ^ m₂) := by
          rw [map_mul, map_pow]; ring
      _ = PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * (m₂ + m₁) : ℕ) : ℤ) (1 : K)) *
            PowerSeries.map (placeLaurentHom D.hE D.O huO) (s₂ i * (D.xChain i) ^ m₁) := by
          rw [hC_sing, hcomp, add_comm m₁ m₂]
      _ = _ := by rw [← hC_sing, map_mul, map_pow]; ring
  have hinv : xU.1 * (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 = 1 := Units.mul_inv xU
  have hcancel : ∀ k : ℕ,
      xU.1 ^ k * (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ k = 1 := fun k ↦ by
    rw [← mul_pow, hinv, one_pow]
  calc D.secInfNorm i huO m₁ s₁ * (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ m₁
      = (D.secInfNorm i huO m₁ s₁ * xU.1 ^ m₂) *
          ((xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ m₁ *
            (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ m₂) := by
        calc _ = D.secInfNorm i huO m₁ s₁ * (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ m₁ *
              (xU.1 ^ m₂ * (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ m₂) := by
              rw [hcancel m₂, mul_one]
          _ = _ := by ring
    _ = (D.secInfNorm i huO m₂ s₂ * xU.1 ^ m₁) *
          ((xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ m₁ *
            (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ m₂) := by rw [hxU_val, hmul_eq]
    _ = D.secInfNorm i huO m₂ s₂ * (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ m₂ := by
        calc _ = D.secInfNorm i huO m₂ s₂ * (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ m₂ *
              (xU.1 ^ m₁ * (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ m₁) := by ring
          _ = _ := by rw [hcancel m₁, mul_one]

/-- Underlying map of `smoothInfLocHom`. -/
noncomputable def smoothInfLocFun (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1)
    (r : D.infChart) : PowerSeries (PowerSeries K) :=
  let m := Classical.choose r.2
  let s := Classical.choose (Classical.choose_spec r.2)
  D.secInfNorm i huO m s *
    ((D.isUnit_xInfNorm i huO).unit⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ m

private theorem smoothInfLocFun_eq (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1)
    (r : D.infChart) {m : ℕ} {s : Fin D.g → PowerSeries E}
    (hs : s ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m)
    (hr : r.1 * D.xF ^ m = D.toF ⟨s, ⟨m, hs⟩⟩) :
    D.smoothInfLocFun i huO r = D.secInfNorm i huO m s *
      ((D.isUnit_xInfNorm i huO).unit⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ m :=
  D.smoothInfLocHom_well i huO r.1 (Classical.choose r.2) m
    (Classical.choose (Classical.choose_spec r.2)) s
    (Classical.choose_spec (Classical.choose_spec r.2)).1 hs
    (Classical.choose_spec (Classical.choose_spec r.2)).2 hr

private theorem smoothInfLocFun_one (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1) :
    D.smoothInfLocFun i huO 1 = 1 := by
  have h1 := D.smoothInfLocFun_eq i huO 1
    (PaperLib.AlgebraicGeometry.one_mem_twistedChainSectionSpace
      D.hE D.O D.hup D.huq D.he D.u₀ D.g)
    (by change (1 : D.F) * D.xF ^ 0 = D.toF 1; rw [pow_zero, mul_one, map_one])
  rw [h1, pow_zero, mul_one]
  apply PowerSeries.map_injective (HahnSeries.ofPowerSeries ℤ K)
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
  rw [D.map_ofPowerSeries_secInfNorm i huO
    (PaperLib.AlgebraicGeometry.one_mem_twistedChainSectionSpace
      D.hE D.O D.hup D.huq D.he D.u₀ D.g)]
  simp [HahnSeries.single_zero_one]

private theorem smoothInfLocFun_zero (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1) :
    D.smoothInfLocFun i huO 0 = 0 := by
  have h0 := D.smoothInfLocFun_eq i huO 0
    (twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g 0).zero_mem
    (by change (0 : D.F) * D.xF ^ 0 = D.toF 0; rw [zero_mul, map_zero])
  rw [h0, pow_zero, mul_one]
  ext n k; simp [secInfNorm, seriesLaurentToBivar]

private theorem smoothInfLocFun_add (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1)
    (a b : D.infChart) :
    D.smoothInfLocFun i huO (a + b) = D.smoothInfLocFun i huO a + D.smoothInfLocFun i huO b := by
  obtain ⟨ma, sa, hsa, hra⟩ := a.2
  obtain ⟨mb, sb, hsb, hrb⟩ := b.2
  have hpow_mem : ∀ k : ℕ, (fun j ↦ D.xChain j ^ k) ∈
      twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g k := fun k ↦ by
    induction k with
    | zero =>
      simpa using PaperLib.AlgebraicGeometry.one_mem_twistedChainSectionSpace
        D.hE D.O D.hup D.huq D.he D.u₀ D.g
    | succ k ih =>
      simpa [pow_succ] using mul_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀
        ih D.xChain_mem
  let s1 : Fin D.g → PowerSeries E := sa * (fun j ↦ D.xChain j ^ mb)
  let s2 : Fin D.g → PowerSeries E := sb * (fun j ↦ D.xChain j ^ ma)
  have hs1 : s1 ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g (ma + mb) :=
    mul_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ hsa (hpow_mem mb)
  have hs2 : s2 ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g (ma + mb) := by
    have h := mul_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ hsb (hpow_mem ma)
    rwa [add_comm mb ma] at h
  let sab : Fin D.g → PowerSeries E := s1 + s2
  have hsab : sab ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g (ma + mb) :=
    (twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g (ma + mb)).add_mem hs1 hs2
  have hrab : (a + b).1 * D.xF ^ (ma + mb) = D.toF ⟨sab, ⟨ma + mb, hsab⟩⟩ := by
    have hsub : (⟨sab, ⟨ma + mb, hsab⟩⟩ : twistedChainRing _ _ _ _ _ _ _) =
        ⟨sa, ⟨ma, hsa⟩⟩ * ⟨D.xChain, ⟨1, D.xChain_mem⟩⟩ ^ mb +
        ⟨sb, ⟨mb, hsb⟩⟩ * ⟨D.xChain, ⟨1, D.xChain_mem⟩⟩ ^ ma := by
      apply Subtype.ext; funext k; simp [sab, s1, s2]
    rw [hsub, RingHom.map_add, RingHom.map_mul, RingHom.map_pow, RingHom.map_mul, RingHom.map_pow]
    have hra' : a.1 * D.xF ^ ma = D.toF ⟨sa, ⟨ma, hsa⟩⟩ := hra
    have hrb' : b.1 * D.xF ^ mb = D.toF ⟨sb, ⟨mb, hsb⟩⟩ := hrb
    change (a.1 + b.1) * D.xF ^ (ma + mb) =
      D.toF ⟨sa, ⟨ma, hsa⟩⟩ * D.xF ^ mb + D.toF ⟨sb, ⟨mb, hsb⟩⟩ * D.xF ^ ma
    rw [← hra', ← hrb', pow_add]; ring
  rw [D.smoothInfLocFun_eq i huO (a + b) hsab hrab,
    D.smoothInfLocFun_eq i huO a hsa hra, D.smoothInfLocFun_eq i huO b hsb hrb]
  have hsec_add : D.secInfNorm i huO (ma + mb) sab =
      D.secInfNorm i huO ma sa * D.xInfNorm i huO ^ mb +
      D.secInfNorm i huO mb sb * D.xInfNorm i huO ^ ma := by
    apply PowerSeries.map_injective (HahnSeries.ofPowerSeries ℤ K)
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
    rw [map_add, map_mul, map_pow, map_mul, map_pow, D.map_ofPowerSeries_secInfNorm i huO hsab,
      D.map_ofPowerSeries_secInfNorm i huO hsa, D.map_ofPowerSeries_secInfNorm i huO hsb,
      D.map_ofPowerSeries_xInfNorm i huO, mul_pow, mul_pow,
      ← RingHom.map_pow PowerSeries.C, ← RingHom.map_pow PowerSeries.C,
      hpow_single_pole (K := K) mb, hpow_single_pole (K := K) ma]
    have hsplit : PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * (ma + mb) : ℕ) : ℤ)
        (1 : K)) =
        PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * ma : ℕ) : ℤ) (1 : K)) *
        PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * mb : ℕ) : ℤ) (1 : K)) := by
      rw [← map_mul, HahnSeries.single_mul_single, one_mul]
      have : ((ellipticPoleDegree K * (ma + mb) : ℕ) : ℤ) =
          ((ellipticPoleDegree K * ma : ℕ) : ℤ) + ((ellipticPoleDegree K * mb : ℕ) : ℤ) := by
        push_cast; ring
      rw [this]
    simp only [sab, s1, s2, Pi.add_apply, Pi.mul_apply, map_add, map_mul, map_pow]
    rw [hsplit]; ring
  let xU : (PowerSeries (PowerSeries K))ˣ := (D.isUnit_xInfNorm i huO).unit
  have hxU_val : xU.1 = D.xInfNorm i huO := IsUnit.unit_spec _
  have hcancel : ∀ k : ℕ,
      D.xInfNorm i huO ^ k * (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ k = 1 := fun k ↦ by
    rw [← hxU_val, ← mul_pow, Units.mul_inv xU, one_pow]
  change D.secInfNorm i huO (ma + mb) sab *
      (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ (ma + mb) = _
  rw [hsec_add, pow_add]
  calc (D.secInfNorm i huO ma sa * D.xInfNorm i huO ^ mb +
          D.secInfNorm i huO mb sb * D.xInfNorm i huO ^ ma) *
        ((xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ ma *
          (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ mb)
      = D.secInfNorm i huO ma sa * (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ ma *
          (D.xInfNorm i huO ^ mb * (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ mb) +
        D.secInfNorm i huO mb sb * (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ mb *
          (D.xInfNorm i huO ^ ma * (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ ma) := by ring
    _ = _ := by rw [hcancel mb, hcancel ma, mul_one, mul_one]

private theorem smoothInfLocFun_mul (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1)
    (a b : D.infChart) :
    D.smoothInfLocFun i huO (a * b) = D.smoothInfLocFun i huO a * D.smoothInfLocFun i huO b := by
  obtain ⟨ma, sa, hsa, hra⟩ := a.2
  obtain ⟨mb, sb, hsb, hrb⟩ := b.2
  let sab : Fin D.g → PowerSeries E := sa * sb
  have hsab : sab ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g (ma + mb) :=
    mul_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ hsa hsb
  have hrab : (a * b).1 * D.xF ^ (ma + mb) = D.toF ⟨sab, ⟨ma + mb, hsab⟩⟩ := by
    have hsub : (⟨sab, ⟨ma + mb, hsab⟩⟩ : twistedChainRing _ _ _ _ _ _ _) =
        ⟨sa, ⟨ma, hsa⟩⟩ * ⟨sb, ⟨mb, hsb⟩⟩ := Subtype.ext rfl
    rw [hsub, RingHom.map_mul]
    have hra' : a.1 * D.xF ^ ma = D.toF ⟨sa, ⟨ma, hsa⟩⟩ := hra
    have hrb' : b.1 * D.xF ^ mb = D.toF ⟨sb, ⟨mb, hsb⟩⟩ := hrb
    change (a.1 * b.1) * D.xF ^ (ma + mb) = D.toF ⟨sa, ⟨ma, hsa⟩⟩ * D.toF ⟨sb, ⟨mb, hsb⟩⟩
    rw [← hra', ← hrb', pow_add]; ring
  rw [D.smoothInfLocFun_eq i huO (a * b) hsab hrab,
    D.smoothInfLocFun_eq i huO a hsa hra, D.smoothInfLocFun_eq i huO b hsb hrb]
  have hsec_mul : D.secInfNorm i huO (ma + mb) sab =
      D.secInfNorm i huO ma sa * D.secInfNorm i huO mb sb := by
    apply PowerSeries.map_injective (HahnSeries.ofPowerSeries ℤ K)
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
    rw [map_mul, D.map_ofPowerSeries_secInfNorm i huO hsab,
      D.map_ofPowerSeries_secInfNorm i huO hsa, D.map_ofPowerSeries_secInfNorm i huO hsb]
    have hsplit : PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * (ma + mb) : ℕ) : ℤ)
        (1 : K)) =
        PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * ma : ℕ) : ℤ) (1 : K)) *
        PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * mb : ℕ) : ℤ) (1 : K)) := by
      rw [← map_mul, HahnSeries.single_mul_single, one_mul]
      have : ((ellipticPoleDegree K * (ma + mb) : ℕ) : ℤ) =
          ((ellipticPoleDegree K * ma : ℕ) : ℤ) + ((ellipticPoleDegree K * mb : ℕ) : ℤ) := by
        push_cast; ring
      rw [this]
    simp only [sab, Pi.mul_apply, map_mul]; rw [hsplit]; ring
  rw [hsec_mul, pow_add]; ring

/-- The local formal power-series chart `D.infChart →+* PowerSeries (PowerSeries K)` at an infinity
point `(i, O)` with uniformizer `uO`. -/
noncomputable def smoothInfLocHom (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1) :
    D.infChart →+* PowerSeries (PowerSeries K) where
  toFun := D.smoothInfLocFun i huO
  map_one' := by exact D.smoothInfLocFun_one i huO
  map_zero' := by exact D.smoothInfLocFun_zero i huO
  map_add' := by exact D.smoothInfLocFun_add i huO
  map_mul' := by exact D.smoothInfLocFun_mul i huO

/-- Formula for `D.smoothInfLocHom i huO` on a quotient `D.toF ⟨s, ⟨m, hs⟩⟩ / xF^m`. -/
theorem smoothInfLocHom_eq_of_mul_xF_pow (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1)
    (r : D.infChart) {m : ℕ} {s : Fin D.g → PowerSeries E}
    (hs : s ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m)
    (hr : r.1 * D.xF ^ m = D.toF ⟨s, ⟨m, hs⟩⟩) :
    D.smoothInfLocHom i huO r * D.xInfNorm i huO ^ m = D.secInfNorm i huO m s := by
  change D.smoothInfLocFun i huO r * _ = _
  rw [D.smoothInfLocFun_eq i huO r hs hr]
  let xU : (PowerSeries (PowerSeries K))ˣ := (D.isUnit_xInfNorm i huO).unit
  have hxU_val : xU.1 = D.xInfNorm i huO := IsUnit.unit_spec _
  have hcancel : (xU⁻¹ : (PowerSeries (PowerSeries K))ˣ).1 ^ m * D.xInfNorm i huO ^ m = 1 := by
    rw [← hxU_val, ← mul_pow, Units.inv_mul xU, one_pow]
  rw [mul_assoc, hcancel, mul_one]

/-- The residue homomorphism `D.infChart →+* K` at an infinity point `(i, O)`. -/
noncomputable def smoothInfEv (i : Fin D.g) : D.infChart →+* K :=
  let huO := D.O.isUniformizer_iff_ord_eq_one.mp (Classical.choose_spec D.O.exists_isUniformizer)
  (PowerSeries.constantCoeff (R := K)).comp
    ((PowerSeries.constantCoeff (R := PowerSeries K)).comp (D.smoothInfLocHom i huO))

private theorem coeff_neg_pow_fE_mul (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1)
    {m : ℕ} {s : Fin D.g → PowerSeries E}
    (hs : s ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m) :
    (placeLaurentHom D.hE D.O huO (PowerSeries.constantCoeff (s i))).coeff
        (-((ellipticPoleDegree K * m : ℕ) : ℤ)) =
      placeEval D.hE D.O (PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹) *
        ((placeLaurentHom D.hE D.O huO D.fE).coeff (-(ellipticPoleDegree K : ℤ))) ^ m := by
  have hfE_ne : D.fE ≠ 0 := fun h0 ↦ by
    have := D.hfE_ord; rw [h0, Place.ord_zero] at this
    have := four_le_ellipticPoleDegree K; omega
  have hratio_reg : PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹ ∈ D.O.integers := by
    by_cases hs0 : PowerSeries.constantCoeff (s i) = 0
    · simp [hs0]
    · rw [D.O.mem_integers_iff_ord_nonneg,
        D.O.ord_mul hs0 (inv_ne_zero (pow_ne_zero m hfE_ne)), D.O.ord_inv, D.O.ord_pow, D.hfE_ord]
      have h1 := (hs.1 i 0 D.O (by rwa [PowerSeries.coeff_zero_eq_constantCoeff])).1 rfl
      rw [PowerSeries.coeff_zero_eq_constantCoeff] at h1
      push_cast at h1 ⊢; nlinarith
  rw [placeEval_eq_coeff_zero D.hE D.O huO hratio_reg]
  have hpow_lead : ∀ k : ℕ, ((placeLaurentHom D.hE D.O huO D.fE).coeff
      (-(ellipticPoleDegree K : ℤ))) ^ k =
      (placeLaurentHom D.hE D.O huO (D.fE ^ k)).coeff
        (-((ellipticPoleDegree K * k : ℕ) : ℤ)) := fun k ↦ by
    rw [map_pow]
    induction k with
    | zero => simp
    | succ k ih =>
      have hord_f : (placeLaurentHom D.hE D.O huO D.fE).order = -(ellipticPoleDegree K : ℤ) := by
        rw [order_placeLaurentHom D.hE D.O huO hfE_ne, D.hfE_ord]
      have hord_fk : ((placeLaurentHom D.hE D.O huO D.fE) ^ k).order =
          -((ellipticPoleDegree K * k : ℕ) : ℤ) := by
        rw [← map_pow, order_placeLaurentHom D.hE D.O huO (pow_ne_zero k hfE_ne),
          D.O.ord_pow, D.hfE_ord]; push_cast; ring
      have hlm := HahnSeries.coeff_mul_order_add_order
        ((placeLaurentHom D.hE D.O huO D.fE) ^ k) (placeLaurentHom D.hE D.O huO D.fE)
      rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hord_fk, hord_f] at hlm
      have hexp : -((ellipticPoleDegree K * k : ℕ) : ℤ) + -(ellipticPoleDegree K : ℤ) =
          -((ellipticPoleDegree K * (k + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [hexp] at hlm
      rw [pow_succ, pow_succ, hlm, ih]
  rw [hpow_lead m]
  have hprod_eq : PowerSeries.constantCoeff (s i) =
      (PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹) * D.fE ^ m := by
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hfE_ne), mul_one]
  by_cases hrat0 : PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹ = 0
  · have hs0 : PowerSeries.constantCoeff (s i) = 0 := by rw [hprod_eq, hrat0, zero_mul]
    simp [hs0]
  · have hord_rat : 0 ≤ (placeLaurentHom D.hE D.O huO
        (PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹)).order := by
      rw [order_placeLaurentHom D.hE D.O huO hrat0]
      exact D.O.mem_integers_iff_ord_nonneg.mp hratio_reg
    have hord_fm : (placeLaurentHom D.hE D.O huO (D.fE ^ m)).order =
        -((ellipticPoleDegree K * m : ℕ) : ℤ) := by
      rw [order_placeLaurentHom D.hE D.O huO (pow_ne_zero m hfE_ne), D.O.ord_pow, D.hfE_ord]
      push_cast; ring
    have hfm_ne : placeLaurentHom D.hE D.O huO (D.fE ^ m) ≠ 0 :=
      fun hz ↦ pow_ne_zero m hfE_ne ((placeLaurentHom D.hE D.O huO).injective
        (hz.trans (map_zero _).symm))
    have hratL_ne : placeLaurentHom D.hE D.O huO
        (PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹) ≠ 0 :=
      fun hz ↦ hrat0 ((placeLaurentHom D.hE D.O huO).injective (hz.trans (map_zero _).symm))
    conv_lhs => rw [hprod_eq, map_mul]
    by_cases hc0 : (placeLaurentHom D.hE D.O huO
        (PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹)).coeff 0 = 0
    · rw [hc0, zero_mul]
      have hrat_pos : 1 ≤ (placeLaurentHom D.hE D.O huO
          (PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹)).order := by
        by_contra hlt
        have h0 : (placeLaurentHom D.hE D.O huO
            (PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹)).order = 0 := by omega
        have hnz := HahnSeries.coeff_order_eq_zero.not.mpr hratL_ne
        rw [h0] at hnz; exact hnz hc0
      have hord_prod : (placeLaurentHom D.hE D.O huO
            (PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹) *
            placeLaurentHom D.hE D.O huO (D.fE ^ m)).order =
          (placeLaurentHom D.hE D.O huO
            (PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹)).order +
          (placeLaurentHom D.hE D.O huO (D.fE ^ m)).order :=
        HahnSeries.order_mul hratL_ne hfm_ne
      have hlt_ord : -((ellipticPoleDegree K * m : ℕ) : ℤ) <
          (placeLaurentHom D.hE D.O huO (PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹) *
            placeLaurentHom D.hE D.O huO (D.fE ^ m)).order := by omega
      exact HahnSeries.coeff_eq_zero_of_lt_order hlt_ord
    · have hord0 : (placeLaurentHom D.hE D.O huO
          (PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹)).order = 0 :=
        le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc0) hord_rat
      have hlm := HahnSeries.coeff_mul_order_add_order
        (placeLaurentHom D.hE D.O huO (PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹))
        (placeLaurentHom D.hE D.O huO (D.fE ^ m))
      rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hord0, hord_fm, zero_add] at hlm
      exact hlm

/-- Constant coefficient compatibility: `constantCoeff (constantCoeff (smoothInfLocHom i huO r))`
equals `D.smoothInfEv i r` (independent of the choice of uniformizer `uO`). -/
@[simp]
theorem constantCoeff_smoothInfLocHom (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1)
    (r : D.infChart) :
    PowerSeries.constantCoeff (PowerSeries.constantCoeff (D.smoothInfLocHom i huO r)) =
      D.smoothInfEv i r := by
  obtain ⟨m, s, hs, hr⟩ := r.2
  have h_eq : ∀ {uO' : E} (huO' : D.O.ord uO' = 1),
      PowerSeries.constantCoeff (PowerSeries.constantCoeff (D.smoothInfLocHom i huO' r)) =
        placeEval D.hE D.O (PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹) := by
    intro uO' huO'
    have hrel' := D.smoothInfLocHom_eq_of_mul_xF_pow i huO' r hs hr
    have h00' := congrArg (fun f : PowerSeries (PowerSeries K) ↦
      PowerSeries.constantCoeff (PowerSeries.constantCoeff f)) hrel'
    rw [map_mul, map_mul, map_pow, map_pow] at h00'
    have hx0' : PowerSeries.constantCoeff (PowerSeries.constantCoeff (D.xInfNorm i huO')) =
        (placeLaurentHom D.hE D.O huO' D.fE).coeff (-(ellipticPoleDegree K : ℤ)) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [xInfNorm, seriesLaurentToBivar, PowerSeries.coeff_zero_eq_constantCoeff,
        D.xChain_const i, HahnSeries.coeff_single_mul]
    have hs0' : PowerSeries.constantCoeff (PowerSeries.constantCoeff (D.secInfNorm i huO' m s)) =
        (placeLaurentHom D.hE D.O huO' (PowerSeries.constantCoeff (s i))).coeff
          (-((ellipticPoleDegree K * m : ℕ) : ℤ)) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [secInfNorm, seriesLaurentToBivar, PowerSeries.coeff_zero_eq_constantCoeff,
        HahnSeries.coeff_single_mul]
    have hx0'_ne : (placeLaurentHom D.hE D.O huO' D.fE).coeff
        (-(ellipticPoleDegree K : ℤ)) ≠ 0 := by
      have hfE_ne : D.fE ≠ 0 := fun h0 ↦ by
        have := D.hfE_ord; rw [h0, Place.ord_zero] at this
        have := four_le_ellipticPoleDegree K; omega
      have hord := order_placeLaurentHom D.hE D.O huO' hfE_ne; rw [D.hfE_ord] at hord
      have hne : placeLaurentHom D.hE D.O huO' D.fE ≠ 0 :=
        fun h0 ↦ hfE_ne ((placeLaurentHom D.hE D.O huO').injective (h0.trans (map_zero _).symm))
      rw [← hord]; exact HahnSeries.coeff_order_eq_zero.not.mpr hne
    rw [hx0', hs0', D.coeff_neg_pow_fE_mul i huO' hs] at h00'
    exact mul_right_cancel₀ (pow_ne_zero m hx0'_ne) h00'
  rw [h_eq huO]
  exact (h_eq (D.O.isUniformizer_iff_ord_eq_one.mp
    (Classical.choose_spec D.O.exists_isUniformizer))).symm

/-- Explicit formula for `D.smoothInfEv i r` when `r * D.xF ^ m = D.toF ⟨s, _⟩`: it equals
`placeEval D.hE D.O (constantCoeff (s i) * (D.fE ^ m)⁻¹)`. -/
theorem smoothInfEv_eq_placeEval_ratio (i : Fin D.g) (r : D.infChart)
    {m : ℕ} {s : Fin D.g → PowerSeries E}
    (hs : s ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m)
    (hr : r.1 * D.xF ^ m = D.toF ⟨s, ⟨m, hs⟩⟩) :
    D.smoothInfEv i r = placeEval D.hE D.O (PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹) := by
  let huO := D.O.isUniformizer_iff_ord_eq_one.mp (Classical.choose_spec D.O.exists_isUniformizer)
  rw [← D.constantCoeff_smoothInfLocHom i huO r]
  have hrel := D.smoothInfLocHom_eq_of_mul_xF_pow i huO r hs hr
  have h00 := congrArg (fun f : PowerSeries (PowerSeries K) ↦
    PowerSeries.constantCoeff (PowerSeries.constantCoeff f)) hrel
  rw [map_mul, map_mul, map_pow, map_pow] at h00
  have hx0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff (D.xInfNorm i huO)) =
      (placeLaurentHom D.hE D.O huO D.fE).coeff (-(ellipticPoleDegree K : ℤ)) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [xInfNorm, seriesLaurentToBivar, PowerSeries.coeff_zero_eq_constantCoeff,
      D.xChain_const i, HahnSeries.coeff_single_mul]
  have hs0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff (D.secInfNorm i huO m s)) =
      (placeLaurentHom D.hE D.O huO (PowerSeries.constantCoeff (s i))).coeff
        (-((ellipticPoleDegree K * m : ℕ) : ℤ)) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [secInfNorm, seriesLaurentToBivar, PowerSeries.coeff_zero_eq_constantCoeff,
      HahnSeries.coeff_single_mul]
  have hx0_ne : (placeLaurentHom D.hE D.O huO D.fE).coeff (-(ellipticPoleDegree K : ℤ)) ≠ 0 := by
    have hfE_ne : D.fE ≠ 0 := fun h0 ↦ by
      have := D.hfE_ord; rw [h0, Place.ord_zero] at this
      have := four_le_ellipticPoleDegree K; omega
    have hord := order_placeLaurentHom D.hE D.O huO hfE_ne; rw [D.hfE_ord] at hord
    have hne : placeLaurentHom D.hE D.O huO D.fE ≠ 0 :=
      fun h0 ↦ hfE_ne ((placeLaurentHom D.hE D.O huO).injective (h0.trans (map_zero _).symm))
    rw [← hord]; exact HahnSeries.coeff_order_eq_zero.not.mpr hne
  rw [hx0, hs0, D.coeff_neg_pow_fE_mul i huO hs] at h00
  exact mul_right_cancel₀ (pow_ne_zero m hx0_ne) h00

/-- Compatibility of `smoothInfLocHom` with `PowerSeries K` scalars. -/
theorem smoothInfLocHom_powerSeries (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1)
    (c : PowerSeries K) :
    D.smoothInfLocHom i huO
      ⟨algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K c),
        ⟨0, (algebraMap (PowerSeries K) (twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g) c).1,
          D.algebraMap_mem_twistedChainSectionSpace_zero c,
          by
            rw [pow_zero, mul_one]
            exact (twistedChainRingToField_algebraMap D.hE D.O D.hup D.huq D.he D.u₀ c).symm⟩⟩ =
      PowerSeries.map PowerSeries.C c := by
  have h0_eq : algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K c) * D.xF ^ 0 =
      D.toF ⟨(algebraMap (PowerSeries K)
          (twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g) c).1,
        ⟨0, D.algebraMap_mem_twistedChainSectionSpace_zero c⟩⟩ := by
    rw [pow_zero, mul_one]
    exact (twistedChainRingToField_algebraMap D.hE D.O D.hup D.huq D.he D.u₀ c).symm
  have hrel := D.smoothInfLocHom_eq_of_mul_xF_pow i huO
    ⟨algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K c),
      ⟨0, (algebraMap (PowerSeries K) (twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g) c).1,
        D.algebraMap_mem_twistedChainSectionSpace_zero c, h0_eq⟩⟩
    (D.algebraMap_mem_twistedChainSectionSpace_zero c) h0_eq
  rw [pow_zero (D.xInfNorm i huO), mul_one] at hrel
  rw [hrel]
  ext n k
  simp only [secInfNorm, seriesLaurentToBivar, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_map, mul_zero, Nat.cast_zero, HahnSeries.coeff_single_mul, sub_zero,
    one_mul, PowerSeries.coeff_C]
  change (placeLaurentHom D.hE D.O huO
    (PowerSeries.coeff n (PowerSeries.map (algebraMap K E) c))).coeff (k : ℤ) = _
  rw [PowerSeries.coeff_map, AlgHom.commutes, HahnSeries.algebraMap_apply',
    PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
    HahnSeries.coeff_single]
  by_cases hk : k = 0
  · subst hk; simp
  · have hne : (k : ℤ) ≠ 0 := by omega
    simp only [hk, hne, ↓reduceIte]

/-- Characterization of `placeSpecRes Q` on `D.infChart` when `D.spec Q = .smooth i D.O`:
it agrees with `D.smoothInfEv i`. -/
theorem placeSpecRes_inf_of_spec_inf {Q : Place (LaurentSeries K) D.F} {i : Fin D.g}
    (hQ : D.spec Q = .smooth i D.O) :
    ∃ hxinv : D.xF⁻¹ ∈ placeSpecSubring D.isFunctionField Q,
      ∀ r : D.infChart,
        placeSpecRes D.isFunctionField Q ⟨r.1, D.infChart_le_placeSpecSubring hxinv r.2⟩ =
          D.smoothInfEv i r := by
  have _ : FiniteDimensional (LaurentSeries K) Q.ResidueField :=
    Q.finiteDimensional_residueField D.isFunctionField
  obtain ⟨hx, hsep1⟩ := D.spec_smooth_O_iff.mp hQ
  have hxinv : D.xF⁻¹ ∈ placeSpecSubring D.isFunctionField Q :=
    ((placeSpecSubring D.isFunctionField Q).mem_or_inv_mem D.xF).resolve_left hx
  refine ⟨hxinv, fun r ↦ ?_⟩
  obtain ⟨m, s, hs, hr⟩ := r.2
  let c : K := D.smoothInfEv i r
  have hc_eq : c = placeEval D.hE D.O (PowerSeries.constantCoeff (s i) * (D.fE ^ m)⁻¹) :=
    D.smoothInfEv_eq_placeEval_ratio i r hs hr
  have hxinv_res0 : placeSpecRes D.isFunctionField Q ⟨D.xF⁻¹, hxinv⟩ = 0 := by
    by_contra hne
    have hunit : IsUnit (⟨D.xF⁻¹, hxinv⟩ : placeSpecSubring D.isFunctionField Q) := by
      by_contra hnu
      have hmem : (⟨D.xF⁻¹, hxinv⟩ : placeSpecSubring D.isFunctionField Q) ∈
          IsLocalRing.maximalIdeal (placeSpecSubring D.isFunctionField Q) :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have hker : placeSpecRes D.isFunctionField Q ⟨D.xF⁻¹, hxinv⟩ = 0 := by
        have h1 : (⟨placeResidue Q hxinv.1, hxinv.2⟩ : laurentExtValSubring K Q.ResidueField) ∈
            IsLocalRing.maximalIdeal (laurentExtValSubring K Q.ResidueField) := by
          by_contra hnu'
          have hu' : IsUnit (⟨placeResidue Q hxinv.1, hxinv.2⟩ :
              laurentExtValSubring K Q.ResidueField) := by
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hnu'; exact hnu'
          have hfinv : D.xF ∈ placeSpecSubring D.isFunctionField Q := by
            have hres_ne : placeResidue Q hxinv.1 ≠ 0 := fun h0 ↦ by
              obtain ⟨u, hu⟩ := hu'
              have h1 := congrArg (fun z : laurentExtValSubring K Q.ResidueField ↦ z.1)
                (Units.mul_inv u)
              change u.1.1 * (u⁻¹ : (laurentExtValSubring K Q.ResidueField)ˣ).1.1 = 1 at h1
              rw [hu] at h1; change placeResidue Q hxinv.1 * _ = 1 at h1
              rw [h0, zero_mul] at h1; exact zero_ne_one h1
            have hx_Q : D.xF ∈ Q.integers := by
              have huQ : IsUnit (⟨D.xF⁻¹, hxinv.1⟩ : Q.integers) := by
                by_contra hnuQ
                exact hres_ne ((IsLocalRing.residue_eq_zero_iff _).mpr
                  ((IsLocalRing.mem_maximalIdeal _).mpr hnuQ))
              obtain ⟨u, hu⟩ := huQ
              have hinv_eq : (u⁻¹ : Q.integersˣ).1.1 = D.xF := by
                have h1 := congrArg (fun z : Q.integers ↦ z.1) (Units.mul_inv u)
                change u.1.1 * (u⁻¹ : Q.integersˣ).1.1 = 1 at h1
                rw [hu] at h1
                have h2 := congrArg (fun z : D.F ↦ D.xF * z) h1
                simp only [mul_one, ← mul_assoc, mul_inv_cancel₀ D.xF_ne_zero, one_mul] at h2
                exact h2
              exact hinv_eq ▸ (u⁻¹ : Q.integersˣ).1.2
            refine ⟨hx_Q, ?_⟩
            obtain ⟨u, hu⟩ := hu'
            have hinv_res : placeResidue Q hx_Q =
                (u⁻¹ : (laurentExtValSubring K Q.ResidueField)ˣ).1.1 := by
              have h1 : placeResidue Q hxinv.1 * placeResidue Q hx_Q = 1 := by
                change IsLocalRing.residue Q.integers ⟨D.xF⁻¹, hxinv.1⟩ *
                  IsLocalRing.residue Q.integers ⟨D.xF, hx_Q⟩ = 1
                rw [← map_mul, show (⟨D.xF⁻¹, hxinv.1⟩ : Q.integers) * ⟨D.xF, hx_Q⟩ = 1 from
                  Subtype.ext (inv_mul_cancel₀ D.xF_ne_zero), map_one]
              have h2 := congrArg (fun z : laurentExtValSubring K Q.ResidueField ↦ z.1)
                (Units.mul_inv u)
              change u.1.1 * (u⁻¹ : (laurentExtValSubring K Q.ResidueField)ˣ).1.1 = 1 at h2
              rw [hu] at h2; change placeResidue Q hxinv.1 * _ = 1 at h2
              exact mul_left_cancel₀ hres_ne (h1.trans h2.symm)
            exact hinv_res ▸ (u⁻¹ : (laurentExtValSubring K Q.ResidueField)ˣ).1.2
          exact hx hfinv
        have := (laurentExtResidue_eq_zero_iff (K := K) (M := Q.ResidueField)
          ⟨placeResidue Q hxinv.1, hxinv.2⟩)
        have hpos_or_zero : placeResidue Q hxinv.1 = 0 ∨
            0 < laurentExtVal (K := K) (placeResidue Q hxinv.1) := by
          by_cases h0 : placeResidue Q hxinv.1 = 0
          · exact Or.inl h0
          · right
            have hnn := (mem_laurentExtValSubring_iff (K := K) (M := Q.ResidueField) _).mp hxinv.2
            by_contra hle
            have hv0 : laurentExtVal (K := K) (placeResidue Q hxinv.1) = 0 := le_antisymm
              (not_lt.mp hle) (hnn.resolve_left h0)
            have hinv_mem : (placeResidue Q hxinv.1)⁻¹ ∈ laurentExtValSubring K Q.ResidueField := by
              rw [mem_laurentExtValSubring_iff, laurentExtVal_inv, hv0, neg_zero]
              exact Or.inr le_rfl
            have hu' : IsUnit (⟨placeResidue Q hxinv.1, hxinv.2⟩ :
                laurentExtValSubring K Q.ResidueField) :=
              isUnit_iff_exists_inv.mpr ⟨⟨_, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
            exact ((IsLocalRing.mem_maximalIdeal _).mp h1) hu'
        exact this.mpr hpos_or_zero
      exact hne hker
    obtain ⟨u, hu⟩ := hunit
    have hinv_eq : (u⁻¹ : (placeSpecSubring D.isFunctionField Q)ˣ).1.1 = D.xF := by
      have h1 := congrArg (fun z : placeSpecSubring D.isFunctionField Q ↦ z.1) (Units.mul_inv u)
      change u.1.1 * (u⁻¹ : (placeSpecSubring D.isFunctionField Q)ˣ).1.1 = 1 at h1
      rw [hu] at h1
      have h2 := congrArg (fun z : D.F ↦ D.xF * z) h1
      simp only [mul_one, ← mul_assoc, mul_inv_cancel₀ D.xF_ne_zero, one_mul] at h2; exact h2
    exact hx (hinv_eq ▸ (u⁻¹ : (placeSpecSubring D.isFunctionField Q)ˣ).1.2)
  let cF : D.F := algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C c))
  let diffF : D.F := D.sepRatio i * (r.1 - cF)
  have hcF_mem : cF ∈ D.infChart :=
    ⟨0, (algebraMap (PowerSeries K) (twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g)
      (PowerSeries.C c)).1, D.algebraMap_mem_twistedChainSectionSpace_zero (PowerSeries.C c),
      by rw [pow_zero, mul_one]; exact (twistedChainRingToField_algebraMap _ _ _ _ _ _ _).symm⟩
  let d0 : ℕ := ellipticPoleDegree K
  have hd0_pos : 1 ≤ d0 := by have := four_le_ellipticPoleDegree K; omega
  let diffSec : Fin D.g → PowerSeries E := fun k ↦
    D.sepSec i k * (s k - PowerSeries.C (algebraMap K E c) * D.xChain k ^ m)
  have hpow_mem : ∀ k : ℕ, (fun j ↦ D.xChain j ^ k) ∈
      twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g k := fun k ↦ by
    induction k with
    | zero =>
      simpa using PaperLib.AlgebraicGeometry.one_mem_twistedChainSectionSpace
        D.hE D.O D.hup D.huq D.he D.u₀ D.g
    | succ k ih =>
      simpa [pow_succ] using mul_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀
        ih D.xChain_mem
  have hdiffSec_mem : diffSec ∈
      twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g (m + 1) := by
    have hsmul : (fun k ↦ PowerSeries.C (algebraMap K E c) * D.xChain k ^ m) ∈
        twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m := by
      have h1 := (twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m).smul_mem
        (PowerSeries.C c) (hpow_mem m)
      have heq : PowerSeries.C c • (fun j ↦ D.xChain j ^ m) =
          (fun k ↦ PowerSeries.C (algebraMap K E c) * D.xChain k ^ m) := by
        funext k; change PowerSeries.map (algebraMap K E) (PowerSeries.C c) * _ = _
        rw [PowerSeries.map_C]
      rwa [heq] at h1
    have hsub := (twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m).sub_mem hs hsmul
    have hmul := mul_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀
      (D.sepSec_mem i) hsub
    rwa [add_comm 1 m] at hmul
  have hdiffF_eq : diffF * D.xF ^ (m + 1) = D.toF ⟨diffSec, ⟨m + 1, hdiffSec_mem⟩⟩ := by
    have hring : (⟨diffSec, ⟨m + 1, hdiffSec_mem⟩⟩ : twistedChainRing _ _ _ _ _ _ _) =
        ⟨D.sepSec i, ⟨1, D.sepSec_mem i⟩⟩ *
          (⟨s, ⟨m, hs⟩⟩ - algebraMap (PowerSeries K) _ (PowerSeries.C c) *
            ⟨D.xChain, ⟨1, D.xChain_mem⟩⟩ ^ m) := by
      apply Subtype.ext; funext k
      change D.sepSec i k * (s k - PowerSeries.C (algebraMap K E c) * D.xChain k ^ m) =
        D.sepSec i k *
          (s k - PowerSeries.map (algebraMap K E) (PowerSeries.C c) * D.xChain k ^ m)
      rw [PowerSeries.map_C]
    rw [hring, RingHom.map_mul, RingHom.map_sub, RingHom.map_mul, RingHom.map_pow,
      twistedChainRingToField_algebraMap]
    change (D.sepRatio i * (r.1 - cF)) * D.xF ^ (m + 1) =
      D.toF ⟨D.sepSec i, ⟨1, D.sepSec_mem i⟩⟩ * (D.toF ⟨s, ⟨m, hs⟩⟩ - cF * D.xF ^ m)
    have hr' : r.1 * D.xF ^ m = D.toF ⟨s, ⟨m, hs⟩⟩ := hr
    rw [← hr', pow_succ]
    change D.toF ⟨D.sepSec i, ⟨1, D.sepSec_mem i⟩⟩ * D.xF⁻¹ * (r.1 - cF) * (D.xF ^ m * D.xF) =
      D.toF ⟨D.sepSec i, ⟨1, D.sepSec_mem i⟩⟩ * (r.1 * D.xF ^ m - cF * D.xF ^ m)
    have h1 : D.xF⁻¹ * D.xF = 1 := inv_mul_cancel₀ D.xF_ne_zero
    calc D.toF ⟨D.sepSec i, ⟨1, D.sepSec_mem i⟩⟩ * D.xF⁻¹ * (r.1 - cF) * (D.xF ^ m * D.xF)
        = D.toF ⟨D.sepSec i, ⟨1, D.sepSec_mem i⟩⟩ * (D.xF⁻¹ * D.xF) *
            (r.1 * D.xF ^ m - cF * D.xF ^ m) := by ring
      _ = _ := by rw [h1, mul_one]
  let powSec : Fin D.g → PowerSeries E := fun k ↦ diffSec k ^ d0
  have hpowSec_mem : powSec ∈
      twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g (d0 * (m + 1)) := by
    have hpow : ∀ n : ℕ, (fun k ↦ diffSec k ^ n) ∈
        twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g (n * (m + 1)) := fun n ↦ by
      induction n with
      | zero =>
        simpa using PaperLib.AlgebraicGeometry.one_mem_twistedChainSectionSpace
          D.hE D.O D.hup D.huq D.he D.u₀ D.g
      | succ n ih =>
        have h := mul_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ ih hdiffSec_mem
        rwa [Nat.succ_mul]
    exact hpow d0
  have hpowSec_const_mem : (fun k ↦ PowerSeries.constantCoeff (powSec k)) ∈
      chainSpecialSpace D.hE D.O D.hup D.huq D.g (d0 * (m + 1) - 1) := by
    have hcs := constantCoeff_mem_chainSpecialSpace_of_twisted D.hE D.O D.hup D.huq D.he D.u₀
      hpowSec_mem
    refine ⟨fun k ↦ ?_, hcs.2⟩
    by_cases hki : k = i
    · subst hki
      by_cases h0 : PowerSeries.constantCoeff (powSec k) = 0
      · dsimp only; rw [h0]; exact (riemannRochSpace _).zero_mem
      · dsimp only; rw [mem_riemannRochSpace_iff_neg_le_ord h0]
        intro Q
        by_cases hQO : Q = D.O
        · subst hQO
          rw [coeff_zsmul_divisor, WeilDivisor.coeff_ofPoint_self, mul_one]
          have hdiff0 : PowerSeries.constantCoeff (diffSec k) =
              D.fE * (PowerSeries.constantCoeff (s k) - algebraMap K E c * D.fE ^ m) := by
            simp [diffSec, D.sepSec_const k k, D.xChain_const k]
          have hdiff_ne : PowerSeries.constantCoeff (diffSec k) ≠ 0 := fun hz ↦ h0 (by
            simp [powSec, hz, zero_pow (by omega : d0 ≠ 0)])
          have hsub_ne : PowerSeries.constantCoeff (s k) - algebraMap K E c * D.fE ^ m ≠ 0 :=
            fun hz ↦ hdiff_ne (by rw [hdiff0, hz, mul_zero])
          have hfE_ne : D.fE ≠ 0 := fun hz ↦ hdiff_ne (by rw [hdiff0, hz, zero_mul])
          have hord_sub : -((d0 * m : ℕ) : ℤ) + 1 ≤
              D.O.ord (PowerSeries.constantCoeff (s k) - algebraMap K E c * D.fE ^ m) := by
            let uO := Classical.choose D.O.exists_isUniformizer
            let huO := D.O.isUniformizer_iff_ord_eq_one.mp
              (Classical.choose_spec D.O.exists_isUniformizer)
            have hrat_eq : (PowerSeries.constantCoeff (s k) - algebraMap K E c * D.fE ^ m) *
                (D.fE ^ m)⁻¹ = PowerSeries.constantCoeff (s k) * (D.fE ^ m)⁻¹ -
                  algebraMap K E c := by
              rw [sub_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hfE_ne), mul_one]
            have hrat_reg : PowerSeries.constantCoeff (s k) * (D.fE ^ m)⁻¹ ∈ D.O.integers := by
              by_cases hs0 : PowerSeries.constantCoeff (s k) = 0
              · simp [hs0]
              · rw [D.O.mem_integers_iff_ord_nonneg,
                  D.O.ord_mul hs0 (inv_ne_zero (pow_ne_zero m hfE_ne)), D.O.ord_inv,
                  D.O.ord_pow, D.hfE_ord]
                have h1 := (hs.1 k 0 D.O (by rwa [PowerSeries.coeff_zero_eq_constantCoeff])).1 rfl
                rw [PowerSeries.coeff_zero_eq_constantCoeff] at h1
                push_cast at h1 ⊢; nlinarith
            have hsub_rat_reg : PowerSeries.constantCoeff (s k) * (D.fE ^ m)⁻¹ -
                algebraMap K E c ∈ D.O.integers :=
              sub_mem hrat_reg (D.O.algebraMap_mem_integers c)
            have hsub_rat_ev0 : (placeLaurentHom D.hE D.O huO
                (PowerSeries.constantCoeff (s k) * (D.fE ^ m)⁻¹ -
                  algebraMap K E c)).coeff 0 = 0 := by
              rw [map_sub, HahnSeries.coeff_sub, ← placeEval_eq_coeff_zero D.hE D.O huO hrat_reg,
                ← hc_eq, AlgHom.commutes]
              rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
                HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single_same,
                sub_self]
            have hrat_ne : PowerSeries.constantCoeff (s k) * (D.fE ^ m)⁻¹ -
                algebraMap K E c ≠ 0 := by
              rw [← hrat_eq]; exact mul_ne_zero hsub_ne (inv_ne_zero (pow_ne_zero m hfE_ne))
            have hord_pos : 1 ≤ D.O.ord (PowerSeries.constantCoeff (s k) * (D.fE ^ m)⁻¹ -
                algebraMap K E c) := by
              have hnn := D.O.mem_integers_iff_ord_nonneg.mp hsub_rat_reg
              by_contra hlt
              have hord0 : D.O.ord (PowerSeries.constantCoeff (s k) * (D.fE ^ m)⁻¹ -
                  algebraMap K E c) = 0 := by omega
              have h1 := order_placeLaurentHom D.hE D.O huO hrat_ne
              rw [hord0] at h1
              have hne : placeLaurentHom D.hE D.O huO
                  (PowerSeries.constantCoeff (s k) * (D.fE ^ m)⁻¹ - algebraMap K E c) ≠ 0 :=
                fun hz ↦ hrat_ne ((placeLaurentHom D.hE D.O huO).injective
                  (hz.trans (map_zero _).symm))
              have hlead : (placeLaurentHom D.hE D.O huO
                  (PowerSeries.constantCoeff (s k) * (D.fE ^ m)⁻¹ -
                    algebraMap K E c)).coeff 0 ≠ 0 := by
                rw [← h1]; exact HahnSeries.coeff_order_eq_zero.not.mpr hne
              exact hlead hsub_rat_ev0
            rw [← hrat_eq, D.O.ord_mul hsub_ne (inv_ne_zero (pow_ne_zero m hfE_ne)),
              D.O.ord_inv, D.O.ord_pow, D.hfE_ord] at hord_pos
            push_cast; nlinarith
          have hord_pow : D.O.ord (PowerSeries.constantCoeff (powSec k)) =
              (d0 : ℤ) * (-(d0 : ℤ) +
                D.O.ord (PowerSeries.constantCoeff (s k) - algebraMap K E c * D.fE ^ m)) := by
            simp only [powSec, map_pow, D.O.ord_pow, hdiff0, D.O.ord_mul hfE_ne hsub_ne,
              D.hfE_ord]
            rfl
          rw [hord_pow]
          have hle1 : 1 ≤ d0 * (m + 1) := by nlinarith
          have hcast : ((ellipticPoleDegree K * (d0 * (m + 1) - 1) : ℕ) : ℤ) =
              (d0 : ℤ) * ((d0 : ℤ) * ((m : ℤ) + 1) - 1) := by
            change ((d0 * (d0 * (m + 1) - 1) : ℕ) : ℤ) = _
            rw [Nat.cast_mul, Nat.cast_sub hle1]; push_cast; ring
          rw [hcast]
          push_cast at hord_sub
          nlinarith
        · have h1 := (mem_riemannRochSpace_iff_neg_le_ord h0).mp (hcs.1 k) Q
          change -((((ellipticPoleDegree K * (d0 * (m + 1) : ℕ) : ℕ) : ℤ) •
            WeilDivisor.ofPoint D.O).coeff Q) ≤ _ at h1
          change -((((ellipticPoleDegree K * (d0 * (m + 1) - 1) : ℕ) : ℤ) •
            WeilDivisor.ofPoint D.O).coeff Q) ≤ _
          rw [coeff_zsmul_divisor, WeilDivisor.coeff_ofPoint_of_ne hQO, mul_zero, neg_zero] at h1 ⊢
          exact h1
    · have h0 : PowerSeries.constantCoeff (powSec k) = 0 := by
        simp [powSec, diffSec, D.sepSec_const i k, hki, zero_pow (by omega : d0 ≠ 0)]
      dsimp only; rw [h0]; exact (riemannRochSpace _).zero_mem
  have hM1 : 1 ≤ d0 * (m + 1) - 1 := by
    have hd4 : 4 ≤ d0 := four_le_ellipticPoleDegree K
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hmul : 4 ≤ d0 * (m + 1) := by nlinarith
    omega
  obtain ⟨lowSec, hlow_mem, hlow_const⟩ :=
    exists_twistedChainSection_lift D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq D.he D.u₀
      hM1 hpowSec_const_mem
  have hlow_mem' := twistedChainSectionSpace_mono D.hE D.O D.hup D.huq D.he D.u₀
    (show d0 * (m + 1) - 1 ≤ d0 * (m + 1) by omega) hlow_mem
  let remSec : Fin D.g → PowerSeries E := fun k ↦ powSec k - lowSec k
  have hrem_mem := (twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g
    (d0 * (m + 1))).sub_mem hpowSec_mem hlow_mem'
  have hrem_const0 : ∀ k : Fin D.g, PowerSeries.constantCoeff (remSec k) = 0 := fun k ↦ by
    simp [remSec, hlow_const k]
  obtain ⟨shiftSec, hshift_mem, hshift_eq⟩ :=
    exists_shift_of_constantCoeff_eq_zero_twisted D.hE D.O D.hup D.huq D.he D.u₀ hrem_mem
      hrem_const0
  let tF : D.F := algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K PowerSeries.X)
  let shiftInf : D.F := D.toF ⟨shiftSec, ⟨d0 * (m + 1), hshift_mem⟩⟩ * (D.xF ^ (d0 * (m + 1)))⁻¹
  let lowInf : D.F := D.toF ⟨lowSec, ⟨d0 * (m + 1) - 1, hlow_mem⟩⟩ *
    (D.xF ^ (d0 * (m + 1) - 1))⁻¹
  have hshift_inf : shiftInf ∈ D.infChart :=
    ⟨d0 * (m + 1), shiftSec, hshift_mem, by
      change D.toF ⟨shiftSec, ⟨d0 * (m + 1), hshift_mem⟩⟩ * (D.xF ^ (d0 * (m + 1)))⁻¹ *
        D.xF ^ (d0 * (m + 1)) = D.toF ⟨shiftSec, ⟨d0 * (m + 1), hshift_mem⟩⟩
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ D.xF_ne_zero), mul_one]⟩
  have hlow_inf : lowInf ∈ D.infChart :=
    ⟨d0 * (m + 1) - 1, lowSec, hlow_mem, by
      change D.toF ⟨lowSec, ⟨d0 * (m + 1) - 1, hlow_mem⟩⟩ * (D.xF ^ (d0 * (m + 1) - 1))⁻¹ *
        D.xF ^ (d0 * (m + 1) - 1) = D.toF ⟨lowSec, ⟨d0 * (m + 1) - 1, hlow_mem⟩⟩
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ D.xF_ne_zero), mul_one]⟩
  have hpow_eq : diffF ^ d0 = tF * shiftInf + lowInf * D.xF⁻¹ := by
    have hmul_pow : diffF ^ d0 * D.xF ^ (d0 * (m + 1)) =
        D.toF ⟨powSec, ⟨d0 * (m + 1), hpowSec_mem⟩⟩ := by
      have hring : (⟨powSec, ⟨d0 * (m + 1), hpowSec_mem⟩⟩ : twistedChainRing _ _ _ _ _ _ _) =
          ⟨diffSec, ⟨m + 1, hdiffSec_mem⟩⟩ ^ d0 := by
        apply Subtype.ext; funext k; simp [powSec]
      rw [hring, RingHom.map_pow, ← hdiffF_eq, mul_pow diffF (D.xF ^ (m + 1)) d0,
        ← pow_mul, mul_comm (m + 1) d0]
    have hring2 : (⟨powSec, ⟨d0 * (m + 1), hpowSec_mem⟩⟩ : twistedChainRing _ _ _ _ _ _ _) =
        algebraMap (PowerSeries K) _ PowerSeries.X * ⟨shiftSec, ⟨d0 * (m + 1), hshift_mem⟩⟩ +
        ⟨lowSec, ⟨d0 * (m + 1) - 1, hlow_mem⟩⟩ := by
      apply Subtype.ext; funext k
      have hk := congrFun hshift_eq k
      change powSec k - lowSec k = PowerSeries.map (algebraMap K E) PowerSeries.X * shiftSec k at hk
      change powSec k = PowerSeries.map (algebraMap K E) PowerSeries.X * shiftSec k + lowSec k
      rw [← hk]; ring
    have hF2 := congrArg D.toF hring2
    rw [RingHom.map_add, RingHom.map_mul, twistedChainRingToField_algebraMap] at hF2
    have hxpow_ne : D.xF ^ (d0 * (m + 1)) ≠ 0 := pow_ne_zero _ D.xF_ne_zero
    apply mul_right_cancel₀ hxpow_ne
    rw [hmul_pow, hF2, add_mul]
    congr 1
    · symm
      change tF * (D.toF ⟨shiftSec, ⟨d0 * (m + 1), hshift_mem⟩⟩ *
        (D.xF ^ (d0 * (m + 1)))⁻¹) * D.xF ^ (d0 * (m + 1)) = _
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hxpow_ne, mul_one]
    · have hexp : d0 * (m + 1) = (d0 * (m + 1) - 1) + 1 := by
        have := four_le_ellipticPoleDegree K; omega
      simp only [lowInf]
      have hxp : D.xF ^ (d0 * (m + 1)) = D.xF ^ (d0 * (m + 1) - 1) * D.xF := by
        conv_lhs => rw [hexp]
        rw [pow_succ]
      rw [hxp]
      have h1 : D.xF⁻¹ * D.xF = 1 := inv_mul_cancel₀ D.xF_ne_zero
      have h2 : (D.xF ^ (d0 * (m + 1) - 1))⁻¹ * D.xF ^ (d0 * (m + 1) - 1) = 1 :=
        inv_mul_cancel₀ (pow_ne_zero _ D.xF_ne_zero)
      calc D.toF ⟨lowSec, ⟨d0 * (m + 1) - 1, hlow_mem⟩⟩
          = D.toF ⟨lowSec, ⟨d0 * (m + 1) - 1, hlow_mem⟩⟩ * 1 * 1 := by ring
        _ = D.toF ⟨lowSec, ⟨d0 * (m + 1) - 1, hlow_mem⟩⟩ *
              ((D.xF ^ (d0 * (m + 1) - 1))⁻¹ * D.xF ^ (d0 * (m + 1) - 1)) *
              (D.xF⁻¹ * D.xF) := by rw [h1, h2]
        _ = _ := by ring
  have hdiff_sub : diffF ∈ placeSpecSubring D.isFunctionField Q :=
    mul_mem (D.infChart_le_placeSpecSubring hxinv (D.sepRatio_mem_infChart i))
      (sub_mem (D.infChart_le_placeSpecSubring hxinv r.2)
        (D.infChart_le_placeSpecSubring hxinv hcF_mem))
  have hres_pow0 : (placeSpecRes D.isFunctionField Q ⟨diffF, hdiff_sub⟩) ^ d0 = 0 := by
    have hsub_eq : (⟨diffF, hdiff_sub⟩ : placeSpecSubring D.isFunctionField Q) ^ d0 =
        ⟨tF, algebraMap_powerSeries_mem_placeSpecSubring D.isFunctionField Q PowerSeries.X⟩ *
          ⟨shiftInf, D.infChart_le_placeSpecSubring hxinv hshift_inf⟩ +
        ⟨lowInf, D.infChart_le_placeSpecSubring hxinv hlow_inf⟩ * ⟨D.xF⁻¹, hxinv⟩ :=
      Subtype.ext hpow_eq
    rw [← map_pow, hsub_eq, map_add, map_mul, map_mul,
      placeSpecRes_powerSeries D.isFunctionField Q PowerSeries.X, PowerSeries.constantCoeff_X,
      zero_mul, hxinv_res0, mul_zero, add_zero]
  have hres_diff0 : placeSpecRes D.isFunctionField Q ⟨diffF, hdiff_sub⟩ = 0 :=
    eq_zero_of_pow_eq_zero hres_pow0
  have hsub_diff : (⟨diffF, hdiff_sub⟩ : placeSpecSubring D.isFunctionField Q) =
      ⟨D.sepRatio i, D.infChart_le_placeSpecSubring hxinv (D.sepRatio_mem_infChart i)⟩ *
        (⟨r.1, D.infChart_le_placeSpecSubring hxinv r.2⟩ -
          ⟨cF, algebraMap_powerSeries_mem_placeSpecSubring D.isFunctionField Q
            (PowerSeries.C c)⟩) := Subtype.ext rfl
  rw [hsub_diff, map_mul, map_sub, hsep1, one_mul,
    placeSpecRes_powerSeries D.isFunctionField Q (PowerSeries.C c),
    PowerSeries.constantCoeff_C, sub_eq_zero] at hres_diff0
  exact hres_diff0

/-- **Smooth infinity Krull divisibility**: at every infinity point `(i, O)`, formal divisibility
in `PowerSeries (PowerSeries K)` descends to the local ring of `D.infChart` at
`ker (D.smoothInfEv i)`. -/
theorem smooth_inf_krull_div (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1)
    {a s : D.infChart} {qhat : PowerSeries (PowerSeries K)}
    (hdiv : D.smoothInfLocHom i huO a = qhat * D.smoothInfLocHom i huO s) :
    ∃ b c : D.infChart, D.smoothInfEv i c ≠ 0 ∧ c * a = b * s := by
  classical
  have : IsNoetherianRing D.infChart := D.isNoetherianRing_infChart
  have hps_sec : ∀ c : PowerSeries K,
      (algebraMap (PowerSeries K) (twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g) c).1 ∈
        twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g 0 :=
    D.algebraMap_mem_twistedChainSectionSpace_zero
  have hps_mem : ∀ c : PowerSeries K,
      algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K c) ∈ D.infChart := fun c ↦
    ⟨0, (algebraMap (PowerSeries K) (twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g) c).1,
      hps_sec c,
      by rw [pow_zero, mul_one]
         exact (twistedChainRingToField_algebraMap D.hE D.O D.hup D.huq D.he D.u₀ c).symm⟩
  let tA : D.infChart := ⟨algebraMap (LaurentSeries K) D.F
    (HahnSeries.ofPowerSeries ℤ K PowerSeries.X), hps_mem PowerSeries.X⟩
  have htA : D.smoothInfLocHom i huO tA = PowerSeries.X := by
    rw [D.smoothInfLocHom_powerSeries i huO PowerSeries.X, PowerSeries.map_X]
  have hconst : ∀ c : K, ∃ a : D.infChart,
      D.smoothInfLocHom i huO a = PowerSeries.C (PowerSeries.C c) := fun c ↦
    ⟨⟨algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C c)),
      hps_mem (PowerSeries.C c)⟩, by
      rw [D.smoothInfLocHom_powerSeries i huO (PowerSeries.C c), PowerSeries.map_C]⟩
  have hlift_single : ∀ (m : ℕ) (hm : 1 ≤ m) (f : E),
      f ∈ riemannRochSpace (((ellipticPoleDegree K * m : ℕ) : ℤ) • WeilDivisor.ofPoint D.O) →
      (f = 0 ∨ 1 ≤ D.p.ord f) → (f = 0 ∨ 1 ≤ D.q.ord f) →
      ∃ sec : Fin D.g → PowerSeries E,
        sec ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m ∧
        ∀ k : Fin D.g, PowerSeries.constantCoeff (sec k) = if k = i then f else 0 := by
    intro m hm f hf hfp hfq
    have hval0 : ∀ (Q : Place K E) {uQ : E} (huQ : Q.ord uQ = 1),
        (f = 0 ∨ 1 ≤ Q.ord f) → (placeLaurentHom D.hE Q huQ f).coeff 0 = 0 := by
      intro Q uQ huQ h1
      rcases h1 with rfl | hpos
      · simp
      · exact coeff_placeLaurentHom_eq_zero_of_lt_ord D.hE Q huQ
          (fun h0 ↦ by rw [h0, Place.ord_zero] at hpos; omega) (by omega)
    have hspec : (fun k : Fin D.g ↦ if k = i then f else 0) ∈
        chainSpecialSpace D.hE D.O D.hup D.huq D.g m := by
      refine ⟨fun k ↦ by dsimp only; split_ifs; exacts [hf, (riemannRochSpace _).zero_mem],
        fun j hj ↦ ?_⟩
      by_cases hji : (⟨j, by omega⟩ : Fin D.g) = i
      · have hj1 : (⟨j + 1, hj⟩ : Fin D.g) ≠ i := fun h ↦ by
          have := congrArg Fin.val (hji.trans h.symm); dsimp at this; omega
        simp only [hji, hj1, ↓reduceIte, map_zero, HahnSeries.coeff_zero]
        exact hval0 D.q D.huq hfq
      · by_cases hj1 : (⟨j + 1, hj⟩ : Fin D.g) = i
        · simp only [hji, hj1, ↓reduceIte, map_zero, HahnSeries.coeff_zero]
          exact (hval0 D.p D.hup hfp).symm
        · simp [hji, hj1]
    exact exists_twistedChainSection_lift D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq D.he D.u₀
      hm hspec
  let S_pq : Finset (Place K E) := {D.p, D.q}
  have hOS_pq : D.O ∉ S_pq := by
    simp only [S_pq, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨D.hOp, D.hOq⟩
  obtain ⟨m_h, hE_inf, hmh1, hh_mem, hh_ne, hh_ord, hh_pq⟩ :=
    exists_elliptic_inf_func_with_orders D.hE D.hgE D.O S_pq hOS_pq 1 (fun _ ↦ 1)
  obtain ⟨hSec, hhSec_mem, hhSec_const⟩ := hlift_single m_h hmh1 hE_inf hh_mem
    (Or.inr (hh_pq D.p (by simp [S_pq]))) (Or.inr (hh_pq D.q (by simp [S_pq])))
  let uA : D.infChart := ⟨D.toF ⟨hSec, ⟨m_h, hhSec_mem⟩⟩ * (D.xF ^ m_h)⁻¹,
    ⟨m_h, hSec, hhSec_mem, by
      change D.toF ⟨hSec, ⟨m_h, hhSec_mem⟩⟩ * (D.xF ^ m_h)⁻¹ * D.xF ^ m_h =
        D.toF ⟨hSec, ⟨m_h, hhSec_mem⟩⟩
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero m_h D.xF_ne_zero), mul_one]⟩⟩
  have huA_mul : uA.1 * D.xF ^ m_h = D.toF ⟨hSec, ⟨m_h, hhSec_mem⟩⟩ := by
    dsimp only [uA]; rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero m_h D.xF_ne_zero), mul_one]
  have hfE_ne : D.fE ≠ 0 := fun h0 ↦ by
    have := D.hfE_ord; rw [h0, Place.ord_zero] at this
    have := four_le_ellipticPoleDegree K; omega
  have huA0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff
      (D.smoothInfLocHom i huO uA)) = 0 := by
    rw [D.constantCoeff_smoothInfLocHom i huO uA,
      D.smoothInfEv_eq_placeEval_ratio i uA hhSec_mem huA_mul, hhSec_const i]
    simp only [↓reduceIte]
    have hord_ratio : D.O.ord (hE_inf * (D.fE ^ m_h)⁻¹) = 1 := by
      rw [D.O.ord_mul hh_ne (inv_ne_zero (pow_ne_zero m_h hfE_ne)), D.O.ord_inv, D.O.ord_pow,
        hh_ord, D.hfE_ord]
      push_cast; ring
    have hreg : hE_inf * (D.fE ^ m_h)⁻¹ ∈ D.O.integers :=
      D.O.mem_integers_iff_ord_nonneg.mpr (by omega)
    rw [placeEval_eq_coeff_zero D.hE D.O huO hreg]
    exact coeff_placeLaurentHom_eq_zero_of_lt_ord D.hE D.O huO
      (mul_ne_zero hh_ne (inv_ne_zero (pow_ne_zero m_h hfE_ne))) (by omega)
  let α : K := PowerSeries.coeff 1 (PowerSeries.constantCoeff (D.smoothInfLocHom i huO uA))
  have hα : α ≠ 0 := by
    have hrel := D.smoothInfLocHom_eq_of_mul_xF_pow i huO uA hhSec_mem huA_mul
    have h0 := congrArg PowerSeries.constantCoeff hrel
    rw [map_mul, map_pow] at h0
    have h1 := congrArg (PowerSeries.coeff 1) h0
    rw [PowerSeries.coeff_mul] at h1
    have hsum1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal 1,
        PowerSeries.coeff x.1 (PowerSeries.constantCoeff (D.smoothInfLocHom i huO uA)) *
        PowerSeries.coeff x.2 ((PowerSeries.constantCoeff (D.xInfNorm i huO)) ^ m_h) =
        α * (PowerSeries.constantCoeff (PowerSeries.constantCoeff (D.xInfNorm i huO))) ^ m_h := by
      rw [Finset.sum_eq_single ((1 : ℕ), (0 : ℕ))]
      · simp [α, PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
      · intro pq hpq hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
        have hp0 : pq.1 = 0 := by
          by_contra hnz; exact hne (Prod.ext (by omega) (by omega))
        rw [hp0, PowerSeries.coeff_zero_eq_constantCoeff, huA0, zero_mul]
      · intro hnot; exfalso
        exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero 1))
    rw [hsum1] at h1
    have hRHS_ne : PowerSeries.coeff 1 (PowerSeries.constantCoeff
        (D.secInfNorm i huO m_h hSec)) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp only [secInfNorm, seriesLaurentToBivar, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, hhSec_const i, ↓reduceIte,
        HahnSeries.coeff_single_mul, one_mul, Nat.cast_one]
      have hord := order_placeLaurentHom D.hE D.O huO hh_ne
      rw [hh_ord] at hord
      have hne : placeLaurentHom D.hE D.O huO hE_inf ≠ 0 :=
        fun h0 ↦ hh_ne ((placeLaurentHom D.hE D.O huO).injective (h0.trans (map_zero _).symm))
      have hexp : (1 : ℤ) - ((ellipticPoleDegree K * m_h : ℕ) : ℤ) =
          -((ellipticPoleDegree K * m_h : ℕ) : ℤ) + ((1 : ℕ) : ℤ) := by
        rw [Nat.cast_one]; ring
      rw [hexp, ← hord]; exact HahnSeries.coeff_order_eq_zero.not.mpr hne
    intro hα0; rw [hα0, zero_mul] at h1; exact hRHS_ne h1.symm
  have hgen : ∀ x : D.infChart, D.smoothInfEv i x = 0 →
      ∃ c b1 b2 : D.infChart, D.smoothInfEv i c ≠ 0 ∧ c * x = b1 * tA + b2 * uA := by
    intro x hx0
    obtain ⟨mx0, sx0, hsx0, hrx0⟩ := x.2
    let mx : ℕ := mx0 + 1
    let sx : Fin D.g → PowerSeries E := fun k ↦ sx0 k * D.xChain k
    have hsx : sx ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g mx :=
      mul_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ hsx0 D.xChain_mem
    have hrx : x.1 * D.xF ^ mx = D.toF ⟨sx, ⟨mx, hsx⟩⟩ := by
      have hring : (⟨sx, ⟨mx, hsx⟩⟩ : twistedChainRing _ _ _ _ _ _ _) =
          ⟨sx0, ⟨mx0, hsx0⟩⟩ * ⟨D.xChain, ⟨1, D.xChain_mem⟩⟩ := Subtype.ext rfl
      rw [hring, RingHom.map_mul]; change x.1 * D.xF ^ (mx0 + 1) = D.toF ⟨sx0, ⟨mx0, hsx0⟩⟩ * D.xF
      have hrx0' : x.1 * D.xF ^ mx0 = D.toF ⟨sx0, ⟨mx0, hsx0⟩⟩ := hrx0
      change x.1 * (D.xF ^ mx0 * D.xF) = D.toF ⟨sx0, ⟨mx0, hsx0⟩⟩ * D.xF
      rw [← mul_assoc, hrx0']
    let f0 : E := PowerSeries.constantCoeff (sx i)
    have hf0_ord : f0 = 0 ∨ -((ellipticPoleDegree K * mx : ℕ) : ℤ) + 1 ≤ D.O.ord f0 := by
      by_cases h0 : f0 = 0
      · exact Or.inl h0
      · right
        have h1 := D.smoothInfEv_eq_placeEval_ratio i x hsx hrx
        rw [hx0] at h1
        have hrat_ne : f0 * (D.fE ^ mx)⁻¹ ≠ 0 :=
          mul_ne_zero h0 (inv_ne_zero (pow_ne_zero mx hfE_ne))
        have hrat_reg : f0 * (D.fE ^ mx)⁻¹ ∈ D.O.integers := by
          rw [D.O.mem_integers_iff_ord_nonneg,
            D.O.ord_mul h0 (inv_ne_zero (pow_ne_zero mx hfE_ne)), D.O.ord_inv, D.O.ord_pow,
            D.hfE_ord]
          have hm := (hsx.1 i 0 D.O (by rwa [PowerSeries.coeff_zero_eq_constantCoeff])).1 rfl
          rw [PowerSeries.coeff_zero_eq_constantCoeff] at hm
          push_cast at hm ⊢; nlinarith
        have hrat_pos : 1 ≤ D.O.ord (f0 * (D.fE ^ mx)⁻¹) := by
          have hnn := D.O.mem_integers_iff_ord_nonneg.mp hrat_reg
          by_contra hlt
          have hord0 : D.O.ord (f0 * (D.fE ^ mx)⁻¹) = 0 := by omega
          have hordL := order_placeLaurentHom D.hE D.O huO hrat_ne
          rw [hord0] at hordL
          have hne : placeLaurentHom D.hE D.O huO (f0 * (D.fE ^ mx)⁻¹) ≠ 0 :=
            fun hz ↦ hrat_ne ((placeLaurentHom D.hE D.O huO).injective (hz.trans (map_zero _).symm))
          have hlead : (placeLaurentHom D.hE D.O huO (f0 * (D.fE ^ mx)⁻¹)).coeff 0 ≠ 0 := by
            rw [← hordL]; exact HahnSeries.coeff_order_eq_zero.not.mpr hne
          rw [placeEval_eq_coeff_zero D.hE D.O huO hrat_reg] at h1
          exact hlead h1.symm
        rw [D.O.ord_mul h0 (inv_ne_zero (pow_ne_zero mx hfE_ne)), D.O.ord_inv, D.O.ord_pow,
          D.hfE_ord] at hrat_pos
        push_cast; nlinarith
    let Z_h : Finset (Place K E) := (Place.finite_setOf_ord_neg D.hE hE_inf⁻¹).toFinset
    let S_c : Finset (Place K E) := (Z_h ∪ S_pq).erase D.O
    have hOSc : D.O ∉ S_c := Finset.notMem_erase D.O _
    let r_c : Place K E → ℕ := fun R ↦ (R.ord hE_inf).toNat + 1
    obtain ⟨m_c0, cE0, hmc01, hcE0_mem, hcE0_ne, hcE0_ord, hcE0_Sc⟩ :=
      exists_elliptic_inf_func_with_orders D.hE D.hgE D.O S_c hOSc 0 r_c
    let m_c : ℕ := m_c0 + m_h
    let cE : E := cE0 * D.fE ^ m_h
    have hcE_ne : cE ≠ 0 := mul_ne_zero hcE0_ne (pow_ne_zero m_h hfE_ne)
    have hcE_mem : cE ∈ riemannRochSpace
        (((ellipticPoleDegree K * m_c : ℕ) : ℤ) • WeilDivisor.ofPoint D.O) := by
      rw [mem_riemannRochSpace_iff_neg_le_ord hcE_ne]
      intro Q
      rw [Q.ord_mul hcE0_ne (pow_ne_zero m_h hfE_ne), Q.ord_pow,
        coeff_zsmul_divisor, coeff_ofPoint_ite]
      by_cases hQO : Q = D.O
      · subst hQO; simp only [↓reduceIte, mul_one]
        rw [hcE0_ord, D.hfE_ord]; simp only [Nat.cast_zero, add_zero, m_c]; push_cast; ring_nf; rfl
      · simp only [hQO, ↓reduceIte, mul_zero, neg_zero]
        have h1 := (mem_riemannRochSpace_iff_neg_le_ord hcE0_ne).mp hcE0_mem Q
        have h2 := (mem_riemannRochSpace_iff_neg_le_ord hfE_ne).mp D.hfE_mem Q
        rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at h1 h2
        simp only [hQO, ↓reduceIte, mul_zero, neg_zero] at h1 h2; nlinarith
    have hcE_ord : D.O.ord cE = -((ellipticPoleDegree K * m_c : ℕ) : ℤ) := by
      rw [D.O.ord_mul hcE0_ne (pow_ne_zero m_h hfE_ne), D.O.ord_pow, hcE0_ord, D.hfE_ord]
      simp only [Nat.cast_zero, add_zero, m_c]; push_cast; ring
    have hcE_p : 1 ≤ D.p.ord cE := by
      rw [D.p.ord_mul hcE0_ne (pow_ne_zero m_h hfE_ne), D.p.ord_pow]
      have h1 := hcE0_Sc D.p (Finset.mem_erase.mpr ⟨D.hOp.symm, by simp [S_pq]⟩)
      dsimp only [r_c] at h1; push_cast at h1
      have h2 := (mem_riemannRochSpace_iff_neg_le_ord hfE_ne).mp D.hfE_mem D.p
      rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at h2
      simp only [D.hOp.symm, ↓reduceIte, mul_zero, neg_zero] at h2
      have := Int.self_le_toNat (D.p.ord hE_inf); nlinarith
    have hcE_q : 1 ≤ D.q.ord cE := by
      rw [D.q.ord_mul hcE0_ne (pow_ne_zero m_h hfE_ne), D.q.ord_pow]
      have h1 := hcE0_Sc D.q (Finset.mem_erase.mpr ⟨D.hOq.symm, by simp [S_pq]⟩)
      dsimp only [r_c] at h1; push_cast at h1
      have h2 := (mem_riemannRochSpace_iff_neg_le_ord hfE_ne).mp D.hfE_mem D.q
      rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at h2
      simp only [D.hOq.symm, ↓reduceIte, mul_zero, neg_zero] at h2
      have := Int.self_le_toNat (D.q.ord hE_inf); nlinarith
    obtain ⟨cSec, hcSec_mem, hcSec_const⟩ :=
      hlift_single m_c (by omega) cE hcE_mem (Or.inr hcE_p) (Or.inr hcE_q)
    let m_b2 : ℕ := m_c0 + mx
    let b2E : E := cE * f0 * hE_inf⁻¹
    have hb2E_mem : b2E ∈ riemannRochSpace
        (((ellipticPoleDegree K * m_b2 : ℕ) : ℤ) • WeilDivisor.ofPoint D.O) := by
      by_cases hb0 : b2E = 0
      · exact hb0 ▸ (riemannRochSpace _).zero_mem
      · have hf0_ne : f0 ≠ 0 := fun hz ↦ hb0 (by simp [b2E, hz])
        rw [mem_riemannRochSpace_iff_neg_le_ord hb0]
        intro Q
        rw [coeff_zsmul_divisor, coeff_ofPoint_ite]
        have hord_b2 : Q.ord b2E = Q.ord cE + Q.ord f0 - Q.ord hE_inf := by
          simp only [b2E]
          rw [Q.ord_mul (mul_ne_zero hcE_ne hf0_ne) (inv_ne_zero hh_ne),
            Q.ord_mul hcE_ne hf0_ne, Q.ord_inv]; ring
        rw [hord_b2]
        by_cases hQO : Q = D.O
        · subst hQO; simp only [↓reduceIte, mul_one]
          have h1 := hf0_ord.resolve_left hf0_ne
          rw [hcE_ord, hh_ord]; simp only [m_c, m_b2]
          push_cast at h1 ⊢; nlinarith
        · simp only [hQO, ↓reduceIte, mul_zero, neg_zero]
          have hf0_nn : 0 ≤ Q.ord f0 := by
            have hcs := (constantCoeff_mem_chainSpecialSpace_of_twisted D.hE D.O D.hup D.huq
              D.he D.u₀ hsx).1 i
            have := (mem_riemannRochSpace_iff_neg_le_ord hf0_ne).mp hcs Q
            rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
            simp only [hQO, ↓reduceIte, mul_zero, neg_zero] at this; exact this
          have hfE_nn : 0 ≤ Q.ord D.fE := by
            have := (mem_riemannRochSpace_iff_neg_le_ord hfE_ne).mp D.hfE_mem Q
            rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
            simp only [hQO, ↓reduceIte, mul_zero, neg_zero] at this; exact this
          have hc0_nn : 0 ≤ Q.ord cE0 := by
            have := (mem_riemannRochSpace_iff_neg_le_ord hcE0_ne).mp hcE0_mem Q
            rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
            simp only [hQO, ↓reduceIte, mul_zero, neg_zero] at this; exact this
          have hc_eq : Q.ord cE = Q.ord cE0 + (m_h : ℤ) * Q.ord D.fE := by
            rw [Q.ord_mul hcE0_ne (pow_ne_zero m_h hfE_ne), Q.ord_pow]
          by_cases hh_pos : 0 < Q.ord hE_inf
          · have hQ_Zh : Q ∈ Z_h := by
              rw [Set.Finite.mem_toFinset]; change Q.ord hE_inf⁻¹ < 0; rw [Q.ord_inv]; omega
            have hQ_Sc : Q ∈ S_c := Finset.mem_erase.mpr ⟨hQO, Finset.mem_union_left _ hQ_Zh⟩
            have h1 := hcE0_Sc Q hQ_Sc; dsimp only [r_c] at h1; push_cast at h1
            have htonat : (Q.ord hE_inf : ℤ) ≤ ((Q.ord hE_inf).toNat : ℤ) :=
              Int.self_le_toNat _
            nlinarith
          · nlinarith
    have hb2E_p : b2E = 0 ∨ 1 ≤ D.p.ord b2E := by
      by_cases hb0 : b2E = 0
      · exact Or.inl hb0
      · right
        have hf0_ne : f0 ≠ 0 := fun hz ↦ hb0 (by simp [b2E, hz])
        have hord_b2 : D.p.ord b2E = D.p.ord cE0 + (m_h : ℤ) * D.p.ord D.fE + D.p.ord f0 -
            D.p.ord hE_inf := by
          simp only [b2E, cE]
          rw [D.p.ord_mul (mul_ne_zero hcE_ne hf0_ne) (inv_ne_zero hh_ne),
            D.p.ord_mul hcE_ne hf0_ne, D.p.ord_mul hcE0_ne (pow_ne_zero m_h hfE_ne),
            D.p.ord_pow, D.p.ord_inv]; ring
        have h1 := hcE0_Sc D.p (Finset.mem_erase.mpr ⟨D.hOp.symm, by simp [S_pq]⟩)
        dsimp only [r_c] at h1; push_cast at h1
        have hf0_nn : 0 ≤ D.p.ord f0 := by
          have hcs := (constantCoeff_mem_chainSpecialSpace_of_twisted D.hE D.O D.hup D.huq
            D.he D.u₀ hsx).1 i
          have := (mem_riemannRochSpace_iff_neg_le_ord hf0_ne).mp hcs D.p
          rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
          simp only [D.hOp.symm, ↓reduceIte, mul_zero, neg_zero] at this; exact this
        have hfE_nn : 0 ≤ D.p.ord D.fE := by
          have := (mem_riemannRochSpace_iff_neg_le_ord hfE_ne).mp D.hfE_mem D.p
          rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
          simp only [D.hOp.symm, ↓reduceIte, mul_zero, neg_zero] at this; exact this
        have := Int.self_le_toNat (D.p.ord hE_inf); nlinarith
    have hb2E_q : b2E = 0 ∨ 1 ≤ D.q.ord b2E := by
      by_cases hb0 : b2E = 0
      · exact Or.inl hb0
      · right
        have hf0_ne : f0 ≠ 0 := fun hz ↦ hb0 (by simp [b2E, hz])
        have hord_b2 : D.q.ord b2E = D.q.ord cE0 + (m_h : ℤ) * D.q.ord D.fE + D.q.ord f0 -
            D.q.ord hE_inf := by
          simp only [b2E, cE]
          rw [D.q.ord_mul (mul_ne_zero hcE_ne hf0_ne) (inv_ne_zero hh_ne),
            D.q.ord_mul hcE_ne hf0_ne, D.q.ord_mul hcE0_ne (pow_ne_zero m_h hfE_ne),
            D.q.ord_pow, D.q.ord_inv]; ring
        have h1 := hcE0_Sc D.q (Finset.mem_erase.mpr ⟨D.hOq.symm, by simp [S_pq]⟩)
        dsimp only [r_c] at h1; push_cast at h1
        have hf0_nn : 0 ≤ D.q.ord f0 := by
          have hcs := (constantCoeff_mem_chainSpecialSpace_of_twisted D.hE D.O D.hup D.huq
            D.he D.u₀ hsx).1 i
          have := (mem_riemannRochSpace_iff_neg_le_ord hf0_ne).mp hcs D.q
          rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
          simp only [D.hOq.symm, ↓reduceIte, mul_zero, neg_zero] at this; exact this
        have hfE_nn : 0 ≤ D.q.ord D.fE := by
          have := (mem_riemannRochSpace_iff_neg_le_ord hfE_ne).mp D.hfE_mem D.q
          rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
          simp only [D.hOq.symm, ↓reduceIte, mul_zero, neg_zero] at this; exact this
        have := Int.self_le_toNat (D.q.ord hE_inf); nlinarith
    obtain ⟨b2Sec, hb2Sec_mem, hb2Sec_const⟩ :=
      hlift_single m_b2 (by omega) b2E hb2E_mem hb2E_p hb2E_q
    let M : ℕ := m_c + mx
    have hM_eq : m_b2 + m_h = M := by omega
    let diffSec : Fin D.g → PowerSeries E := fun k ↦ cSec k * sx k - b2Sec k * hSec k
    have hdiff_mem : diffSec ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g M := by
      have h1 := mul_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ hcSec_mem hsx
      have h2 := mul_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ hb2Sec_mem
        hhSec_mem
      rw [hM_eq] at h2
      exact (twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g M).sub_mem h1 h2
    have hdiff_const0 : ∀ k : Fin D.g, PowerSeries.constantCoeff (diffSec k) = 0 := fun k ↦ by
      simp only [diffSec, map_sub, map_mul, hcSec_const k, hb2Sec_const k, hhSec_const k]
      split_ifs with hki
      · subst hki; simp only [b2E, f0]
        rw [mul_assoc (cE * PowerSeries.constantCoeff (sx k)), inv_mul_cancel₀ hh_ne, mul_one,
          sub_self]
      · simp
    obtain ⟨b1Sec, hb1Sec_mem, hb1Sec_eq⟩ :=
      exists_shift_of_constantCoeff_eq_zero_twisted D.hE D.O D.hup D.huq D.he D.u₀ hdiff_mem
        hdiff_const0
    let cA : D.infChart := ⟨D.toF ⟨cSec, ⟨m_c, hcSec_mem⟩⟩ * (D.xF ^ m_c)⁻¹,
      ⟨m_c, cSec, hcSec_mem, by
        change D.toF ⟨cSec, ⟨m_c, hcSec_mem⟩⟩ * (D.xF ^ m_c)⁻¹ * D.xF ^ m_c =
          D.toF ⟨cSec, ⟨m_c, hcSec_mem⟩⟩
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero m_c D.xF_ne_zero), mul_one]⟩⟩
    let b1A : D.infChart := ⟨D.toF ⟨b1Sec, ⟨M, hb1Sec_mem⟩⟩ * (D.xF ^ M)⁻¹,
      ⟨M, b1Sec, hb1Sec_mem, by
        change D.toF ⟨b1Sec, ⟨M, hb1Sec_mem⟩⟩ * (D.xF ^ M)⁻¹ * D.xF ^ M =
          D.toF ⟨b1Sec, ⟨M, hb1Sec_mem⟩⟩
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero M D.xF_ne_zero), mul_one]⟩⟩
    let b2A : D.infChart := ⟨D.toF ⟨b2Sec, ⟨m_b2, hb2Sec_mem⟩⟩ * (D.xF ^ m_b2)⁻¹,
      ⟨m_b2, b2Sec, hb2Sec_mem, by
        change D.toF ⟨b2Sec, ⟨m_b2, hb2Sec_mem⟩⟩ * (D.xF ^ m_b2)⁻¹ * D.xF ^ m_b2 =
          D.toF ⟨b2Sec, ⟨m_b2, hb2Sec_mem⟩⟩
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero m_b2 D.xF_ne_zero), mul_one]⟩⟩
    refine ⟨cA, b1A, b2A, ?_, ?_⟩
    · have hcA_mul : cA.1 * D.xF ^ m_c = D.toF ⟨cSec, ⟨m_c, hcSec_mem⟩⟩ := by
        dsimp only [cA]; rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero m_c D.xF_ne_zero), mul_one]
      rw [D.smoothInfEv_eq_placeEval_ratio i cA hcSec_mem hcA_mul, hcSec_const i]
      simp only [↓reduceIte]
      have hrat_ne : cE * (D.fE ^ m_c)⁻¹ ≠ 0 :=
        mul_ne_zero hcE_ne (inv_ne_zero (pow_ne_zero m_c hfE_ne))
      have hord0 : D.O.ord (cE * (D.fE ^ m_c)⁻¹) = 0 := by
        rw [D.O.ord_mul hcE_ne (inv_ne_zero (pow_ne_zero m_c hfE_ne)), D.O.ord_inv,
          D.O.ord_pow, hcE_ord, D.hfE_ord]; push_cast; ring
      have hreg : cE * (D.fE ^ m_c)⁻¹ ∈ D.O.integers :=
        D.O.mem_integers_iff_ord_nonneg.mpr (by omega)
      rw [placeEval_eq_coeff_zero D.hE D.O huO hreg]
      have hordL := order_placeLaurentHom D.hE D.O huO hrat_ne
      rw [hord0] at hordL
      have hne : placeLaurentHom D.hE D.O huO (cE * (D.fE ^ m_c)⁻¹) ≠ 0 :=
        fun h0 ↦ hrat_ne ((placeLaurentHom D.hE D.O huO).injective (h0.trans (map_zero _).symm))
      rw [← hordL]; exact HahnSeries.coeff_order_eq_zero.not.mpr hne
    · apply Subtype.ext
      apply mul_right_cancel₀ (pow_ne_zero M D.xF_ne_zero)
      have hring : (⟨cSec, ⟨m_c, hcSec_mem⟩⟩ : twistedChainRing _ _ _ _ _ _ _) *
          ⟨sx, ⟨mx, hsx⟩⟩ =
          ⟨b1Sec, ⟨M, hb1Sec_mem⟩⟩ * algebraMap (PowerSeries K) _ PowerSeries.X +
          ⟨b2Sec, ⟨m_b2, hb2Sec_mem⟩⟩ * ⟨hSec, ⟨m_h, hhSec_mem⟩⟩ := by
        apply Subtype.ext; funext k
        have hk := congrFun hb1Sec_eq k
        change cSec k * sx k - b2Sec k * hSec k =
          PowerSeries.map (algebraMap K E) PowerSeries.X * b1Sec k at hk
        change cSec k * sx k = b1Sec k * PowerSeries.map (algebraMap K E) PowerSeries.X +
          b2Sec k * hSec k
        rw [mul_comm (b1Sec k), ← hk]; ring
      have hF := congrArg D.toF hring
      rw [RingHom.map_mul, RingHom.map_add, RingHom.map_mul, RingHom.map_mul,
        twistedChainRingToField_algebraMap] at hF
      change (cA.1 * x.1) * D.xF ^ M = (b1A.1 * tA.1 + b2A.1 * uA.1) * D.xF ^ M
      have hLHS : (cA.1 * x.1) * D.xF ^ M =
          D.toF ⟨cSec, ⟨m_c, hcSec_mem⟩⟩ * D.toF ⟨sx, ⟨mx, hsx⟩⟩ := by
        change (D.toF ⟨cSec, ⟨m_c, hcSec_mem⟩⟩ * (D.xF ^ m_c)⁻¹ * x.1) * D.xF ^ (m_c + mx) = _
        rw [pow_add D.xF m_c mx, ← hrx]
        have h1 : (D.xF ^ m_c)⁻¹ * D.xF ^ m_c = 1 := inv_mul_cancel₀ (pow_ne_zero m_c D.xF_ne_zero)
        calc D.toF ⟨cSec, ⟨m_c, hcSec_mem⟩⟩ * (D.xF ^ m_c)⁻¹ * x.1 * (D.xF ^ m_c * D.xF ^ mx)
            = D.toF ⟨cSec, ⟨m_c, hcSec_mem⟩⟩ * ((D.xF ^ m_c)⁻¹ * D.xF ^ m_c) *
                (x.1 * D.xF ^ mx) := by ring
          _ = _ := by rw [h1, mul_one]
      have hRHS : (b1A.1 * tA.1 + b2A.1 * uA.1) * D.xF ^ M =
          D.toF ⟨b1Sec, ⟨M, hb1Sec_mem⟩⟩ * tA.1 +
          D.toF ⟨b2Sec, ⟨m_b2, hb2Sec_mem⟩⟩ * D.toF ⟨hSec, ⟨m_h, hhSec_mem⟩⟩ := by
        rw [add_mul]
        congr 1
        · simp only [b1A]
          have h1 : (D.xF ^ M)⁻¹ * D.xF ^ M = 1 := inv_mul_cancel₀ (pow_ne_zero M D.xF_ne_zero)
          calc D.toF ⟨b1Sec, ⟨M, hb1Sec_mem⟩⟩ * (D.xF ^ M)⁻¹ * tA.1 * D.xF ^ M
              = D.toF ⟨b1Sec, ⟨M, hb1Sec_mem⟩⟩ * ((D.xF ^ M)⁻¹ * D.xF ^ M) * tA.1 := by ring
            _ = _ := by rw [h1, mul_one]
        · rw [← hM_eq, pow_add]
          simp only [b2A, uA]
          have h1 : (D.xF ^ m_b2)⁻¹ * D.xF ^ m_b2 = 1 :=
            inv_mul_cancel₀ (pow_ne_zero m_b2 D.xF_ne_zero)
          have h2 : (D.xF ^ m_h)⁻¹ * D.xF ^ m_h = 1 :=
            inv_mul_cancel₀ (pow_ne_zero m_h D.xF_ne_zero)
          calc D.toF ⟨b2Sec, ⟨m_b2, hb2Sec_mem⟩⟩ * (D.xF ^ m_b2)⁻¹ *
                (D.toF ⟨hSec, ⟨m_h, hhSec_mem⟩⟩ * (D.xF ^ m_h)⁻¹) * (D.xF ^ m_b2 * D.xF ^ m_h)
              = D.toF ⟨b2Sec, ⟨m_b2, hb2Sec_mem⟩⟩ * ((D.xF ^ m_b2)⁻¹ * D.xF ^ m_b2) *
                (D.toF ⟨hSec, ⟨m_h, hhSec_mem⟩⟩ * ((D.xF ^ m_h)⁻¹ * D.xF ^ m_h)) := by ring
            _ = _ := by rw [h1, h2, mul_one, mul_one]
      rw [hLHS, hRHS]; exact hF
  exact bivar_krull_div (D.smoothInfEv i) (D.smoothInfLocHom i huO)
    (D.constantCoeff_smoothInfLocHom i huO) hconst hα htA huA0 rfl hgen hdiv

end SmoothInfDiv

end TwistedChainSpec

end AlgebraicGeometry
