module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CurvePicardCone.TautologicalKhosla
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.QuadricRankBridge

import PaperLib.AlgebraicGeometry.ModuliCurveK3.BiquadraticQuadricRank.FunctionField
import PaperLib.AlgebraicGeometry.ModuliCurveK3.BiquadraticQuadricRank.RiemannRoch
import PaperLib.AlgebraicGeometry.ModuliCurveK3.BiquadraticQuadricRank.Tower
import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffRegular.Normality
import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffRegular.Regularity
import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffRegular.Specialization

/-!
# Smooth Birkhoff Curve and Proof of the Khosla--Farkas Maximal Quadric Rank Theorem

This module assembles the final bridge from the normal Birkhoff two-chart algebras constructed in
`BirkhoffRegular` to the `RegularProperCurveCat k` existence statement of the Khosla--Farkas
Maximal Quadric Rank Theorem at Brill--Noether number `ρ = 0`:

1. For `r = 2`, we invoke the explicit biquadratic hyperelliptic construction
   `khoslaFarkas_maximalQuadricRank_r_eq_two`.
2. For `r ≥ 3`, we specialize the smooth Birkhoff family to `k` (`exists_birkhoff_over_field`),
   deduce normality and integrality of both charts (`birkhoffAlg_isDomain_and_isIntegrallyClosed`),
   embed both chart algebras into the fraction field `F = FractionRing A₀`, verify all hypotheses
   of `exists_regularProperCurve_of_twoChartSubalgebras` (transcendence of `t`, integrality over
   `k[t]` and `k[t⁻¹]`, fraction-field degree `d`, asymptotic Hilbert polynomial `n d + 1 - g`,
   `h⁰(D) = r + 1`, `h⁰(2D) = 2d + 1 - g`, and maximal quadric multiplication rank via the
   nonvanishing maximal minor of `birkhoffQuadMat`), and obtain the smooth curve witness.

## Main declarations

* `AlgebraicGeometry.khoslaFarkas_maximalQuadricRank_proof`: complete (under standard Lean axioms)
  existence proof of
  the Khosla--Farkas maximal quadric rank theorem at Brill--Noether number `ρ = 0` for all `r ≥ 2`
  and `s ≥ 1` over an algebraically closed field of characteristic zero.
-/

@[expose] public section

open scoped BigOperators IntermediateField Matrix Polynomial
open PaperLib.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

open scoped PaperLib.AlgebraicGeometry.Curves

section BirkhoffTwoChartCurve

/-- Transport `IsIntegrallyClosed` from a normal domain `A` to the image `φ.range ⊆ F` of an
injective `k`-algebra homomorphism `φ : A →ₐ[k] F` whose range has fraction field `F`. -/
private theorem isIntegrallyClosed_range_of_injective {k A F : Type*} [Field k] [CommRing A]
    [IsIntegrallyClosed A] [Field F] [Algebra k A] [Algebra k F]
    (φ : A →ₐ[k] F) (hφ : Function.Injective φ) (hfrac : IsFractionRing φ.range F) :
    IsIntegrallyClosed φ.range := by
  have _ : IsFractionRing φ.range F := hfrac
  rw [isIntegrallyClosed_iff F]
  intro z hz
  let e : A ≃ₐ[k] φ.range := AlgEquiv.ofInjective φ hφ
  let _ : Algebra A F := φ.toRingHom.toAlgebra
  have _ : IsFractionRing A F :=
    IsFractionRing.of_ringEquiv_left e.toRingEquiv fun a ↦ rfl
  have hzA : _root_.IsIntegral A z := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hz
    refine ⟨p.map e.symm.toRingHom, hp_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hp_eval using 2
    ext ⟨y, hy⟩
    change φ (e.symm ⟨y, hy⟩) = y
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := F)).mp hzA
  exact ⟨e a, ha⟩

/-- Every element in the image of a `k`-algebra map `φ : BirkhoffAlg hr c hc →ₐ[k] F` sending
`birkhoffT hr hc ↦ u` is integral over `Algebra.adjoin k {u}`. -/
private theorem isIntegral_birkhoff_range {k F : Type*} [Field k] [Field F] [Algebra k F]
    {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → k[X]}
    (hc : IsBirkhoffConst r s c) (φ : BirkhoffAlg hr c hc →ₐ[k] F) (u : F)
    (hu : φ (birkhoffT hr hc) = u) (a : F) (ha : a ∈ φ.range) :
    _root_.IsIntegral (Algebra.adjoin k {u}) a := by
  let A := BirkhoffAlg hr c hc
  have hfin : Module.Finite k[X] A := by
    refine Module.Finite.of_fg_top ?_
    have htop : Submodule.span k[X] (Set.range (birkhoffGen hr hc)) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ by
        rw [birkhoffAlg_eq_sum x]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        have hsmul : algebraMap k[X] A (x.coord i) * birkhoffGen hr hc i =
            x.coord i • birkhoffGen hr hc i := (Algebra.smul_def _ _).symm
        rw [hsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [← htop]
    exact Submodule.fg_span (Set.finite_range _)
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨P, hP_monic, hP_eval⟩ := IsIntegral.of_finite k[X] x
  let u' : Algebra.adjoin k {u} := ⟨u, Algebra.subset_adjoin rfl⟩
  let ψ : k[X] →+* Algebra.adjoin k {u} := (Polynomial.aeval u').toRingHom
  have hcomm : (algebraMap (Algebra.adjoin k {u}) F).comp ψ =
      φ.toRingHom.comp (algebraMap k[X] A) := by
    refine RingHom.ext fun q ↦ ?_
    change (Polynomial.aeval u' q : F) = φ (algebraMap k[X] A q)
    rw [← aeval_birkhoffT, ← Polynomial.aeval_algHom_apply φ, hu]
    exact (Polynomial.aeval_algHom_apply (Algebra.adjoin k {u}).val u' q).symm
  refine ⟨P.map ψ, hP_monic.map _, ?_⟩
  rw [Polynomial.eval₂_map, hcomm]
  have h0 := congrArg φ.toRingHom hP_eval
  rwa [map_zero, Polynomial.hom_eval₂] at h0

/-- Weight positivity for `l ≥ r`: every Birkhoff index `l` with `r ≤ l.val` has
weight `≥ 2`. -/
private theorem two_le_birkhoffWeight_of_ge {r s : ℕ} (hr : 2 ≤ r)
    (l : Fin (khoslaDegree r s)) (hl : r ≤ l.val) :
    2 ≤ birkhoffWeight r s l := by
  have hlt := l.isLt
  have hd : khoslaDegree r s = r * s + r := rfl
  have hmul : (r - 1) * s + s = r * s := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
  by_cases h2 : l.val < r + (r - 1) * s
  · have hj : l.val - r < (r - 1) * s := by omega
    have heq : l = ⟨r + (⟨l.val - r, hj⟩ : Fin ((r - 1) * s)).val, by dsimp; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq, birkhoffWeight_two_block ⟨l.val - r, hj⟩ (by dsimp; omega) (by omega)]
  · have hj : l.val - (r + (r - 1) * s) < s := by omega
    have heq : l = ⟨r + (r - 1) * s + (⟨l.val - (r + (r - 1) * s), hj⟩ : Fin s).val,
        by dsimp; omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq, birkhoffWeight_three_block ⟨l.val - (r + (r - 1) * s), hj⟩
      (by dsimp; omega) (by omega)]
    omega

/-- Weight equality for `1 ≤ l.val < r`: every index in the degree-1 block has weight `1`. -/
private theorem birkhoffWeight_eq_one_of_lt {r s : ℕ}
    (l : Fin (khoslaDegree r s)) (h0 : 1 ≤ l.val) (hrl : l.val < r) :
    birkhoffWeight r s l = 1 := by
  have hj : l.val - 1 < r - 1 := by omega
  have heq : l = ⟨(⟨l.val - 1, hj⟩ : Fin (r - 1)).val + 1, by dsimp; omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [heq, birkhoffWeight_one_block ⟨l.val - 1, hj⟩]

/-- Construct the smooth curve and maximal quadric rank witness from a normal pair of Birkhoff
algebras over `k` and a nonvanishing maximal minor of `birkhoffQuadMat`. -/
private theorem khoslaFarkas_of_birkhoff_normal
    (k : Type u) [Field k] [IsAlgClosed k]
    {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → k[X]}
    (hc : IsBirkhoffConst r s c)
    [IsDomain (BirkhoffAlg hr c hc)]
    [IsIntegrallyClosed (BirkhoffAlg hr c hc)]
    [IsIntegrallyClosed (BirkhoffAlg hr (birkhoffRevConst c) hc.rev)]
    {F : Type u} [Field F] [Algebra k F] [Algebra (BirkhoffAlg hr c hc) F]
    [IsScalarTower k (BirkhoffAlg hr c hc) F] [IsFractionRing (BirkhoffAlg hr c hc) F]
    (rows : Fin (min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s)) →
      Sym2 (Fin (r + 1)))
    (cols : Fin (min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s)) →
      BirkhoffSec2Idx r s)
    (hdet : ((birkhoffQuadMat hr hc).submatrix rows cols).det ≠ 0) :
    ∃ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
        (D : TauCeti.Divisor k C.toScheme.functionField),
      C.toScheme.genus k = khoslaGenus r s ∧
      TauCeti.Divisor.degree D = (khoslaDegree r s : ℤ) ∧
      TauCeti.Divisor.dim D = r + 1 ∧
      TauCeti.Divisor.dim (D + D) = 2 * khoslaDegree r s + 1 - khoslaGenus r s ∧
      Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) =
        min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s) := by
  classical
  let d := khoslaDegree r s
  let A₀ := BirkhoffAlg hr c hc
  let A₁ := BirkhoffAlg hr (birkhoffRevConst c) hc.rev
  let L₀ := Localization.Away (birkhoffT hr hc)
  let L₁ := Localization.Away (birkhoffT hr hc.rev)
  let ι₀ : A₀ →ₐ[k] F := IsScalarTower.toAlgHom k A₀ F
  have hι₀_inj : Function.Injective ι₀ := IsFractionRing.injective A₀ F
  let S₀ : Subalgebra k F := ι₀.range
  let t : F := ι₀ (birkhoffT hr hc)
  have hι₀_poly : ∀ p : k[X],
      ι₀ (algebraMap k[X] A₀ p) = Polynomial.aeval t p := fun p ↦ by
    rw [← aeval_birkhoffT, Polynomial.aeval_algHom_apply]
  have hT_ne : birkhoffT hr hc ≠ 0 := fun h0 ↦ by
    have hc0 := congrArg (fun x : A₀ ↦ x.coord ⟨0, khoslaDegree_pos hr⟩) h0
    have hT0 : (birkhoffT hr hc).coord ⟨0, khoslaDegree_pos hr⟩ = Polynomial.X := rfl
    rw [hT0, BirkhoffAlg.zero_coord] at hc0
    exact Polynomial.X_ne_zero hc0
  have ht_ne : t ≠ 0 := by
    simpa only [map_zero] using hι₀_inj.ne_iff.mpr hT_ne
  -- Step 1: `t` is transcendental over `k`.
  have ht : Transcendental k t := by
    rw [transcendental_iff_injective]
    intro p q hpq
    have hA : algebraMap k[X] A₀ p = algebraMap k[X] A₀ q :=
      hι₀_inj (by rw [hι₀_poly, hι₀_poly]; exact hpq)
    exact congrArg (fun x : A₀ ↦ x.coord ⟨0, khoslaDegree_pos hr⟩) hA
  -- Step 2: Embed the reversed chart `A₁` into `F` via `birkhoffGlueEquiv`.
  have ht_unit : IsUnit (ι₀ (birkhoffT hr hc)) := isUnit_iff_ne_zero.mpr ht_ne
  let ιL₀ : L₀ →ₐ[k] F :=
    IsLocalization.Away.liftAlgHom (f := ι₀) (birkhoffT hr hc) ht_unit
  have hιL₀_alg : ∀ x : A₀, ιL₀ (algebraMap A₀ L₀ x) = ι₀ x := fun x ↦ by
    dsimp only [ιL₀]
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  have hιL₀_inj : Function.Injective ιL₀ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, s_pow⟩, hzs⟩ := IsLocalization.surj (Submonoid.powers (birkhoffT hr hc)) z
    have ha0 : ι₀ a = 0 := by
      have h1 := congrArg ιL₀ hzs
      rw [map_mul, hz, zero_mul, hιL₀_alg] at h1
      exact h1.symm
    have ha_zero : a = 0 := hι₀_inj (by rwa [map_zero])
    rw [ha_zero, map_zero] at hzs
    have hu : IsUnit (algebraMap A₀ L₀ s_pow) := IsLocalization.map_units L₀ s_pow
    exact hu.mul_right_cancel (by rw [hzs, zero_mul])
  let ιL₁ : L₁ →ₐ[k] F := ιL₀.comp (birkhoffGlueEquiv hr hc).symm.toAlgHom
  have hιL₁_inj : Function.Injective ιL₁ :=
    hιL₀_inj.comp (birkhoffGlueEquiv hr hc).symm.injective
  let ι₁ : A₁ →ₐ[k] F := ιL₁.comp (IsScalarTower.toAlgHom k A₁ L₁)
  have hι₁_inj : Function.Injective ι₁ :=
    hιL₁_inj.comp (birkhoff_algebraMap_locAway_injective hr hc.rev)
  let S₁ : Subalgebra k F := ι₁.range
  have hglue : ∀ x : A₀, ιL₁ (birkhoffToLocRev hr hc x) = ι₀ x := fun x ↦ by
    dsimp only [ιL₁]
    rw [AlgHom.comp_apply, ← birkhoffGlueEquiv_algebraMap hr hc x]
    change ιL₀ ((birkhoffGlueEquiv hr hc).symm (birkhoffGlueEquiv hr hc (algebraMap A₀ L₀ x))) = _
    rw [AlgEquiv.symm_apply_apply, hιL₀_alg]
  have hι₁_T : ι₁ (birkhoffT hr hc.rev) = t⁻¹ := by
    have hmul : ι₁ (birkhoffT hr hc.rev) * t = 1 := by
      have h1 : algebraMap A₁ L₁ (birkhoffT hr hc.rev) *
          birkhoffToLocRev hr hc (birkhoffT hr hc) = 1 := by
        rw [birkhoffToLocRev_birkhoffT, IsLocalization.Away.mul_invSelf]
      have h2 := congrArg ιL₁ h1
      rw [map_mul, map_one, hglue] at h2
      exact h2
    exact eq_inv_of_mul_eq_one_left hmul
  -- Step 3: Exact coordinate criterion for `t⁻¹ ^ n * ι₀ x ∈ S₁`.
  have hS₁_mem_iff : ∀ (n : ℕ) (x : A₀),
      t⁻¹ ^ n * ι₀ x ∈ S₁ ↔
        ∀ (l : Fin d) (u : ℕ), n < birkhoffWeight r s l + u → (x.coord l).coeff u = 0 :=
    fun n x ↦ by
      have hlhs : t⁻¹ ^ n * ι₀ x =
          ιL₁ (algebraMap A₁ L₁ (birkhoffT hr hc.rev) ^ n * birkhoffToLocRev hr hc x) := by
        rw [map_mul, map_pow, hglue]
        congr 1
        exact congrArg (· ^ n) hι₁_T.symm
      rw [hlhs, ← mem_chart1_mul_pow_iff hr hc n x]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨y, hιL₁_inj hy⟩
      · rintro ⟨y, hy⟩
        exact ⟨y, congrArg ιL₁ hy⟩
  -- Step 4: Integrality, fraction rings, and normality for `S₀` and `S₁`.
  have ht0 : t ∈ S₀ := ⟨birkhoffT hr hc, rfl⟩
  have ht1 : t⁻¹ ∈ S₁ := ⟨birkhoffT hr hc.rev, hι₁_T⟩
  have hS0_int : ∀ a ∈ S₀, _root_.IsIntegral (Algebra.adjoin k {t}) a :=
    isIntegral_birkhoff_range hr hc ι₀ t rfl
  have hS1_int : ∀ a ∈ S₁, _root_.IsIntegral (Algebra.adjoin k {t⁻¹}) a :=
    isIntegral_birkhoff_range hr hc.rev ι₁ t⁻¹ hι₁_T
  let e₀ : A₀ ≃ₐ[k] S₀ := AlgEquiv.ofInjective ι₀ hι₀_inj
  have hS0_frac : IsFractionRing S₀ F :=
    IsFractionRing.of_ringEquiv_left e₀.symm.toRingEquiv fun x ↦ by
      exact (congrArg Subtype.val (e₀.apply_symm_apply x)).symm
  have hS0_ic : IsIntegrallyClosed S₀ :=
    isIntegrallyClosed_range_of_injective ι₀ hι₀_inj hS0_frac
  have hS1_frac : IsFractionRing S₁ F := by
    refine ⟨?_, ?_, ?_⟩
    · intro y
      have hy_ne : (y : F) ≠ 0 := fun h0 ↦ by
        have hy0 : (y : S₁) = 0 := Subtype.ext h0
        have := (mem_nonZeroDivisors_iff.mp y.2).1 1 (by rw [hy0, zero_mul])
        exact one_ne_zero this
      exact isUnit_iff_ne_zero.mpr hy_ne
    · intro z
      obtain ⟨⟨a, b⟩, hzb⟩ := IsLocalization.surj (nonZeroDivisors A₀) z
      change z * ι₀ b.1 = ι₀ a at hzb
      let Na : ℕ := Finset.univ.sup fun l : Fin d ↦
        (a.coord l).natDegree + birkhoffWeight r s l
      let Nb : ℕ := Finset.univ.sup fun l : Fin d ↦
        (b.1.coord l).natDegree + birkhoffWeight r s l
      let N : ℕ := max Na Nb
      have ha_mem : t⁻¹ ^ N * ι₀ a ∈ S₁ := (hS₁_mem_iff N a).mpr fun l u hu ↦ by
        have hle : (a.coord l).natDegree + birkhoffWeight r s l ≤ Na :=
          Finset.le_sup (f := fun l : Fin d ↦ (a.coord l).natDegree + birkhoffWeight r s l)
            (Finset.mem_univ l)
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hb_mem : t⁻¹ ^ N * ι₀ b.1 ∈ S₁ := (hS₁_mem_iff N b.1).mpr fun l u hu ↦ by
        have hle : (b.1.coord l).natDegree + birkhoffWeight r s l ≤ Nb :=
          Finset.le_sup (f := fun l : Fin d ↦ (b.1.coord l).natDegree + birkhoffWeight r s l)
            (Finset.mem_univ l)
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hb_ne : t⁻¹ ^ N * ι₀ b.1 ≠ 0 := by
        refine mul_ne_zero (pow_ne_zero N (inv_ne_zero ht_ne)) ?_
        have hb0 : b.1 ≠ 0 := fun h0 ↦
          one_ne_zero ((mem_nonZeroDivisors_iff.mp b.2).1 1 (by rw [h0, zero_mul]))
        simpa only [map_zero] using hι₀_inj.ne_iff.mpr hb0
      have hb_nzd : (⟨t⁻¹ ^ N * ι₀ b.1, hb_mem⟩ : S₁) ∈ nonZeroDivisors S₁ :=
        mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hb_ne (congrArg Subtype.val h0)
      refine ⟨(⟨t⁻¹ ^ N * ι₀ a, ha_mem⟩,
        ⟨⟨t⁻¹ ^ N * ι₀ b.1, hb_mem⟩, hb_nzd⟩), ?_⟩
      change z * (t⁻¹ ^ N * ι₀ b.1) = t⁻¹ ^ N * ι₀ a
      calc z * (t⁻¹ ^ N * ι₀ b.1) = t⁻¹ ^ N * (z * ι₀ b.1) := by ring
        _ = t⁻¹ ^ N * ι₀ a := by rw [hzb]
    · intro x y hxy
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      exact Subtype.ext hxy
  have hS1_ic : IsIntegrallyClosed S₁ :=
    isIntegrallyClosed_range_of_injective ι₁ hι₁_inj hS1_frac
  -- Step 5: `F` has dimension `d` over `k⟮t⟯` with basis `ι₀ (birkhoffGen i)`.
  let v : Fin d → F := fun i ↦ ι₀ (birkhoffGen hr hc i)
  have hli_F : LinearIndependent k⟮t⟯ v := by
    let Q : IntermediateField k F :=
      { carrier := {z : F |
          ∃ p q : k[X], q ≠ 0 ∧ z * Polynomial.aeval t q = Polynomial.aeval t p}
        add_mem' := fun {x y} ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩ ↦
          ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, by
            rw [map_add, map_mul, map_mul, map_mul, add_mul]
            calc x * (Polynomial.aeval t q₁ * Polynomial.aeval t q₂) +
                  y * (Polynomial.aeval t q₁ * Polynomial.aeval t q₂)
                = (x * Polynomial.aeval t q₁) * Polynomial.aeval t q₂ +
                  (y * Polynomial.aeval t q₂) * Polynomial.aeval t q₁ := by ring
              _ = Polynomial.aeval t p₁ * Polynomial.aeval t q₂ +
                  Polynomial.aeval t p₂ * Polynomial.aeval t q₁ := by rw [h₁, h₂]⟩
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        mul_mem' := fun {x y} ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩ ↦
          ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by
            rw [map_mul, map_mul]
            calc x * y * (Polynomial.aeval t q₁ * Polynomial.aeval t q₂)
                = (x * Polynomial.aeval t q₁) * (y * Polynomial.aeval t q₂) := by ring
              _ = Polynomial.aeval t p₁ * Polynomial.aeval t p₂ := by rw [h₁, h₂]⟩
        inv_mem' := fun {x} ⟨p, q, hq, h⟩ ↦ by
          by_cases hx : x = 0
          · subst hx; exact ⟨0, 1, one_ne_zero, by simp⟩
          · have hq_ne : Polynomial.aeval t q ≠ 0 := by
              have hinj := transcendental_iff_injective.mp ht
              simpa only [map_zero] using hinj.ne_iff.mpr hq
            have hp_ne : p ≠ 0 := fun hp0 ↦ by
              rw [hp0, map_zero] at h
              exact mul_ne_zero hx hq_ne h
            refine ⟨q, p, hp_ne, ?_⟩
            rw [← h, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
        algebraMap_mem' := fun a ↦ ⟨Polynomial.C a, 1, one_ne_zero, by simp⟩ }
    have hle_Q : k⟮t⟯ ≤ Q :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        ⟨Polynomial.X, 1, one_ne_zero, by simp⟩)
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hrat : ∀ i : Fin d, ∃ p q : k[X],
        q ≠ 0 ∧ (g i : F) * Polynomial.aeval t q = Polynomial.aeval t p :=
      fun i ↦ hle_Q (g i).2
    choose p q hq_ne hgpq using hrat
    let Qall : k[X] := ∏ j : Fin d, q j
    have hQall_ne : Qall ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hq_ne j
    have hterm : ∀ i : Fin d,
        Polynomial.aeval t Qall * ((g i : F) * v i) =
          ι₀ (algebraMap k[X] A₀ (p i * ∏ j ∈ Finset.univ.erase i, q j) *
            birkhoffGen hr hc i) := fun i ↦ by
      have hQsplit : Qall = q i * ∏ j ∈ Finset.univ.erase i, q j :=
        (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
      rw [map_mul, hι₀_poly, hQsplit, map_mul, map_mul]
      calc Polynomial.aeval t (q i) * Polynomial.aeval t (∏ j ∈ Finset.univ.erase i, q j) *
            ((g i : F) * v i)
          = ((g i : F) * Polynomial.aeval t (q i)) *
              Polynomial.aeval t (∏ j ∈ Finset.univ.erase i, q j) * v i := by ring
        _ = Polynomial.aeval t (p i) *
              Polynomial.aeval t (∏ j ∈ Finset.univ.erase i, q j) * v i := by rw [hgpq i]
    have hA_zero : ∑ i : Fin d,
        algebraMap k[X] A₀ (p i * ∏ j ∈ Finset.univ.erase i, q j) * birkhoffGen hr hc i = 0 := by
      apply hι₀_inj
      rw [map_sum, map_zero]
      trans Polynomial.aeval t Qall * (∑ i : Fin d, (g i : F) * v i)
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (hterm i).symm
      · change Polynomial.aeval t Qall * (∑ i : Fin d, g i • v i) = 0
        rw [hg, mul_zero]
    intro i
    have hci := congrArg (fun x : A₀ ↦ x.coord i) hA_zero
    rw [BirkhoffAlg.sum_coord, BirkhoffAlg.zero_coord] at hci
    rw [Finset.sum_eq_single i] at hci
    · rw [birkhoffPoly_mul_coord, birkhoffGen_coord] at hci
      simp only [↓reduceIte, mul_one] at hci
      have hprod_ne : ∏ j ∈ Finset.univ.erase i, q j ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hq_ne j
      have hpi : p i = 0 := (mul_eq_zero.mp hci).resolve_right hprod_ne
      have hq_neF : Polynomial.aeval t (q i) ≠ 0 := by
        have hinj := transcendental_iff_injective.mp ht
        simpa only [map_zero] using hinj.ne_iff.mpr (hq_ne i)
      have hgiF : (g i : F) = 0 := by
        have h1 := hgpq i
        rw [hpi, map_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right hq_neF
      exact Subtype.ext hgiF
    · intro j _ hji
      rw [birkhoffPoly_mul_coord, birkhoffGen_coord]
      simp only [Ne.symm hji, ↓reduceIte, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hspan_F : Submodule.span k⟮t⟯ (Set.range v) = ⊤ := by
    let W : Submodule k⟮t⟯ F := Submodule.span k⟮t⟯ (Set.range v)
    have hpoly_mem : ∀ p : k[X], Polynomial.aeval t p ∈ k⟮t⟯ := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      | monomial n a =>
        rw [Polynomial.aeval_monomial]
        exact mul_mem (algebraMap_mem k⟮t⟯ a)
          (pow_mem (IntermediateField.mem_adjoin_simple_self k t) n)
    have hA₀_mem : ∀ x : A₀, ι₀ x ∈ W := fun x ↦ by
      rw [birkhoffAlg_eq_sum x, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_mul, hι₀_poly]
      have hsmul : Polynomial.aeval t (x.coord i) * v i =
          (⟨Polynomial.aeval t (x.coord i), hpoly_mem (x.coord i)⟩ : k⟮t⟯) • v i := rfl
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hW_one : (1 : F) ∈ W := by
      have h1 : ι₀ 1 = 1 := map_one ι₀
      rw [← h1]
      exact hA₀_mem 1
    have hW_mul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
      intro x hx
      refine Submodule.span_induction (p := fun z _ ↦ ∀ y ∈ W, z * y ∈ W) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩ y hy
        refine Submodule.span_induction (p := fun w _ ↦ v i * w ∈ W) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨j, rfl⟩
          change ι₀ (birkhoffGen hr hc i) * ι₀ (birkhoffGen hr hc j) ∈ W
          rw [← map_mul]
          exact hA₀_mem _
        · rw [mul_zero]; exact W.zero_mem
        · intro w₁ w₂ _ _ h₁ h₂; rw [mul_add]; exact W.add_mem h₁ h₂
        · intro α w _ hw
          rw [mul_smul_comm]
          exact W.smul_mem α hw
      · intro y _; rw [zero_mul]; exact W.zero_mem
      · intro z₁ z₂ _ _ h₁ h₂ y hy; rw [add_mul]; exact W.add_mem (h₁ y hy) (h₂ y hy)
      · intro α z _ hz y hy; rw [smul_mul_assoc]; exact W.smul_mem α (hz y hy)
    have hW_fin : FiniteDimensional k⟮t⟯ W :=
      Module.Finite.of_fg_top (by
        rw [Submodule.fg_top]
        exact Submodule.fg_span (Set.finite_range v))
    have hW_inv : ∀ w ∈ W, w ≠ 0 → w⁻¹ ∈ W := fun w hw hw_ne ↦ by
      let L : W →ₗ[k⟮t⟯] W :=
        { toFun := fun z ↦ ⟨w * z.1, hW_mul w hw z.1 z.2⟩
          map_add' := fun z₁ z₂ ↦ Subtype.ext (mul_add w z₁.1 z₂.1)
          map_smul' := fun α z ↦ Subtype.ext (mul_smul_comm α w z.1) }
      have hL_inj : Function.Injective L := fun z₁ z₂ hz ↦
        Subtype.ext (mul_left_cancel₀ hw_ne (congrArg Subtype.val hz))
      have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
      obtain ⟨u, hu⟩ := hL_surj ⟨1, hW_one⟩
      have hwu : w * u.1 = 1 := congrArg Subtype.val hu
      have hu_eq : w⁻¹ = u.1 := (eq_inv_of_mul_eq_one_right hwu).symm
      rw [hu_eq]
      exact u.2
    refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨⟨a, b⟩, hzb⟩ := IsLocalization.surj (nonZeroDivisors A₀) z
    change z * ι₀ b.1 = ι₀ a at hzb
    have hb_ne : ι₀ b.1 ≠ 0 := by
      have hb0 : b.1 ≠ 0 := fun h0 ↦
        one_ne_zero ((mem_nonZeroDivisors_iff.mp b.2).1 1 (by rw [h0, zero_mul]))
      simpa only [map_zero] using hι₀_inj.ne_iff.mpr hb0
    have hz_eq : z = ι₀ a * (ι₀ b.1)⁻¹ := by
      calc z = z * (ι₀ b.1 * (ι₀ b.1)⁻¹) := by rw [mul_inv_cancel₀ hb_ne, mul_one]
        _ = (z * ι₀ b.1) * (ι₀ b.1)⁻¹ := by ring
        _ = ι₀ a * (ι₀ b.1)⁻¹ := by rw [hzb]
    rw [hz_eq]
    exact hW_mul _ (hA₀_mem a) _ (hW_inv _ (hA₀_mem b.1) hb_ne)
  let bF : Module.Basis (Fin d) k⟮t⟯ F := Module.Basis.mk hli_F (le_of_eq hspan_F.symm)
  have hfin : FiniteDimensional k⟮t⟯ F := Module.Finite.of_basis bF
  have hrank : Module.finrank k⟮t⟯ F = khoslaDegree r s := by
    rw [Module.finrank_eq_card_basis bF, Fintype.card_fin]
  -- Step 6: Explicit `k`-basis of `twoChartGlobalSections t S₀ S₁ n` for every `n : ℕ`.
  let Idx (n : ℕ) :=
    { p : Fin d × Fin (n + 1) // birkhoffWeight r s p.1 + p.2.val ≤ n }
  let secElem (n : ℕ) (p : Idx n) : A₀ :=
    algebraMap k[X] A₀ (Polynomial.X ^ p.1.2.val) * birkhoffGen hr hc p.1.1
  have hsec_mem : ∀ (n : ℕ) (p : Idx n), ι₀ (secElem n p) ∈ twoChartGlobalSections t S₀ S₁ n :=
    fun n p ↦ by
      rw [mem_twoChartGlobalSections_iff]
      refine ⟨⟨secElem n p, rfl⟩, (hS₁_mem_iff n (secElem n p)).mpr fun l u hu ↦ ?_⟩
      dsimp only [secElem]
      rw [birkhoffPoly_mul_coord, birkhoffGen_coord]
      split_ifs with hlp
      · subst hlp
        rw [mul_one, Polynomial.coeff_X_pow]
        have hne : u ≠ p.1.2.val := by have := p.2; omega
        simp [hne]
      · simp
  have hfinrank_sec : ∀ n : ℕ,
      Module.finrank k (twoChartGlobalSections t S₀ S₁ n) = Fintype.card (Idx n) := by
    intro n
    let bFun : Idx n → twoChartGlobalSections t S₀ S₁ n :=
      fun p ↦ ⟨ι₀ (secElem n p), hsec_mem n p⟩
    have hb_li : LinearIndependent k bFun := by
      rw [Fintype.linearIndependent_iff]
      intro α hα
      have hF : ∑ p : Idx n, α p • ι₀ (secElem n p) = 0 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using
          congrArg Subtype.val hα
      have hA : ∑ p : Idx n, algebraMap k[X] A₀ (Polynomial.C (α p) * Polynomial.X ^ p.1.2.val) *
          birkhoffGen hr hc p.1.1 = 0 := by
        apply hι₀_inj
        rw [map_sum, map_zero, ← hF]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← map_smul]
        congr 1
        dsimp only [secElem]
        rw [map_mul, mul_assoc]
        exact (Algebra.smul_def (α p) _).symm
      intro p₀
      have hc0 := congrArg (fun x : A₀ ↦ (x.coord p₀.1.1).coeff p₀.1.2.val) hA
      rw [BirkhoffAlg.sum_coord, BirkhoffAlg.zero_coord, Polynomial.coeff_zero,
        polynomial_finset_sum_coeff, Finset.sum_eq_single p₀] at hc0
      · rw [birkhoffPoly_mul_coord, birkhoffGen_coord] at hc0
        simp only [↓reduceIte, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ↓reduceIte, mul_one] at hc0
        exact hc0
      · intro p _ hpp
        rw [birkhoffPoly_mul_coord, birkhoffGen_coord]
        split_ifs with hl
        · rw [mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have hne : p₀.1.2.val ≠ p.1.2.val := fun hu ↦
            hpp (Subtype.ext (Prod.ext hl.symm (Fin.ext hu.symm)))
          simp [hne]
        · simp
      · intro hnot; exact absurd (Finset.mem_univ p₀) hnot
    have hb_span : Submodule.span k (Set.range bFun) = ⊤ := by
      refine eq_top_iff.mpr fun f _ ↦ ?_
      have hf := (mem_twoChartGlobalSections_iff.mp f.2)
      obtain ⟨x, hx⟩ := hf.1
      change ι₀ x = f.1 at hx
      have hvan : ∀ (l : Fin d) (u : ℕ), n < birkhoffWeight r s l + u →
          (x.coord l).coeff u = 0 := (hS₁_mem_iff n x).mp (by rw [hx]; exact hf.2)
      have hx_sum : x = ∑ p : Idx n,
          algebraMap k[X] A₀ (Polynomial.C ((x.coord p.1.1).coeff p.1.2.val) *
            Polynomial.X ^ p.1.2.val) * birkhoffGen hr hc p.1.1 := by
        refine BirkhoffAlg.ext fun l ↦ ?_
        ext u
        rw [BirkhoffAlg.sum_coord, polynomial_finset_sum_coeff]
        by_cases hle : birkhoffWeight r s l + u ≤ n
        · have hu_lt : u < n + 1 := by omega
          let p₀ : Idx n := ⟨(l, ⟨u, hu_lt⟩), hle⟩
          rw [Finset.sum_eq_single p₀]
          · rw [birkhoffPoly_mul_coord, birkhoffGen_coord]
            simp only [p₀, ↓reduceIte, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          · intro p _ hpp
            rw [birkhoffPoly_mul_coord, birkhoffGen_coord]
            split_ifs with hl
            · rw [mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              have hne : u ≠ p.1.2.val := fun hu ↦
                hpp (Subtype.ext (Prod.ext hl.symm (Fin.ext hu.symm)))
              simp [hne]
            · simp
          · intro hnot; exact absurd (Finset.mem_univ p₀) hnot
        · rw [hvan l u (by omega)]
          symm
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          rw [birkhoffPoly_mul_coord, birkhoffGen_coord]
          split_ifs with hl
          · subst hl
            rw [mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            have hne : u ≠ p.1.2.val := by have := p.2; omega
            simp [hne]
          · simp
      have hf_eq : f = ∑ p : Idx n, ((x.coord p.1.1).coeff p.1.2.val) • bFun p := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        conv_lhs => rw [← hx, hx_sum, map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        change ι₀ _ = ((x.coord p.1.1).coeff p.1.2.val) • ι₀ (secElem n p)
        rw [← map_smul]
        congr 1
        dsimp only [secElem]
        rw [map_mul, mul_assoc]
        exact (Algebra.smul_def _ _).symm
      rw [hf_eq]
      exact Submodule.sum_mem _ fun p _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    let b : Module.Basis (Idx n) k (twoChartGlobalSections t S₀ S₁ n) :=
      Module.Basis.mk hb_li (le_of_eq hb_span.symm)
    exact Module.finrank_eq_card_basis b
  -- Step 7: Asymptotic Hilbert polynomial, `h⁰(D) = r + 1`, and `h⁰(2D) = 2d + 1 - g`.
  have hHilb : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      Module.finrank k (twoChartGlobalSections t S₀ S₁ n) =
        n * khoslaDegree r s + 1 - khoslaGenus r s :=
    ⟨3, fun n hn ↦ (hfinrank_sec n).trans (card_birkhoffMonomials_eq hr hn)⟩
  have h2 : Module.finrank k (twoChartGlobalSections t S₀ S₁ 2) =
      2 * khoslaDegree r s + 1 - khoslaGenus r s :=
    (hfinrank_sec 2).trans (card_birkhoffSec2Idx hr)
  have h1 : Module.finrank k (twoChartGlobalSections t S₀ S₁ 1) = r + 1 := by
    rw [hfinrank_sec 1]
    have hd_ge : r ≤ d := by change r ≤ r * s + r; omega
    let toIdx : Fin (r + 1) → Idx 1 := fun a ↦
      if h : a.val = r then
        ⟨(⟨0, khoslaDegree_pos hr⟩, ⟨1, by omega⟩), by
          simp only [birkhoffWeight_zero (khoslaDegree_pos hr), zero_add, le_rfl]⟩
      else
        ⟨(⟨a.val, by have := a.isLt; omega⟩, ⟨0, by omega⟩), by
          dsimp only
          by_cases ha0 : a.val = 0
          · have heq : (⟨a.val, by have := a.isLt; omega⟩ : Fin d) =
                ⟨0, khoslaDegree_pos hr⟩ := Fin.ext ha0
            simp only [heq, birkhoffWeight_zero (khoslaDegree_pos hr), add_zero, Nat.zero_le]
          · rw [birkhoffWeight_eq_one_of_lt ⟨a.val, by have := a.isLt; omega⟩
              (by dsimp only; omega) (by have := a.isLt; dsimp only; omega)]⟩
    let ofIdx : Idx 1 → Fin (r + 1) := fun p ↦
      if p.1.2.val = 1 then Fin.last r
      else ⟨p.1.1.val, by
        by_contra hge
        have hw := two_le_birkhoffWeight_of_ge hr p.1.1 (by omega)
        have := p.2; omega⟩
    have hbij : Function.Bijective toIdx := by
      refine ⟨fun a b hab ↦ ?_, fun p ↦ ?_⟩
      · have hval := congrArg ofIdx hab
        have hleft : ∀ x : Fin (r + 1), ofIdx (toIdx x) = x := fun x ↦ by
          by_cases hxr : x.val = r
          · simp only [toIdx, ofIdx, hxr, ↓reduceDIte, ↓reduceIte]
            exact Fin.ext hxr.symm
          · simp only [toIdx, ofIdx, hxr, ↓reduceDIte, zero_ne_one, ↓reduceIte]
        rwa [hleft a, hleft b] at hval
      · refine ⟨ofIdx p, ?_⟩
        dsimp only [ofIdx, toIdx]
        by_cases hp2 : p.1.2.val = 1
        · have hp1 : p.1.1.val = 0 := by
            by_contra hne
            by_cases hlt : p.1.1.val < r
            · have hw := birkhoffWeight_eq_one_of_lt p.1.1 (by omega) hlt
              have := p.2; omega
            · have hw := two_le_birkhoffWeight_of_ge hr p.1.1 (by omega)
              have := p.2; omega
          simp only [hp2, ↓reduceIte, Fin.val_last]
          exact Subtype.ext (Prod.ext (Fin.ext hp1.symm) (Fin.ext hp2.symm))
        · have hp2_zero : p.1.2.val = 0 := by have := p.1.2.isLt; omega
          have hp1_lt : p.1.1.val < r := by
            by_contra hge
            have hw := two_le_birkhoffWeight_of_ge hr p.1.1 (by omega)
            have := p.2; omega
          have hne_r : p.1.1.val ≠ r := by omega
          simp only [hp2, ↓reduceIte, hne_r]
          exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext hp2_zero.symm))
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  -- Step 8: Maximal quadric rank lower bound from `hdet`.
  have hrk : min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s) ≤
      Module.finrank k (riemannRochMulSpan (twoChartGlobalSections t S₀ S₁ 1)) := by
    let V₁ := twoChartGlobalSections t S₀ S₁ 1
    let V₂ := twoChartGlobalSections t S₀ S₁ 2
    let m := min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s)
    have hsec1_mem : ∀ a : Fin (r + 1), ι₀ (birkhoffSec1 hr c hc a) ∈ V₁ := fun a ↦ by
      by_cases har : a.val = r
      · have ha : a = Fin.last r := Fin.ext har
        rw [ha, birkhoffSec1_last]
        have hT_eq : birkhoffT hr hc =
            secElem 1 ⟨(⟨0, khoslaDegree_pos hr⟩, ⟨1, by omega⟩), by
              simp [birkhoffWeight_zero (khoslaDegree_pos hr)]⟩ := by
          dsimp only [secElem]
          rw [pow_one, birkhoffGen_zero, mul_one]
          rfl
        rw [hT_eq]
        exact hsec_mem 1 _
      · by_cases ha0 : a.val = 0
        · have ha : a = 0 := Fin.ext ha0
          rw [ha, birkhoffSec1_zero]
          have h1_eq : (1 : A₀) =
              secElem 1 ⟨(⟨0, khoslaDegree_pos hr⟩, ⟨0, by omega⟩), by
                simp [birkhoffWeight_zero (khoslaDegree_pos hr)]⟩ := by
            dsimp only [secElem]
            rw [pow_zero, map_one, one_mul, birkhoffGen_zero]
          rw [h1_eq]
          exact hsec_mem 1 _
        · have hj : a.val - 1 < r - 1 := by have := a.isLt; omega
          have ha : a = ⟨(⟨a.val - 1, hj⟩ : Fin (r - 1)).val + 1, by dsimp; omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [ha, birkhoffSec1_succ_lt hr hc ⟨a.val - 1, hj⟩]
          have hgen_eq : birkhoffGen hr hc ⟨a.val - 1 + 1, by
              change a.val - 1 + 1 < r * s + r
              have := Nat.zero_le (r * s); omega⟩ =
              secElem 1 ⟨(⟨a.val - 1 + 1, by
                change a.val - 1 + 1 < r * s + r
                have := Nat.zero_le (r * s); omega⟩, ⟨0, by omega⟩), by
                rw [birkhoffWeight_one_block ⟨a.val - 1, hj⟩]; simp⟩ := by
            dsimp only [secElem]
            rw [pow_zero, map_one, one_mul]
          rw [hgen_eq]
          exact hsec_mem 1 _
    have hspan_le : riemannRochMulSpan V₁ ≤ V₂ := by
      rw [riemannRochMulSpan_def, Submodule.span_le]
      rintro _ ⟨f, hf, g, hg, rfl⟩
      change f ∈ twoChartGlobalSections t S₀ S₁ 1 at hf
      change g ∈ twoChartGlobalSections t S₀ S₁ 1 at hg
      change f * g ∈ twoChartGlobalSections t S₀ S₁ 2
      rw [mem_twoChartGlobalSections_iff] at hf hg ⊢
      refine ⟨S₀.mul_mem hf.1 hg.1, ?_⟩
      have hmul : t⁻¹ ^ 2 * (f * g) = (t⁻¹ ^ 1 * f) * (t⁻¹ ^ 1 * g) := by ring
      rw [hmul]
      exact S₁.mul_mem hf.2 hg.2
    have hV₂_fin : FiniteDimensional k V₂ := by
      have hpos : 0 < Module.finrank k V₂ := by
        rw [h2]
        have hd : khoslaDegree r s = r * s + r := rfl
        have hg : khoslaGenus r s = r * s + s := rfl
        have hrs : s ≤ r * s := Nat.le_mul_of_pos_left s (by omega)
        omega
      exact Module.finite_of_finrank_pos hpos
    have hspan_fin : FiniteDimensional k (riemannRochMulSpan V₁) :=
      Submodule.finiteDimensional_of_le hspan_le
    let prodA₀ : Sym2 (Fin (r + 1)) → A₀ :=
      Sym2.lift ⟨fun a b ↦ birkhoffSec1 hr c hc a * birkhoffSec1 hr c hc b,
        fun a b ↦ mul_comm _ _⟩
    have hprod_mem : ∀ q : Sym2 (Fin (r + 1)), ι₀ (prodA₀ q) ∈ riemannRochMulSpan V₁ := fun q ↦ by
      induction q using Sym2.ind with
      | _ a b =>
        rw [riemannRochMulSpan_def]
        exact Submodule.subset_span
          ⟨ι₀ (birkhoffSec1 hr c hc a), hsec1_mem a,
           ι₀ (birkhoffSec1 hr c hc b), hsec1_mem b, map_mul ι₀ _ _⟩
    let fam : Fin m → riemannRochMulSpan V₁ := fun i ↦ ⟨ι₀ (prodA₀ (rows i)), hprod_mem (rows i)⟩
    have hfam_li : LinearIndependent k fam := by
      rw [Fintype.linearIndependent_iff]
      intro α hα
      have hF : ∑ i : Fin m, α i • ι₀ (prodA₀ (rows i)) = 0 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using
          congrArg Subtype.val hα
      have hA : ∑ i : Fin m, α i • prodA₀ (rows i) = 0 := by
        apply hι₀_inj
        rw [map_sum, map_zero, ← hF]
        refine Finset.sum_congr rfl fun i _ ↦ map_smul ι₀ (α i) _
      let M : Matrix (Fin m) (Fin m) k := (birkhoffQuadMat hr hc).submatrix rows cols
      have hvecMul : α ᵥ* M = 0 := by
        ext j
        have hc0 := congrArg (fun x : A₀ ↦ (x.coord (cols j).1.1).coeff (cols j).1.2.val) hA
        rw [BirkhoffAlg.sum_coord, BirkhoffAlg.zero_coord, Polynomial.coeff_zero,
          polynomial_finset_sum_coeff] at hc0
        change ∑ i : Fin m, α i * M i j = 0
        rw [← hc0]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsmul_coord : ((α i • prodA₀ (rows i)).coord (cols j).1.1).coeff (cols j).1.2.val =
            α i * ((prodA₀ (rows i)).coord (cols j).1.1).coeff (cols j).1.2.val := by
          have h1 : α i • prodA₀ (rows i) =
              algebraMap k[X] A₀ (Polynomial.C (α i)) * prodA₀ (rows i) :=
            Algebra.smul_def (α i) (prodA₀ (rows i))
          rw [h1, birkhoffPoly_mul_coord, Polynomial.coeff_C_mul]
        rw [hsmul_coord]
        congr 1
        dsimp only [M, Matrix.submatrix_apply]
        induction rows i using Sym2.ind with
        | _ a b =>
          rw [birkhoffQuadMat_mk]
          rfl
      have hα0 : α = 0 := by
        calc α = α ᵥ* (1 : Matrix (Fin m) (Fin m) k) := (Matrix.vecMul_one α).symm
          _ = α ᵥ* (M * M⁻¹) := by
              rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)]
          _ = (α ᵥ* M) ᵥ* M⁻¹ := (Matrix.vecMul_vecMul α M M⁻¹).symm
          _ = 0 := by rw [hvecMul, Matrix.zero_vecMul]
      exact fun i ↦ congrFun hα0 i
    have hcard := hfam_li.fintype_card_le_finrank
    rwa [Fintype.card_fin] at hcard
  exact exists_regularProperCurve_of_twoChartSubalgebras t ht S₀ S₁ ht0 ht1 hS0_int hS1_int
    hS0_ic hS1_ic hS0_frac hS1_frac hfin hrank hHilb h1 h2 hrk

/-- **Complete proof under standard Lean axioms of the Khosla--Farkas Maximal Quadric Rank Theorem
at `ρ = 0`**:
over an algebraically closed field `k` of characteristic zero and for all `r ≥ 2`, `s ≥ 1`, there
exist a smooth proper curve `C` of genus `g = khoslaGenus r s` and a divisor `D` of degree
`d = khoslaDegree r s` with `h⁰(D) = r + 1`, `h⁰(2D) = 2d + 1 - g`, and maximal quadratic
multiplication rank `min ((r + 2).choose 2) (2d + 1 - g)`, combining the explicit biquadratic
witness at `r = 2` with the smoothed Birkhoff two-chart curve for `r ≥ 3`. -/
theorem khoslaFarkas_maximalQuadricRank_proof
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    {r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) :
    ∃ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
        (D : TauCeti.Divisor k C.toScheme.functionField),
      C.toScheme.genus k = khoslaGenus r s ∧
      TauCeti.Divisor.degree D = (khoslaDegree r s : ℤ) ∧
      TauCeti.Divisor.dim D = r + 1 ∧
      TauCeti.Divisor.dim (D + D) = 2 * khoslaDegree r s + 1 - khoslaGenus r s ∧
      Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) =
        min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s) := by
  by_cases hr2 : r = 2
  · subst hr2
    exact khoslaFarkas_maximalQuadricRank_r_eq_two k hs
  · have hr3 : 3 ≤ r := by omega
    obtain ⟨c, hc, rows, cols, hjac0, hjac1, hdet⟩ :=
      exists_birkhoff_over_field (k := k) hr3 hs
    obtain ⟨hdom0, hic0, _, hic1⟩ :=
      birkhoffAlg_isDomain_and_isIntegrallyClosed hr hc hjac0 hjac1
    exact khoslaFarkas_of_birkhoff_normal k hr hc (F := FractionRing (BirkhoffAlg hr c hc))
      rows cols hdet

end BirkhoffTwoChartCurve

end AlgebraicGeometry
