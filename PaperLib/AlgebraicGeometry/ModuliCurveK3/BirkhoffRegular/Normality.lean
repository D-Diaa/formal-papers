module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacIdeal.Gluing
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacIdeal.Jacobian
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacIdeal.Presentation
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffRegular.Regularity

/-!
# Chart Gluing and Global Normality of Birkhoff Algebras

This module characterizes global section regularity across the two Birkhoff charts and deduces
global integrality and normality of both chart algebras:

1. **Non-zero-divisor and chart gluing** (`birkhoffT_mem_nonZeroDivisors`,
   `birkhoff_algebraMap_locAway_injective`, `mem_chart1_mul_pow_iff`): characterizes when
   `T' ^ n * birkhoffToLocRev x` lies in `A₁ ⊆ Localization.Away T'` purely in terms of the
   Birkhoff weights and polynomial degrees of `x.coord l`.
2. **Global normality** (`birkhoffAlg_isDomain_and_isIntegrallyClosed`): combines local regularity
   at every maximal ideal (`birkhoff_atPrime_isDomain_and_isIntegrallyClosed`) with
   `mem_chart1_mul_pow_iff` at `n = 0` to rule out nontrivial idempotents (connectedness), deducing
   `IsDomain` and `IsIntegrallyClosed` for both `A₀` and `A₁`.

## Main declarations

* `AlgebraicGeometry.nontrivial_birkhoffAlg`: `BirkhoffAlg hr c hc` is a nontrivial ring over any
  nontrivial commutative ring `R`.
* `AlgebraicGeometry.birkhoffT_mem_nonZeroDivisors`: `birkhoffT` is a non-zero-divisor in
  `BirkhoffAlg` over any integral domain.
* `AlgebraicGeometry.birkhoff_algebraMap_locAway_injective`: injectivity of the localization map
  `BirkhoffAlg hr c hc → Localization.Away (birkhoffT hr hc)` over a domain.
* `AlgebraicGeometry.mem_chart1_mul_pow_iff`: exact coordinate criterion for
  `T' ^ n * birkhoffToLocRev x` to lie in `A₁`.
* `AlgebraicGeometry.birkhoffAlg_isDomain_and_isIntegrallyClosed`: unit Jacobian ideals on both
  charts imply both `A₀` and `A₁` are integrally closed domains.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section ChartGluing

/-- Over any nontrivial commutative ring `R`, `BirkhoffAlg hr c hc` is a nontrivial ring
(`0 ≠ 1`). -/
theorem nontrivial_birkhoffAlg {R : Type*} [CommRing R] [Nontrivial R] {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) :
    Nontrivial (BirkhoffAlg hr c hc) :=
  ⟨⟨1, 0, fun h ↦ by
    have h0 : (1 : BirkhoffAlg hr c hc).coord ⟨0, khoslaDegree_pos hr⟩ =
        (0 : BirkhoffAlg hr c hc).coord ⟨0, khoslaDegree_pos hr⟩ :=
      congrArg (fun x : BirkhoffAlg hr c hc ↦ x.coord ⟨0, khoslaDegree_pos hr⟩) h
    rw [BirkhoffAlg.one_coord, BirkhoffAlg.zero_coord] at h0
    simp at h0⟩⟩

/-- `birkhoffT` is a non-zero-divisor in `BirkhoffAlg` over any integral domain. -/
theorem birkhoffT_mem_nonZeroDivisors {R : Type*} [CommRing R] [IsDomain R] {r s : ℕ}
    (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) :
    birkhoffT hr hc ∈ nonZeroDivisors (BirkhoffAlg hr c hc) := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun x hx ↦ (birkhoffPoly_mul_eq_zero_iff Polynomial.X_ne_zero).mp hx,
    fun x hx ↦ (birkhoffPoly_mul_eq_zero_iff Polynomial.X_ne_zero).mp (by rwa [mul_comm])⟩

/-- The localization map `A → Localization.Away (birkhoffT hr hc)` is injective over a domain. -/
theorem birkhoff_algebraMap_locAway_injective {R : Type*} [CommRing R] [IsDomain R] {r s : ℕ}
    (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) :
    Function.Injective (algebraMap (BirkhoffAlg hr c hc)
      (Localization.Away (birkhoffT hr hc))) :=
  IsLocalization.injective (Localization.Away (birkhoffT hr hc))
    (Submonoid.powers_le.mpr (birkhoffT_mem_nonZeroDivisors hr hc))

/-- Exact coordinate criterion for `T' ^ n * birkhoffToLocRev x` to be regular on Chart 1:
it lies in `algebraMap A₁ L₁` if and only if every coefficient `(x.coord l).coeff u` with
`birkhoffWeight r s l + u > n` vanishes. -/
theorem mem_chart1_mul_pow_iff {R : Type*} [CommRing R] [IsDomain R] {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) (n : ℕ) (x : BirkhoffAlg hr c hc) :
    (∃ y : BirkhoffAlg hr (birkhoffRevConst c) hc.rev,
      algebraMap _ (Localization.Away (birkhoffT hr hc.rev)) y =
        algebraMap _ (Localization.Away (birkhoffT hr hc.rev)) (birkhoffT hr hc.rev) ^ n *
          birkhoffToLocRev hr hc x) ↔
      ∀ (l : Fin (khoslaDegree r s)) (u : ℕ),
        n < birkhoffWeight r s l + u → (x.coord l).coeff u = 0 := by
  let A₁ := BirkhoffAlg hr (birkhoffRevConst c) hc.rev
  let L₁ := Localization.Away (birkhoffT hr hc.rev)
  let t₁ : L₁ := algebraMap A₁ L₁ (birkhoffT hr hc.rev)
  let s₁ : L₁ := IsLocalization.Away.invSelf (birkhoffT hr hc.rev)
  have hts : t₁ * s₁ = 1 := IsLocalization.Away.mul_invSelf (birkhoffT hr hc.rev)
  let M : ℕ := Finset.univ.sup fun l : Fin (khoslaDegree r s) ↦
    (x.coord l).natDegree + birkhoffWeight r s l
  let z : A₁ := ⟨fun l ↦
    ∑ u ∈ Finset.range ((x.coord l).natDegree + 1),
      Polynomial.C ((x.coord l).coeff u) *
        Polynomial.X ^ (M + n - u - birkhoffWeight r s l)⟩
  have hM_ge : ∀ l : Fin (khoslaDegree r s),
      (x.coord l).natDegree + birkhoffWeight r s l ≤ M := fun l ↦
    Finset.le_sup (f := fun l : Fin (khoslaDegree r s) ↦
      (x.coord l).natDegree + birkhoffWeight r s l) (Finset.mem_univ l)
  have hz_loc : t₁ ^ (M + n) * birkhoffToLocRev hr hc x = algebraMap A₁ L₁ z := by
    rw [birkhoffToLocRev_apply, Finset.mul_sum]
    conv_rhs => rw [birkhoffAlg_eq_sum z, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, ← aeval_birkhoffT]
    change _ = (IsScalarTower.toAlgHom R A₁ L₁)
        (Polynomial.aeval (birkhoffT hr hc.rev) (z.coord l)) *
      algebraMap A₁ L₁ (birkhoffGen hr hc.rev l)
    rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom R A₁ L₁)
      (birkhoffT hr hc.rev)]
    have hl_le := hM_ge l
    conv_lhs =>
      arg 2; arg 1
      rw [Polynomial.as_sum_range_C_mul_X_pow (x.coord l)]
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    change ∑ u ∈ Finset.range ((x.coord l).natDegree + 1), _ =
      Polynomial.aeval t₁ (z.coord l) * algebraMap A₁ L₁ (birkhoffGen hr hc.rev l)
    dsimp only [z]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_le : u ≤ (x.coord l).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    have hpow : t₁ ^ (M + n) * (s₁ ^ u * s₁ ^ birkhoffWeight r s l) =
        t₁ ^ (M + n - u - birkhoffWeight r s l) := by
      have hsplit : M + n = (M + n - u - birkhoffWeight r s l) + (u + birkhoffWeight r s l) := by
        omega
      rw [← pow_add]
      conv_lhs => rw [hsplit]
      rw [pow_add, mul_assoc, ← mul_pow, hts, one_pow, mul_one]
    calc t₁ ^ (M + n) * (algebraMap R L₁ ((x.coord l).coeff u) * s₁ ^ u *
            (s₁ ^ birkhoffWeight r s l * algebraMap A₁ L₁ (birkhoffGen hr hc.rev l)))
        = algebraMap R L₁ ((x.coord l).coeff u) *
            (t₁ ^ (M + n) * (s₁ ^ u * s₁ ^ birkhoffWeight r s l)) *
              algebraMap A₁ L₁ (birkhoffGen hr hc.rev l) := by ring
      _ = algebraMap R L₁ ((x.coord l).coeff u) *
            t₁ ^ (M + n - u - birkhoffWeight r s l) *
              algebraMap A₁ L₁ (birkhoffGen hr hc.rev l) := by rw [hpow]
  have hcoeff_z : ∀ (l : Fin (khoslaDegree r s)) (m : ℕ),
      (z.coord l).coeff m =
        ∑ u ∈ Finset.range ((x.coord l).natDegree + 1),
          if m = M + n - u - birkhoffWeight r s l then (x.coord l).coeff u else 0 := fun l m ↦ by
    dsimp only [z]
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  have hinj := birkhoff_algebraMap_locAway_injective hr hc.rev
  constructor
  · rintro ⟨y, hy⟩ l u hu
    have hmul_eq : algebraMap A₁ L₁ (birkhoffT hr hc.rev ^ M * y) = algebraMap A₁ L₁ z := by
      rw [map_mul, map_pow, hy, ← hz_loc, pow_add]
      change t₁ ^ M * (t₁ ^ n * birkhoffToLocRev hr hc x) =
        t₁ ^ M * t₁ ^ n * birkhoffToLocRev hr hc x
      ring
    have hyz : birkhoffT hr hc.rev ^ M * y = z := hinj hmul_eq
    have hcoord : Polynomial.X ^ M * y.coord l = z.coord l := by
      have h1 := congrArg (fun w : A₁ ↦ w.coord l) hyz
      have hTM : birkhoffT hr hc.rev ^ M = algebraMap R[X] A₁ (Polynomial.X ^ M) := by
        rw [map_pow]; rfl
      rwa [hTM, birkhoffPoly_mul_coord] at h1
    by_cases hu_deg : u ≤ (x.coord l).natDegree
    · have hl_le := hM_ge l
      let m := M + n - u - birkhoffWeight r s l
      have hm_lt : m < M := by omega
      have h0 : (z.coord l).coeff m = 0 := by
        rw [← hcoord, Polynomial.coeff_X_pow_mul']
        simp [show ¬ M ≤ m by omega]
      rw [hcoeff_z, Finset.sum_eq_single u] at h0
      · simpa only [m, ↓reduceIte] using h0
      · intro v hv hvu
        have hv_le : v ≤ (x.coord l).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
        have hne : m ≠ M + n - v - birkhoffWeight r s l := by omega
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hu_deg)) hnot
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro hvan
    have hdvd : ∀ l : Fin (khoslaDegree r s), Polynomial.X ^ M ∣ z.coord l := fun l ↦ by
      rw [Polynomial.X_pow_dvd_iff]
      intro m hm
      rw [hcoeff_z]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hu_le : u ≤ (x.coord l).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hl_le := hM_ge l
      split_ifs with heq
      · exact hvan l u (by omega)
      · rfl
    choose ycoord hycoord using hdvd
    refine ⟨⟨ycoord⟩, ?_⟩
    have hTM : birkhoffT hr hc.rev ^ M = algebraMap R[X] A₁ (Polynomial.X ^ M) := by
      rw [map_pow]; rfl
    have hyz : birkhoffT hr hc.rev ^ M * (⟨ycoord⟩ : A₁) = z := BirkhoffAlg.ext fun l ↦ by
      rw [hTM, birkhoffPoly_mul_coord, ← hycoord l]
    have hloc := congrArg (algebraMap A₁ L₁) hyz
    rw [map_mul, map_pow, ← hz_loc, pow_add] at hloc
    have huM : IsUnit (t₁ ^ M) :=
      (IsLocalization.Away.algebraMap_isUnit (birkhoffT hr hc.rev)).pow M
    apply huM.mul_left_cancel
    change t₁ ^ M * algebraMap A₁ L₁ ⟨ycoord⟩ =
      t₁ ^ M * (t₁ ^ n * birkhoffToLocRev hr hc x)
    rw [← mul_assoc]
    exact hloc

end ChartGluing

section GlobalNormality

/-- If every localization `Localization.AtPrime 𝔪` at a maximal ideal `𝔪` of `A` is a normal
domain, and `s ∈ nonZeroDivisors A`, then any element `z ∈ Localization.Away s` integral over
`A` lies in `Set.range (algebraMap A (Localization.Away s))`. -/
private theorem mem_range_of_isIntegral_in_locAway {A : Type*} [CommRing A]
    (hloc : ∀ (𝔪 : Ideal A) [𝔪.IsMaximal],
      IsDomain (Localization.AtPrime 𝔪) ∧ IsIntegrallyClosed (Localization.AtPrime 𝔪))
    (s : A) (hs : s ∈ nonZeroDivisors A) (z : Localization.Away s)
    (hz : _root_.IsIntegral A z) :
    ∃ y : A, algebraMap A (Localization.Away s) y = z := by
  classical
  let L := Localization.Away s
  let C : Ideal A :=
    { carrier := {a : A | ∃ b : A, algebraMap A L a * z = algebraMap A L b}
      add_mem' := fun {a₁ a₂} ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ ↦
        ⟨b₁ + b₂, by rw [map_add, add_mul, h₁, h₂, map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun r {a} ⟨b, h⟩ ↦
        ⟨r * b, by rw [smul_eq_mul, map_mul, mul_assoc, h, map_mul]⟩ }
  by_contra hnot
  have hC_ne_top : C ≠ ⊤ := fun htop ↦ by
    obtain ⟨y, hy⟩ : (1 : A) ∈ C := htop ▸ Submodule.mem_top
    rw [map_one, one_mul] at hy
    exact hnot ⟨y, hy.symm⟩
  obtain ⟨𝔪, h𝔪_max, hC_le⟩ := Ideal.exists_le_maximal C hC_ne_top
  obtain ⟨hdom, hic⟩ := hloc 𝔪
  let R𝔪 := Localization.AtPrime 𝔪
  have _ : IsDomain R𝔪 := hdom
  let F𝔪 := FractionRing R𝔪
  have hs_nzd_loc : algebraMap A R𝔪 s ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv⟩ := (IsLocalization.map_eq_zero_iff 𝔪.primeCompl R𝔪 _).mp h0
    have hv0 : (v : A) = 0 := (mem_nonZeroDivisors_iff.mp hs).2 v hv
    exact v.2 (hv0 ▸ 𝔪.zero_mem)
  have hs_unit_F : IsUnit (algebraMap R𝔪 F𝔪 (algebraMap A R𝔪 s)) :=
    isUnit_iff_ne_zero.mpr (by
      simpa only [map_zero] using (IsFractionRing.injective R𝔪 F𝔪).ne_iff.mpr hs_nzd_loc)
  let φ : L →+* F𝔪 :=
    IsLocalization.Away.lift (g := (algebraMap R𝔪 F𝔪).comp (algebraMap A R𝔪)) s hs_unit_F
  have hφ_alg : ∀ a : A,
      φ (algebraMap A L a) = algebraMap R𝔪 F𝔪 (algebraMap A R𝔪 a) := fun a ↦
    IsLocalization.Away.lift_eq
      (g := (algebraMap R𝔪 F𝔪).comp (algebraMap A R𝔪)) s hs_unit_F a
  have hφz_int : _root_.IsIntegral R𝔪 (φ z) := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hz
    refine ⟨p.map (algebraMap A R𝔪), hp_monic.map _, ?_⟩
    have h0 := congrArg φ hp_eval
    rw [map_zero, Polynomial.hom_eval₂] at h0
    rw [Polynomial.eval₂_map]
    convert h0 using 2
    ext a
    exact (hφ_alg a).symm
  obtain ⟨y_loc, hy_loc⟩ :=
    (IsIntegrallyClosed.isIntegral_iff (R := R𝔪) (K := F𝔪)).mp hφz_int
  obtain ⟨⟨b, u⟩, hy_eq⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl y_loc
  dsimp only at hy_eq
  obtain ⟨⟨c, s_pow⟩, hz_eq⟩ := IsLocalization.surj (Submonoid.powers s) z
  have hF_eq : algebraMap R𝔪 F𝔪 (algebraMap A R𝔪 ((u : A) * c)) =
      algebraMap R𝔪 F𝔪 (algebraMap A R𝔪 ((s_pow : A) * b)) := by
    have h1 : φ z * algebraMap R𝔪 F𝔪 (algebraMap A R𝔪 s_pow) =
        algebraMap R𝔪 F𝔪 (algebraMap A R𝔪 c) := by
      have := congrArg φ hz_eq
      rw [map_mul, hφ_alg, hφ_alg] at this
      exact this
    have h2 : φ z * algebraMap R𝔪 F𝔪 (algebraMap A R𝔪 u) =
        algebraMap R𝔪 F𝔪 (algebraMap A R𝔪 b) := by
      rw [← hy_loc, ← hy_eq, ← map_mul, mul_comm, IsLocalization.mk'_spec']
    rw [map_mul, map_mul, map_mul, map_mul, ← h1, ← h2]
    ring
  have hR_eq : algebraMap A R𝔪 ((u : A) * c) = algebraMap A R𝔪 ((s_pow : A) * b) :=
    IsFractionRing.injective R𝔪 F𝔪 hF_eq
  obtain ⟨v, hv⟩ := (IsLocalization.eq_iff_exists 𝔪.primeCompl R𝔪).mp hR_eq
  have hmemC : (v : A) * (u : A) ∈ C := by
    refine ⟨(v : A) * b, ?_⟩
    have hu_s : IsUnit (algebraMap A L s_pow) := IsLocalization.map_units L s_pow
    apply hu_s.mul_right_cancel
    rw [mul_assoc, hz_eq, ← map_mul, ← map_mul]
    congr 1
    calc (v : A) * (u : A) * c = (v : A) * ((u : A) * c) := by ring
      _ = (v : A) * ((s_pow : A) * b) := hv
      _ = (v : A) * b * (s_pow : A) := by ring
  exact (𝔪.primeCompl.mul_mem v.2 u.2) (hC_le hmemC)

/-- A Noetherian ring that is locally a domain at every maximal ideal and has no nontrivial
idempotents is an integral domain. -/
private theorem isDomain_of_local_isDomain_of_no_idempotent {A : Type*} [CommRing A] [Nontrivial A]
    [IsNoetherianRing A]
    (hloc : ∀ (𝔪 : Ideal A) [𝔪.IsMaximal], IsDomain (Localization.AtPrime 𝔪))
    (hidem : ∀ e : A, e * e = e → e = 0 ∨ e = 1) :
    IsDomain A := by
  have _ : NoZeroDivisors A := ⟨fun {a b} hab ↦ by
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      let I₁ : Ideal A :=
        { carrier := {x : A | x * a = 0}
          add_mem' := fun {x y} hx hy ↦ by change (x + y) * a = 0; rw [add_mul, hx, hy, add_zero]
          zero_mem' := zero_mul a
          smul_mem' := fun r {x} hx ↦ by
            change r * x * a = 0; rw [mul_assoc, hx, mul_zero] }
      let I₂ : Ideal A :=
        { carrier := {y : A | ∀ x ∈ I₁, y * x = 0}
          add_mem' := fun {y₁ y₂} h₁ h₂ x hx ↦ by
            rw [add_mul, h₁ x hx, h₂ x hx, add_zero]
          zero_mem' := fun x _ ↦ zero_mul x
          smul_mem' := fun r {y} hy x hx ↦ by
            change r * y * x = 0; rw [mul_assoc, hy x hx, mul_zero] }
      have hsup : I₁ ⊔ I₂ = ⊤ := by
        by_contra hne
        obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal _ hne
        have _ : IsDomain (Localization.AtPrime 𝔪) := hloc 𝔪
        by_cases ha0 : algebraMap A (Localization.AtPrime 𝔪) a = 0
        · obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff 𝔪.primeCompl _ a).mp ha0
          exact u.2 (hle (Ideal.mem_sup_left hu))
        · obtain ⟨s, hs⟩ := IsNoetherian.noetherian I₁
          have hkill : ∀ x ∈ s, ∃ u : 𝔪.primeCompl, (u : A) * x = 0 := fun x hx ↦ by
            have hxI : x ∈ I₁ := hs ▸ Ideal.subset_span hx
            have hmul0 : algebraMap A (Localization.AtPrime 𝔪) x *
                algebraMap A (Localization.AtPrime 𝔪) a = 0 := by
              rw [← map_mul, hxI, map_zero]
            have hx0 : algebraMap A (Localization.AtPrime 𝔪) x = 0 :=
              (mul_eq_zero.mp hmul0).resolve_right ha0
            exact (IsLocalization.map_eq_zero_iff 𝔪.primeCompl _ x).mp hx0
          classical
          choose u hu using hkill
          let U : 𝔪.primeCompl := ∏ x ∈ s.attach, u x.1 x.2
          have hU_mem : (U : A) ∈ I₂ := fun x hx ↦ by
            rw [← hs] at hx
            refine Submodule.span_induction (p := fun z _ ↦ (U : A) * z = 0) ?_ (mul_zero _)
              (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [mul_add, h₁, h₂, add_zero])
              (fun r y _ hy ↦ by rw [smul_eq_mul, mul_left_comm, hy, mul_zero]) hx
            intro y hy
            have hmem_att : (⟨y, hy⟩ : {z // z ∈ s}) ∈ s.attach := Finset.mem_attach _ _
            have hU_split : (U : A) = (∏ z ∈ s.attach.erase ⟨y, hy⟩, (u z.1 z.2 : A)) *
                (u y hy : A) := by
              change (Submonoid.subtype 𝔪.primeCompl) (∏ z ∈ s.attach, u z.1 z.2) = _
              rw [map_prod, ← Finset.mul_prod_erase _ _ hmem_att, mul_comm]
              rfl
            rw [hU_split, mul_assoc, hu y hy, mul_zero]
          exact U.2 (hle (Ideal.mem_sup_right hU_mem))
      obtain ⟨e₁, he₁, e₂, he₂, heq⟩ :=
        Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : A) ∈ _)
      have hmul12 : e₂ * e₁ = 0 := he₂ e₁ he₁
      have hid : e₁ * e₁ = e₁ := by
        have h1 := congrArg (· * e₁) heq
        rw [one_mul, add_mul, hmul12, add_zero] at h1
        exact h1
      rcases hidem e₁ hid with rfl | rfl
      · rw [zero_add] at heq
        rw [heq] at he₂
        have hbI : b ∈ I₁ := by change b * a = 0; rwa [mul_comm]
        have := he₂ b hbI
        rwa [one_mul] at this
      · exact absurd (by change 1 * a = 0 at he₁; simpa using he₁) ha⟩
  exact NoZeroDivisors.to_isDomain A

/-- An integral domain whose localizations at all maximal ideals are integrally closed is itself
integrally closed. -/
private theorem isIntegrallyClosed_of_local_isIntegrallyClosed {A : Type*} [CommRing A]
    [IsDomain A]
    (hloc : ∀ (𝔪 : Ideal A) [𝔪.IsMaximal], IsIntegrallyClosed (Localization.AtPrime 𝔪)) :
    IsIntegrallyClosed A := by
  classical
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro z hz
  let K := FractionRing A
  let C : Ideal A :=
    { carrier := {a : A | ∃ b : A, algebraMap A K a * z = algebraMap A K b}
      add_mem' := fun {a₁ a₂} ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ ↦
        ⟨b₁ + b₂, by rw [map_add, add_mul, h₁, h₂, map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun r {a} ⟨b, h⟩ ↦
        ⟨r * b, by rw [smul_eq_mul, map_mul, mul_assoc, h, map_mul]⟩ }
  by_contra hnot
  have hC_ne_top : C ≠ ⊤ := fun htop ↦ by
    obtain ⟨y, hy⟩ : (1 : A) ∈ C := htop ▸ Submodule.mem_top
    rw [map_one, one_mul] at hy
    exact hnot ⟨y, hy.symm⟩
  obtain ⟨𝔪, h𝔪_max, hC_le⟩ := Ideal.exists_le_maximal C hC_ne_top
  have _ : IsIntegrallyClosed (Localization.AtPrime 𝔪) := hloc 𝔪
  let R𝔪 := Localization.AtPrime 𝔪
  have _ : IsFractionRing R𝔪 K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization 𝔪.primeCompl R𝔪 K
  have hz_loc : _root_.IsIntegral R𝔪 z := hz.tower_top
  obtain ⟨y_loc, hy_loc⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R𝔪) (K := K)).mp hz_loc
  obtain ⟨⟨b, u⟩, hy_eq⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl y_loc
  dsimp only at hy_eq
  have hmemC : (u : A) ∈ C := by
    refine ⟨b, ?_⟩
    rw [← hy_loc, ← hy_eq, IsScalarTower.algebraMap_apply A R𝔪 K,
      ← map_mul, IsLocalization.mk'_spec', ← IsScalarTower.algebraMap_apply A R𝔪 K]
  exact u.2 (hC_le hmemC)

/-- **Global normality of both Birkhoff charts**: over an algebraically closed field `k`, if the
Jacobian ideals of both Birkhoff charts equal `⊤`, then both `A₀` and `A₁` are integrally
closed domains. -/
theorem birkhoffAlg_isDomain_and_isIntegrallyClosed {k : Type*} [Field k] [IsAlgClosed k]
    {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → k[X]}
    (hc : IsBirkhoffConst r s c)
    (hjac0 : (1 : BirkhoffAlg hr c hc) ∈ birkhoffJacIdeal hr hc)
    (hjac1 : (1 : BirkhoffAlg hr (birkhoffRevConst c) hc.rev) ∈ birkhoffJacIdeal hr hc.rev) :
    IsDomain (BirkhoffAlg hr c hc) ∧
    IsIntegrallyClosed (BirkhoffAlg hr c hc) ∧
    IsDomain (BirkhoffAlg hr (birkhoffRevConst c) hc.rev) ∧
    IsIntegrallyClosed (BirkhoffAlg hr (birkhoffRevConst c) hc.rev) := by
  let A₀ := BirkhoffAlg hr c hc
  let A₁ := BirkhoffAlg hr (birkhoffRevConst c) hc.rev
  have _ : Nontrivial A₀ := nontrivial_birkhoffAlg hr hc
  have _ : Nontrivial A₁ := nontrivial_birkhoffAlg hr hc.rev
  have _ : IsNoetherianRing A₀ :=
    isNoetherianRing_of_surjective _ _ (birkhoffPres hr hc).toRingHom
      (birkhoffPres_surjective hr hc)
  have _ : IsNoetherianRing A₁ :=
    isNoetherianRing_of_surjective _ _ (birkhoffPres hr hc.rev).toRingHom
      (birkhoffPres_surjective hr hc.rev)
  have hloc0 : ∀ (𝔪 : Ideal A₀) [𝔪.IsMaximal],
      IsDomain (Localization.AtPrime 𝔪) ∧ IsIntegrallyClosed (Localization.AtPrime 𝔪) :=
    fun 𝔪 ↦ birkhoff_atPrime_isDomain_and_isIntegrallyClosed hr hc hjac0 𝔪
  have hloc1 : ∀ (𝔪 : Ideal A₁) [𝔪.IsMaximal],
      IsDomain (Localization.AtPrime 𝔪) ∧ IsIntegrallyClosed (Localization.AtPrime 𝔪) :=
    fun 𝔪 ↦ birkhoff_atPrime_isDomain_and_isIntegrallyClosed hr hc.rev hjac1 𝔪
  -- Connectedness of `A₀`: any idempotent in `A₀` extends across `U₁`, hence is constant.
  have hidem0 : ∀ e : A₀, e * e = e → e = 0 ∨ e = 1 := fun e he ↦ by
    let z := birkhoffToLocRev hr hc e
    have hz_idem : z * z = z := by
      dsimp only [z]; rw [← map_mul, he]
    have hz_int : _root_.IsIntegral A₁ z :=
      ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub (by simp), by
        simp [sq, hz_idem]⟩
    obtain ⟨y, hy⟩ := mem_range_of_isIntegral_in_locAway hloc1 (birkhoffT hr hc.rev)
      (birkhoffT_mem_nonZeroDivisors hr hc.rev) z hz_int
    have hvan := (mem_chart1_mul_pow_iff hr hc 0 e).mp ⟨y, by simpa using hy⟩
    have hcoord_nz : ∀ l : Fin (khoslaDegree r s), l.val ≠ 0 → e.coord l = 0 :=
      fun l hl ↦ by
      have hw_pos : 0 < birkhoffWeight r s l := by
        have hlt := l.isLt
        have hd : khoslaDegree r s = r * s + r := rfl
        have hmul : (r - 1) * s + s = r * s := by
          rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
        by_cases h1 : l.val < r
        · have hj : l.val - 1 < r - 1 := by omega
          have heq : l = ⟨(⟨l.val - 1, hj⟩ : Fin (r - 1)).val + 1, by dsimp; omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq, birkhoffWeight_one_block ⟨l.val - 1, hj⟩]; omega
        · by_cases h2 : l.val < r + (r - 1) * s
          · have hj : l.val - r < (r - 1) * s := by omega
            have heq : l = ⟨r + (⟨l.val - r, hj⟩ : Fin ((r - 1) * s)).val,
                by dsimp; omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq, birkhoffWeight_two_block ⟨l.val - r, hj⟩ (by dsimp; omega) (by omega)]
            omega
          · have hj : l.val - (r + (r - 1) * s) < s := by omega
            have heq : l = ⟨r + (r - 1) * s + (⟨l.val - (r + (r - 1) * s), hj⟩ : Fin s).val,
                by dsimp; omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq, birkhoffWeight_three_block ⟨l.val - (r + (r - 1) * s), hj⟩
              (by dsimp; omega) (by omega)]; omega
      ext u
      exact hvan l u (by omega)
    let i0 : Fin (khoslaDegree r s) := ⟨0, khoslaDegree_pos hr⟩
    let c₀ : k := (e.coord i0).coeff 0
    have he_eq : e = algebraMap k A₀ c₀ := BirkhoffAlg.ext fun l ↦ by
      rw [BirkhoffAlg.algebraMap_base_coord]
      by_cases hl : l.val = 0
      · have hl0 : l = i0 := Fin.ext hl
        subst hl0
        simp only [i0, ↓reduceIte]
        ext u
        rcases u with _ | u
        · rw [Polynomial.coeff_C_zero]
        · rw [Polynomial.coeff_C_succ]
          exact hvan i0 (u + 1) (by omega)
      · simp only [hl, ↓reduceIte]
        exact hcoord_nz l hl
    have hc_idem : c₀ * c₀ = c₀ := by
      have h0 := congrArg (fun x : A₀ ↦ (x.coord i0).coeff 0) he
      rw [he_eq, ← map_mul, BirkhoffAlg.algebraMap_base_coord, BirkhoffAlg.algebraMap_base_coord]
        at h0
      simpa [i0] using h0
    have h01 : c₀ = 0 ∨ c₀ = 1 := by
      have hfac : c₀ * (c₀ - 1) = 0 := by rw [mul_sub, mul_one, hc_idem, sub_self]
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases h01 with h0 | h1
    · exact Or.inl (by rw [he_eq, h0, map_zero])
    · exact Or.inr (by rw [he_eq, h1, map_one])
  -- Connectedness of `A₁`: transport idempotents across `birkhoffGlueEquiv.symm` to `A₀`.
  have hidem1 : ∀ e : A₁, e * e = e → e = 0 ∨ e = 1 := fun e he ↦ by
    let z := (birkhoffGlueEquiv hr hc).symm
      (algebraMap A₁ (Localization.Away (birkhoffT hr hc.rev)) e)
    have hz_idem : z * z = z := by
      dsimp only [z]; rw [← map_mul, ← map_mul, he]
    have hz_int : _root_.IsIntegral A₀ z :=
      ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub (by simp), by
        simp [sq, hz_idem]⟩
    obtain ⟨e₀, he₀⟩ := mem_range_of_isIntegral_in_locAway hloc0 (birkhoffT hr hc)
      (birkhoffT_mem_nonZeroDivisors hr hc) z hz_int
    have he₀_idem : e₀ * e₀ = e₀ :=
      birkhoff_algebraMap_locAway_injective hr hc (by rw [map_mul, he₀, hz_idem])
    rcases hidem0 e₀ he₀_idem with rfl | rfl
    · left
      apply birkhoff_algebraMap_locAway_injective hr hc.rev
      apply (birkhoffGlueEquiv hr hc).symm.injective
      change z = (birkhoffGlueEquiv hr hc).symm (algebraMap A₁ _ 0)
      rw [← he₀, map_zero, map_zero, map_zero]
    · right
      apply birkhoff_algebraMap_locAway_injective hr hc.rev
      apply (birkhoffGlueEquiv hr hc).symm.injective
      change z = (birkhoffGlueEquiv hr hc).symm (algebraMap A₁ _ 1)
      rw [← he₀, map_one, map_one, map_one]
  have hdom0 : IsDomain A₀ :=
    isDomain_of_local_isDomain_of_no_idempotent (fun 𝔪 ↦ (hloc0 𝔪).1) hidem0
  have hdom1 : IsDomain A₁ :=
    isDomain_of_local_isDomain_of_no_idempotent (fun 𝔪 ↦ (hloc1 𝔪).1) hidem1
  have hic0 : IsIntegrallyClosed A₀ :=
    isIntegrallyClosed_of_local_isIntegrallyClosed (fun 𝔪 ↦ (hloc0 𝔪).2)
  have hic1 : IsIntegrallyClosed A₁ :=
    isIntegrallyClosed_of_local_isIntegrallyClosed (fun 𝔪 ↦ (hloc1 𝔪).2)
  exact ⟨hdom0, hic0, hdom1, hic1⟩

end GlobalNormality

end AlgebraicGeometry
