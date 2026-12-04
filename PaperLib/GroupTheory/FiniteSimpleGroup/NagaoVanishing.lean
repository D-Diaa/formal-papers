module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import PaperLib.GroupTheory.FiniteSimpleGroup.BrauerMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Submodule-Free Nagao Vanishing Theorem

Over the $2$-adic integers `ℤ_[2]`, this module establishes:

1. The concrete $2$-modular triple
   `(ℤ_[2], AlgebraicClosure ℚ_[2], IsLocalRing.ResidueField ℤ_[2])`.
2. **Unit lemma**: `1 - 2 • t` is a unit in `ℤ_[2][G]` for every finite group `G` and
   `t : ℤ_[2][G]`.
3. **Submodule-free Nagao vanishing**: if `x : G` is a nontrivial $2$-element, `y ∈ C_G(x)` has odd
   order, and `f ∈ ℤ_[2][G]` is an idempotent commuting with `C_G(x)` whose coefficients on `C_G(x)`
   lie in `IsLocalRing.maximalIdeal ℤ_[2]`, then `tr(ρ(x * y) ∘ₗ ρ.asAlgebraHom (mapRingHom G ι f))
   = 0` for every finite-dimensional `K[G]`-representation `ρ` over any characteristic-zero field
   `K` with ring homomorphism `ι : ℤ_[2] →+* K`.
-/

public section

open scoped MonoidAlgebra

namespace PraegerSocle

/-! ### 1. Concrete 2-Modular Triple -/

/-- Characteristic-zero algebraically closed field containing `ℤ_[2]` used for `2`-block theory. -/
abbrev ZStarField : Type := AlgebraicClosure ℚ_[2]

/-- Residue field of `ℤ_[2]`, a field of characteristic `2`. -/
abbrev ZStarResidue : Type := IsLocalRing.ResidueField ℤ_[2]

/-- Canonical ring embedding `ℤ_[2] →+* AlgebraicClosure ℚ_[2]`. -/
noncomputable def zstarAlgebraMap : ℤ_[2] →+* ZStarField :=
  (algebraMap ℚ_[2] ZStarField).comp PadicInt.Coe.ringHom

@[simp]
theorem zstarAlgebraMap_apply (r : ℤ_[2]) :
    zstarAlgebraMap r = algebraMap ℚ_[2] ZStarField (PadicInt.Coe.ringHom r) := by rfl

/-- The canonical algebra map `ℤ_[2] →+* ZStarResidue` is surjective. -/
lemma zstarResidue_surj : Function.Surjective (algebraMap ℤ_[2] ZStarResidue) :=
  IsLocalRing.residue_surjective (R := ℤ_[2])

/-- The kernel of `algebraMap ℤ_[2] ZStarResidue` is `IsLocalRing.maximalIdeal ℤ_[2]`. -/
lemma zstarResidue_ker :
    RingHom.ker (algebraMap ℤ_[2] ZStarResidue) = IsLocalRing.maximalIdeal ℤ_[2] :=
  IsLocalRing.ker_residue (R := ℤ_[2])

private noncomputable def residueFieldPadicIntTwoEquivZMod : ZStarResidue ≃+* ZMod 2 :=
  (Ideal.quotEquivOfEq (PadicInt.ker_toZMod (p := 2)).symm).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))))

/-- The residue field `ZStarResidue` has characteristic `2`. -/
lemma charP_zstarResidue : CharP ZStarResidue 2 :=
  ⟨fun n ↦ by
    have eqv := residueFieldPadicIntTwoEquivZMod
    rw [← map_eq_zero_iff eqv eqv.injective, map_natCast, CharP.cast_eq_zero_iff (ZMod 2) 2 n]⟩

private lemma two_dvd_of_mem_maximalIdeal_padicInt_two {r : ℤ_[2]}
    (hr : r ∈ IsLocalRing.maximalIdeal ℤ_[2]) : ∃ s : ℤ_[2], r = 2 * s := by
  have hspan : IsLocalRing.maximalIdeal ℤ_[2] = Ideal.span {(2 : ℤ_[2])} := by
    simpa using PadicInt.maximalIdeal_eq_span_p (p := 2)
  rw [hspan, Ideal.mem_span_singleton] at hr
  exact hr

/-! ### 2. Unit Lemma in `ℤ_[2][G]` -/

/-- For any finite group `G` and any `t : ℤ_[2][G]`, the element `1 - 2 • t` is a unit in
`ℤ_[2][G]`. -/
private lemma isUnit_one_sub_two_smul {G : Type*} [Group G] [Finite G]
    (t : MonoidAlgebra ℤ_[2] G) : IsUnit (1 - (2 : ℤ_[2]) • t) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let a : MonoidAlgebra ℤ_[2] G := 1 - (2 : ℤ_[2]) • t
  let L : MonoidAlgebra ℤ_[2] G →ₗ[ℤ_[2]] MonoidAlgebra ℤ_[2] G := LinearMap.mulLeft ℤ_[2] a
  let B := MonoidAlgebra.basis G ℤ_[2]
  let M : Matrix G G ℤ_[2] := LinearMap.toMatrix B B L
  have hM_eq : M = 1 - (2 : ℤ_[2]) •
      LinearMap.toMatrix B B (LinearMap.mulLeft ℤ_[2] t) := by
    have hL : L = LinearMap.id - (2 : ℤ_[2]) • LinearMap.mulLeft ℤ_[2] t := by
      refine LinearMap.ext fun x ↦ ?_
      simp only [L, a, LinearMap.mulLeft_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smul_apply, sub_mul, one_mul, smul_mul_assoc]
    rw [show M = LinearMap.toMatrix B B L from rfl, hL, map_sub, map_smul,
      LinearMap.toMatrix_id]
  have hdet_unit : IsUnit M.det := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod (p := 2), RingHom.mem_ker]
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    have hmap : M.map (PadicInt.toZMod (p := 2)) = 1 := by
      rw [hM_eq]
      ext i j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        map_sub, map_mul, map_ofNat]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul, sub_zero]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hmap, Matrix.det_one]
    decide
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hdet_unit
  have hL_unit : IsUnit L := by
    obtain ⟨u, hu⟩ := hM_unit
    let e := LinearMap.toMatrixAlgEquiv B
    refine ⟨⟨e.symm u.1, e.symm u.2, ?_, ?_⟩, ?_⟩
    · rw [← map_mul, u.val_inv, map_one]
    · rw [← map_mul, u.inv_val, map_one]
    · change e.symm u.1 = L
      rw [hu]; exact e.symm_apply_apply L
  obtain ⟨U, hU⟩ := hL_unit
  let s : MonoidAlgebra ℤ_[2] G := U⁻¹.1 1
  have has : a * s = 1 := by
    have h1 : (U.1 * U⁻¹.1) (1 : MonoidAlgebra ℤ_[2] G) = 1 := by
      rw [Units.mul_inv]; rfl
    change U.1 s = 1 at h1
    rw [hU] at h1
    exact h1
  have hsa : s * a = 1 := by
    have hinj : Function.Injective L := by
      intro x y hxy
      have h1 := congrArg (fun f : Module.End ℤ_[2] (MonoidAlgebra ℤ_[2] G) ↦ f x) U.inv_mul
      have h2 := congrArg (fun f : Module.End ℤ_[2] (MonoidAlgebra ℤ_[2] G) ↦ f y) U.inv_mul
      change U⁻¹.1 (U.1 x) = x at h1
      change U⁻¹.1 (U.1 y) = y at h2
      rw [hU] at h1 h2
      rw [← h1, hxy, h2]
    apply hinj
    change a * (s * a) = a * 1
    rw [← mul_assoc, has, one_mul, mul_one]
  exact ⟨⟨a, s, has, hsa⟩, rfl⟩

/-! ### 3. Subgroup Parity Decomposition and Submodule-Free Nagao Vanishing -/

private lemma coeff_conj_single {R G : Type*} [CommRing R] [Group G]
    (a : G) (f : MonoidAlgebra R G) (g : G) :
    (MonoidAlgebra.single a (1 : R) * f * MonoidAlgebra.single a⁻¹ (1 : R)).coeff g =
      f.coeff (a⁻¹ * g * a) := by
  classical
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [mul_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hu, hv]
  | single h c =>
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.single_mul_single, mul_one,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    congr 1
    refine propext ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · calc h = a⁻¹ * (a * h * a⁻¹) * a := by group
        _ = a⁻¹ * g * a := by rw [heq]
    · calc a * h * a⁻¹ = a * (a⁻¹ * g * a) * a⁻¹ := by rw [heq]
        _ = g := by group

/-- An element `f ∈ R[G]` commutes with `single a 1` iff its coefficients are invariant under
conjugation by `a`. -/
lemma commute_single_iff_coeff_conj {R G : Type*} [CommRing R] [Group G]
    (a : G) (f : MonoidAlgebra R G) :
    MonoidAlgebra.single a (1 : R) * f = f * MonoidAlgebra.single a (1 : R) ↔
      ∀ g : G, f.coeff (a * g * a⁻¹) = f.coeff g := by
  constructor
  · intro hcomm g
    have heq : MonoidAlgebra.single a (1 : R) * f * MonoidAlgebra.single a⁻¹ (1 : R) = f := by
      rw [hcomm, mul_assoc, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one,
        ← MonoidAlgebra.one_def, mul_one]
    have hc := congrArg (fun z : MonoidAlgebra R G ↦ z.coeff (a * g * a⁻¹)) heq
    rw [coeff_conj_single] at hc
    have hsimp : a⁻¹ * (a * g * a⁻¹) * a = g := by group
    rw [hsimp] at hc
    exact hc.symm
  · intro hcoeff
    have heq : MonoidAlgebra.single a (1 : R) * f * MonoidAlgebra.single a⁻¹ (1 : R) = f := by
      ext g
      rw [coeff_conj_single]
      have h1 := hcoeff (a⁻¹ * g * a)
      have hsimp : a * (a⁻¹ * g * a) * a⁻¹ = g := by group
      rw [hsimp] at h1
      exact h1.symm
    calc MonoidAlgebra.single a (1 : R) * f
        = (MonoidAlgebra.single a (1 : R) * f * MonoidAlgebra.single a⁻¹ (1 : R)) *
            MonoidAlgebra.single a (1 : R) := by
          rw [mul_assoc, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one,
            ← MonoidAlgebra.one_def, mul_one]
      _ = f * MonoidAlgebra.single a (1 : R) := by rw [heq]

private lemma exists_zpow_mul_zpow_of_mem_closure_pair {G : Type*} [Group G] {x y : G}
    (hxy : x * y = y * x) {a : G} (ha : a ∈ Subgroup.closure ({x, y} : Set G)) :
    ∃ r l : ℤ, a = x ^ r * y ^ l := by
  have hcomm : Commute x y := hxy
  refine Subgroup.closure_induction (p := fun a _ ↦ ∃ r l : ℤ, a = x ^ r * y ^ l)
    ?_ ?_ ?_ ?_ ha
  · intro g hg
    rcases hg with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  · exact ⟨0, 0, by simp⟩
  · rintro _ _ _ _ ⟨r₁, l₁, rfl⟩ ⟨r₂, l₂, rfl⟩
    refine ⟨r₁ + r₂, l₁ + l₂, ?_⟩
    have hswap : y ^ l₁ * x ^ r₂ = x ^ r₂ * y ^ l₁ :=
      ((hcomm.zpow_left r₂).zpow_right l₁).symm.eq
    calc x ^ r₁ * y ^ l₁ * (x ^ r₂ * y ^ l₂)
        = x ^ r₁ * (y ^ l₁ * x ^ r₂) * y ^ l₂ := by group
      _ = x ^ r₁ * (x ^ r₂ * y ^ l₁) * y ^ l₂ := by rw [hswap]
      _ = (x ^ r₁ * x ^ r₂) * (y ^ l₁ * y ^ l₂) := by group
      _ = x ^ (r₁ + r₂) * y ^ (l₁ + l₂) := by rw [zpow_add, zpow_add]
  · rintro _ _ ⟨r, l, rfl⟩
    refine ⟨-r, -l, ?_⟩
    rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]
    exact ((hcomm.zpow_left (-r)).zpow_right (-l)).symm.eq

private lemma mem_closure_sq_iff_parity {G : Type*} [Group G] [Finite G] {x y : G}
    (hx_ne : x ≠ 1) (hx2 : IsPGroup 2 (Subgroup.zpowers x))
    (hxy : x * y = y * x) (hy_odd : Odd (orderOf y)) :
    x ∉ Subgroup.closure ({x ^ 2, y} : Set G) ∧
      ∀ a ∈ Subgroup.closure ({x, y} : Set G),
        a ∈ Subgroup.closure ({x ^ 2, y} : Set G) ∨
          x⁻¹ * a ∈ Subgroup.closure ({x ^ 2, y} : Set G) := by
  have hcomm : Commute x y := hxy
  have hcomm2 : x ^ 2 * y = y * x ^ 2 := (hcomm.pow_left 2).eq
  have h2_dvd_ordx : 2 ∣ orderOf x := by
    have hcard : Nat.card (Subgroup.zpowers x) = orderOf x := Nat.card_zpowers x
    obtain ⟨k, hk⟩ := hx2.exists_card_eq
    rw [hcard] at hk
    cases k with
    | zero =>
      rw [pow_zero] at hk
      exact absurd (orderOf_eq_one_iff.mp hk) hx_ne
    | succ k =>
      rw [hk, pow_succ']; exact dvd_mul_right 2 _
  constructor
  · intro hxB
    obtain ⟨k, l, hkl⟩ := exists_zpow_mul_zpow_of_mem_closure_pair hcomm2 hxB
    let m : ℕ := orderOf y
    have hm_odd : Odd m := hy_odd
    have hpow : x ^ m = x ^ (2 * k * (m : ℤ)) := by
      have h1 : x ^ m = ((x ^ 2) ^ k * y ^ l) ^ m := by rw [← hkl]
      have hc : Commute ((x ^ 2) ^ k) (y ^ l) := ((hcomm.pow_left 2).zpow_left k).zpow_right l
      rw [hc.mul_pow, ← zpow_natCast (y ^ l), ← zpow_mul, mul_comm l (m : ℤ), zpow_mul,
        zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one, ← zpow_natCast ((x ^ 2) ^ k),
        ← zpow_mul] at h1
      have h2 : (x ^ 2) ^ (k * (m : ℤ)) = x ^ (2 * k * (m : ℤ)) := by
        rw [← zpow_natCast x 2, ← zpow_mul]
        congr 1
        push_cast
        ring
      exact h1.trans h2
    have hpow_z : x ^ ((m : ℤ) - 2 * k * (m : ℤ)) = 1 := by
      rw [zpow_sub, zpow_natCast, hpow, mul_inv_cancel]
    have hdvd_z : (orderOf x : ℤ) ∣ (m : ℤ) - 2 * k * (m : ℤ) :=
      orderOf_dvd_iff_zpow_eq_one.mpr hpow_z
    have h2_dvd_z : (2 : ℤ) ∣ (m : ℤ) * (1 - 2 * k) := by
      have h2z : (2 : ℤ) ∣ (orderOf x : ℤ) := Int.ofNat_dvd.mpr h2_dvd_ordx
      have heq : (m : ℤ) - 2 * k * (m : ℤ) = (m : ℤ) * (1 - 2 * k) := by ring
      rw [← heq]
      exact dvd_trans h2z hdvd_z
    obtain ⟨q, hq⟩ := h2_dvd_z
    obtain ⟨t, ht⟩ := hm_odd
    have h1 : (2 : ℤ) * (q - (t : ℤ) + 2 * (t : ℤ) * k + k) = 1 := by
      have hm_z : (m : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
      rw [hm_z] at hq
      linarith
    omega
  · intro a ha
    obtain ⟨r, l, rfl⟩ := exists_zpow_mul_zpow_of_mem_closure_pair hxy ha
    rcases Int.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      have hr : x ^ r = (x ^ 2) ^ k := by
        rw [hk, ← two_mul, zpow_mul, zpow_ofNat]
      rw [hr]
      exact Subgroup.mul_mem _
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) k)
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) l)
    · right
      have hr : x⁻¹ * (x ^ r * y ^ l) = (x ^ 2) ^ k * y ^ l := by
        rw [← mul_assoc, hk, add_comm (2 * k) 1, zpow_add, zpow_one, ← mul_assoc,
          inv_mul_cancel, one_mul, zpow_mul, zpow_ofNat]
      rw [hr]
      exact Subgroup.mul_mem _
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) k)
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) l)

private lemma stabilizer_le_sq_subgroup_of_not_mem_centralizer {G : Type*} [Group G] [Finite G]
    {x y : G} (hx2 : IsPGroup 2 (Subgroup.zpowers x)) (hxy : x * y = y * x)
    (hy_odd : Odd (orderOf y)) {g : G} (hg : g ∉ Subgroup.centralizer ({x} : Set G))
    {a : G} (ha : a ∈ Subgroup.closure ({x, y} : Set G)) (hag : a * g * a⁻¹ = g) :
    a ∈ Subgroup.closure ({x ^ 2, y} : Set G) := by
  have hcomm : Commute x y := hxy
  obtain ⟨r, l, rfl⟩ := exists_zpow_mul_zpow_of_mem_closure_pair hxy ha
  rcases Int.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hr : x ^ r = (x ^ 2) ^ k := by
      rw [hk, ← two_mul, zpow_mul, zpow_ofNat]
    rw [hr]
    exact Subgroup.mul_mem _
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) k)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) l)
  · exfalso
    let m : ℕ := orderOf y
    have hm_odd : Odd m := hy_odd
    have hpow_eq : (x ^ r * y ^ l) ^ m = x ^ (r * (m : ℤ)) := by
      have hc : Commute (x ^ r) (y ^ l) := (hcomm.zpow_left r).zpow_right l
      rw [hc.mul_pow, ← zpow_natCast (y ^ l), ← zpow_mul, mul_comm l (m : ℤ), zpow_mul,
        zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one, ← zpow_natCast (x ^ r), ← zpow_mul]
    have hrm_odd : Odd (Int.natAbs (r * (m : ℤ))) := by
      have hr_odd : Odd (Int.natAbs r) := by
        obtain ⟨t, ht⟩ : ∃ t, Int.natAbs r = 2 * t + 1 := by
          have hmod : r % 2 = 1 := by omega
          have habs : (Int.natAbs r : ℤ) % 2 = 1 := by
            rcases Int.natAbs_eq r with h | h <;> omega
          exact ⟨Int.natAbs r / 2, by omega⟩
        exact ⟨t, ht⟩
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact hr_odd.mul hm_odd
    have hcop : Nat.Coprime (Int.natAbs (r * (m : ℤ))) (orderOf x) := by
      obtain ⟨e, he⟩ := hx2.exists_card_eq
      rw [Nat.card_zpowers] at he
      rw [he]
      exact (Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.odd_iff.mp hrm_odd |> fun h hdvd ↦ by
          obtain ⟨q, hq⟩ := hdvd; omega))).pow_right e
    have hx_in_zpow : x ∈ Subgroup.zpowers (x ^ (r * (m : ℤ))) := by
      obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * (r * (m : ℤ)) + v * (orderOf x : ℤ) = 1 := by
        have hgcd : Int.gcd (r * (m : ℤ)) (orderOf x : ℤ) = 1 := by
          simpa [Int.gcd] using hcop
        refine ⟨Int.gcdA (r * (m : ℤ)) (orderOf x : ℤ),
          Int.gcdB (r * (m : ℤ)) (orderOf x : ℤ), ?_⟩
        have hbez := Int.gcd_eq_gcd_ab (r * (m : ℤ)) (orderOf x : ℤ)
        rw [hgcd] at hbez
        push_cast at hbez
        linarith
      refine ⟨u, ?_⟩
      dsimp only
      rw [← zpow_mul, mul_comm (r * (m : ℤ)) u]
      have h1 : x ^ (u * (r * (m : ℤ))) * x ^ (v * (orderOf x : ℤ)) = x := by
        rw [← zpow_add, huv, zpow_one]
      have h2 : x ^ (v * (orderOf x : ℤ)) = 1 := by
        rw [mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
      rwa [h2, mul_one] at h1
    have hcomm_a : Commute (x ^ r * y ^ l) g := by
      calc (x ^ r * y ^ l) * g
          = ((x ^ r * y ^ l) * g * (x ^ r * y ^ l)⁻¹) * (x ^ r * y ^ l) := by group
        _ = g * (x ^ r * y ^ l) := by rw [hag]
    have hcomm_pow : Commute (x ^ (r * (m : ℤ))) g := by
      rw [← hpow_eq]; exact hcomm_a.pow_left m
    obtain ⟨u, hu⟩ := hx_in_zpow
    have hcomm_x : Commute x g := by
      rw [← hu]; exact hcomm_pow.zpow_left u
    apply hg
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact hcomm_x.eq

/-- **Relative trace decomposition on `G \ C_G(x)`**: if `γ ∈ R[G]` is
`⟨x, y⟩`-conjugation-invariant and supported on `G \ C_G(x)`, then `γ = α + x α x⁻¹` for some
`α ∈ R[G]` commuting with `⟨x², y⟩`. -/
private lemma exists_relTrace_of_support_outside_centralizer {R G : Type*} [CommRing R]
    [Group G] [Finite G] {x y : G} (hx_ne : x ≠ 1) (hx2 : IsPGroup 2 (Subgroup.zpowers x))
    (hxy : x * y = y * x) (hy_odd : Odd (orderOf y)) (γ : MonoidAlgebra R G)
    (hγ_supp : ∀ h ∈ Subgroup.centralizer ({x} : Set G), γ.coeff h = 0)
    (hγ_inv : ∀ a ∈ Subgroup.closure ({x, y} : Set G),
      MonoidAlgebra.single a (1 : R) * γ = γ * MonoidAlgebra.single a (1 : R)) :
    ∃ α : MonoidAlgebra R G,
      (∀ b ∈ Subgroup.closure ({x ^ 2, y} : Set G),
        MonoidAlgebra.single b (1 : R) * α = α * MonoidAlgebra.single b (1 : R)) ∧
      γ = α + MonoidAlgebra.single x (1 : R) * α * MonoidAlgebra.single x⁻¹ (1 : R) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let H := Subgroup.centralizer ({x} : Set G)
  let A := Subgroup.closure ({x, y} : Set G)
  let B := Subgroup.closure ({x ^ 2, y} : Set G)
  have hxA : x ∈ A := Subgroup.subset_closure (Set.mem_insert x {y})
  have hBA : B ≤ A := (Subgroup.closure_le _).2 fun z hz ↦ by
    rcases hz with rfl | rfl
    · rw [sq]; exact A.mul_mem hxA hxA
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem x rfl)
  have hAH : A ≤ H := (Subgroup.closure_le _).2 fun z hz ↦ by
    change z ∈ Subgroup.centralizer ({x} : Set G)
    rw [Subgroup.mem_centralizer_iff]
    intro w hw; rw [Set.mem_singleton_iff.mp hw]
    rcases hz with rfl | rfl
    · rfl
    · exact hxy
  obtain ⟨hx_notB, hA_split⟩ := mem_closure_sq_iff_parity hx_ne hx2 hxy hy_odd
  let act : MulAction A G :=
    { smul := fun a g ↦ a.1 * g * a.1⁻¹
      one_smul := fun g ↦ by change (1 : G) * g * (1 : G)⁻¹ = g; group
      mul_smul := fun a b g ↦ by
        change (a.1 * b.1) * g * (a.1 * b.1)⁻¹ = a.1 * (b.1 * g * b.1⁻¹) * a.1⁻¹
        group }
  let Ω := @MulAction.orbitRel.Quotient A G _ act
  let rep : Ω → G := fun ω ↦ Quotient.out ω
  have hrep_eq : ∀ ω : Ω, (@Quotient.mk' G (@MulAction.orbitRel A G _ act) (rep ω)) = ω :=
    fun ω ↦ Quotient.out_eq ω
  let U : Set G :=
    {g : G | g ∉ H ∧ ∃ b ∈ B, b * rep (@Quotient.mk' G (@MulAction.orbitRel A G _ act) g) * b⁻¹ = g}
  have hU_B_inv : ∀ b ∈ B, ∀ g : G, (b * g * b⁻¹ ∈ U ↔ g ∈ U) := by
    intro b hb g
    set r₀ := rep (@Quotient.mk' G (@MulAction.orbitRel A G _ act) g)
    have hq : (@Quotient.mk' G (@MulAction.orbitRel A G _ act) (b * g * b⁻¹)) =
        @Quotient.mk' G (@MulAction.orbitRel A G _ act) g := by
      apply Quotient.sound
      exact ⟨⟨b, hBA hb⟩, rfl⟩
    have hH_iff : b * g * b⁻¹ ∈ H ↔ g ∈ H := by
      have hbH : b ∈ H := hAH (hBA hb)
      constructor
      · intro hbg
        have h1 := H.mul_mem (H.mul_mem (H.inv_mem hbH) hbg) hbH
        have heq : b⁻¹ * (b * g * b⁻¹) * b = g := by group
        rwa [heq] at h1
      · intro hg; exact H.mul_mem (H.mul_mem hbH hg) (H.inv_mem hbH)
    constructor
    · rintro ⟨hnotH, b', hb', hrep⟩
      rw [hq] at hrep
      refine ⟨mt hH_iff.mpr hnotH, b⁻¹ * b', B.mul_mem (B.inv_mem hb) hb', ?_⟩
      change (b⁻¹ * b') * r₀ * (b⁻¹ * b')⁻¹ = g
      calc (b⁻¹ * b') * r₀ * (b⁻¹ * b')⁻¹
          = b⁻¹ * (b' * r₀ * b'⁻¹) * b := by group
        _ = b⁻¹ * (b * g * b⁻¹) * b := by rw [hrep]
        _ = g := by group
    · rintro ⟨hnotH, b', hb', hrep⟩
      refine ⟨mt hH_iff.mp hnotH, b * b', B.mul_mem hb hb', ?_⟩
      rw [hq]
      change (b * b') * r₀ * (b * b')⁻¹ = b * g * b⁻¹
      calc (b * b') * r₀ * (b * b')⁻¹
          = b * (b' * r₀ * b'⁻¹) * b⁻¹ := by group
        _ = b * g * b⁻¹ := by rw [hrep]
  have hU_disj : ∀ g : G, ¬ (g ∈ U ∧ x⁻¹ * g * x ∈ U) := by
    rintro g ⟨⟨hnotH, b₁, hb₁, h1⟩, ⟨_, b₂, hb₂, h2⟩⟩
    have hq : (@Quotient.mk' G (@MulAction.orbitRel A G _ act) (x⁻¹ * g * x)) =
        @Quotient.mk' G (@MulAction.orbitRel A G _ act) g := by
      apply Quotient.sound
      exact ⟨⟨x⁻¹, A.inv_mem hxA⟩, by change x⁻¹ * g * (x⁻¹)⁻¹ = x⁻¹ * g * x; rw [inv_inv]⟩
    rw [hq] at h2
    set r₀ := rep (@Quotient.mk' G (@MulAction.orbitRel A G _ act) g)
    have hr₀_notH : r₀ ∉ H := by
      intro hr₀H
      apply hnotH
      rw [← h1]
      exact H.mul_mem (H.mul_mem (hAH (hBA hb₁)) hr₀H) (H.inv_mem (hAH (hBA hb₁)))
    have hstab : (b₂⁻¹ * x⁻¹ * b₁) * r₀ * (b₂⁻¹ * x⁻¹ * b₁)⁻¹ = r₀ := by
      calc (b₂⁻¹ * x⁻¹ * b₁) * r₀ * (b₂⁻¹ * x⁻¹ * b₁)⁻¹
          = b₂⁻¹ * (x⁻¹ * (b₁ * r₀ * b₁⁻¹) * x) * b₂ := by group
        _ = b₂⁻¹ * (x⁻¹ * g * x) * b₂ := by rw [h1]
        _ = b₂⁻¹ * (b₂ * r₀ * b₂⁻¹) * b₂ := by rw [h2]
        _ = r₀ := by group
    have hmemA : b₂⁻¹ * x⁻¹ * b₁ ∈ A :=
      A.mul_mem (A.mul_mem (A.inv_mem (hBA hb₂)) (A.inv_mem hxA)) (hBA hb₁)
    have hmemB : b₂⁻¹ * x⁻¹ * b₁ ∈ B :=
      stabilizer_le_sq_subgroup_of_not_mem_centralizer hx2 hxy hy_odd hr₀_notH hmemA hstab
    have hx_inv_B : x⁻¹ ∈ B := by
      have h3 := B.mul_mem (B.mul_mem hb₂ hmemB) (B.inv_mem hb₁)
      have heq : b₂ * (b₂⁻¹ * x⁻¹ * b₁) * b₁⁻¹ = x⁻¹ := by group
      rwa [heq] at h3
    exact hx_notB (by simpa using B.inv_mem hx_inv_B)
  have hU_cover : ∀ g : G, g ∉ H → g ∈ U ∨ x⁻¹ * g * x ∈ U := by
    intro g hg
    let ω := @Quotient.mk' G (@MulAction.orbitRel A G _ act) g
    have hrel : (@MulAction.orbitRel A G _ act).r (rep ω) g :=
      Quotient.exact (hrep_eq ω)
    obtain ⟨a, ha_eq⟩ := hrel
    have ha_inv : a.1⁻¹ * rep ω * a.1 = g := by
      change a.1 * g * a.1⁻¹ = rep ω at ha_eq
      rw [← ha_eq]; group
    rcases hA_split a.1⁻¹ (A.inv_mem a.2) with hB | hxB
    · left
      exact ⟨hg, a.1⁻¹, hB, by simpa only [inv_inv] using ha_inv⟩
    · right
      have hg' : x⁻¹ * g * x ∉ H := by
        intro hmem
        apply hg
        have hxH : x ∈ H := hAH hxA
        have h1 := H.mul_mem (H.mul_mem hxH hmem) (H.inv_mem hxH)
        have heq : x * (x⁻¹ * g * x) * x⁻¹ = g := by group
        rwa [heq] at h1
      have hq : (@Quotient.mk' G (@MulAction.orbitRel A G _ act) (x⁻¹ * g * x)) = ω := by
        apply Quotient.sound
        exact ⟨⟨x⁻¹, A.inv_mem hxA⟩, by change x⁻¹ * g * (x⁻¹)⁻¹ = x⁻¹ * g * x; rw [inv_inv]⟩
      refine ⟨hg', x⁻¹ * a.1⁻¹, hxB, ?_⟩
      rw [hq]
      calc (x⁻¹ * a.1⁻¹) * rep ω * (x⁻¹ * a.1⁻¹)⁻¹
          = x⁻¹ * (a.1⁻¹ * rep ω * a.1) * x := by group
        _ = x⁻¹ * g * x := by rw [ha_inv]
  let α : MonoidAlgebra R G :=
    ∑ g ∈ Finset.univ.filter (fun g : G ↦ g ∈ U), MonoidAlgebra.single g (γ.coeff g)
  have hα_coeff : ∀ g : G, α.coeff g = if g ∈ U then γ.coeff g else 0 := fun g ↦ by
    simp only [α, coeff_finset_sum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hgU
    · rw [Finset.sum_eq_single g]
      · simp
      · intro b _ hbg; simp [hbg]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgU⟩) h
    · refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbU : b ∈ U := (Finset.mem_filter.mp hb).2
      have hne : b ≠ g := fun h ↦ hgU (h ▸ hbU)
      simp [hne]
  refine ⟨α, ?_, ?_⟩
  · intro b hb
    rw [commute_single_iff_coeff_conj]
    intro g
    rw [hα_coeff, hα_coeff]
    by_cases hgU : g ∈ U
    · simp only [hgU, (hU_B_inv b hb g).mpr hgU, ↓reduceIte]
      exact (commute_single_iff_coeff_conj b γ).mp (hγ_inv b (hBA hb)) g
    · have hbg_notU : b * g * b⁻¹ ∉ U := mt (hU_B_inv b hb g).mp hgU
      simp only [hgU, hbg_notU, ↓reduceIte]
  · ext g
    rw [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_conj_single,
      hα_coeff, hα_coeff]
    by_cases hgH : g ∈ H
    · have hg_notU : g ∉ U := fun h ↦ h.1 hgH
      have hxg_eq : x⁻¹ * g * x = g := by
        have hxg : x * g = g * x := hgH x rfl
        calc x⁻¹ * g * x = x⁻¹ * (g * x) := by group
          _ = x⁻¹ * (x * g) := by rw [← hxg]
          _ = g := by group
      rw [hxg_eq]
      simp only [hg_notU, ↓reduceIte, add_zero, hγ_supp g hgH]
    · rcases hU_cover g hgH with hgU | hxgU
      · have hnot : x⁻¹ * g * x ∉ U := fun h ↦ hU_disj g ⟨hgU, h⟩
        simp only [hgU, hnot, ↓reduceIte, add_zero]
      · have hnot : g ∉ U := fun h ↦ hU_disj g ⟨h, hxgU⟩
        simp only [hnot, hxgU, ↓reduceIte, zero_add]
        have hinv := (commute_single_iff_coeff_conj x⁻¹ γ).mp (hγ_inv x⁻¹ (A.inv_mem hxA)) g
        simpa only [inv_inv] using hinv.symm

/-- **Submodule-free Nagao Vanishing Theorem**: let `x : G` be a nontrivial `2`-element,
`y ∈ C_G(x)` have odd order, and `f ∈ ℤ_[2][G]` be an idempotent commuting with `C_G(x)` whose
coefficients on `C_G(x)` lie in `IsLocalRing.maximalIdeal ℤ_[2]`. Then for any characteristic-zero
field `K`, ring homomorphism `ι : ℤ_[2] →+* K`, and finite-dimensional `K[G]`-representation `ρ`,
the trace of `ρ(x * y) ∘ₗ ρ.asAlgebraHom (mapRingHom G ι f)` is `0`. -/
theorem trace_mul_asAlgebraHom_eq_zero_of_nagao {G : Type*} [Group G] [Finite G]
    {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (ι : ℤ_[2] →+* K) (ρ : Representation K G V)
    {x y : G} (hx_ne : x ≠ 1) (hx2 : IsPGroup 2 (Subgroup.zpowers x))
    (hyH : y ∈ Subgroup.centralizer ({x} : Set G)) (hy_odd : Odd (orderOf y))
    {f : MonoidAlgebra ℤ_[2] G} (hf_id : f * f = f)
    (hf_comm : ∀ h ∈ Subgroup.centralizer ({x} : Set G),
      MonoidAlgebra.single h (1 : ℤ_[2]) * f = f * MonoidAlgebra.single h (1 : ℤ_[2]))
    (hf_mod : ∀ h ∈ Subgroup.centralizer ({x} : Set G),
      f.coeff h ∈ IsLocalRing.maximalIdeal ℤ_[2]) :
    LinearMap.trace K V (ρ (x * y) ∘ₗ ρ.asAlgebraHom (MonoidAlgebra.mapRingHom G ι f)) = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let H := Subgroup.centralizer ({x} : Set G)
  let A := Subgroup.closure ({x, y} : Set G)
  let B := Subgroup.closure ({x ^ 2, y} : Set G)
  have hxy : x * y = y * x := hyH x rfl
  have hxH : x ∈ H := by
    rw [Subgroup.mem_centralizer_iff]; intro w hw; rw [Set.mem_singleton_iff.mp hw]
  have hAH : A ≤ H := (Subgroup.closure_le _).2 fun z hz ↦ by
    rcases hz with rfl | rfl
    · exact hxH
    · exact hyH
  have hBA : B ≤ A := (Subgroup.closure_le _).2 fun z hz ↦ by
    rcases hz with rfl | rfl
    · rw [sq]; exact A.mul_mem (Subgroup.subset_closure (Set.mem_insert x {y}))
        (Subgroup.subset_closure (Set.mem_insert x {y}))
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem x rfl)
  -- Split `f = 2 • w + γ` with `w` supported on `H` and `γ` supported on `G \ H`
  let halfCoeff : G → ℤ_[2] := fun g ↦
    if hg : g ∈ H then (two_dvd_of_mem_maximalIdeal_padicInt_two (hf_mod g hg)).choose else 0
  have hhalf_spec : ∀ g : G, g ∈ H → (2 : ℤ_[2]) * halfCoeff g = f.coeff g := fun g hg ↦ by
    simp only [halfCoeff, hg, ↓reduceDIte]
    exact (two_dvd_of_mem_maximalIdeal_padicInt_two (hf_mod g hg)).choose_spec.symm
  let w : MonoidAlgebra ℤ_[2] G := ∑ g : G, MonoidAlgebra.single g (halfCoeff g)
  let γ : MonoidAlgebra ℤ_[2] G :=
    ∑ g ∈ Finset.univ.filter (fun g : G ↦ g ∉ H), MonoidAlgebra.single g (f.coeff g)
  have hw_coeff : ∀ g : G, w.coeff g = halfCoeff g := fun g ↦ by
    simp only [w, coeff_finset_sum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_eq_single g]
    · simp
    · intro b _ hbg; simp [hbg]
    · intro h; exact absurd (Finset.mem_univ g) h
  have hγ_coeff : ∀ g : G, γ.coeff g = if g ∈ H then 0 else f.coeff g := fun g ↦ by
    simp only [γ, coeff_finset_sum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hgH
    · refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hne : b ≠ g := fun h ↦ (Finset.mem_filter.mp hb).2 (h ▸ hgH)
      simp [hne]
    · rw [Finset.sum_eq_single g]
      · simp
      · intro b _ hbg; simp [hbg]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgH⟩) h
  have hf_split : f = (2 : ℤ_[2]) • w + γ := by
    ext g
    rw [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, MonoidAlgebra.coeff_smul,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hw_coeff, hγ_coeff]
    by_cases hgH : g ∈ H
    · simp only [hgH, ↓reduceIte, add_zero, hhalf_spec g hgH]
    · simp only [halfCoeff, hgH, ↓reduceDIte, ↓reduceIte, mul_zero, zero_add]
  have hw_comm : ∀ a ∈ A, MonoidAlgebra.single a (1 : ℤ_[2]) * w =
      w * MonoidAlgebra.single a (1 : ℤ_[2]) := fun a ha ↦ by
    rw [commute_single_iff_coeff_conj]
    intro g
    rw [hw_coeff, hw_coeff]
    have haH : a ∈ H := hAH ha
    by_cases hgH : g ∈ H
    · have hagH : a * g * a⁻¹ ∈ H := H.mul_mem (H.mul_mem haH hgH) (H.inv_mem haH)
      have h2ne : (2 : ℤ_[2]) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h2ne
      rw [hhalf_spec _ hagH, hhalf_spec _ hgH]
      exact (commute_single_iff_coeff_conj a f).mp (hf_comm a haH) g
    · have hag_notH : a * g * a⁻¹ ∉ H := fun hmem ↦ hgH <| by
        have h1 := H.mul_mem (H.mul_mem (H.inv_mem haH) hmem) haH
        have heq : a⁻¹ * (a * g * a⁻¹) * a = g := by group
        rwa [heq] at h1
      simp only [halfCoeff, hag_notH, hgH, ↓reduceDIte]
  have hγ_comm : ∀ a ∈ A, MonoidAlgebra.single a (1 : ℤ_[2]) * γ =
      γ * MonoidAlgebra.single a (1 : ℤ_[2]) := fun a ha ↦ by
    have hf_a := hf_comm a (hAH ha)
    have hw_a := hw_comm a ha
    have hγ_eq : γ = f - (2 : ℤ_[2]) • w := by rw [hf_split, add_sub_cancel_left]
    rw [hγ_eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hf_a, hw_a]
  obtain ⟨α, hα_comm, hγ_eq⟩ := exists_relTrace_of_support_outside_centralizer hx_ne hx2 hxy hy_odd
    γ (fun h hh ↦ by
      rw [hγ_coeff]
      change (if h ∈ Subgroup.centralizer ({x} : Set G) then 0 else _) = 0
      simp [hh])
    hγ_comm
  -- Invert `1 - 2 • w` to obtain `β ∈ ℤ_[2][G]` commuting with `B` and `f = β + x β x⁻¹`
  obtain ⟨u, hu⟩ := isUnit_one_sub_two_smul w
  have hu_comm : ∀ a ∈ A, MonoidAlgebra.single a (1 : ℤ_[2]) * (u⁻¹ : Units _).val =
      (u⁻¹ : Units _).val * MonoidAlgebra.single a (1 : ℤ_[2]) := fun a ha ↦ by
    have h1w : MonoidAlgebra.single a (1 : ℤ_[2]) * u.val =
        u.val * MonoidAlgebra.single a (1 : ℤ_[2]) := by
      rw [hu, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hw_comm a ha]
    calc MonoidAlgebra.single a (1 : ℤ_[2]) * u⁻¹.val
        = u⁻¹.val * (u.val * MonoidAlgebra.single a (1 : ℤ_[2])) * u⁻¹.val := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = u⁻¹.val * (MonoidAlgebra.single a (1 : ℤ_[2]) * u.val) * u⁻¹.val := by rw [h1w]
      _ = u⁻¹.val * MonoidAlgebra.single a (1 : ℤ_[2]) := by
          rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  let sx : MonoidAlgebra ℤ_[2] G := MonoidAlgebra.single x (1 : ℤ_[2])
  let sxi : MonoidAlgebra ℤ_[2] G := MonoidAlgebra.single x⁻¹ (1 : ℤ_[2])
  let sy : MonoidAlgebra ℤ_[2] G := MonoidAlgebra.single y (1 : ℤ_[2])
  have hsx_inv : sx * sxi = 1 := by
    simp [sx, sxi, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
  have hsxi_inv : sxi * sx = 1 := by
    simp [sx, sxi, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
  have hfx : sx * f = f * sx := hf_comm x hxH
  have hfxi : sxi * f = f * sxi := hf_comm x⁻¹ (H.inv_mem hxH)
  have hfy : sy * f = f * sy := hf_comm y hyH
  have hsxy : sx * sy = sy * sx := by
    simp [sx, sy, MonoidAlgebra.single_mul_single, hxy]
  have hsxiy : sxi * sy = sy * sxi := by
    have hxiy : x⁻¹ * y = y * x⁻¹ := by
      calc x⁻¹ * y = x⁻¹ * (y * x) * x⁻¹ := by group
        _ = x⁻¹ * (x * y) * x⁻¹ := by rw [hxy]
        _ = y * x⁻¹ := by group
    simp [sxi, sy, MonoidAlgebra.single_mul_single, hxiy]
  have hux : sx * u⁻¹.val = u⁻¹.val * sx :=
    hu_comm x (Subgroup.subset_closure (Set.mem_insert x {y}))
  let β : MonoidAlgebra ℤ_[2] G := u⁻¹.val * α * f
  have hβ_comm : ∀ b ∈ B, MonoidAlgebra.single b (1 : ℤ_[2]) * β =
      β * MonoidAlgebra.single b (1 : ℤ_[2]) := fun b hb ↦ by
    dsimp only [β]
    calc MonoidAlgebra.single b 1 * (u⁻¹.val * α * f)
        = (MonoidAlgebra.single b 1 * u⁻¹.val) * α * f := by simp only [mul_assoc]
      _ = (u⁻¹.val * MonoidAlgebra.single b 1) * α * f := by rw [hu_comm b (hBA hb)]
      _ = u⁻¹.val * (MonoidAlgebra.single b 1 * α) * f := by simp only [mul_assoc]
      _ = u⁻¹.val * (α * MonoidAlgebra.single b 1) * f := by rw [hα_comm b hb]
      _ = u⁻¹.val * α * (MonoidAlgebra.single b 1 * f) := by simp only [mul_assoc]
      _ = u⁻¹.val * α * (f * MonoidAlgebra.single b 1) := by rw [hf_comm b (hAH (hBA hb))]
      _ = u⁻¹.val * α * f * MonoidAlgebra.single b 1 := by simp only [mul_assoc]
  have hf_rel : f = β + sx * β * sxi := by
    have h1 : u.val * f = γ * f := by
      rw [hu, sub_mul, one_mul, smul_mul_assoc]
      have h2 := congrArg (· * f) hf_split
      rw [hf_id, add_mul, smul_mul_assoc] at h2
      exact sub_eq_of_eq_add' h2
    have h2 : f = u⁻¹.val * (γ * f) := by
      calc f = u⁻¹.val * (u.val * f) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = u⁻¹.val * (γ * f) := by rw [h1]
    rw [hγ_eq, add_mul, mul_add] at h2
    rw [h2]
    congr 1
    · simp only [β, mul_assoc]
    · calc u⁻¹.val * (sx * α * sxi * f)
          = (u⁻¹.val * sx) * α * (sxi * f) := by simp only [mul_assoc]
        _ = (sx * u⁻¹.val) * α * (f * sxi) := by rw [← hux, hfxi]
        _ = sx * (u⁻¹.val * α * f) * sxi := by simp only [mul_assoc]
  -- Construct the `-1`-twist unit `ψ = 1 - 2 • (f * sx * β * sxi * f)`
  let ψ : MonoidAlgebra ℤ_[2] G := 1 - (2 : ℤ_[2]) • (f * sx * β * sxi * f)
  obtain ⟨vψ, hvψ⟩ := isUnit_one_sub_two_smul (f * sx * β * sxi * f)
  have hψf_eq : ψ * f = f * (β - sx * β * sxi) * f := by
    have hfff : f * (β + sx * β * sxi) * f = f := by rw [← hf_rel, hf_id, hf_id]
    have h2sub : (2 : ℤ_[2]) • (f * sx * β * sxi * f) =
        f * sx * β * sxi * f + f * sx * β * sxi * f := by
      rw [two_smul]
    calc ψ * f = f - (2 : ℤ_[2]) • (f * sx * β * sxi * f) * f := by rw [sub_mul, one_mul]
      _ = f - (2 : ℤ_[2]) • (f * sx * β * sxi * f) := by
          rw [smul_mul_assoc, mul_assoc _ f f, hf_id]
      _ = f * (β + sx * β * sxi) * f - (f * sx * β * sxi * f + f * sx * β * sxi * f) := by
          rw [hfff, h2sub]
      _ = f * (β - sx * β * sxi) * f := by
          simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
          abel
  have hfψ_eq : f * ψ = ψ * f := by
    rw [hψf_eq]
    have hfff : f * (β + sx * β * sxi) * f = f := by rw [← hf_rel, hf_id, hf_id]
    have h2sub : (2 : ℤ_[2]) • (f * sx * β * sxi * f) =
        f * sx * β * sxi * f + f * sx * β * sxi * f := by
      rw [two_smul]
    have hleft : f * (f * sx * β * sxi * f) = f * sx * β * sxi * f := by
      calc f * (f * sx * β * sxi * f)
          = (f * f) * (sx * β * sxi * f) := by simp only [mul_assoc]
        _ = f * (sx * β * sxi * f) := by rw [hf_id]
        _ = f * sx * β * sxi * f := by simp only [mul_assoc]
    calc f * ψ = f - f * ((2 : ℤ_[2]) • (f * sx * β * sxi * f)) := by rw [mul_sub, mul_one]
      _ = f - (2 : ℤ_[2]) • (f * sx * β * sxi * f) := by rw [mul_smul_comm, hleft]
      _ = f * (β + sx * β * sxi) * f - (f * sx * β * sxi * f + f * sx * β * sxi * f) := by
          rw [hfff, h2sub]
      _ = f * (β - sx * β * sxi) * f := by
          simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
          abel
  have hβ_x2 : (sx * sx) * β = β * (sx * sx) := by
    have hx2B : x ^ 2 ∈ B := Subgroup.subset_closure (Set.mem_insert (x ^ 2) {y})
    have hsx2 : sx * sx = MonoidAlgebra.single (x ^ 2) (1 : ℤ_[2]) := by
      simp [sx, sq, MonoidAlgebra.single_mul_single]
    rw [hsx2]; exact hβ_comm (x ^ 2) hx2B
  have hβ_y : sy * β = β * sy :=
    hβ_comm y (Subgroup.subset_closure (Set.mem_insert_of_mem (x ^ 2) rfl))
  have hψf_anti_x : sx * (ψ * f) = - ((ψ * f) * sx) := by
    rw [hψf_eq]
    have h1 : sx * (f * (β - sx * β * sxi) * f) = f * (sx * β - β * sx) * f := by
      have hterm : sx * (sx * β * sxi) = β * sx := by
        calc sx * (sx * β * sxi) = ((sx * sx) * β) * sxi := by simp only [mul_assoc]
          _ = (β * (sx * sx)) * sxi := by rw [hβ_x2]
          _ = β * (sx * (sx * sxi)) := by simp only [mul_assoc]
          _ = β * sx := by rw [hsx_inv, mul_one]
      calc sx * (f * (β - sx * β * sxi) * f)
          = (sx * f) * (β - sx * β * sxi) * f := by simp only [mul_assoc]
        _ = f * (sx * (β - sx * β * sxi)) * f := by rw [hfx]; simp only [mul_assoc]
        _ = f * (sx * β - β * sx) * f := by rw [mul_sub, hterm]
    have h2 : (f * (β - sx * β * sxi) * f) * sx = f * (β * sx - sx * β) * f := by
      have hterm : (sx * β * sxi) * sx = sx * β := by
        rw [mul_assoc, hsxi_inv, mul_one]
      calc f * (β - sx * β * sxi) * f * sx
          = f * (β - sx * β * sxi) * (f * sx) := by simp only [mul_assoc]
        _ = f * (β - sx * β * sxi) * (sx * f) := by rw [hfx]
        _ = f * ((β - sx * β * sxi) * sx) * f := by simp only [mul_assoc]
        _ = f * (β * sx - sx * β) * f := by rw [sub_mul, hterm]
    rw [h1, h2]
    have hneg : sx * β - β * sx = -(β * sx - sx * β) := by abel
    rw [hneg, mul_neg, neg_mul]
  have hψf_comm_y : sy * (ψ * f) = (ψ * f) * sy := by
    rw [hψf_eq]
    have hsub : sy * (β - sx * β * sxi) = (β - sx * β * sxi) * sy := by
      rw [mul_sub, sub_mul, hβ_y]
      congr 1
      calc sy * (sx * β * sxi) = (sy * sx) * β * sxi := by simp only [mul_assoc]
        _ = (sx * sy) * β * sxi := by rw [← hsxy]
        _ = sx * (sy * β) * sxi := by simp only [mul_assoc]
        _ = sx * (β * sy) * sxi := by rw [hβ_y]
        _ = sx * β * (sy * sxi) := by simp only [mul_assoc]
        _ = sx * β * (sxi * sy) := by rw [← hsxiy]
        _ = sx * β * sxi * sy := by simp only [mul_assoc]
    calc sy * (f * (β - sx * β * sxi) * f)
        = (sy * f) * (β - sx * β * sxi) * f := by simp only [mul_assoc]
      _ = f * (sy * (β - sx * β * sxi)) * f := by rw [hfy]; simp only [mul_assoc]
      _ = f * ((β - sx * β * sxi) * sy) * f := by rw [hsub]
      _ = f * (β - sx * β * sxi) * (sy * f) := by simp only [mul_assoc]
      _ = f * (β - sx * β * sxi) * (f * sy) := by rw [hfy]
      _ = f * (β - sx * β * sxi) * f * sy := by simp only [mul_assoc]
  -- Core algebraic conjugation identity in `ℤ_[2][G]`:
  -- `ψ * (single (x * y) 1 * f) = -(single (x * y) 1 * f) * ψ`
  have hanti : ψ * (MonoidAlgebra.single (x * y) (1 : ℤ_[2]) * f) =
      -(MonoidAlgebra.single (x * y) (1 : ℤ_[2]) * f) * ψ := by
    have hs_prod : MonoidAlgebra.single (x * y) (1 : ℤ_[2]) = sx * sy := by
      simp [sx, sy, MonoidAlgebra.single_mul_single]
    rw [hs_prod]
    have hψfx : (ψ * f) * sx = -(sx * (ψ * f)) := by
      rw [hψf_anti_x, neg_neg]
    calc ψ * (sx * sy * f)
        = ψ * (sx * (sy * f)) := by simp only [mul_assoc]
      _ = ψ * (sx * (f * sy)) := by rw [hfy]
      _ = ψ * ((sx * f) * sy) := by simp only [mul_assoc]
      _ = ψ * ((f * sx) * sy) := by rw [hfx]
      _ = ((ψ * f) * sx) * sy := by simp only [mul_assoc]
      _ = (-(sx * (ψ * f))) * sy := by rw [hψfx]
      _ = -(sx * ((ψ * f) * sy)) := by rw [neg_mul]; simp only [mul_assoc]
      _ = -(sx * (sy * (ψ * f))) := by rw [hψf_comm_y]
      _ = -(sx * (sy * (f * ψ))) := by rw [← hfψ_eq]
      _ = -(sx * sy * f) * ψ := by rw [neg_mul]; simp only [mul_assoc]
  -- Apply `Φ = ρ.asAlgebraHom ∘ mapRingHom G ι` and take trace
  let Φ : MonoidAlgebra ℤ_[2] G →+* Module.End K V :=
    ρ.asAlgebraHom.toRingHom.comp (MonoidAlgebra.mapRingHom G ι)
  let U : (Module.End K V)ˣ := Units.map Φ.toMonoidHom vψ
  let M : Module.End K V := ρ (x * y) ∘ₗ ρ.asAlgebraHom (MonoidAlgebra.mapRingHom G ι f)
  have hM_eq : M = Φ (MonoidAlgebra.single (x * y) (1 : ℤ_[2]) * f) := by
    simp only [Φ, M, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_mul, MonoidAlgebra.mapRingHom_single, map_one,
      Representation.asAlgebraHom_single_one]
    rfl
  have hU_val : (U : Module.End K V) = Φ ψ := by
    change Φ vψ.val = Φ ψ
    rw [hvψ]
  have hconj : (U : Module.End K V) * M * (U⁻¹ : (Module.End K V)ˣ).val = -M := by
    rw [hM_eq, hU_val, ← map_mul, hanti, map_mul, map_neg, ← hU_val, mul_assoc,
      Units.mul_inv, mul_one]
  have htr : LinearMap.trace K V M = -LinearMap.trace K V M := by
    calc LinearMap.trace K V M
        = LinearMap.trace K V ((U : Module.End K V) * M * (U⁻¹ : (Module.End K V)ˣ).val) :=
          (LinearMap.trace_conj (R := K) (M := V) M U).symm
      _ = LinearMap.trace K V (-M) := by rw [hconj]
      _ = -LinearMap.trace K V M := map_neg _ M
  have h2tr : (2 : K) * LinearMap.trace K V M = 0 := by
    rw [two_mul]
    nth_rw 2 [htr]
    exact add_neg_cancel _
  exact (mul_eq_zero.mp h2tr).resolve_left two_ne_zero

end PraegerSocle
