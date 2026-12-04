module

public import PaperLib.GroupTheory.FiniteSimpleGroup.LinearFourTwo
public import PaperLib.GroupTheory.FiniteSimpleGroup.PermSupport

import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
import PaperLib.GroupTheory.Perm.LivingstoneWagner
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Solvable Primitive Orbits and Homogeneity Bounds

This module establishes (under standard Lean axioms) structural bounds on solvable permutation
groups
used in the
proof of the Liebeck–Praeger–Saxl alternating factorization theorem: affine representation of
primitive solvable groups, the large-prime orbit dichotomy, and the homogeneity degree bound for
solvable $k$-homogeneous groups.

## Main declarations

- `Equiv.Perm.exists_affine_action_of_isPreprimitive_of_isSolvable`,
  `Equiv.Perm.card_dvd_agl_of_isPreprimitive_of_isSolvable`: a primitive solvable subgroup of
  `Perm α` (`2 ≤ |α|`) acts by affine transformations on `Fin m → ZMod q` (`|α| = q ^ m`) with
  point stabilizer embedding into `GL (Fin m) (ZMod q)` and order dividing $|\mathrm{AGL}_m(q)|$.
- `Equiv.Perm.solvable_orbit_of_prime_gt_half`,
  `Equiv.Perm.not_dvd_two_primes_gt_half_of_isSolvable`: orbit-degree dichotomy (`p` or `p + 1`)
  for an odd prime `p > |α| / 2` dividing a solvable permutation group, ruling out two distinct
  odd primes `> |α| / 2`.
- `Equiv.Perm.isKHomogeneous_of_le`, `Equiv.Perm.isPreprimitive_of_isTwoHomogeneous`,
  `Equiv.Perm.choose_dvd_card_of_isKHomogeneous`, `Equiv.Perm.k_le_of_isSolvable_isKHomogeneous`:
  homogeneity descent, primitivity of $2$-homogeneous groups, orbit-stabilizer divisibility, and
  the homogeneity degree bound for solvable $k$-homogeneous permutation groups (`k ≤ 3`, `k = 1`
  outside prime powers, `k ≤ 2` for odd prime powers and `n = 16`).
-/

@[expose] public section

open MulAction Finset Subgroup
open scoped Pointwise

namespace Equiv.Perm

section AffineStructure

/-- Every `AddEquiv` between `ZMod q`-modules is `ZMod q`-linear. -/
private def addEquivToZModLinearEquiv {q : ℕ} {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module (ZMod q) M] [Module (ZMod q) N]
    (hq : q.Prime) (f : M ≃+ N) : M ≃ₗ[ZMod q] N where
  toAddEquiv := f
  map_smul' c v := by
    have : NeZero q := ⟨hq.ne_zero⟩
    have hc : (c.val : ZMod q) = c := ZMod.natCast_zmod_val c
    simp only [RingHom.id_apply]
    rw [← hc, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact map_nsmul f c.val v

/-- A primitive solvable subgroup `H ≤ Perm α` (`2 ≤ Fintype.card α`) identifies `α` with
`Fin m → ZMod q` (`q` prime, `1 ≤ m`) so that every `h ∈ H` acts as an affine map
`v ↦ L v + b`, with `Nat.card H = q ^ m * Nat.card (stabilizer H ω)` and an injective
homomorphism `stabilizer H ω →* GL (Fin m) (ZMod q)`. -/
theorem exists_affine_action_of_isPreprimitive_of_isSolvable {α : Type*} [Fintype α]
    {H : Subgroup (Perm α)} [MulAction.IsPreprimitive H α]
    (hα : 2 ≤ Fintype.card α) (hSolv : Group.IsSolvable H) :
    ∃ (q m : ℕ) (_ : q.Prime) (_ : 1 ≤ m) (ω : α) (e : α ≃ (Fin m → ZMod q)),
      Fintype.card α = q ^ m ∧
      Nat.card H = q ^ m * Nat.card (MulAction.stabilizer H ω) ∧
      (∃ ψ : MulAction.stabilizer H ω →* GL (Fin m) (ZMod q), Function.Injective ψ) ∧
      (∀ h ∈ H, ∃ (L : (Fin m → ZMod q) ≃ₗ[ZMod q] (Fin m → ZMod q)) (b : Fin m → ZMod q),
        ∀ v, e (h (e.symm v)) = L v + b) := by
  classical
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨ω⟩ : Nonempty α := inferInstance
  have hfaith : FaithfulSMul H α := ⟨fun h ↦ Subtype.ext (Equiv.ext fun x ↦ h x)⟩
  have hgal := MulAction.galois_affine_socle_of_isSolvable (G := H) (Ω := α) ω
  rcases hgal with ⟨hSocMin, _, hSocReg, ⟨q, m, hq, hm, ⟨eSoc⟩, hSocCard, hαCard⟩,
    hCent, _, hInf, ⟨eSemi⟩⟩
  have hα_eq : Fintype.card α = q ^ m := by rwa [Nat.card_eq_fintype_card] at hαCard
  have hH_card : Nat.card H = q ^ m * Nat.card (MulAction.stabilizer H ω) := by
    rw [← Nat.card_congr eSemi.toEquiv, Nat.card_congr SemidirectProduct.equivProd,
      Nat.card_prod, hSocCard]
  let φV : Subgroup.socle H ≃ (Fin m → ZMod q) :=
    eSoc.toEquiv.trans (Equiv.piCongrRight fun _ ↦ Multiplicative.toAdd)
  have hφV_mul : ∀ x y : Subgroup.socle H, φV (x * y) = φV x + φV y := by
    intro x y
    ext i
    change Multiplicative.toAdd (eSoc (x * y) i) =
      Multiplicative.toAdd (eSoc x i) + Multiplicative.toAdd (eSoc y i)
    rw [map_mul, Pi.mul_apply, toAdd_mul]
  have hφV_symm_add : ∀ u v : Fin m → ZMod q, φV.symm (u + v) = φV.symm u * φV.symm v := by
    intro u v
    apply φV.injective
    rw [hφV_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let eOrb : Subgroup.socle H ≃ α :=
    Equiv.ofBijective (fun s : Subgroup.socle H ↦ s • ω)
      ⟨hSocReg.2.2.smul_left_injective ω, fun x ↦ hSocReg.2.1.exists_smul_eq ω x⟩
  let e : α ≃ (Fin m → ZMod q) := eOrb.symm.trans φV
  have he_smul : ∀ s : Subgroup.socle H, e (s • ω) = φV s := fun s ↦ by
    change φV (eOrb.symm (eOrb s)) = φV s
    rw [eOrb.symm_apply_apply]
  let conjAdd (k : MulAction.stabilizer H ω) : (Fin m → ZMod q) ≃+ (Fin m → ZMod q) :=
    { toFun := fun v ↦
        φV ⟨(k : H) * (φV.symm v : H) * (k : H)⁻¹,
          hSocMin.normal.conj_mem _ (φV.symm v).2 k⟩
      invFun := fun v ↦
        φV ⟨(k : H)⁻¹ * (φV.symm v : H) * (k : H), by
          simpa using hSocMin.normal.conj_mem _ (φV.symm v).2 (k : H)⁻¹⟩
      left_inv := fun v ↦ by
        simp only [Equiv.symm_apply_apply]
        have : (⟨(k : H)⁻¹ * ((k : H) * (φV.symm v : H) * (k : H)⁻¹) * (k : H), by
            simpa using hSocMin.normal.conj_mem _
              (hSocMin.normal.conj_mem _ (φV.symm v).2 k) (k : H)⁻¹⟩ : Subgroup.socle H) =
            φV.symm v := Subtype.ext (by group)
        rw [this, Equiv.apply_symm_apply]
      right_inv := fun v ↦ by
        simp only [Equiv.symm_apply_apply]
        have : (⟨(k : H) * ((k : H)⁻¹ * (φV.symm v : H) * (k : H)) * (k : H)⁻¹,
            hSocMin.normal.conj_mem _ (by
              simpa using hSocMin.normal.conj_mem _ (φV.symm v).2 (k : H)⁻¹) k⟩ :
              Subgroup.socle H) =
            φV.symm v := Subtype.ext (by group)
        rw [this, Equiv.apply_symm_apply]
      map_add' := fun u v ↦ by
        rw [hφV_symm_add]
        have hmul : (⟨(k : H) * ((φV.symm u * φV.symm v : Subgroup.socle H) : H) * (k : H)⁻¹,
            hSocMin.normal.conj_mem _ (φV.symm u * φV.symm v).2 k⟩ : Subgroup.socle H) =
            ⟨(k : H) * (φV.symm u : H) * (k : H)⁻¹, hSocMin.normal.conj_mem _ (φV.symm u).2 k⟩ *
            ⟨(k : H) * (φV.symm v : H) * (k : H)⁻¹, hSocMin.normal.conj_mem _ (φV.symm v).2 k⟩ :=
          Subtype.ext (by simp only [Subgroup.coe_mul]; group)
        rw [hmul, hφV_mul] }
  let conjLin (k : MulAction.stabilizer H ω) :
      (Fin m → ZMod q) ≃ₗ[ZMod q] (Fin m → ZMod q) :=
    addEquivToZModLinearEquiv hq (conjAdd k)
  let ψLin : MulAction.stabilizer H ω →* ((Fin m → ZMod q) ≃ₗ[ZMod q] (Fin m → ZMod q)) :=
    { toFun := conjLin
      map_one' := by
        ext v i
        change φV ⟨1 * (φV.symm v : H) * 1⁻¹, _⟩ i = v i
        have : (⟨1 * (φV.symm v : H) * 1⁻¹,
            hSocMin.normal.conj_mem _ (φV.symm v).2 1⟩ : Subgroup.socle H) = φV.symm v :=
          Subtype.ext (by group)
        rw [this, Equiv.apply_symm_apply]
      map_mul' := fun k₁ k₂ ↦ by
        ext v i
        change φV ⟨((k₁ : H) * (k₂ : H)) * (φV.symm v : H) * ((k₁ : H) * (k₂ : H))⁻¹, _⟩ i =
          φV ⟨(k₁ : H) * ((φV.symm (φV ⟨(k₂ : H) * (φV.symm v : H) * (k₂ : H)⁻¹, _⟩) :
            Subgroup.socle H) : H) * (k₁ : H)⁻¹, _⟩ i
        simp only [Equiv.symm_apply_apply]
        have : (⟨((k₁ : H) * (k₂ : H)) * (φV.symm v : H) * ((k₁ : H) * (k₂ : H))⁻¹,
            hSocMin.normal.conj_mem _ (φV.symm v).2 ((k₁ : H) * (k₂ : H))⟩ : Subgroup.socle H) =
            ⟨(k₁ : H) * ((k₂ : H) * (φV.symm v : H) * (k₂ : H)⁻¹) * (k₁ : H)⁻¹,
              hSocMin.normal.conj_mem _ (hSocMin.normal.conj_mem _ (φV.symm v).2 k₂) k₁⟩ :=
          Subtype.ext (by group)
        rw [this] }
  have hψLin_inj : Function.Injective ψLin := by
    rw [injective_iff_map_eq_one]
    intro k hk
    have hcomm : (k : H) ∈ Subgroup.centralizer (Subgroup.socle H : Set H) := by
      rw [Subgroup.mem_centralizer_iff]
      intro s hs
      have hv := congrArg (fun f : (Fin m → ZMod q) ≃ₗ[ZMod q] (Fin m → ZMod q) ↦
        f (φV ⟨s, hs⟩)) hk
      change φV ⟨(k : H) * (φV.symm (φV ⟨s, hs⟩) : H) * (k : H)⁻¹, _⟩ = φV ⟨s, hs⟩ at hv
      have hs_eq := congrArg Subtype.val (φV.injective hv)
      simp only [Equiv.symm_apply_apply] at hs_eq
      exact eq_mul_inv_iff_mul_eq.mp hs_eq.symm
    rw [hCent] at hcomm
    have hbot : (k : H) ∈ Subgroup.socle H ⊓ MulAction.stabilizer H ω := ⟨hcomm, k.2⟩
    rw [hInf, Subgroup.mem_bot] at hbot
    exact Subtype.ext hbot
  let toGL : ((Fin m → ZMod q) ≃ₗ[ZMod q] (Fin m → ZMod q)) ≃* GL (Fin m) (ZMod q) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv
      (R := ZMod q) (M := Fin m → ZMod q)).symm.trans Matrix.GeneralLinearGroup.toLin.symm
  let ψ : MulAction.stabilizer H ω →* GL (Fin m) (ZMod q) := toGL.toMonoidHom.comp ψLin
  have hψ_inj : Function.Injective ψ := toGL.injective.comp hψLin_inj
  refine ⟨q, m, hq, hm, ω, e, hα_eq, hH_card, ⟨ψ, hψ_inj⟩, ?_⟩
  intro h hh
  let t : Subgroup.socle H := eOrb.symm (h ω)
  have htω : (t : H) • ω = (⟨h, hh⟩ : H) • ω := eOrb.apply_symm_apply (h ω)
  let kH : H := (t : H)⁻¹ * ⟨h, hh⟩
  have hk_stab : kH ∈ MulAction.stabilizer H ω := by
    change kH • ω = ω
    change ((t : H)⁻¹ * ⟨h, hh⟩) • ω = ω
    rw [mul_smul, ← htω, inv_smul_smul]
  let k : MulAction.stabilizer H ω := ⟨kH, hk_stab⟩
  have htk_eq : (⟨h, hh⟩ : H) = (t : H) * (k : H) := by
    change (⟨h, hh⟩ : H) = (t : H) * ((t : H)⁻¹ * ⟨h, hh⟩)
    group
  refine ⟨conjLin k, φV t, fun v ↦ ?_⟩
  have hkω : (k : H) • ω = ω := k.2
  let s' : Subgroup.socle H :=
    ⟨(k : H) * (φV.symm v : H) * (k : H)⁻¹, hSocMin.normal.conj_mem _ (φV.symm v).2 k⟩
  have hstep : h (e.symm v) = (t * s') • ω := by
    change (⟨h, hh⟩ : H) • ((φV.symm v : H) • ω) = ((t : H) * (s' : H)) • ω
    have hks : (k : H) * (φV.symm v : H) = (s' : H) * (k : H) := by
      change (k : H) * (φV.symm v : H) = (k : H) * (φV.symm v : H) * (k : H)⁻¹ * (k : H); group
    rw [htk_eq, ← mul_smul, mul_assoc, hks, ← mul_assoc, mul_smul, hkω]
  rw [hstep, he_smul, hφV_mul, add_comm]
  rfl

/-- Cardinality divisibility into `AGL_m(q)` for a primitive solvable permutation group. -/
theorem card_dvd_agl_of_isPreprimitive_of_isSolvable {α : Type*} [Fintype α]
    {H : Subgroup (Perm α)} [MulAction.IsPreprimitive H α]
    (hα : 2 ≤ Fintype.card α) (hSolv : Group.IsSolvable H) :
    ∃ (q m : ℕ), q.Prime ∧ 1 ≤ m ∧ Fintype.card α = q ^ m ∧
      Nat.card H ∣ q ^ m * ∏ i : Fin m, (q ^ m - q ^ i.val) := by
  obtain ⟨q, m, hq, hm, ω, _, hα_eq, hH_card, ⟨ψ, hψ_inj⟩, _⟩ :=
    exists_affine_action_of_isPreprimitive_of_isSolvable hα hSolv
  have : Fact q.Prime := ⟨hq⟩
  have hStab_dvd : Nat.card (MulAction.stabilizer H ω) ∣ Nat.card (GL (Fin m) (ZMod q)) :=
    Subgroup.card_dvd_of_injective ψ hψ_inj
  have hGL_card : Nat.card (GL (Fin m) (ZMod q)) = ∏ i : Fin m, (q ^ m - q ^ i.val) := by
    rw [Matrix.card_GL_field, ZMod.card]
  rw [hGL_card] at hStab_dvd
  exact ⟨q, m, hq, hm, hα_eq, hH_card ▸ mul_dvd_mul_left (q ^ m) hStab_dvd⟩

end AffineStructure

section SolvableLargePrime

/-- **Solvable large-prime orbit dichotomy**: if `H ≤ Perm α` is solvable and an odd prime `p`
satisfies `Fintype.card α < 2 * p` and `p ∣ Nat.card H`, then `H` has an orbit `Δ` on which it
acts primitively with restricted order divisible by `p`, and either:
- `Δ.card = p` and `Nat.card H|_Δ ∣ p * (p - 1)`, or
- `Δ.card = p + 1 = 2 ^ m` (`m ≥ 2`) and `Nat.card H|_Δ ∣ 2 ^ m * ∏ i < m, (2 ^ m - 2 ^ i)`. -/
theorem solvable_orbit_of_prime_gt_half {α : Type*} [Fintype α]
    {H : Subgroup (Perm α)} (hSolv : Group.IsSolvable H) {p : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) (hcard : Fintype.card α < 2 * p) (hdvd : p ∣ Nat.card H) :
    ∃ (Δ : Finset α) (hstab : ∀ g ∈ H, ∀ x, x ∈ Δ ↔ g x ∈ Δ),
      MulAction.IsPreprimitive (restrictStabHom Δ H hstab).range Δ ∧
      p ∣ Nat.card (restrictStabHom Δ H hstab).range ∧
      ((Δ.card = p ∧ Nat.card (restrictStabHom Δ H hstab).range ∣ p * (p - 1)) ∨
        (∃ m : ℕ, 2 ≤ m ∧ Δ.card = 2 ^ m ∧ 2 ^ m = p + 1 ∧
          Nat.card (restrictStabHom Δ H hstab).range ∣
            2 ^ m * ∏ i : Fin m, (2 ^ m - 2 ^ i.val))) := by
  obtain ⟨Δ, hstab, hp_le, hprim, hp_dvd⟩ :=
    exists_orbit_primitive_of_prime_dvd_card_gt_half hp hcard hdvd
  let φ := restrictStabHom Δ H hstab
  have hSolv_ran : Group.IsSolvable φ.range :=
    Group.isSolvable_of_surjective φ.rangeRestrict_surjective
  have hΔ2 : 2 ≤ Fintype.card Δ := by rw [Fintype.card_coe]; omega
  obtain ⟨q, m, hq, hm, hΔ_eq, hcard_dvd⟩ :=
    card_dvd_agl_of_isPreprimitive_of_isSolvable hΔ2 hSolv_ran
  rw [Fintype.card_coe] at hΔ_eq
  have hΔ_lt : q ^ m < 2 * p := hΔ_eq ▸ lt_of_le_of_lt (card_le_univ Δ) hcard
  have hp_dvd_agl : p ∣ q ^ m * ∏ i : Fin m, (q ^ m - q ^ i.val) := hp_dvd.trans hcard_dvd
  refine ⟨Δ, hstab, hprim, hp_dvd, ?_⟩
  by_cases hp_q : p ∣ q ^ m
  · left
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hp_q)
    subst hpq
    have hm1 : m = 1 := by
      by_contra hne
      have h2m : 2 ≤ m := by omega
      have hpow : p ^ 2 ≤ p ^ m := Nat.pow_le_pow_right hp.pos h2m
      nlinarith [sq p]
    subst hm1
    refine ⟨by simpa using hΔ_eq, ?_⟩
    simpa [Fin.prod_univ_one] using hcard_dvd
  · right
    have hp_prod : p ∣ ∏ i : Fin m, (q ^ m - q ^ i.val) :=
      (hp.dvd_mul.mp hp_dvd_agl).resolve_left hp_q
    obtain ⟨i, _, hp_fac⟩ := Prime.exists_mem_finset_dvd hp.prime hp_prod
    have hfac_eq : q ^ m - q ^ i.val = q ^ i.val * (q ^ (m - i.val) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le i.2.le]
    rw [hfac_eq] at hp_fac
    have hp_ne_q : p ≠ q := by
      rintro rfl
      exact hp_q (dvd_pow_self p (by omega))
    have hp_sub : p ∣ q ^ (m - i.val) - 1 :=
      (hp.dvd_mul.mp hp_fac).resolve_left fun h ↦
        hp_ne_q ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
    have hsub_pos : 0 < q ^ (m - i.val) - 1 := by
      have : 1 ≤ m - i.val := by omega
      have : 2 ≤ q ^ (m - i.val) := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
      omega
    have hsub_lt : q ^ (m - i.val) - 1 < 2 * p := by
      have : q ^ (m - i.val) ≤ q ^ m := Nat.pow_le_pow_right hq.pos (Nat.sub_le m i.val)
      omega
    obtain ⟨c, hc⟩ := hp_sub
    have hc_pos : 0 < c := by
      by_contra h0; rw [show c = 0 by omega, mul_zero] at hc; omega
    have hc1 : c = 1 := by nlinarith
    have hq_sub : q ^ (m - i.val) = p + 1 := by rw [hc1, mul_one] at hc; omega
    have hi0 : i.val = 0 := by
      by_contra hi_ne
      have hpow_ge : q * q ^ (m - i.val) ≤ q ^ m := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right hq.pos (by omega)
      have := hq.two_le
      nlinarith
    have hqm_eq : q ^ m = p + 1 := by simpa [hi0] using hq_sub
    have hq2 : q = 2 := by
      obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega : p ≠ 2)
      have h2_dvd : 2 ∣ q ^ m := ⟨a + 1, by omega⟩
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
        (Nat.prime_two.dvd_of_dvd_pow h2_dvd)).symm
    subst hq2
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have : m = 1 := by omega
      rw [this] at hqm_eq
      omega
    exact ⟨m, hm2, hΔ_eq, hqm_eq, hcard_dvd⟩

/-- A solvable subgroup of `Perm α` cannot have its order divisible by two distinct odd primes
both exceeding `Fintype.card α / 2`. -/
theorem not_dvd_two_primes_gt_half_of_isSolvable {α : Type*} [Fintype α]
    {H : Subgroup (Perm α)} (hSolv : Group.IsSolvable H)
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁3 : 3 ≤ p₁) (hlt : p₁ < p₂)
    (hcard : Fintype.card α < 2 * p₁) :
    ¬ (p₁ ∣ Nat.card H ∧ p₂ ∣ Nat.card H) := by
  classical
  rintro ⟨h1, h2⟩
  obtain ⟨Δ₁, hstab₁, hprim₁, _, hcase₁⟩ :=
    solvable_orbit_of_prime_gt_half hSolv hp₁ hp₁3 hcard h1
  obtain ⟨Δ₂, hstab₂, hprim₂, _, hcase₂⟩ :=
    solvable_orbit_of_prime_gt_half hSolv hp₂ (by omega) (by omega) h2
  have hcard₁ : Δ₁.card = p₁ ∨ Δ₁.card = p₁ + 1 := by
    rcases hcase₁ with ⟨heq, _⟩ | ⟨_, _, heq1, heq2, _⟩
    · left; exact heq
    · right; omega
  have hcard₂ : Δ₂.card = p₂ ∨ Δ₂.card = p₂ + 1 := by
    rcases hcase₂ with ⟨heq, _⟩ | ⟨_, _, heq1, heq2, _⟩
    · left; exact heq
    · right; omega
  have hinter_ne : (Δ₁ ∩ Δ₂).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : _root_.Disjoint Δ₁ Δ₂ := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hunion : (Δ₁ ∪ Δ₂).card = Δ₁.card + Δ₂.card := Finset.card_union_of_disjoint hdisj
    have hle : (Δ₁ ∪ Δ₂).card ≤ Fintype.card α := card_le_univ _
    omega
  obtain ⟨x, hx⟩ := hinter_ne
  rw [Finset.mem_inter] at hx
  have hΔ_eq : Δ₁ = Δ₂ := by
    ext y
    constructor
    · intro hy
      obtain ⟨⟨_, ⟨g, rfl⟩⟩, hgx⟩ :=
        hprim₁.toIsPretransitive.exists_smul_eq (⟨x, hx.1⟩ : Δ₁) (⟨y, hy⟩ : Δ₁)
      have hgy : g.1 x = y := congrArg Subtype.val hgx
      rw [← hgy]
      exact (hstab₂ g.1 g.2 x).mp hx.2
    · intro hy
      obtain ⟨⟨_, ⟨g, rfl⟩⟩, hgx⟩ :=
        hprim₂.toIsPretransitive.exists_smul_eq (⟨x, hx.2⟩ : Δ₂) (⟨y, hy⟩ : Δ₂)
      have hgy : g.1 x = y := congrArg Subtype.val hgx
      rw [← hgy]
      exact (hstab₁ g.1 g.2 x).mp hx.1
  obtain ⟨a₁, ha₁⟩ := hp₁.odd_of_ne_two (by omega : p₁ ≠ 2)
  obtain ⟨a₂, ha₂⟩ := hp₂.odd_of_ne_two (by omega : p₂ ≠ 2)
  have hcard_eq : Δ₁.card = Δ₂.card := congrArg Finset.card hΔ_eq
  omega

end SolvableLargePrime

section HomogeneityBounds

/-- Homogeneity descent (wrapper around Livingstone–Wagner): if `H ≤ Perm α` acts transitively on
`m`-element finsets of `α` with `k ≤ m` and `2 * m ≤ Fintype.card α`, then `H` acts transitively
on `k`-element finsets of `α`. -/
theorem isKHomogeneous_of_le {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Perm α)} {k m : ℕ} (hkm : k ≤ m) (hm : 2 * m ≤ Fintype.card α)
    (hHom : ∀ s t : Finset α, s.card = m → t.card = m → ∃ σ ∈ H, s.image σ = t) :
    ∀ s t : Finset α, s.card = k → t.card = k → ∃ σ ∈ H, s.image σ = t := by
  have htr_m : MulAction.IsPretransitive H (Set.powersetCard α m) :=
    ⟨fun s t ↦ by
      obtain ⟨σ, hσ, himg⟩ := hHom s.1 t.1 s.2 t.2
      refine ⟨⟨σ, hσ⟩, Subtype.ext ?_⟩
      change (⟨σ, hσ⟩ : H) • s.1 = t.1
      ext x
      rw [Finset.mem_smul_finset, ← himg, Finset.mem_image]
      rfl⟩
  have htr_k : MulAction.IsPretransitive H (Set.powersetCard α k) :=
    @Set.powersetCard.isPretransitive_of_le H α _ _ _ _ _ _ hkm
      (by rwa [Nat.card_eq_fintype_card]) htr_m
  intro s t hs ht
  obtain ⟨⟨σ, hσ⟩, hσeq⟩ := htr_k.exists_smul_eq (⟨s, hs⟩ : Set.powersetCard α k) ⟨t, ht⟩
  refine ⟨σ, hσ, ?_⟩
  have hcoe : (⟨σ, hσ⟩ : H) • s = t := congrArg Subtype.val hσeq
  ext x
  rw [← hcoe, Finset.mem_smul_finset, Finset.mem_image]
  rfl

/-- A `2`-homogeneous subgroup `H ≤ Perm α` (`3 ≤ Fintype.card α`) is primitive on `α`. -/
theorem isPreprimitive_of_isTwoHomogeneous {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Perm α)} (hα : 3 ≤ Fintype.card α)
    (h2 : ∀ s t : Finset α, s.card = 2 → t.card = 2 → ∃ σ ∈ H, s.image σ = t) :
    MulAction.IsPreprimitive H α := by
  classical
  have htr : MulAction.IsPretransitive H α := by
    refine ⟨fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · exact ⟨1, by simp [hxy]⟩
    · obtain ⟨z, hzx, hzy⟩ : ∃ z : α, z ≠ x ∧ z ≠ y := by
        by_contra hall
        push Not at hall
        have hsub : (univ : Finset α) ⊆ {x, y} := fun w _ ↦ by
          by_cases hwx : w = x
          · rw [hwx]; exact mem_insert_self x {y}
          · exact mem_insert_of_mem (mem_singleton.mpr (hall w hwx))
        have hle := card_le_card hsub
        rw [card_univ, card_pair hxy] at hle
        omega
      obtain ⟨σ, hσ, himg1⟩ := h2 {x, y} {y, z} (card_pair hxy) (card_pair hzy.symm)
      obtain ⟨τ, hτ, himg2⟩ := h2 {x, z} {y, z} (card_pair hzx.symm) (card_pair hzy.symm)
      by_cases hσx : σ x = y
      · exact ⟨⟨σ, hσ⟩, hσx⟩
      · have hσx_z : σ x = z := by
          have hmem : σ x ∈ ({y, z} : Finset α) :=
            himg1 ▸ mem_image_of_mem σ (mem_insert_self x {y})
          rcases mem_insert.mp hmem with h | h
          · exact (hσx h).elim
          · exact mem_singleton.mp h
        have hσy_y : σ y = y := by
          have hmem : σ y ∈ ({y, z} : Finset α) :=
            himg1 ▸ mem_image_of_mem σ (mem_insert_of_mem (mem_singleton_self y))
          rcases mem_insert.mp hmem with h | h
          · exact h
          · exact (hxy (σ.injective (hσx_z.trans (mem_singleton.mp h).symm))).elim
        by_cases hτx : τ x = y
        · exact ⟨⟨τ, hτ⟩, hτx⟩
        · have hτx_z : τ x = z := by
            have hmem : τ x ∈ ({y, z} : Finset α) :=
              himg2 ▸ mem_image_of_mem τ (mem_insert_self x {z})
            rcases mem_insert.mp hmem with h | h
            · exact (hτx h).elim
            · exact mem_singleton.mp h
          have hτz_y : τ z = y := by
            have hmem : τ z ∈ ({y, z} : Finset α) :=
              himg2 ▸ mem_image_of_mem τ (mem_insert_of_mem (mem_singleton_self z))
            rcases mem_insert.mp hmem with h | h
            · exact h
            · exact (hzx.symm (τ.injective (hτx_z.trans (mem_singleton.mp h).symm))).elim
          refine ⟨⟨τ * σ, H.mul_mem hτ hσ⟩, ?_⟩
          change τ (σ x) = y
          rw [hσx_z, hτz_y]
  refine ⟨fun {B} hB ↦ ?_⟩
  by_cases hsub : B.Subsingleton
  · exact Or.inl hsub
  · right
    by_contra hne_univ
    rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨x, hx, y, hy, hxy⟩ := hsub
    obtain ⟨z, hz⟩ : ∃ z : α, z ∉ B := by
      by_contra hall; push Not at hall
      exact hne_univ (Set.eq_univ_of_forall hall)
    have hxz : x ≠ z := fun h ↦ hz (h ▸ hx)
    obtain ⟨σ, hσ, himg⟩ := h2 {x, y} {x, z} (card_pair hxy) (card_pair hxz)
    have hx_img : x ∈ ({x, y} : Finset α).image σ := himg ▸ mem_insert_self x {z}
    have hz_img : z ∈ ({x, y} : Finset α).image σ :=
      himg ▸ mem_insert_of_mem (mem_singleton_self z)
    obtain ⟨u, hu, hσu⟩ := mem_image.mp hx_img
    obtain ⟨v, hv, hσv⟩ := mem_image.mp hz_img
    have huB : u ∈ B := by
      rcases mem_insert.mp hu with rfl | h
      · exact hx
      · rw [mem_singleton.mp h]; exact hy
    have hvB : v ∈ B := by
      rcases mem_insert.mp hv with rfl | h
      · exact hx
      · rw [mem_singleton.mp h]; exact hy
    have hB_eq : (⟨σ, hσ⟩ : H) • B = B := by
      by_contra hne
      have hdisj := hB (g₁ := ⟨σ, hσ⟩) (g₂ := 1) (by simpa using hne)
      exact Set.disjoint_left.mp hdisj ⟨u, huB, hσu⟩ (by simpa using hx)
    exact hz (hB_eq ▸ ⟨v, hvB, hσv⟩)

/-- Orbit-stabilizer divisibility: if `H ≤ Perm α` is `k`-homogeneous, then
`Nat.choose (Fintype.card α) k ∣ Nat.card H`. -/
theorem choose_dvd_card_of_isKHomogeneous {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Perm α)} {k : ℕ} (hk : k ≤ Fintype.card α)
    (hHom : ∀ s t : Finset α, s.card = k → t.card = k → ∃ σ ∈ H, s.image σ = t) :
    Nat.choose (Fintype.card α) k ∣ Nat.card H := by
  classical
  let _ : MulAction.IsPretransitive H (Set.powersetCard α k) :=
    ⟨fun s t ↦ by
      obtain ⟨σ, hσ, himg⟩ := hHom s.1 t.1 s.2 t.2
      refine ⟨⟨σ, hσ⟩, Subtype.ext ?_⟩
      change (⟨σ, hσ⟩ : H) • s.1 = t.1
      ext x
      rw [Finset.mem_smul_finset, ← himg, Finset.mem_image]
      rfl⟩
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_subset_card_eq (s := (univ : Finset α)) (n := k)
    (by rw [card_univ]; exact hk)
  let x₀ : Set.powersetCard α k := ⟨s₀, hs₀⟩
  have hcard_orb : Nat.card (MulAction.orbit H x₀) = Nat.choose (Fintype.card α) k := by
    have huniv : MulAction.orbit H x₀ = _root_.Set.univ := MulAction.orbit_eq_univ H x₀
    rw [huniv, Nat.card_coe_set_eq, _root_.Set.ncard_univ, Set.powersetCard.card,
      Nat.card_eq_fintype_card]
  have hidx_eq : (MulAction.stabilizer H x₀).index = Nat.choose (Fintype.card α) k := by
    rw [← hcard_orb]
    exact (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H x₀)).symm
  rw [← hidx_eq]
  exact Subgroup.index_dvd_card (MulAction.stabilizer H x₀)

/-- **Solvable homogeneity bound**: if `H ≤ Perm α` is solvable and `k`-homogeneous with
`2 * k ≤ Fintype.card α`, then:
1. `k ≤ 3`;
2. if `2 ≤ k`, then `Fintype.card α = q ^ m` for a prime `q` and `1 ≤ m`;
3. if `k = 3`, then `Fintype.card α = 2 ^ m` with `3 ≤ m` and `m ≠ 4`. -/
theorem k_le_of_isSolvable_isKHomogeneous {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Perm α)} (hSolv : Group.IsSolvable H)
    {k : ℕ} (h2k : 2 * k ≤ Fintype.card α)
    (hHom : ∀ s t : Finset α, s.card = k → t.card = k → ∃ σ ∈ H, s.image σ = t) :
    k ≤ 3 ∧
      (2 ≤ k → ∃ q m : ℕ, q.Prime ∧ 1 ≤ m ∧ Fintype.card α = q ^ m) ∧
      (k = 3 → ∃ m : ℕ, 3 ≤ m ∧ m ≠ 4 ∧ Fintype.card α = 2 ^ m) := by
  classical
  have hge2_impl : 2 ≤ k → ∃ q m : ℕ, q.Prime ∧ 1 ≤ m ∧ Fintype.card α = q ^ m := by
    intro hk2
    have h2 := isKHomogeneous_of_le hk2 h2k hHom
    have hprim := isPreprimitive_of_isTwoHomogeneous (by omega) h2
    obtain ⟨q, m, hq, hm, _, _, hα_eq, _, _, _⟩ :=
      exists_affine_action_of_isPreprimitive_of_isSolvable (by omega) hSolv
    exact ⟨q, m, hq, hm, hα_eq⟩
  have hge3_impl : 3 ≤ k → ∃ m : ℕ, 3 ≤ m ∧ m ≠ 4 ∧ Fintype.card α = 2 ^ m := by
    intro hk3
    have h2 := isKHomogeneous_of_le (by omega : 2 ≤ k) h2k hHom
    have h3 := isKHomogeneous_of_le hk3 h2k hHom
    have hprim := isPreprimitive_of_isTwoHomogeneous (by omega) h2
    obtain ⟨q, m, hq, hm, ω, e, hα_eq, hH_card, ⟨ψ, hψ_inj⟩, haff⟩ :=
      exists_affine_action_of_isPreprimitive_of_isSolvable (by omega) hSolv
    by_cases hm1 : m = 1
    · exfalso
      subst hm1
      rw [pow_one] at hα_eq
      have hch_dvd : Nat.choose q 3 ∣ Nat.card H :=
        hα_eq ▸ choose_dvd_card_of_isKHomogeneous (by omega) h3
      have hH_dvd : Nat.card H ∣ q * (q - 1) := by
        have : Fact q.Prime := ⟨hq⟩
        have hStab_dvd : Nat.card (MulAction.stabilizer H ω) ∣ q - 1 := by
          have h1 := Subgroup.card_dvd_of_injective ψ hψ_inj
          rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_one] at h1
          simpa using h1
        rw [hH_card, pow_one]
        exact mul_dvd_mul_left q hStab_dvd
      have hch_dvd' : Nat.choose q 3 ∣ q * (q - 1) := hch_dvd.trans hH_dvd
      obtain ⟨c, hc⟩ := hch_dvd'
      have hch6 : Nat.choose q 3 * 6 = q * (q - 1) * (q - 2) := by
        have h := Nat.descFactorial_eq_factorial_mul_choose q 3
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
          Nat.descFactorial_zero, Nat.sub_zero, mul_one] at h
        have h3fac : Nat.factorial 3 = 6 := by decide
        rw [h3fac] at h
        rw [mul_comm, ← h]
        ring
      have h6eq : c * (q - 2) = 6 := by
        have hq_pos : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
        have hmul : q * (q - 1) * 6 = q * (q - 1) * (c * (q - 2)) := by
          calc q * (q - 1) * 6 = Nat.choose q 3 * c * 6 := by rw [hc]
            _ = (Nat.choose q 3 * 6) * c := by ring
            _ = q * (q - 1) * (q - 2) * c := by rw [hch6]
            _ = q * (q - 1) * (c * (q - 2)) := by ring
        exact (Nat.eq_of_mul_eq_mul_left hq_pos hmul).symm
      have hq_le : q ≤ 8 := by
        have hc_pos : 0 < c := by
          by_contra h0; rw [show c = 0 by omega, zero_mul] at h6eq; omega
        have hle := Nat.le_mul_of_pos_left (q - 2) hc_pos
        omega
      have hq_ge : 6 ≤ q := by omega
      interval_cases q
      · exact absurd hq (by decide)
      · omega
      · exact absurd hq (by decide)
    · have hm2 : 2 ≤ m := by omega
      have hq2 : q = 2 := by
        rcases hq.eq_two_or_odd with rfl | hq_odd
        · rfl
        · exfalso
          have hq3 : 3 ≤ q := by have := hq.two_le; omega
          let i0 : Fin m := ⟨0, by omega⟩
          let i1 : Fin m := ⟨1, by omega⟩
          have hi01 : i0 ≠ i1 := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
          let e0 : Fin m → ZMod q := fun i ↦ if i = i0 then 1 else 0
          let e1 : Fin m → ZMod q := fun i ↦ if i = i1 then 1 else 0
          let s₁ : Finset α := {e.symm 0, e.symm e0, e.symm (2 • e0)}
          let s₂ : Finset α := {e.symm 0, e.symm e0, e.symm e1}
          have : NeZero q := ⟨hq.ne_zero⟩
          have h10 : (1 : ZMod q) ≠ 0 := by
            intro h; have := congrArg ZMod.val h
            rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
          have h20 : (2 : ZMod q) ≠ 0 := by
            intro h; have := congrArg ZMod.val h
            have h2v : (2 : ZMod q).val = 2 := by
              rw [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) from rfl]
              exact ZMod.val_natCast_of_lt (by omega)
            rw [h2v, ZMod.val_zero] at this; omega
          have h21 : (2 : ZMod q) ≠ 1 := by
            intro h; have := congrArg ZMod.val h
            have h2v : (2 : ZMod q).val = 2 := by
              rw [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) from rfl]
              exact ZMod.val_natCast_of_lt (by omega)
            rw [h2v, ZMod.val_one'' (by omega)] at this; omega
          have he0_ne0 : e0 ≠ 0 := fun h ↦ h10 (by
            simpa [e0] using congrFun h i0)
          have h2e0_ne0 : (2 • e0) ≠ 0 := fun h ↦ h20 (by
            have h0 := congrFun h i0
            simpa [e0, two_nsmul, one_add_one_eq_two] using h0)
          have h2e0_ne_e0 : (2 • e0) ≠ e0 := fun h ↦ h21 (by
            have h0 := congrFun h i0
            simpa [e0, two_nsmul, one_add_one_eq_two] using h0)
          have he1_ne0 : e1 ≠ 0 := fun h ↦ h10 (by
            simpa [e1] using congrFun h i1)
          have he1_ne_e0 : e1 ≠ e0 := fun h ↦ h10 (by
            simpa [e0, e1, hi01.symm] using congrFun h i1)
          have hs₁_card : s₁.card = 3 := by
            simp only [s₁]
            rw [card_insert_of_notMem, card_pair]
            · exact fun h ↦ h2e0_ne_e0 (e.symm.injective h).symm
            · simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h ↦ he0_ne0 (e.symm.injective h).symm,
                fun h ↦ h2e0_ne0 (e.symm.injective h).symm⟩
          have hs₂_card : s₂.card = 3 := by
            simp only [s₂]
            rw [card_insert_of_notMem, card_pair]
            · exact fun h ↦ he1_ne_e0 (e.symm.injective h).symm
            · simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h ↦ he0_ne0 (e.symm.injective h).symm,
                fun h ↦ he1_ne0 (e.symm.injective h).symm⟩
          obtain ⟨σ, hσ, himg⟩ := h3 s₁ s₂ hs₁_card hs₂_card
          obtain ⟨L, b, hσ_aff⟩ := haff σ hσ
          have hmem : ∀ v ∈ ({0, e0, 2 • e0} : Finset (Fin m → ZMod q)),
              L v + b ∈ ({0, e0, e1} : Finset (Fin m → ZMod q)) := by
            intro v hv
            have h1 : e.symm v ∈ s₁ := by
              rcases mem_insert.mp hv with rfl | hv'
              · exact mem_insert_self _ _
              · rcases mem_insert.mp hv' with rfl | hv''
                · exact mem_insert_of_mem (mem_insert_self _ _)
                · rw [mem_singleton.mp hv'']
                  exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
            have h2 : σ (e.symm v) ∈ s₂ := himg ▸ mem_image_of_mem σ h1
            have h3 : e (σ (e.symm v)) = L v + b := hσ_aff v
            rw [← h3]
            rcases mem_insert.mp h2 with h2' | h2'
            · rw [h2', e.apply_symm_apply]; exact mem_insert_self _ _
            · rcases mem_insert.mp h2' with h2'' | h2''
              · rw [h2'', e.apply_symm_apply]; exact mem_insert_of_mem (mem_insert_self _ _)
              · rw [mem_singleton.mp h2'', e.apply_symm_apply]
                exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          set x0 := L 0 + b
          set x1 := L e0 + b
          set x2 := L (2 • e0) + b
          have hcol : x2 - x0 = (2 : ZMod q) • (x1 - x0) := by
            simp only [x0, x1, x2, map_zero, zero_add, add_sub_cancel_right]
            rw [show (2 : ℕ) • e0 = (2 : ZMod q) • e0 from
              (Nat.cast_smul_eq_nsmul (ZMod q) 2 e0).symm, map_smul]
          have hdistinct : x0 ≠ x1 ∧ x0 ≠ x2 ∧ x1 ≠ x2 := by
            refine ⟨fun h ↦ he0_ne0 (L.injective (by simpa [x0, x1] using h.symm)),
              fun h ↦ h2e0_ne0 (L.injective (by simpa [x0, x2] using h.symm)),
              fun h ↦ h2e0_ne_e0 (L.injective (by simpa [x1, x2] using h.symm))⟩
          have hx0 : x0 = 0 ∨ x0 = e0 ∨ x0 = e1 := by
            have := hmem 0 (mem_insert_self _ _)
            simpa [x0, mem_insert, mem_singleton] using this
          have hx1 : x1 = 0 ∨ x1 = e0 ∨ x1 = e1 := by
            have := hmem e0 (mem_insert_of_mem (mem_insert_self _ _))
            simpa [x1, mem_insert, mem_singleton] using this
          have hx2 : x2 = 0 ∨ x2 = e0 ∨ x2 = e1 := by
            have := hmem (2 • e0) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            simpa [x2, mem_insert, mem_singleton] using this
          rcases hx0 with hx0 | hx0 | hx0 <;> rcases hx1 with hx1 | hx1 | hx1 <;>
            rcases hx2 with hx2 | hx2 | hx2
          all_goals
            try exact (hdistinct.1 (hx0.trans hx1.symm)).elim
            try exact (hdistinct.2.1 (hx0.trans hx2.symm)).elim
            try exact (hdistinct.2.2 (hx1.trans hx2.symm)).elim
          · rw [hx0, hx1, hx2, sub_zero, sub_zero] at hcol
            exact h10 (by simpa [e0, e1, hi01.symm] using congrFun hcol i1)
          · rw [hx0, hx1, hx2, sub_zero, sub_zero] at hcol
            exact h10 (by simpa [e0, e1, hi01] using congrFun hcol i0)
          · rw [hx0, hx1, hx2, zero_sub] at hcol
            exact h10 (by simpa [e0, e1, hi01.symm] using congrFun hcol i1)
          · rw [hx0, hx1, hx2, zero_sub] at hcol
            have := congrFun hcol i1; simp [e0, e1, hi01.symm, h20.symm] at this
          · rw [hx0, hx1, hx2, zero_sub] at hcol
            exact h10 (by simpa [e0, e1, hi01] using congrFun hcol i0)
          · rw [hx0, hx1, hx2, zero_sub] at hcol
            have := congrFun hcol i0; simp [e0, e1, hi01, h20.symm] at this
      subst hq2
      have hm3 : 3 ≤ m := by
        by_contra hlt
        have : m = 2 := by omega
        rw [this] at hα_eq
        omega
      have hm4 : m ≠ 4 := by
        rintro rfl
        have hch_dvd : Nat.choose 16 3 ∣ Nat.card H := by
          have := choose_dvd_card_of_isKHomogeneous (by omega) h3
          rwa [hα_eq] at this
        rw [hH_card] at hch_dvd
        have h35 : 35 ∣ Nat.card (MulAction.stabilizer H ω) := by
          have h560 : Nat.choose 16 3 = 16 * 35 := by decide
          rw [h560] at hch_dvd
          exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 16)).mp hch_dvd
        have hSolv_ran : Group.IsSolvable ψ.range :=
          Group.isSolvable_of_surjective ψ.rangeRestrict_surjective
        have hcard_ran : Nat.card ψ.range = Nat.card (MulAction.stabilizer H ω) := by
          let eRan : MulAction.stabilizer H ω ≃ ψ.range :=
            Equiv.ofBijective (fun x ↦ ⟨ψ x, x, rfl⟩)
              ⟨fun a b h ↦ hψ_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
          exact Nat.card_congr eRan.symm
        exact not_dvd_35_of_isSolvable_subgroup_gl_four_two hSolv_ran (hcard_ran.symm ▸ h35)
      exact ⟨m, hm3, hm4, hα_eq⟩
  have hk_le3 : k ≤ 3 := by
    by_contra hge4
    have hk4 : 4 ≤ k := by omega
    obtain ⟨m, hm3, _, hα2m⟩ := hge3_impl (by omega)
    have h2 := isKHomogeneous_of_le (by omega : 2 ≤ k) h2k hHom
    have h4 := isKHomogeneous_of_le hk4 h2k hHom
    have hprim := isPreprimitive_of_isTwoHomogeneous (by omega) h2
    obtain ⟨q, m', hq, hm', _, e, hα_eq, _, _, haff⟩ :=
      exists_affine_action_of_isPreprimitive_of_isSolvable (by omega) hSolv
    have hq2 : q = 2 := by
      have hdiv : q ∣ 2 ^ m := by
        rw [← hα2m, hα_eq]; exact dvd_pow_self q (by omega)
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hdiv)
    subst hq2
    have hm'_eq : m = m' := Nat.pow_right_injective (by decide : 1 < 2) (hα2m.symm.trans hα_eq)
    subst hm'_eq
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    let i2 : Fin m := ⟨2, by omega⟩
    have hi01 : i0 ≠ i1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
    have hi02 : i0 ≠ i2 := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [i0, i2] at this; omega
    have hi12 : i1 ≠ i2 := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [i1, i2] at this; omega
    let e0 : Fin m → ZMod 2 := fun i ↦ if i = i0 then 1 else 0
    let e1 : Fin m → ZMod 2 := fun i ↦ if i = i1 then 1 else 0
    let e2 : Fin m → ZMod 2 := fun i ↦ if i = i2 then 1 else 0
    let s₁ : Finset α := {e.symm 0, e.symm e0, e.symm e1, e.symm (e0 + e1)}
    let s₂ : Finset α := {e.symm 0, e.symm e0, e.symm e1, e.symm e2}
    have hne : ∀ u v : Fin m → ZMod 2, (∃ i : Fin m, u i ≠ v i) → u ≠ v :=
      fun u v ⟨i, hi⟩ h ↦ hi (congrFun h i)
    have h01_ne : (0 : ZMod 2) ≠ 1 := by decide
    have h10_ne : (1 : ZMod 2) ≠ 0 := by decide
    have hs₁_card : s₁.card = 4 := by
      simp only [s₁]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
      · exact fun h ↦ hne e1 (e0 + e1) ⟨i0, by
          simp [e0, e1, hi01]⟩ (e.symm.injective h)
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h ↦ hne e0 e1 ⟨i0, by simp [e0, e1, hi01]⟩ (e.symm.injective h),
          fun h ↦ hne e0 (e0 + e1) ⟨i1, by
            simp [e0, e1, hi01.symm]⟩ (e.symm.injective h)⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h ↦ hne 0 e0 ⟨i0, by simp [e0]⟩ (e.symm.injective h),
          fun h ↦ hne 0 e1 ⟨i1, by simp [e1]⟩ (e.symm.injective h),
          fun h ↦ hne 0 (e0 + e1) ⟨i0, by simp [e0, e1, hi01]⟩ (e.symm.injective h)⟩
    have hs₂_card : s₂.card = 4 := by
      simp only [s₂]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
      · exact fun h ↦ hne e1 e2 ⟨i1, by simp [e1, e2, hi12]⟩ (e.symm.injective h)
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h ↦ hne e0 e1 ⟨i0, by simp [e0, e1, hi01]⟩ (e.symm.injective h),
          fun h ↦ hne e0 e2 ⟨i0, by simp [e0, e2, hi02]⟩ (e.symm.injective h)⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h ↦ hne 0 e0 ⟨i0, by simp [e0]⟩ (e.symm.injective h),
          fun h ↦ hne 0 e1 ⟨i1, by simp [e1]⟩ (e.symm.injective h),
          fun h ↦ hne 0 e2 ⟨i2, by simp [e2]⟩ (e.symm.injective h)⟩
    obtain ⟨σ, hσ, himg⟩ := h4 s₁ s₂ hs₁_card hs₂_card
    obtain ⟨L, b, hσ_aff⟩ := haff σ hσ
    have hsum_img : ∑ x ∈ s₂, e x = ∑ x ∈ s₁, e (σ x) := by
      rw [← himg, Finset.sum_image (fun a _ b _ h ↦ σ.injective h)]
    have hzmod2_add : ∀ z : ZMod 2, z + z = 0 := by decide
    have hsum_s₁ : ∑ x ∈ s₁, e (σ x) = 0 := by
      have hstep : ∀ x ∈ s₁, e (σ x) = L (e x) + b := fun x _ ↦ by
        have := hσ_aff (e x); simpa using this
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← map_sum,
        Finset.sum_const, hs₁_card]
      have h4b : (4 : ℕ) • b = 0 := by
        ext i
        have h4 : (4 : ℕ) • b i = (b i + b i) + (b i + b i) := by
          simp [nsmul_eq_mul]; ring
        change (4 : ℕ) • b i = 0
        rw [h4, hzmod2_add]
      have hsum_e : ∑ x ∈ s₁, e x = 0 := by
        simp only [s₁]
        rw [sum_insert, sum_insert, sum_pair]
        · simp only [e.apply_symm_apply]
          ext i
          simp only [Pi.add_apply, Pi.zero_apply]
          calc (0 : ZMod 2) + (e0 i + (e1 i + (e0 i + e1 i)))
              = (e0 i + e0 i) + (e1 i + e1 i) := by abel
            _ = 0 := by rw [hzmod2_add, hzmod2_add, add_zero]
        · exact fun h ↦ hne e1 (e0 + e1) ⟨i0, by simp [e0, e1, hi01]⟩ (e.symm.injective h)
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h ↦ hne e0 e1 ⟨i0, by simp [e0, e1, hi01]⟩ (e.symm.injective h),
            fun h ↦ hne e0 (e0 + e1) ⟨i1, by simp [e0, e1, hi01.symm]⟩ (e.symm.injective h)⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h ↦ hne 0 e0 ⟨i0, by simp [e0]⟩ (e.symm.injective h),
            fun h ↦ hne 0 e1 ⟨i1, by simp [e1]⟩ (e.symm.injective h),
            fun h ↦ hne 0 (e0 + e1) ⟨i0, by simp [e0, e1, hi01]⟩ (e.symm.injective h)⟩
      rw [hsum_e, map_zero, h4b, add_zero]
    have hsum_s₂ : ∑ x ∈ s₂, e x = e0 + e1 + e2 := by
      simp only [s₂]
      rw [sum_insert, sum_insert, sum_pair]
      · simp only [e.apply_symm_apply, zero_add]; abel
      · exact fun h ↦ hne e1 e2 ⟨i1, by simp [e1, e2, hi12]⟩ (e.symm.injective h)
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h ↦ hne e0 e1 ⟨i0, by simp [e0, e1, hi01]⟩ (e.symm.injective h),
          fun h ↦ hne e0 e2 ⟨i0, by simp [e0, e2, hi02]⟩ (e.symm.injective h)⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h ↦ hne 0 e0 ⟨i0, by simp [e0]⟩ (e.symm.injective h),
          fun h ↦ hne 0 e1 ⟨i1, by simp [e1]⟩ (e.symm.injective h),
          fun h ↦ hne 0 e2 ⟨i2, by simp [e2]⟩ (e.symm.injective h)⟩
    have hcontra : e0 + e1 + e2 = 0 := by rw [← hsum_s₂, hsum_img, hsum_s₁]
    have hval := congrFun hcontra i2
    simp only [Pi.add_apply, Pi.zero_apply, e0, e1, e2, hi02.symm, hi12.symm,
      ↓reduceIte, zero_add] at hval
    exact h10_ne hval
  exact ⟨hk_le3, hge2_impl, fun h3 ↦ hge3_impl (by omega)⟩

end HomogeneityBounds

end Equiv.Perm
