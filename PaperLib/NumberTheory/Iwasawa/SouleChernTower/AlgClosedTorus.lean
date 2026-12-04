/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlMonomialSylow
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylCohomology

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Mod-`r^m` Cohomology of Algebraically Closed Tori `T_N(F̄)`

For any prime `r`, `m ≥ 1`, and algebraically closed field `F̄` with `(r : F̄) ≠ 0` (covering both
`𝔽̄_q` with `r ∤ q` and characteristic-`0` algebraically closed fields such as `ℂ` or `ℚ̄`), this
module establishes:
1. Divisibility and Baer splitting `F̄ˣ ≃* unitLPrimary r F̄ × Q` with uniquely `r`-divisible `Q`.
2. Complete vanishing of odd mod-`r^m` cohomology `H^{2d+1}(T_N(F̄); ZMod (r^m)) = 0`.
3. Canonical degree-`2` generator `algClosedGenTwo ζ ∈ H^2(F̄ˣ; ZMod (r^m))` with exact
   restriction to finite cyclic subgroups, Galois equivariance, and `m + 1 → m` coherence.
4. Full `ZMod (r^m)`-algebra isomorphisms
   `torusAlgClosedPolyEquiv : (ZMod (r^m))[t_1, …, t_N] ≃ₐ H^{2*}(T_N(F̄); ZMod (r^m))` and
   `torusAlgClosedWeylEquiv : (ZMod (r^m))[c_1, …, c_N] ≃ₐ H^{2*}(T_N(F̄); ZMod (r^m))^{S_N}`.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology
open Rep.FiniteCyclicGroup
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicTorusKunneth
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SelfInjectiveLimits
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlMonomialSylow
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylCohomology

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.AlgClosedTorus

universe u

private theorem of_eq_iff {k G : Type u} [CommRing k] [Group G] {n : ℕ}
    {x y : groupCohomology (Rep.trivial k G k) n}
    (h : DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) n x =
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) n y) :
    x = y := by
  simpa only [DirectSum.of_eq_same] using congrArg (fun a : CohomologyRing k G ↦ a n) h

private theorem directSum_of_cast_eq {k G : Type} [CommRing k] [Group G] {a b : ℕ} (h : a = b)
    (x : groupCohomology (Rep.trivial k G k) a) :
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type)) a x =
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type)) b
        (cast (congrArg (fun n ↦ (groupCohomology (Rep.trivial k G k) n : Type)) h) x) := by
  subst h; rfl

private theorem map_comp_id_trivial {k G₁ G₂ G₃ : Type u} [CommRing k]
    [Group G₁] [Group G₂] [Group G₃] (φ₁ : G₁ →* G₂) (φ₂ : G₂ →* G₃) (n : ℕ)
    (x : groupCohomology (Rep.trivial k G₃ k) n) :
    groupCohomology.map φ₁ (𝟙 (Rep.trivial k G₁ k)) n
        (groupCohomology.map φ₂ (𝟙 (Rep.trivial k G₂ k)) n x) =
      groupCohomology.map (φ₂.comp φ₁) (𝟙 (Rep.trivial k G₁ k)) n x := by
  have h := congrArg (fun a : CohomologyRing k G₁ ↦ a n)
    (congrArg (fun f ↦ f (DirectSum.of _ n x)) (cohomologyRingMap_comp (k := k) φ₂ φ₁).symm)
  simpa only [AlgHom.comp_apply, cohomologyRingMap_of, DirectSum.of_eq_same] using h

private theorem map_congr_id_trivial {k G₁ G₂ : Type u} [CommRing k]
    [Group G₁] [Group G₂] {φ ψ : G₁ →* G₂} (h : φ = ψ) (n : ℕ)
    (x : groupCohomology (Rep.trivial k G₂ k) n) :
    groupCohomology.map φ (𝟙 (Rep.trivial k G₁ k)) n x =
      groupCohomology.map ψ (𝟙 (Rep.trivial k G₁ k)) n x := by
  subst h; rfl

private theorem map_resTrivialSelf_eq {k G₁ G₂ : Type u} [CommRing k] [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (n : ℕ) (x : groupCohomology (Rep.trivial k G₂ k) n) :
    groupCohomology.map φ (resTrivialSelf k φ) n x =
      groupCohomology.map φ (𝟙 (Rep.trivial k G₁ k)) n x := by
  have h : resTrivialSelf k φ =
      (𝟙 (Rep.trivial k G₁ k) : Rep.res φ (Rep.trivial k G₂ k) ⟶ Rep.trivial k G₁ k) :=
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
  rw [h]

private theorem map_resTrivialHom_eq {k G₁ G₂ : Type u} [CommRing k] [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (n : ℕ) (x : groupCohomology (Rep.trivial k G₂ k) n) :
    groupCohomology.map φ (resTrivialHom (k := k) φ k) n x =
      groupCohomology.map φ (𝟙 (Rep.trivial k G₁ k)) n x := by
  have h : resTrivialHom (k := k) φ k =
      (𝟙 (Rep.trivial k G₁ k) : Rep.res φ (Rep.trivial k G₂ k) ⟶ Rep.trivial k G₁ k) :=
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
  rw [h]

private theorem mapIso_hom_eq {k G₁ G₂ : Type u} [CommRing k] [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (n : ℕ) (x : groupCohomology (Rep.trivial k G₁ k) n) :
    (groupCohomology.mapIso (A := Rep.trivial k G₂ k) (B := Rep.trivial k G₁ k)
      e (LinearEquiv.refl k k) (fun _ ↦ rfl) n).hom x =
      groupCohomology.map e.symm.toMonoidHom (𝟙 (Rep.trivial k G₂ k)) n x :=
  ConcreteCategory.congr_hom (groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) n) x

private theorem mapIso_inv_eq {k G₁ G₂ : Type u} [CommRing k] [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (n : ℕ) (x : groupCohomology (Rep.trivial k G₂ k) n) :
    (groupCohomology.mapIso (A := Rep.trivial k G₂ k) (B := Rep.trivial k G₁ k)
      e (LinearEquiv.refl k k) (fun _ ↦ rfl) n).inv x =
      groupCohomology.map e.toMonoidHom (𝟙 (Rep.trivial k G₁ k)) n x :=
  ConcreteCategory.congr_hom (groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) n) x

private theorem cohomologyRingMap_apply' {k G₁ G₂ : Type u} [CommRing k] [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (a : CohomologyRing k G₂) (j : ℕ) :
    (cohomologyRingMap (k := k) φ a) j =
      groupCohomology.map φ (𝟙 (Rep.trivial k G₁ k)) j (a j) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_of a]
  rw [map_sum]
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → CohomologyRing k G₁),
      (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => simp [Finset.sum_insert hx, ih]
  rw [hsum]
  by_cases hj : j ∈ a.support
  · rw [Finset.sum_eq_single j]
    · rw [cohomologyRingMap_of, DirectSum.of_eq_same]
    · intro i _ hne; rw [cohomologyRingMap_of]; exact DirectSum.of_eq_of_ne _ _ _ hne.symm
    · intro hm; exact absurd hj hm
  · rw [Finset.sum_eq_zero, (DFinsupp.notMem_support_iff).mp hj, map_zero]
    intro i hi; rw [cohomologyRingMap_of]
    exact DirectSum.of_eq_of_ne _ _ _ fun h ↦ hj (h ▸ hi)

@[instance_reducible]
private def fintypeZPowersOfOrderOf {G : Type*} [Group G] (ζ : G) {n : ℕ} (hn : 0 < n)
    (hζ : orderOf ζ = n) : Fintype (Subgroup.zpowers ζ) := by
  classical
  exact Fintype.ofSurjective
    (fun i : Fin n ↦
      (⟨ζ ^ i.val, Subgroup.mem_zpowers_iff.mpr ⟨i.val, by simp⟩⟩ : Subgroup.zpowers ζ))
    fun ⟨_, hx⟩ ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hnn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
      have hlt : (k % (n : ℤ)).toNat < n := by
        have h1 : k % (n : ℤ) < n := Int.emod_lt_of_pos k (by omega)
        omega
      refine ⟨⟨(k % (n : ℤ)).toNat, hlt⟩, Subtype.ext ?_⟩
      change ζ ^ (k % (n : ℤ)).toNat = ζ ^ k
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn, ← hζ, zpow_mod_orderOf]

/-! ### 1. Algebraically Closed Torus `T_N(F̄)` (Both `𝔽̄_q` and Characteristic `0`) -/

section AlgClosedTorus

/-- The `r ^ k`-torsion subgroup `μ_{r^k}(F)` inside `Fˣ` (`\label{def:sct-twc-algclosed}`). -/
@[expose] def unitTorsionSubgroup (r k : ℕ) (F : Type*) [Field F] : Subgroup Fˣ where
  carrier := {x | x ^ (r ^ k) = 1}
  mul_mem' {a b} ha hb := by
    change (a * b) ^ (r ^ k) = 1
    rw [mul_pow, show a ^ (r ^ k) = 1 from ha, show b ^ (r ^ k) = 1 from hb, one_mul]
  one_mem' := one_pow _
  inv_mem' {a} ha := by
    change a⁻¹ ^ (r ^ k) = 1
    rw [inv_pow, show a ^ (r ^ k) = 1 from ha, inv_one]

/-- Over an algebraically closed field `F̄` with `(r : F̄) ≠ 0`, `μ_{r^k}(F̄)` is a finite cyclic
group of exact cardinality `r ^ k` (`\label{prop:sct-twc-algclosed-split}`). -/
theorem unitTorsionSubgroup_finite_cyclic_card {r : ℕ} [Fact r.Prime] (Fbar : Type*) [Field Fbar]
    [IsAlgClosed Fbar] (hrF : (r : Fbar) ≠ 0) (k : ℕ) :
    ∃ (_ : Fintype (unitTorsionSubgroup r k Fbar)) (_ : IsCyclic (unitTorsionSubgroup r k Fbar)),
      Nat.card (unitTorsionSubgroup r k Fbar) = r ^ k := by
  have hr : r.Prime := Fact.out
  have hpos : 0 < r ^ k := pow_pos hr.pos k
  have hneF : ((r ^ k : ℕ) : Fbar) ≠ 0 := by push_cast; exact pow_ne_zero k hrF
  let p : Polynomial Fbar := Polynomial.X ^ (r ^ k) - Polynomial.C 1
  have hsep : p.Separable := Polynomial.separable_X_pow_sub_C 1 hneF one_ne_zero
  have hp_ne : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hpos 1
  have hcard_roots : p.roots.card = r ^ k := by
    rw [(IsAlgClosed.splits p).natDegree_eq_card_roots.symm]
    dsimp only [p]
    exact Polynomial.natDegree_X_pow_sub_C (n := r ^ k) (a := (1 : Fbar))
  have hnodup : p.roots.Nodup := Polynomial.nodup_roots hsep
  let S : Finset Fbar := ⟨p.roots, hnodup⟩
  have hScard : S.card = r ^ k := hcard_roots
  have hbij : Nonempty (unitTorsionSubgroup r k Fbar ≃ S) := by
    refine ⟨{ toFun := fun ⟨x, hx⟩ ↦ ⟨(x : Fbar), by
                change (x : Fbar) ∈ p.roots
                rw [Polynomial.mem_roots hp_ne]
                simp only [p, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
                  Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
                exact congrArg Units.val (show x ^ (r ^ k) = 1 from hx)⟩
              invFun := fun ⟨a, ha⟩ ↦
                have ha_pow : a ^ (r ^ k) = 1 := by
                  have h1 := (Polynomial.mem_roots hp_ne).mp ha
                  simpa only [p, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
                    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] using h1
                have ha_ne : a ≠ 0 := fun h0 ↦ by
                  rw [h0, zero_pow hpos.ne'] at ha_pow; exact zero_ne_one ha_pow
                ⟨Units.mk0 a ha_ne, Units.ext (by simpa using ha_pow)⟩
              left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Units.ext rfl)
              right_inv := fun ⟨_, _⟩ ↦ rfl }⟩
  obtain ⟨e⟩ := hbij
  let : Fintype (unitTorsionSubgroup r k Fbar) := Fintype.ofEquiv S e.symm
  have hcyc : IsCyclic (unitTorsionSubgroup r k Fbar) :=
    isCyclic_of_injective_ringHom
      ((Units.coeHom Fbar).comp (unitTorsionSubgroup r k Fbar).subtype)
      (Units.val_injective.comp Subtype.val_injective)
  refine ⟨inferInstance, hcyc, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hScard]

/-- **Divisibility & Baer Splitting of `F̄ˣ`**: for any algebraically closed field `F̄` and prime
`r`, `unitLPrimary r F̄` is a direct factor of `F̄ˣ` with uniquely `r`-divisible complement `Q`:
`F̄ˣ ≃* unitLPrimary r F̄ × Q` and `q ↦ q ^ r` is bijective on `Q`
(`\label{prop:sct-twc-algclosed-split}`). -/
theorem algClosed_units_split_lPrimary {r : ℕ} [Fact r.Prime] (Fbar : Type) [Field Fbar]
    [IsAlgClosed Fbar] :
    ∃ (Q : Type) (_ : CommGroup Q) (e : Fbarˣ ≃* (unitLPrimary r Fbar × Q)),
      (∀ x : unitLPrimary r Fbar, e x.1 = (x, 1)) ∧
      Function.Bijective (fun q : Q ↦ q ^ r) := by
  have hr : r.Prime := Fact.out
  have hdiv : ∀ (x : unitLPrimary r Fbar) (n : ℕ), n ≠ 0 →
      ∃ y : unitLPrimary r Fbar, y ^ n = x := by
    intro ⟨x, t, ht⟩ n hn
    set a := n.factorization r
    set b := n / r ^ a
    have hpow_dvd : r ^ a ∣ n := Nat.ordProj_dvd n r
    have hnab : n = r ^ a * b := (Nat.mul_div_cancel' hpow_dvd).symm
    have hcop_rb : Nat.Coprime r b := by
      rw [hr.coprime_iff_not_dvd]
      intro hrb
      have h1 : r ^ (a + 1) ∣ n := by
        obtain ⟨b', hb'⟩ := hrb
        exact ⟨b', by rw [hnab, hb', pow_succ]; ring⟩
      have hle := (hr.pow_dvd_iff_le_factorization hn).mp h1
      omega
    have hcop_pow : Nat.Coprime b (r ^ t) := hcop_rb.symm.pow_right t
    have hbez := Nat.gcd_eq_gcd_ab b (r ^ t)
    rw [hcop_pow.gcd_eq_one] at hbez
    let x₁ : Fbarˣ := x ^ (Nat.gcdA b (r ^ t))
    have hx₁_pow : x₁ ^ b = x := by
      calc x₁ ^ b = x ^ (Nat.gcdA b (r ^ t) * (b : ℤ)) := by
            rw [← zpow_natCast, ← zpow_mul]
        _ = x ^ (1 - ((r ^ t : ℕ) : ℤ) * Nat.gcdB b (r ^ t)) := by
            congr 1
            have hbez' : (1 : ℤ) = (b : ℤ) * Nat.gcdA b (r ^ t) +
                ((r ^ t : ℕ) : ℤ) * Nat.gcdB b (r ^ t) := by exact_mod_cast hbez
            linarith
        _ = x ^ (1 : ℤ) * (x ^ (r ^ t)) ^ (-Nat.gcdB b (r ^ t)) := by
            rw [sub_eq_add_neg, zpow_add, ← mul_neg, zpow_mul, zpow_natCast]
        _ = x := by rw [ht, one_zpow, mul_one, zpow_one]
    have hx₁_mem : x₁ ^ (r ^ t) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht, one_zpow]
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x₁ : Fbar) (pow_pos hr.pos a)
    have hz_ne : z ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (pow_pos hr.pos a).ne'] at hz; exact x₁.ne_zero hz.symm
    let u : Fbarˣ := Units.mk0 z hz_ne
    have hu_pow : u ^ (r ^ a) = x₁ := Units.ext (by simpa [u] using hz)
    refine ⟨⟨u, a + t, by rw [pow_add, pow_mul, hu_pow, hx₁_mem]⟩, Subtype.ext ?_⟩
    change u ^ n = x
    rw [hnab, pow_mul, hu_pow, hx₁_pow]
  have hbaer : Module.Baer ℤ (Additive (unitLPrimary r Fbar)) := by
    intro I g
    obtain ⟨m, hm⟩ := IsPrincipalIdealRing.principal I
    by_cases hm0 : m = 0
    · refine ⟨0, fun x hx ↦ ?_⟩
      have hx0 : x = 0 := by
        rw [hm, hm0, Ideal.submodule_span_eq, Ideal.span_singleton_zero] at hx
        exact Ideal.mem_bot.mp hx
      subst hx0
      change 0 = g 0
      exact (map_zero g).symm
    · obtain ⟨y, hy⟩ := hdiv (Additive.toMul (g ⟨m, hm ▸ Ideal.subset_span (Set.mem_singleton m)⟩))
        m.natAbs (Int.natAbs_ne_zero.mpr hm0)
      let y' : Additive (unitLPrimary r Fbar) :=
        if 0 ≤ m then Additive.ofMul y else -Additive.ofMul y
      refine ⟨LinearMap.toSpanSingleton ℤ _ y', fun x hx ↦ ?_⟩
      rw [hm, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      have hm_eq : m • y' = g ⟨m, hm ▸ Ideal.subset_span (Set.mem_singleton m)⟩ := by
        dsimp only [y']
        split_ifs with hpos
        · have h1 : m = (m.natAbs : ℤ) := (Int.natAbs_of_nonneg hpos).symm
          conv_lhs => rw [h1]
          rw [natCast_zsmul]; exact congrArg Additive.ofMul hy
        · have h1 : m = -(m.natAbs : ℤ) := by omega
          conv_lhs => rw [h1]
          rw [neg_smul, smul_neg, neg_neg, natCast_zsmul]
          exact congrArg Additive.ofMul hy
      calc (LinearMap.toSpanSingleton ℤ _ y') (m * c) = (c * m) • y' := by
            simp [mul_comm]
        _ = c • (m • y') := mul_smul c m y'
        _ = c • g ⟨m, _⟩ := by rw [hm_eq]
        _ = g (c • ⟨m, _⟩) := (map_smul g c _).symm
        _ = g ⟨m * c, _⟩ := by congr 1; exact Subtype.ext (mul_comm c m)
  obtain ⟨retAdd, hretAdd⟩ := Module.Baer.extension_property_addMonoidHom hbaer
    (MonoidHom.toAdditive (unitLPrimary r Fbar).subtype)
    Subtype.val_injective (AddMonoidHom.id _)
  let ret : Fbarˣ →* unitLPrimary r Fbar := MonoidHom.toAdditive.symm retAdd
  have hret_id : ∀ x : unitLPrimary r Fbar, ret x.1 = x := fun x ↦
    congrFun (congrArg DFunLike.coe hretAdd) x
  let Q : Subgroup Fbarˣ := ret.ker
  refine ⟨Q, inferInstance, {
    toFun := fun u ↦ (ret u, ⟨u * (ret u).1⁻¹, by
      change ret (u * (ret u).1⁻¹) = 1
      rw [map_mul, map_inv, hret_id, mul_inv_cancel]⟩)
    invFun := fun ⟨a, q⟩ ↦ a.1 * q.1
    left_inv := fun u ↦ by dsimp; rw [mul_comm u, ← mul_assoc, mul_inv_cancel, one_mul]
    right_inv := fun ⟨a, q⟩ ↦ Prod.ext (by
      dsimp; rw [map_mul, hret_id, show ret q.1 = 1 from q.2, mul_one])
      (Subtype.ext (by
        dsimp; rw [map_mul, hret_id, show ret q.1 = 1 from q.2, mul_one, mul_inv_cancel_comm]))
    map_mul' := fun u v ↦ Prod.ext (map_mul ret u v) (Subtype.ext (by
      dsimp; rw [map_mul]; simp only [Subgroup.coe_mul, mul_inv_rev]; ac_rfl)) },
    fun x ↦ Prod.ext (hret_id x) (Subtype.ext (by dsimp; rw [hret_id, mul_inv_cancel])), ?_⟩
  constructor
  · intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hpow
    apply Subtype.ext
    have hdiv_mem : q₁ * q₂⁻¹ ∈ unitLPrimary r Fbar := ⟨1, by
      rw [pow_one, mul_pow, inv_pow]
      have h1 : q₁ ^ r = q₂ ^ r := congrArg Subtype.val hpow
      rw [h1, mul_inv_cancel]⟩
    have hret1 : ret (q₁ * q₂⁻¹) = 1 := by
      rw [map_mul, map_inv, hq₁, hq₂, inv_one, mul_one]
    have h1 : (⟨q₁ * q₂⁻¹, hdiv_mem⟩ : unitLPrimary r Fbar) = 1 :=
      (hret_id ⟨q₁ * q₂⁻¹, hdiv_mem⟩).symm.trans hret1
    exact mul_inv_eq_one.mp (congrArg Subtype.val h1)
  · intro ⟨q, hq⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (q : Fbar) hr.pos
    have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hr.ne_zero] at hz; exact q.ne_zero hz.symm
    let u : Fbarˣ := Units.mk0 z hz_ne
    have hu_pow : u ^ r = q := Units.ext (by simpa [u] using hz)
    have hret_pow : (ret u) ^ r = 1 := by rw [← map_pow, hu_pow, hq]
    let u' : Fbarˣ := u * (ret u).1⁻¹
    have hu'_ker : u' ∈ Q := by
      change ret (u * (ret u).1⁻¹) = 1
      rw [map_mul, map_inv, hret_id, mul_inv_cancel]
    refine ⟨⟨u', hu'_ker⟩, Subtype.ext ?_⟩
    change (u * (ret u).1⁻¹) ^ r = q
    rw [mul_pow, inv_pow, hu_pow, show (ret u).1 ^ r = 1 from congrArg Subtype.val hret_pow,
      inv_one, mul_one]

private def torusSplitFiltration (r m : ℕ) (Fbar : Type) [Field Fbar] (Q : Type) [CommGroup Q]
    (N k : ℕ) : Subgroup ((Fin N → unitLPrimary r Fbar) × (Fin N → Q)) where
  carrier := {p | ∀ i : Fin N, (p.1 i).1 ^ (r ^ (m + k)) = 1}
  mul_mem' {a b} ha hb i := by simp only [Prod.fst_mul, Pi.mul_apply, Subgroup.coe_mul, mul_pow,
    ha i, hb i, one_mul]
  one_mem' _ := one_pow _
  inv_mem' {a} ha i := by simp only [Prod.fst_inv, Pi.inv_apply, Subgroup.coe_inv, inv_pow,
    ha i, inv_one]

private theorem torusSplitFiltration_mono (r m : ℕ) (Fbar : Type) [Field Fbar] (Q : Type)
    [CommGroup Q] (N : ℕ) : Monotone (torusSplitFiltration r m Fbar Q N) := by
  intro k₁ k₂ hk p hp i
  have h1 : m + k₂ = (m + k₁) + (k₂ - k₁) := by omega
  rw [h1, pow_add, pow_mul, hp i, one_pow]

private theorem torusSplitFiltration_iSup_eq_top (r m : ℕ) (Fbar : Type) [Field Fbar] (Q : Type)
    [CommGroup Q] (N : ℕ) : ⨆ k : ℕ, torusSplitFiltration r m Fbar Q N k = ⊤ := by
  rw [eq_top_iff]; intro ⟨u, v⟩ _
  choose t ht using fun i : Fin N ↦ (u i).2
  let k : ℕ := (Finset.univ : Finset (Fin N)).sup t
  refine Subgroup.mem_iSup_of_mem k fun i ↦ ?_
  have hle : t i ≤ m + k := le_trans (Finset.le_sup (Finset.mem_univ i)) (Nat.le_add_left k m)
  have h1 : m + k = t i + (m + k - t i) := by omega
  rw [h1, pow_add, pow_mul, ht i, one_pow]

private def torusSplitStepEquiv (r m : ℕ) (Fbar : Type) [Field Fbar] (Q : Type) [CommGroup Q]
    (N k : ℕ) :
    torusSplitFiltration r m Fbar Q N k ≃*
      ((Fin N → unitTorsionSubgroup r (m + k) Fbar) × (Fin N → Q)) where
  toFun p := (fun i ↦ ⟨(p.1.1 i).1, p.2 i⟩, p.1.2)
  invFun q := ⟨(fun i ↦ ⟨(q.1 i).1, ⟨m + k, (q.1 i).2⟩⟩, q.2), fun i ↦ (q.1 i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def unitTorsionIncl (r : ℕ) {a b : ℕ} (hab : a ≤ b) (F : Type) [Field F] :
    unitTorsionSubgroup r a F →* unitTorsionSubgroup r b F where
  toFun x := ⟨x.1, by
    change x.1 ^ (r ^ b) = 1
    have h1 : b = a + (b - a) := by omega
    rw [h1, pow_add, pow_mul, x.2, one_pow]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem torusProd_H2_res_zpowers_bijective {n : ℕ} {C H : Type}
    [CommGroup C] [Finite C] [IsCyclic C] [Group H]
    (hH : ∀ d : ℕ, Subsingleton (groupCohomology (Rep.trivial (ZMod n) H (ZMod n)) (d + 1)))
    (ζ : C) (hζ : orderOf ζ = n) :
    Function.Bijective
      (groupCohomology.map
        (MonoidHom.prod (MonoidHom.pi fun _ : Fin 1 ↦ (Subgroup.zpowers ζ).subtype) 1 :
          Subgroup.zpowers ζ →* ((Fin 1 → C) × H))
        (resTrivialSelf (ZMod n) _) 2) := by
  let : Fintype C := Fintype.ofFinite C
  let Z := Subgroup.zpowers ζ
  let ι : Z →* ((Fin 1 → C) × H) :=
    MonoidHom.prod (MonoidHom.pi fun _ : Fin 1 ↦ Z.subtype) 1
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  obtain ⟨u, hu⟩ := canonicalGenTwo_eq_unit_smul_cyclicGenTwo ζ hζ g hg
  have hdvd : n ∣ Nat.card C := by
    rw [Nat.card_eq_fintype_card, ← hζ]; exact orderOf_dvd_card
  have hcard : (Nat.card C : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  let eqK := torusProdKunnethEquiv (ZMod n) g hg hcard hH 1 2
  let e₂ : DegTuple 1 2 := ⟨fun _ ↦ 2, by simp⟩
  have he₂_uniq : ∀ e : DegTuple 1 2, e = e₂ := fun e ↦
    Subtype.ext (funext fun i ↦ by fin_cases i; simpa [e₂] using e.2)
  have hbasis : eqK (Pi.single e₂ 1) =
      groupCohomology.map (torusProdCoord C H 0)
        (𝟙 (Rep.trivial (ZMod n) ((Fin 1 → C) × H) (ZMod n))) 2 (cyclicGenTwo (ZMod n) g hg) := by
    have h1 := evenOf_torusProdKunnethEquiv_even (ZMod n) g hg hcard hH 1 1 (fun _ ↦ 1) rfl
    have h2 : (⟨fun _ : Fin 1 ↦ 2 * 1, by simp⟩ : DegTuple 1 2) = e₂ := Subtype.ext rfl
    simp only [h2, Fin.prod_univ_one, pow_one] at h1
    exact of_eq_iff (congrArg Subtype.val h1)
  have hcomp_ι : (torusProdCoord C H 0).comp ι = Z.subtype := MonoidHom.ext fun _ ↦ rfl
  have hres_pr : ∀ β : groupCohomology (Rep.trivial (ZMod n) C (ZMod n)) 2,
      groupCohomology.map ι (resTrivialSelf (ZMod n) ι) 2
        (groupCohomology.map (torusProdCoord C H 0)
          (𝟙 (Rep.trivial (ZMod n) ((Fin 1 → C) × H) (ZMod n))) 2 β) =
      cyclicResZPowersEquiv ζ hζ β := fun β ↦ by
    change _ = groupCohomology.map Z.subtype (resTrivialSelf (ZMod n) Z.subtype) 2 β
    rw [map_resTrivialSelf_eq, map_resTrivialSelf_eq, map_comp_id_trivial,
      map_congr_id_trivial hcomp_ι]
  have hspan : ∀ α : groupCohomology (Rep.trivial (ZMod n) ((Fin 1 → C) × H) (ZMod n)) 2,
      ∃ c : ZMod n, α = c • groupCohomology.map (torusProdCoord C H 0)
        (𝟙 (Rep.trivial (ZMod n) ((Fin 1 → C) × H) (ZMod n))) 2
        (canonicalGenTwo ζ hζ) := fun α ↦ by
    have hf : eqK.symm α = (eqK.symm α e₂) • Pi.single e₂ 1 := by
      funext e; rw [he₂_uniq e]; simp
    refine ⟨eqK.symm α e₂ * ((u⁻¹ : (ZMod n)ˣ) : ZMod n), ?_⟩
    conv_lhs => rw [← eqK.apply_symm_apply α, hf, map_smul, hbasis]
    rw [hu, map_smul, smul_smul, mul_assoc, Units.inv_mul, mul_one]
  constructor
  · intro α₁ α₂ h12
    obtain ⟨c₁, rfl⟩ := hspan α₁; obtain ⟨c₂, rfl⟩ := hspan α₂
    change groupCohomology.map ι (resTrivialSelf (ZMod n) ι) 2 _ =
      groupCohomology.map ι (resTrivialSelf (ZMod n) ι) 2 _ at h12
    rw [map_smul, map_smul, hres_pr] at h12
    rw [← map_smul, ← map_smul] at h12
    have h1 := (cyclicResZPowersEquiv ζ hζ).injective h12
    have hc : c₁ = c₂ := by
      let eC := cyclicCohomologyEvenEquiv (ZMod n) g hg hcard 1
      have h2 := congrArg eC h1
      rw [hu, map_smul, map_smul, map_smul, map_smul] at h2
      change c₁ • (u : ZMod n) • eC (cyclicGenEven (ZMod n) g hg 1) =
        c₂ • (u : ZMod n) • eC (cyclicGenEven (ZMod n) g hg 1) at h2
      simp only [eC, cyclicCohomologyEvenEquiv_gen, smul_eq_mul, mul_one] at h2
      have h3 := congrArg (· * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)) h2
      simpa only [mul_assoc, Units.mul_inv, mul_one] using h3
    rw [hc]
  · intro β
    refine ⟨groupCohomology.map (torusProdCoord C H 0)
      (𝟙 (Rep.trivial (ZMod n) ((Fin 1 → C) × H) (ZMod n))) 2
      ((cyclicResZPowersEquiv ζ hζ).symm β), ?_⟩
    change groupCohomology.map ι (resTrivialSelf (ZMod n) ι) 2 _ = β
    rw [hres_pr, LinearEquiv.apply_symm_apply]

/-- **Vanishing of Odd Cohomology of `T_N(F̄)`**: for any prime `r`, `m ≥ 1`, and algebraically
closed field `F̄` with `(r : F̄) ≠ 0` (covering both `𝔽̄_q` and char `0`), the odd mod-`r^m`
cohomology of `T_N(F̄) = (F̄ˣ)^N` vanishes (`\label{thm:sct-twc-algclosed-odd}`). -/
theorem subsingleton_torusAlgClosed_odd {r m : ℕ} [Fact r.Prime] (hm : 1 ≤ m)
    {Fbar : Type} [Field Fbar] [IsAlgClosed Fbar] (hrF : (r : Fbar) ≠ 0)
    (N d : ℕ) (hd : Odd d) :
    Subsingleton (groupCohomology
      (Rep.trivial (ZMod (r ^ m)) (Fin N → Fbarˣ) (ZMod (r ^ m))) d) := by
  have hr : r.Prime := Fact.out
  have : NeZero (r ^ m) := ⟨pow_ne_zero m hr.ne_zero⟩
  obtain ⟨Q, _, eSplit, _, hQ_bij⟩ := algClosed_units_split_lPrimary (r := r) Fbar
  have hQN_bij : Function.Bijective (fun v : Fin N → Q ↦ v ^ r) := by
    refine ⟨fun v₁ v₂ h ↦ funext fun i ↦ hQ_bij.1 (congrFun h i), fun v ↦ ?_⟩
    choose w hw using fun i ↦ hQ_bij.2 (v i)
    exact ⟨w, funext hw⟩
  have hQN_acyc : ∀ n : ℕ,
      Subsingleton (groupCohomology
        (Rep.trivial (ZMod (r ^ m)) (Fin N → Q) (ZMod (r ^ m))) (n + 1)) :=
    subsingleton_groupCohomology_zmod_pow_of_bijective_pow r m hm hQN_bij
  let eN : (Fin N → Fbarˣ) ≃* ((Fin N → unitLPrimary r Fbar) × (Fin N → Q)) :=
    { toFun := fun u ↦ (fun i ↦ (eSplit (u i)).1, fun i ↦ (eSplit (u i)).2)
      invFun := fun p i ↦ eSplit.symm (p.1 i, p.2 i)
      left_inv := fun u ↦ funext fun i ↦ by simp
      right_inv := fun ⟨u, v⟩ ↦ Prod.ext (funext fun i ↦ by simp) (funext fun i ↦ by simp)
      map_mul' := fun _ _ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp) }
  let isoN := groupCohomology.mapIso
    (A := Rep.trivial (ZMod (r ^ m))
      ((Fin N → unitLPrimary r Fbar) × (Fin N → Q)) (ZMod (r ^ m)))
    (B := Rep.trivial (ZMod (r ^ m)) (Fin N → Fbarˣ) (ZMod (r ^ m)))
    eN (LinearEquiv.refl _ _) (fun _ ↦ rfl) d
  suffices hsub : Subsingleton (groupCohomology (Rep.trivial (ZMod (r ^ m))
      ((Fin N → unitLPrimary r Fbar) × (Fin N → Q)) (ZMod (r ^ m))) d) from
    isoN.toLinearEquiv.injective.subsingleton
  let S := torusSplitFiltration r m Fbar Q N
  have hdir : Directed (· ≤ ·) S := (torusSplitFiltration_mono r m Fbar Q N).directed_le
  have htop : ⨆ k, S k = ⊤ := torusSplitFiltration_iSup_eq_top r m Fbar Q N
  let eqLim := directedUnionCohomologyEquiv (k := ZMod (r ^ m)) hdir htop (ZMod (r ^ m)) d
  refine ⟨fun α β ↦ eqLim.injective (Subtype.ext (funext fun k ↦ ?_))⟩
  suffices hzero : ∀ γ : groupCohomology (Rep.trivial (ZMod (r ^ m))
      ((Fin N → unitLPrimary r Fbar) × (Fin N → Q)) (ZMod (r ^ m))) d,
      groupCohomology.map (S k).subtype (resTrivialHom (S k).subtype _) d γ = 0 by
    rw [directedUnionCohomologyEquiv_apply, directedUnionCohomologyEquiv_apply, hzero α, hzero β]
  intro γ
  obtain ⟨hfin₁, hcyc₁, hcard₁⟩ := unitTorsionSubgroup_finite_cyclic_card (r := r) Fbar hrF (m + k)
  obtain ⟨hfin₂, hcyc₂, hcard₂⟩ :=
    unitTorsionSubgroup_finite_cyclic_card (r := r) Fbar hrF (m + (k + m))
  let := hfin₁; let := hcyc₁; let := hfin₂; let := hcyc₂
  obtain ⟨g₂, hg₂⟩ := IsCyclic.exists_generator (α := unitTorsionSubgroup r (m + (k + m)) Fbar)
  have hcard₂0 : (Nat.card (unitTorsionSubgroup r (m + (k + m)) Fbar) : ZMod (r ^ m)) = 0 := by
    rw [hcard₂, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow r (by omega)
  let φC := unitTorsionIncl r (by omega : m + k ≤ m + (k + m)) Fbar
  have hkill : ∀ x : groupCohomology (Rep.trivial (ZMod (r ^ m))
      (unitTorsionSubgroup r (m + (k + m)) Fbar) (ZMod (r ^ m))) 1,
      groupCohomology.map φC
        (𝟙 (Rep.trivial (ZMod (r ^ m)) (unitTorsionSubgroup r (m + k) Fbar) (ZMod (r ^ m)))) 1 x =
      0 := fun x ↦ by
    rw [← map_resTrivialSelf_eq]
    exact map_groupCohomology_one_eq_zero_of_dvd_index (n := r ^ m) φC
      (fun x y h ↦ by have hv : (φC x).1 = (φC y).1 := congrArg Subtype.val h; exact Subtype.ext hv)
      (by rw [hcard₁]; exact pow_dvd_pow r (by omega))
      (by rw [hcard₁, hcard₂, ← pow_add]; exact dvd_of_eq (by congr 1; omega)) x
  let e₁ := torusSplitStepEquiv r m Fbar Q N k
  let e₂ := torusSplitStepEquiv r m Fbar Q N (k + m)
  have hsq : (S k).subtype = (S (k + m)).subtype.comp
      (e₂.symm.toMonoidHom.comp
        ((MonoidHom.prodMap (piMapMonoidHom fun _ ↦ φC) (MonoidHom.id (Fin N → Q))).comp
          e₁.toMonoidHom)) := MonoidHom.ext fun _ ↦ rfl
  rw [map_resTrivialHom_eq, map_congr_id_trivial hsq, ← map_comp_id_trivial,
    ← map_comp_id_trivial, ← map_comp_id_trivial,
    map_torusProd_odd_eq_zero g₂ hg₂ hcard₂0 hQN_acyc φC (MonoidHom.id _) hkill N d hd, map_zero]

/-- **Canonical Restriction Equivalence on `H^2(F̄ˣ; ZMod (r^m))`**: restriction from `F̄ˣ` to
`Subgroup.zpowers ζ` is an isomorphism for any algebraically closed field `F̄` with `(r : F̄) ≠ 0`
and primitive `r^m`-th root `ζ : F̄ˣ` (`\label{thm:sct-twc-algclosed-gen}`). -/
@[expose] def algClosedResZPowersEquiv {r m : ℕ} [Fact r.Prime] (hm : 1 ≤ m)
    {Fbar : Type} [Field Fbar] [IsAlgClosed Fbar] (hrF : (r : Fbar) ≠ 0)
    (ζ : Fbarˣ) (hζ : orderOf ζ = r ^ m) :
    groupCohomology (Rep.trivial (ZMod (r ^ m)) Fbarˣ (ZMod (r ^ m))) 2 ≃ₗ[ZMod (r ^ m)]
      groupCohomology (Rep.trivial (ZMod (r ^ m)) (Subgroup.zpowers ζ) (ZMod (r ^ m))) 2 :=
  LinearEquiv.ofBijective
    (groupCohomology.map (Subgroup.zpowers ζ).subtype
      (resTrivialSelf (ZMod (r ^ m)) (Subgroup.zpowers ζ).subtype) 2).hom <| by
  have hr : r.Prime := Fact.out
  have : NeZero (r ^ m) := ⟨pow_ne_zero m hr.ne_zero⟩
  let Z := Subgroup.zpowers ζ
  obtain ⟨Q, _, eSplit, heSplit_id, hQ_bij⟩ := algClosed_units_split_lPrimary (r := r) Fbar
  have hQ1_bij : Function.Bijective (fun v : Fin 1 → Q ↦ v ^ r) :=
    ⟨fun v₁ v₂ h ↦ funext fun i ↦ hQ_bij.1 (congrFun h i), fun v ↦
      ⟨fun i ↦ (hQ_bij.2 (v i)).choose, funext fun i ↦ (hQ_bij.2 (v i)).choose_spec⟩⟩
  have hQ1_acyc := subsingleton_groupCohomology_zmod_pow_of_bijective_pow r m hm hQ1_bij
  let e1 : Fbarˣ ≃* ((Fin 1 → unitLPrimary r Fbar) × (Fin 1 → Q)) :=
    { toFun := fun u ↦ (fun _ ↦ (eSplit u).1, fun _ ↦ (eSplit u).2)
      invFun := fun p ↦ eSplit.symm (p.1 0, p.2 0)
      left_inv := fun u ↦ by simp
      right_inv := fun ⟨u, v⟩ ↦ Prod.ext (funext fun i ↦ by fin_cases i; simp)
        (funext fun i ↦ by fin_cases i; simp)
      map_mul' := fun _ _ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp) }
  let S := torusSplitFiltration r m Fbar Q 1
  have hdir : Directed (· ≤ ·) S := (torusSplitFiltration_mono r m Fbar Q 1).directed_le
  have htop : ⨆ k, S k = ⊤ := torusSplitFiltration_iSup_eq_top r m Fbar Q 1
  let eqLim := directedUnionCohomologyEquiv (k := ZMod (r ^ m)) hdir htop (ZMod (r ^ m)) 2
  have hζ_mem : ∀ k : ℕ, ζ ∈ unitTorsionSubgroup r (m + k) Fbar := fun k ↦ by
    change ζ ^ (r ^ (m + k)) = 1
    rw [pow_add, pow_mul, ← hζ, pow_orderOf_eq_one, one_pow]
  let ιS : ∀ k : ℕ, Z →* S k := fun k ↦
    { toFun := fun z ↦ ⟨e1 z.1, fun _ ↦ by
        obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp z.2
        have hz_lp : z.1 ∈ unitLPrimary r Fbar := ⟨m, by
          rw [← ht, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hζ,
            pow_orderOf_eq_one, one_zpow]⟩
        have heq := heSplit_id ⟨z.1, hz_lp⟩
        change ((eSplit z.1).1 : Fbarˣ) ^ (r ^ (m + k)) = 1
        rw [heq]; change z.1 ^ (r ^ (m + k)) = 1
        rw [← ht, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
          show ζ ^ (r ^ (m + k)) = 1 from hζ_mem k, one_zpow]⟩
      map_one' := Subtype.ext (map_one e1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e1 _ _) }
  have hιS_bij : ∀ k : ℕ, Function.Bijective
      (groupCohomology.map (ιS k) (resTrivialSelf (ZMod (r ^ m)) (ιS k)) 2) := fun k ↦ by
    obtain ⟨hfin, hcyc, _⟩ := unitTorsionSubgroup_finite_cyclic_card (r := r) Fbar hrF (m + k)
    let := hfin; let := hcyc
    let ζk : unitTorsionSubgroup r (m + k) Fbar := ⟨ζ, hζ_mem k⟩
    have hζk : orderOf ζk = r ^ m := by rw [← Subgroup.orderOf_coe, hζ]
    let eZk : Z ≃* Subgroup.zpowers ζk :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, by
          obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
          change (ζ ^ t) ^ (r ^ (m + k)) = 1
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
            show ζ ^ (r ^ (m + k)) = 1 from hζ_mem k, one_zpow]⟩, by
          obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
          exact Subgroup.mem_zpowers_iff.mpr ⟨t, Subtype.ext (by simp [ζk])⟩⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x.1, by
          obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hx
          exact Subgroup.mem_zpowers_iff.mpr ⟨t, by simpa [ζk] using congrArg Subtype.val ht⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let ek := torusSplitStepEquiv r m Fbar Q 1 k
    have hcomm : (ek.toMonoidHom.comp (ιS k)) =
        (MonoidHom.prod (MonoidHom.pi fun _ : Fin 1 ↦ (Subgroup.zpowers ζk).subtype) 1).comp
          eZk.toMonoidHom := MonoidHom.ext fun ⟨x, hx⟩ ↦ by
      obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hlp : ζ ^ t ∈ unitLPrimary r Fbar := ⟨m, by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hζ,
          pow_orderOf_eq_one, one_zpow]⟩
      have heq := heSplit_id ⟨ζ ^ t, hlp⟩
      apply Prod.ext
      · funext _; apply Subtype.ext; exact congrArg (fun p ↦ (p.1 : Fbarˣ)) heq
      · funext _; exact congrArg Prod.snd heq
    have hbij1 := torusProd_H2_res_zpowers_bijective hQ1_acyc ζk hζk
    let hiso_k := groupCohomology.mapIso
      (A := Rep.trivial (ZMod (r ^ m))
        ((Fin 1 → unitTorsionSubgroup r (m + k) Fbar) × (Fin 1 → Q)) (ZMod (r ^ m)))
      (B := Rep.trivial (ZMod (r ^ m)) (S k) (ZMod (r ^ m)))
      ek (LinearEquiv.refl _ _) (fun _ ↦ rfl) 2
    let hiso_Z := groupCohomology.mapIso
      (A := Rep.trivial (ZMod (r ^ m)) (Subgroup.zpowers ζk) (ZMod (r ^ m)))
      (B := Rep.trivial (ZMod (r ^ m)) Z (ZMod (r ^ m)))
      eZk (LinearEquiv.refl _ _) (fun _ ↦ rfl) 2
    have hfac : ∀ x, groupCohomology.map (ιS k) (resTrivialSelf (ZMod (r ^ m)) (ιS k)) 2 x =
        hiso_Z.inv (groupCohomology.map
          (MonoidHom.prod (MonoidHom.pi fun _ : Fin 1 ↦ (Subgroup.zpowers ζk).subtype) 1)
          (resTrivialSelf (ZMod (r ^ m)) _) 2 (hiso_k.hom x)) := fun x ↦ by
      have h1 : groupCohomology.map (ιS k) (resTrivialSelf (ZMod (r ^ m)) (ιS k)) 2
            (hiso_k.inv (hiso_k.hom x)) =
          hiso_Z.inv (groupCohomology.map
            (MonoidHom.prod (MonoidHom.pi fun _ : Fin 1 ↦ (Subgroup.zpowers ζk).subtype) 1)
            (resTrivialSelf (ZMod (r ^ m)) _) 2 (hiso_k.hom x)) := by
        rw [map_resTrivialSelf_eq, map_resTrivialSelf_eq, mapIso_inv_eq, mapIso_inv_eq,
          map_comp_id_trivial, map_comp_id_trivial, map_congr_id_trivial hcomm]
      rwa [CategoryTheory.Iso.hom_inv_id_apply] at h1
    have hfun : (groupCohomology.map (ιS k) (resTrivialSelf (ZMod (r ^ m)) (ιS k)) 2 : _ → _) =
        hiso_Z.inv ∘
          (groupCohomology.map
            (MonoidHom.prod (MonoidHom.pi fun _ : Fin 1 ↦ (Subgroup.zpowers ζk).subtype) 1)
            (resTrivialSelf (ZMod (r ^ m)) _) 2 : _ → _) ∘ hiso_k.hom := funext hfac
    rw [hfun]
    exact (hiso_Z.symm.toLinearEquiv.bijective.comp hbij1).comp hiso_k.toLinearEquiv.bijective
  let iso1 := groupCohomology.mapIso
    (A := Rep.trivial (ZMod (r ^ m)) ((Fin 1 → unitLPrimary r Fbar) × (Fin 1 → Q)) (ZMod (r ^ m)))
    (B := Rep.trivial (ZMod (r ^ m)) Fbarˣ (ZMod (r ^ m)))
    e1 (LinearEquiv.refl _ _) (fun _ ↦ rfl) 2
  have hfac_Z : ∀ (k : ℕ)
      (α : groupCohomology (Rep.trivial (ZMod (r ^ m)) Fbarˣ (ZMod (r ^ m))) 2),
      groupCohomology.map Z.subtype (resTrivialSelf (ZMod (r ^ m)) Z.subtype) 2 α =
        groupCohomology.map (ιS k) (resTrivialSelf (ZMod (r ^ m)) (ιS k)) 2
          (groupCohomology.map (S k).subtype (resTrivialHom (S k).subtype _) 2 (iso1.hom α)) :=
      fun k α ↦ by
    have hsq : Z.subtype = e1.symm.toMonoidHom.comp ((S k).subtype.comp (ιS k)) :=
      MonoidHom.ext fun z ↦ by simp [ιS]
    rw [map_resTrivialSelf_eq, map_resTrivialSelf_eq, map_resTrivialHom_eq, mapIso_hom_eq,
      map_comp_id_trivial, map_comp_id_trivial, map_congr_id_trivial hsq]
  constructor
  · intro α β hαβ
    apply iso1.toLinearEquiv.injective
    apply eqLim.injective
    apply Subtype.ext; funext k
    rw [directedUnionCohomologyEquiv_apply, directedUnionCohomologyEquiv_apply]
    apply (hιS_bij k).1
    change groupCohomology.map (ιS k) (resTrivialSelf (ZMod (r ^ m)) (ιS k)) 2
        (groupCohomology.map (S k).subtype (resTrivialHom (S k).subtype _) 2 (iso1.hom α)) =
      groupCohomology.map (ιS k) (resTrivialSelf (ZMod (r ^ m)) (ιS k)) 2
        (groupCohomology.map (S k).subtype (resTrivialHom (S k).subtype _) 2 (iso1.hom β))
    rw [← hfac_Z k α, ← hfac_Z k β]
    exact hαβ
  · intro β
    choose fk hfk using fun k ↦ (hιS_bij k).2 β
    have hcompat : ∀ {i j : ℕ} (hij : S i ≤ S j),
        groupCohomology.map (Subgroup.inclusion hij)
          (resTrivialHom (Subgroup.inclusion hij) (ZMod (r ^ m))) 2 (fk j) = fk i :=
        fun {i j} hij ↦ by
      apply (hιS_bij i).1
      have hsq : (Subgroup.inclusion hij).comp (ιS i) = ιS j := MonoidHom.ext fun _ ↦ rfl
      rw [map_resTrivialSelf_eq, map_resTrivialHom_eq, map_comp_id_trivial,
        map_congr_id_trivial hsq, ← map_resTrivialSelf_eq, hfk j, hfk i]
    refine ⟨iso1.inv (eqLim.symm ⟨fk, @hcompat⟩), ?_⟩
    change groupCohomology.map Z.subtype (resTrivialSelf (ZMod (r ^ m)) Z.subtype) 2 _ = β
    rw [hfac_Z 0, CategoryTheory.Iso.inv_hom_id_apply]
    have hlim0 : groupCohomology.map (S 0).subtype (resTrivialHom (S 0).subtype _) 2
        (eqLim.symm ⟨fk, @hcompat⟩) = fk 0 := by
      have h := congrFun (congrArg Subtype.val (eqLim.apply_symm_apply ⟨fk, @hcompat⟩)) 0
      rwa [directedUnionCohomologyEquiv_apply] at h
    rw [hlim0, hfk 0]

/-- **Canonical Degree-`2` Generator `t_ζ ∈ H^2(F̄ˣ; ZMod (r^m))`** for an algebraically closed
field `F̄` with `(r : F̄) ≠ 0` and primitive `r^m`-th root `ζ : F̄ˣ`
(`\label{thm:sct-twc-algclosed-gen}`). -/
def algClosedGenTwo {r m : ℕ} [Fact r.Prime] (hm : 1 ≤ m)
    {Fbar : Type} [Field Fbar] [IsAlgClosed Fbar] (hrF : (r : Fbar) ≠ 0)
    (ζ : Fbarˣ) (hζ : orderOf ζ = r ^ m) :
    groupCohomology (Rep.trivial (ZMod (r ^ m)) Fbarˣ (ZMod (r ^ m))) 2 :=
  let _ := fintypeZPowersOfOrderOf ζ (pow_pos (Fact.out : r.Prime).pos m) hζ
  (algClosedResZPowersEquiv hm hrF ζ hζ).symm
    (cyclicGenTwo (ZMod (r ^ m)) (⟨ζ, Subgroup.mem_zpowers ζ⟩ : Subgroup.zpowers ζ)
      (fun ⟨_, hx⟩ ↦ by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simp)⟩))

@[simp] theorem res_zpowers_algClosedGenTwo {r m : ℕ} [Fact r.Prime] (hm : 1 ≤ m)
    {Fbar : Type} [Field Fbar] [IsAlgClosed Fbar] (hrF : (r : Fbar) ≠ 0)
    (ζ : Fbarˣ) (hζ : orderOf ζ = r ^ m) [inst : Fintype (Subgroup.zpowers ζ)] :
    groupCohomology.map (Subgroup.zpowers ζ).subtype
        (resTrivialSelf (ZMod (r ^ m)) (Subgroup.zpowers ζ).subtype) 2
        (algClosedGenTwo hm hrF ζ hζ) =
      cyclicGenTwo (ZMod (r ^ m)) (⟨ζ, Subgroup.mem_zpowers ζ⟩ : Subgroup.zpowers ζ)
        (fun ⟨_, hx⟩ ↦ by
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
          exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simp)⟩) := by
  have hinst : inst = fintypeZPowersOfOrderOf ζ (pow_pos (Fact.out : r.Prime).pos m) hζ :=
    Subsingleton.elim _ _
  subst hinst
  exact (algClosedResZPowersEquiv hm hrF ζ hζ).apply_symm_apply _

/-- Pullback of `algClosedGenTwo` to any finite cyclic group `C` along `φ : C →* F̄ˣ` carrying
`ζ_C ↦ ζ` recovers `canonicalGenTwo ζ_C` (`\label{thm:sct-twc-algclosed-gen}`). -/
theorem map_algClosedGenTwo_to_cyclic {r m : ℕ} [Fact r.Prime] (hm : 1 ≤ m)
    {Fbar : Type} [Field Fbar] [IsAlgClosed Fbar] (hrF : (r : Fbar) ≠ 0)
    (ζ : Fbarˣ) (hζ : orderOf ζ = r ^ m)
    {C : Type} [CommGroup C] [Fintype C] [IsCyclic C] (ζC : C) (hζC : orderOf ζC = r ^ m)
    (φ : C →* Fbarˣ) (hφ : φ ζC = ζ) :
    groupCohomology.map φ (resTrivialSelf (ZMod (r ^ m)) φ) 2 (algClosedGenTwo hm hrF ζ hζ) =
      canonicalGenTwo ζC hζC := by
  have : NeZero (r ^ m) := ⟨pow_ne_zero m (Fact.out : r.Prime).ne_zero⟩
  let := fintypeZPowersOfOrderOf ζ (pow_pos (Fact.out : r.Prime).pos m) hζ
  let ZC := Subgroup.zpowers ζC
  let Z := Subgroup.zpowers ζ
  let ζC' : ZC := ⟨ζC, Subgroup.mem_zpowers ζC⟩
  let ζ' : Z := ⟨ζ, Subgroup.mem_zpowers ζ⟩
  have hζC' : ∀ x : ZC, x ∈ Subgroup.zpowers ζC' := fun ⟨_, hx⟩ ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simp [ζC'])⟩
  have hζ' : ∀ x : Z, x ∈ Subgroup.zpowers ζ' := fun ⟨_, hx⟩ ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simp [ζ'])⟩
  let φZ : ZC →* Z :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨φ x, by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, by rw [map_zpow, hφ]⟩⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul φ _ _) }
  apply (cyclicResZPowersEquiv ζC hζC).injective
  change groupCohomology.map ZC.subtype (resTrivialSelf _ ZC.subtype) 2
      (groupCohomology.map φ (resTrivialSelf _ φ) 2 (algClosedGenTwo hm hrF ζ hζ)) =
    groupCohomology.map ZC.subtype (resTrivialSelf _ ZC.subtype) 2 (canonicalGenTwo ζC hζC)
  rw [res_zpowers_canonicalGenTwo]
  have hsq : φ.comp ZC.subtype = Z.subtype.comp φZ := MonoidHom.ext fun _ ↦ rfl
  have hZ : groupCohomology.map Z.subtype (𝟙 (Rep.trivial (ZMod (r ^ m)) Z (ZMod (r ^ m)))) 2
        (algClosedGenTwo hm hrF ζ hζ) = cyclicGenTwo (ZMod (r ^ m)) ζ' hζ' := by
    rw [← map_resTrivialSelf_eq]; exact res_zpowers_algClosedGenTwo hm hrF ζ hζ
  rw [map_resTrivialSelf_eq, map_resTrivialSelf_eq, map_comp_id_trivial,
    map_congr_id_trivial hsq, ← map_comp_id_trivial, hZ, ← map_resTrivialSelf_eq]
  rw [map_cyclicGenTwo_eq_smul ζC' hζC' ζ' hζ' φZ 1 1
    (Subtype.ext (by simpa [φZ, ζC', ζ'] using hφ))
    (by simp [← Subgroup.orderOf_coe, hζC, hζ, ζC', ζ']), Nat.cast_one, one_smul]

/-- **Galois / Automorphism Equivariance of `algClosedGenTwo`**: if `σ : F̄ˣ →* F̄ˣ` sends
`ζ ↦ ζ ^ c`, then `σ^*(t_ζ) = c • t_ζ` (`\label{thm:sct-twc-algclosed-gen}`). -/
theorem map_algClosedGenTwo_pow {r m : ℕ} [Fact r.Prime] (hm : 1 ≤ m)
    {Fbar : Type} [Field Fbar] [IsAlgClosed Fbar] (hrF : (r : Fbar) ≠ 0)
    (ζ : Fbarˣ) (hζ : orderOf ζ = r ^ m) (σ : Fbarˣ →* Fbarˣ) (c : ℕ) (hσ : σ ζ = ζ ^ c) :
    groupCohomology.map σ (resTrivialSelf (ZMod (r ^ m)) σ) 2 (algClosedGenTwo hm hrF ζ hζ) =
      (c : ZMod (r ^ m)) • algClosedGenTwo hm hrF ζ hζ := by
  let := fintypeZPowersOfOrderOf ζ (pow_pos (Fact.out : r.Prime).pos m) hζ
  let Z := Subgroup.zpowers ζ
  let ζ' : Z := ⟨ζ, Subgroup.mem_zpowers ζ⟩
  have hζ' : ∀ x : Z, x ∈ Subgroup.zpowers ζ' := fun ⟨_, hx⟩ ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simp [ζ'])⟩
  let σZ : Z →* Z :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨σ x, by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        exact Subgroup.mem_zpowers_iff.mpr ⟨(c : ℤ) * k, by
          rw [map_zpow, hσ, ← zpow_natCast, ← zpow_mul]⟩⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul σ _ _) }
  apply (algClosedResZPowersEquiv hm hrF ζ hζ).injective
  change groupCohomology.map Z.subtype (resTrivialSelf _ Z.subtype) 2
      (groupCohomology.map σ (resTrivialSelf _ σ) 2 (algClosedGenTwo hm hrF ζ hζ)) =
    groupCohomology.map Z.subtype (resTrivialSelf _ Z.subtype) 2
      ((c : ZMod (r ^ m)) • algClosedGenTwo hm hrF ζ hζ)
  rw [map_smul, res_zpowers_algClosedGenTwo]
  have hsq : σ.comp Z.subtype = Z.subtype.comp σZ := MonoidHom.ext fun _ ↦ rfl
  have hZ : groupCohomology.map Z.subtype (𝟙 (Rep.trivial (ZMod (r ^ m)) Z (ZMod (r ^ m)))) 2
        (algClosedGenTwo hm hrF ζ hζ) = cyclicGenTwo (ZMod (r ^ m)) ζ' hζ' := by
    rw [← map_resTrivialSelf_eq]; exact res_zpowers_algClosedGenTwo hm hrF ζ hζ
  rw [map_resTrivialSelf_eq, map_resTrivialSelf_eq, map_comp_id_trivial,
    map_congr_id_trivial hsq, ← map_comp_id_trivial, hZ, ← map_resTrivialSelf_eq]
  exact map_cyclicGenTwo_eq_smul ζ' hζ' ζ' hζ' σZ c c
    (Subtype.ext (by simpa [σZ, ζ'] using hσ)) rfl

/-- **Modulus Coherence of `algClosedGenTwo`**: for `m₁ ≤ m₂`, coefficient reduction
`ZMod (r^m₂) →+* ZMod (r^m₁)` carries `algClosedGenTwo ζ₂` to `algClosedGenTwo (ζ₂ ^ r^(m₂-m₁))`
(`\label{thm:sct-twc-algclosed-gen}`). -/
theorem cohomologyCoeffMap_algClosedGenTwo {r m₁ m₂ : ℕ} [Fact r.Prime] (hm₁ : 1 ≤ m₁)
    (hm₁₂ : m₁ ≤ m₂) {Fbar : Type} [Field Fbar] [IsAlgClosed Fbar] (hrF : (r : Fbar) ≠ 0)
    (ζ₂ : Fbarˣ) (hζ₂ : orderOf ζ₂ = r ^ m₂) (ζ₁ : Fbarˣ) (hζ₁ : orderOf ζ₁ = r ^ m₁)
    (hpow : ζ₁ = ζ₂ ^ (r ^ (m₂ - m₁))) :
    cohomologyCoeffMap (ZMod.castHom (pow_dvd_pow r hm₁₂) (ZMod (r ^ m₁))) Fbarˣ 2
        (algClosedGenTwo (le_trans hm₁ hm₁₂) hrF ζ₂ hζ₂) =
      algClosedGenTwo hm₁ hrF ζ₁ hζ₁ := by
  let := fintypeZPowersOfOrderOf ζ₁ (pow_pos (Fact.out : r.Prime).pos m₁) hζ₁
  let := fintypeZPowersOfOrderOf ζ₂ (pow_pos (Fact.out : r.Prime).pos m₂) hζ₂
  let Z₁ := Subgroup.zpowers ζ₁
  let Z₂ := Subgroup.zpowers ζ₂
  let ζ₁' : Z₁ := ⟨ζ₁, Subgroup.mem_zpowers ζ₁⟩
  let ζ₂' : Z₂ := ⟨ζ₂, Subgroup.mem_zpowers ζ₂⟩
  have hζ₁' : ∀ x : Z₁, x ∈ Subgroup.zpowers ζ₁' := fun ⟨_, hx⟩ ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simp [ζ₁'])⟩
  have hζ₂' : ∀ x : Z₂, x ∈ Subgroup.zpowers ζ₂' := fun ⟨_, hx⟩ ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simp [ζ₂'])⟩
  have hle : Z₁ ≤ Z₂ := fun _ hx ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.mem_zpowers_iff.mpr ⟨(r ^ (m₂ - m₁) : ℕ) * k, by
      rw [hpow, ← zpow_natCast, ← zpow_mul]⟩
  apply (algClosedResZPowersEquiv hm₁ hrF ζ₁ hζ₁).injective
  change groupCohomology.map Z₁.subtype (resTrivialSelf _ Z₁.subtype) 2
      (cohomologyCoeffMap (ZMod.castHom (pow_dvd_pow r hm₁₂) (ZMod (r ^ m₁))) Fbarˣ 2
        (algClosedGenTwo (le_trans hm₁ hm₁₂) hrF ζ₂ hζ₂)) =
    groupCohomology.map Z₁.subtype (resTrivialSelf _ Z₁.subtype) 2 (algClosedGenTwo hm₁ hrF ζ₁ hζ₁)
  rw [res_zpowers_algClosedGenTwo, map_resTrivialSelf_eq,
    ← cohomologyCoeffMap_map _ Fbarˣ Z₁.subtype 2]
  have hsq : Z₁.subtype = Z₂.subtype.comp (Subgroup.inclusion hle) := MonoidHom.ext fun _ ↦ rfl
  have hZ₂ : groupCohomology.map Z₂.subtype (𝟙 (Rep.trivial (ZMod (r ^ m₂)) Z₂ (ZMod (r ^ m₂)))) 2
        (algClosedGenTwo (le_trans hm₁ hm₁₂) hrF ζ₂ hζ₂) =
      cyclicGenTwo (ZMod (r ^ m₂)) ζ₂' hζ₂' := by
    rw [← map_resTrivialSelf_eq]
    exact res_zpowers_algClosedGenTwo (le_trans hm₁ hm₁₂) hrF ζ₂ hζ₂
  rw [map_congr_id_trivial hsq, ← map_comp_id_trivial, hZ₂, cohomologyCoeffMap_map,
    cohomologyCoeffMap_cyclicGenTwo, ← map_resTrivialSelf_eq]
  rw [map_cyclicGenTwo_eq_smul ζ₁' hζ₁' ζ₂' hζ₂' (Subgroup.inclusion hle)
    (r ^ (m₂ - m₁)) 1 (Subtype.ext (by simpa [ζ₁', ζ₂'] using hpow))
    (by simp [← Subgroup.orderOf_coe, hζ₁, hζ₂, ζ₁', ζ₂', ← pow_add, Nat.sub_add_cancel hm₁₂]),
    Nat.cast_one, one_smul]

/-- **Full Even Polynomial Cohomology of `T_N(F̄)`**: for any prime `r`, `m ≥ 1`, and algebraically
closed field `F̄` with `(r : F̄) ≠ 0`, `torusEvenPolyHom (algClosedGenTwo ζ)` is a `ZMod (r^m)`-
algebra isomorphism `(ZMod (r^m))[t_1, …, t_N] ≃ₐ H^{2*}(T_N(F̄); ZMod (r^m))`
(`\label{thm:sct-twc-algclosed-poly}`). -/
@[expose] def torusAlgClosedPolyEquiv {r m : ℕ} [Fact r.Prime] (hm : 1 ≤ m)
    {Fbar : Type} [Field Fbar] [IsAlgClosed Fbar] (hrF : (r : Fbar) ≠ 0)
    (ζ : Fbarˣ) (hζ : orderOf ζ = r ^ m) (N : ℕ) :
    MvPolynomial (Fin N) (ZMod (r ^ m)) ≃ₐ[ZMod (r ^ m)]
      evenCohomologySubalgebra (ZMod (r ^ m)) (Fin N → Fbarˣ) :=
  AlgEquiv.ofBijective (torusEvenPolyHom (algClosedGenTwo hm hrF ζ hζ) N) <| by
  have hr : r.Prime := Fact.out
  have : NeZero (r ^ m) := ⟨pow_ne_zero m hr.ne_zero⟩
  refine ⟨?_, ?_⟩
  · let := fintypeZPowersOfOrderOf ζ (pow_pos hr.pos m) hζ
    let Z := Subgroup.zpowers ζ
    let ζ' : Z := ⟨ζ, Subgroup.mem_zpowers ζ⟩
    have hζ' : orderOf ζ' = r ^ m := by rw [← Subgroup.orderOf_coe, hζ]
    have hfac : (evenCohomologyRingMap (ZMod (r ^ m)) (Fin N → Fbarˣ)
          (piMapMonoidHom fun _ : Fin N ↦ Z.subtype)).comp
          (torusEvenPolyHom (algClosedGenTwo hm hrF ζ hζ) N) =
        torusEvenPolyHom (canonicalGenTwo ζ' hζ') N := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, torusEvenPolyHom_X, evenCohomologyRingMap_evenOf]
      congr 1
      have hsq : (Pi.evalMonoidHom (fun _ ↦ Fbarˣ) i).comp
          (piMapMonoidHom fun _ : Fin N ↦ Z.subtype) =
          Z.subtype.comp (Pi.evalMonoidHom (fun _ ↦ Z) i) := MonoidHom.ext fun _ ↦ rfl
      have hZ : groupCohomology.map Z.subtype (𝟙 (Rep.trivial (ZMod (r ^ m)) Z (ZMod (r ^ m)))) 2
            (algClosedGenTwo hm hrF ζ hζ) = canonicalGenTwo ζ' hζ' := by
        rw [← map_resTrivialSelf_eq]
        exact map_algClosedGenTwo_to_cyclic hm hrF ζ hζ ζ' hζ' Z.subtype rfl
      change groupCohomology.map (piMapMonoidHom fun _ : Fin N ↦ Z.subtype)
          (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → Z) (ZMod (r ^ m)))) 2
          (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ Fbarˣ) i)
            (𝟙 (Rep.trivial (ZMod (r ^ m)) (Fin N → Fbarˣ) (ZMod (r ^ m)))) 2
            (algClosedGenTwo hm hrF ζ hζ)) = _
      rw [map_comp_id_trivial, map_congr_id_trivial hsq, ← map_comp_id_trivial, hZ]
    intro P Q hPQ
    exact torusEvenPolyHom_canonical_injective ζ' hζ' N (by
      rw [← hfac, AlgHom.comp_apply, AlgHom.comp_apply, hPQ])
  · obtain ⟨Q, _, eSplit, heSplit_id, hQ_bij⟩ := algClosed_units_split_lPrimary (r := r) Fbar
    have hQ1_bij : Function.Bijective (fun v : Fin 1 → Q ↦ v ^ r) :=
      ⟨fun v₁ v₂ h ↦ funext fun i ↦ hQ_bij.1 (congrFun h i), fun v ↦
        ⟨fun i ↦ (hQ_bij.2 (v i)).choose, funext fun i ↦ (hQ_bij.2 (v i)).choose_spec⟩⟩
    have hQN_bij : Function.Bijective (fun v : Fin N → Q ↦ v ^ r) :=
      ⟨fun v₁ v₂ h ↦ funext fun i ↦ hQ_bij.1 (congrFun h i), fun v ↦
        ⟨fun i ↦ (hQ_bij.2 (v i)).choose, funext fun i ↦ (hQ_bij.2 (v i)).choose_spec⟩⟩
    have hQ1_acyc := subsingleton_groupCohomology_zmod_pow_of_bijective_pow r m hm hQ1_bij
    have hQN_acyc := subsingleton_groupCohomology_zmod_pow_of_bijective_pow r m hm hQN_bij
    let eN : (Fin N → Fbarˣ) ≃* ((Fin N → unitLPrimary r Fbar) × (Fin N → Q)) :=
      { toFun := fun u ↦ (fun i ↦ (eSplit (u i)).1, fun i ↦ (eSplit (u i)).2)
        invFun := fun p i ↦ eSplit.symm (p.1 i, p.2 i)
        left_inv := fun u ↦ funext fun i ↦ by simp
        right_inv := fun ⟨u, v⟩ ↦ Prod.ext (funext fun i ↦ by simp) (funext fun i ↦ by simp)
        map_mul' := fun _ _ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp) }
    let S := torusSplitFiltration r m Fbar Q N
    have hdir : Directed (· ≤ ·) S := (torusSplitFiltration_mono r m Fbar Q N).directed_le
    have htop : ⨆ k, S k = ⊤ := torusSplitFiltration_iSup_eq_top r m Fbar Q N
    have hζ_mem : ∀ k : ℕ, ζ ∈ unitTorsionSubgroup r (m + k) Fbar := fun k ↦ by
      change ζ ^ (r ^ (m + k)) = 1
      rw [pow_add, pow_mul, ← hζ, pow_orderOf_eq_one, one_pow]
    have hhomog : ∀ (d : ℕ)
        (ξ : groupCohomology (Rep.trivial (ZMod (r ^ m)) (Fin N → Fbarˣ) (ZMod (r ^ m))) (2 * d)),
        ∃ P : MvPolynomial (Fin N) (ZMod (r ^ m)),
          torusEvenPolyHom (algClosedGenTwo hm hrF ζ hζ) N P =
            evenOf (ZMod (r ^ m)) (Fin N → Fbarˣ) d ξ := fun d ξ ↦ by
      let ψ : ∀ k : ℕ,
          ((Fin N → unitTorsionSubgroup r (m + k) Fbar) × (Fin N → Q)) →* (Fin N → Fbarˣ) :=
        fun k ↦ eN.symm.toMonoidHom.comp
          ((S k).subtype.comp (torusSplitStepEquiv r m Fbar Q N k).symm.toMonoidHom)
      have hψ_poly : ∀ (k : ℕ) [Fintype (unitTorsionSubgroup r (m + k) Fbar)]
          [IsCyclic (unitTorsionSubgroup r (m + k) Fbar)] (P : MvPolynomial (Fin N) (ZMod (r ^ m))),
          evenCohomologyRingMap (ZMod (r ^ m)) (Fin N → Fbarˣ) (ψ k)
            (torusEvenPolyHom (algClosedGenTwo hm hrF ζ hζ) N P) =
          torusProdPolyHom (ZMod (r ^ m)) (H := Fin N → Q)
            (canonicalGenTwo (⟨ζ, hζ_mem k⟩ : unitTorsionSubgroup r (m + k) Fbar)
              (by rw [← Subgroup.orderOf_coe, hζ])) N P := fun k _ _ P ↦ by
        let Ck := unitTorsionSubgroup r (m + k) Fbar
        let ζk : Ck := ⟨ζ, hζ_mem k⟩
        have hζk : orderOf ζk = r ^ m := by rw [← Subgroup.orderOf_coe, hζ]
        let ιk : ((Fin 1 → Ck) × (Fin 1 → Q)) →* Fbarˣ :=
          { toFun := fun p ↦ eSplit.symm (⟨(p.1 0).1, ⟨m + k, (p.1 0).2⟩⟩, p.2 0)
            map_one' := by simp
            map_mul' := fun _ _ ↦ by rw [← map_mul]; congr 1 }
        have hιk_gen : groupCohomology.map ιk
              (𝟙 (Rep.trivial (ZMod (r ^ m)) ((Fin 1 → Ck) × (Fin 1 → Q)) (ZMod (r ^ m)))) 2
              (algClosedGenTwo hm hrF ζ hζ) =
            groupCohomology.map (torusProdCoord Ck (Fin 1 → Q) 0)
              (𝟙 (Rep.trivial (ZMod (r ^ m)) ((Fin 1 → Ck) × (Fin 1 → Q)) (ZMod (r ^ m)))) 2
              (canonicalGenTwo ζk hζk) := by
          apply (torusProd_H2_res_zpowers_bijective hQ1_acyc ζk hζk).1
          let Zk := Subgroup.zpowers ζk
          let jZ : Zk →* ((Fin 1 → Ck) × (Fin 1 → Q)) :=
            MonoidHom.prod (MonoidHom.pi fun _ : Fin 1 ↦ Zk.subtype) 1
          have hL : ιk.comp jZ = Ck.subtype.comp Zk.subtype := MonoidHom.ext fun ⟨x, _⟩ ↦ by
            have h1 := heSplit_id ⟨x.1, ⟨m + k, x.2⟩⟩
            have h2 := congrArg eSplit.symm h1
            simpa [ιk, jZ] using h2.symm
          have hR : (torusProdCoord Ck (Fin 1 → Q) 0).comp jZ = Zk.subtype :=
            MonoidHom.ext fun _ ↦ rfl
          have hCk : groupCohomology.map Ck.subtype
                (𝟙 (Rep.trivial (ZMod (r ^ m)) Ck (ZMod (r ^ m)))) 2
                (algClosedGenTwo hm hrF ζ hζ) = canonicalGenTwo ζk hζk := by
            rw [← map_resTrivialSelf_eq]
            exact map_algClosedGenTwo_to_cyclic hm hrF ζ hζ ζk hζk Ck.subtype rfl
          change groupCohomology.map jZ (resTrivialSelf (ZMod (r ^ m)) jZ) 2 _ =
            groupCohomology.map jZ (resTrivialSelf (ZMod (r ^ m)) jZ) 2 _
          rw [map_resTrivialSelf_eq, map_resTrivialSelf_eq, map_comp_id_trivial,
            map_comp_id_trivial, map_congr_id_trivial hL, map_congr_id_trivial hR,
            ← map_comp_id_trivial, hCk]
        have hstep : ∀ i : Fin N,
            groupCohomology.map ((Pi.evalMonoidHom (fun _ ↦ Fbarˣ) i).comp (ψ k))
              (𝟙 (Rep.trivial (ZMod (r ^ m)) ((Fin N → Ck) × (Fin N → Q)) (ZMod (r ^ m)))) 2
              (algClosedGenTwo hm hrF ζ hζ) =
            groupCohomology.map (torusProdCoord Ck (Fin N → Q) i)
              (𝟙 (Rep.trivial (ZMod (r ^ m)) ((Fin N → Ck) × (Fin N → Q)) (ZMod (r ^ m)))) 2
              (canonicalGenTwo ζk hζk) := fun i ↦ by
          let pair_i : ((Fin N → Ck) × (Fin N → Q)) →* ((Fin 1 → Ck) × (Fin 1 → Q)) :=
            MonoidHom.prod (MonoidHom.pi fun _ ↦ torusProdCoord Ck (Fin N → Q) i)
              (MonoidHom.pi fun _ ↦ (Pi.evalMonoidHom (fun _ ↦ Q) i).comp (MonoidHom.snd _ _))
          have hfac1 : (Pi.evalMonoidHom (fun _ ↦ Fbarˣ) i).comp (ψ k) = ιk.comp pair_i :=
            MonoidHom.ext fun _ ↦ rfl
          have hfac2 : (torusProdCoord Ck (Fin 1 → Q) 0).comp pair_i =
              torusProdCoord Ck (Fin N → Q) i := MonoidHom.ext fun _ ↦ rfl
          rw [map_congr_id_trivial hfac1, ← map_comp_id_trivial, hιk_gen, map_comp_id_trivial,
            map_congr_id_trivial hfac2]
        have heq_hom : (evenCohomologyRingMap (ZMod (r ^ m)) (Fin N → Fbarˣ) (ψ k)).comp
              (torusEvenPolyHom (algClosedGenTwo hm hrF ζ hζ) N) =
            torusProdPolyHom (ZMod (r ^ m)) (H := Fin N → Q) (canonicalGenTwo ζk hζk) N := by
          apply MvPolynomial.algHom_ext; intro i
          simp only [AlgHom.comp_apply, torusEvenPolyHom_X, torusProdPolyHom_X,
            evenCohomologyRingMap_evenOf]
          congr 1
          rw [map_comp_id_trivial]
          exact hstep i
        exact AlgHom.congr_fun heq_hom P
      have hexP : ∀ k : ℕ, ∃ P : MvPolynomial (Fin N) (ZMod (r ^ m)),
          evenCohomologyRingMap (ZMod (r ^ m)) (Fin N → Fbarˣ) (ψ k)
            (torusEvenPolyHom (algClosedGenTwo hm hrF ζ hζ) N P) =
          evenCohomologyRingMap (ZMod (r ^ m)) (Fin N → Fbarˣ) (ψ k)
            (evenOf (ZMod (r ^ m)) (Fin N → Fbarˣ) d ξ) := fun k ↦ by
        obtain ⟨hfin₁, hcyc₁, hcard₁⟩ :=
          unitTorsionSubgroup_finite_cyclic_card (r := r) Fbar hrF (m + k)
        obtain ⟨hfin₂, hcyc₂, hcard₂⟩ :=
          unitTorsionSubgroup_finite_cyclic_card (r := r) Fbar hrF (m + (k + m))
        let := hfin₁; let := hcyc₁; let := hfin₂; let := hcyc₂
        obtain ⟨g₂, hg₂⟩ :=
          IsCyclic.exists_generator (α := unitTorsionSubgroup r (m + (k + m)) Fbar)
        let ζ₁ : unitTorsionSubgroup r (m + k) Fbar := ⟨ζ, hζ_mem k⟩
        let ζ₂ : unitTorsionSubgroup r (m + (k + m)) Fbar := ⟨ζ, hζ_mem (k + m)⟩
        have hζ₁ : orderOf ζ₁ = r ^ m := by rw [← Subgroup.orderOf_coe, hζ]
        have hζ₂ : orderOf ζ₂ = r ^ m := by rw [← Subgroup.orderOf_coe, hζ]
        obtain ⟨u₂, hu₂⟩ := canonicalGenTwo_eq_unit_smul_cyclicGenTwo ζ₂ hζ₂ g₂ hg₂
        have hcard₂0 :
            (Nat.card (unitTorsionSubgroup r (m + (k + m)) Fbar) : ZMod (r ^ m)) = 0 := by
          rw [hcard₂, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow r (by omega)
        let φC := unitTorsionIncl r (by omega : m + k ≤ m + (k + m)) Fbar
        have hkill : ∀ x : groupCohomology (Rep.trivial (ZMod (r ^ m))
            (unitTorsionSubgroup r (m + (k + m)) Fbar) (ZMod (r ^ m))) 1,
            groupCohomology.map φC
              (𝟙 (Rep.trivial (ZMod (r ^ m)) (unitTorsionSubgroup r (m + k) Fbar) (ZMod (r ^ m))))
              1 x = 0 := fun x ↦ by
          rw [← map_resTrivialSelf_eq]
          exact map_groupCohomology_one_eq_zero_of_dvd_index (n := r ^ m) φC
            (fun x y h ↦ by
              have hv : (φC x).1 = (φC y).1 := congrArg Subtype.val h; exact Subtype.ext hv)
            (by rw [hcard₁]; exact pow_dvd_pow r (by omega))
            (by rw [hcard₁, hcard₂, ← pow_add]; exact dvd_of_eq (by congr 1; omega)) x
        have ht : groupCohomology.map φC
              (𝟙 (Rep.trivial (ZMod (r ^ m)) (unitTorsionSubgroup r (m + k) Fbar) (ZMod (r ^ m))))
              2 (canonicalGenTwo ζ₂ hζ₂) =
            canonicalGenTwo ζ₁ hζ₁ := by
          rw [← map_resTrivialSelf_eq]
          exact map_canonicalGenTwo ζ₁ hζ₁ ζ₂ hζ₂ φC rfl
        let ξ₂ := groupCohomology.map (ψ (k + m))
          (𝟙 (Rep.trivial (ZMod (r ^ m))
            ((Fin N → unitTorsionSubgroup r (m + (k + m)) Fbar) × (Fin N → Q)) (ZMod (r ^ m))))
          (2 * d) ξ
        obtain ⟨P, hP⟩ := map_torusProd_even_mem_polyRange g₂ hg₂ hcard₂0 hQN_acyc φC
          (MonoidHom.id _) hkill (canonicalGenTwo ζ₁ hζ₁) (canonicalGenTwo ζ₂ hζ₂) ht u₂ hu₂ N d ξ₂
        refine ⟨P, ?_⟩
        rw [hψ_poly k P, hP, evenCohomologyRingMap_evenOf]
        congr 1
        have hsq : (ψ (k + m)).comp
            (MonoidHom.prodMap (piMapMonoidHom fun _ ↦ φC) (MonoidHom.id _)) = ψ k :=
          MonoidHom.ext fun _ ↦ rfl
        rw [map_comp_id_trivial, map_congr_id_trivial hsq]
      choose Pk hPk using hexP
      refine ⟨Pk 0, ?_⟩
      have hPk_eq : ∀ k : ℕ, Pk k = Pk 0 := fun k ↦ by
        obtain ⟨hfin₀, hcyc₀, hcard₀⟩ :=
          unitTorsionSubgroup_finite_cyclic_card (r := r) Fbar hrF (m + 0)
        let := hfin₀; let := hcyc₀
        obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := unitTorsionSubgroup r (m + 0) Fbar)
        let ζ₀ : unitTorsionSubgroup r (m + 0) Fbar := ⟨ζ, hζ_mem 0⟩
        have hζ₀ : orderOf ζ₀ = r ^ m := by rw [← Subgroup.orderOf_coe, hζ]
        obtain ⟨u₀, hu₀⟩ := canonicalGenTwo_eq_unit_smul_cyclicGenTwo ζ₀ hζ₀ g₀ hg₀
        have hcard₀0 : (Nat.card (unitTorsionSubgroup r (m + 0) Fbar) : ZMod (r ^ m)) = 0 := by
          rw [hcard₀, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow r (by omega)
        let φ0k := MonoidHom.prodMap
          (piMapMonoidHom fun _ : Fin N ↦ unitTorsionIncl r (by omega : m + 0 ≤ m + k) Fbar)
          (MonoidHom.id (Fin N → Q))
        have hsq : (ψ k).comp φ0k = ψ 0 := MonoidHom.ext fun _ ↦ rfl
        have hmap : evenCohomologyRingMap (ZMod (r ^ m)) (Fin N → Fbarˣ) (ψ 0)
              (torusEvenPolyHom (algClosedGenTwo hm hrF ζ hζ) N (Pk k)) =
            evenCohomologyRingMap (ZMod (r ^ m)) (Fin N → Fbarˣ) (ψ 0)
              (evenOf (ZMod (r ^ m)) (Fin N → Fbarˣ) d ξ) := by
          rw [← hsq, evenCohomologyRingMap_comp, AlgHom.comp_apply, AlgHom.comp_apply, hPk k]
        have h0eq : torusProdPolyHom (ZMod (r ^ m)) (H := Fin N → Q)
              ((u₀ : ZMod (r ^ m)) • cyclicGenTwo (ZMod (r ^ m)) g₀ hg₀) N (Pk k) =
            torusProdPolyHom (ZMod (r ^ m)) (H := Fin N → Q)
              ((u₀ : ZMod (r ^ m)) • cyclicGenTwo (ZMod (r ^ m)) g₀ hg₀) N (Pk 0) := by
          rw [← hu₀, ← hψ_poly 0, ← hψ_poly 0, hmap, hPk 0]
        exact torusProdPolyHom_injective g₀ hg₀ hcard₀0 hQN_acyc u₀ N h0eq
      apply Subtype.ext; ext j
      let isoJ := groupCohomology.mapIso
        (A := Rep.trivial (ZMod (r ^ m))
          ((Fin N → unitLPrimary r Fbar) × (Fin N → Q)) (ZMod (r ^ m)))
        (B := Rep.trivial (ZMod (r ^ m)) (Fin N → Fbarˣ) (ZMod (r ^ m)))
        eN (LinearEquiv.refl _ _) (fun _ ↦ rfl) j
      apply isoJ.toLinearEquiv.injective
      let eqLimJ := directedUnionCohomologyEquiv (k := ZMod (r ^ m)) hdir htop (ZMod (r ^ m)) j
      apply eqLimJ.injective; apply Subtype.ext; funext k
      rw [directedUnionCohomologyEquiv_apply, directedUnionCohomologyEquiv_apply]
      let ek := torusSplitStepEquiv r m Fbar Q N k
      let isoK := groupCohomology.mapIso
        (A := Rep.trivial (ZMod (r ^ m))
          ((Fin N → unitTorsionSubgroup r (m + k) Fbar) × (Fin N → Q)) (ZMod (r ^ m)))
        (B := Rep.trivial (ZMod (r ^ m)) (S k) (ZMod (r ^ m)))
        ek (LinearEquiv.refl _ _) (fun _ ↦ rfl) j
      apply isoK.toLinearEquiv.injective
      have hcomp_j : ∀ a : evenCohomologySubalgebra (ZMod (r ^ m)) (Fin N → Fbarˣ),
          isoK.hom (groupCohomology.map (S k).subtype (resTrivialHom (S k).subtype _) j
            (isoJ.hom (a.1 j))) =
          ((evenCohomologyRingMap (ZMod (r ^ m)) (Fin N → Fbarˣ) (ψ k) a :
            CohomologyRing (ZMod (r ^ m)) _) j) := fun a ↦ by
        rw [mapIso_hom_eq, map_resTrivialHom_eq, mapIso_hom_eq, map_comp_id_trivial,
          map_comp_id_trivial]
        exact (cohomologyRingMap_apply' (ψ k) a.1 j).symm
      change isoK.hom (groupCohomology.map (S k).subtype (resTrivialHom (S k).subtype _) j
          (isoJ.hom ((torusEvenPolyHom (algClosedGenTwo hm hrF ζ hζ) N (Pk 0)).1 j))) =
        isoK.hom (groupCohomology.map (S k).subtype (resTrivialHom (S k).subtype _) j
          (isoJ.hom ((evenOf (ZMod (r ^ m)) (Fin N → Fbarˣ) d ξ).1 j)))
      rw [hcomp_j, hcomp_j, ← hPk_eq k, hPk k]
    intro x
    classical
    have hx_sum : x = ∑ j ∈ x.1.support.attach,
        evenOf (ZMod (r ^ m)) (Fin N → Fbarˣ) (j.1 / 2)
          (cast (by
            have hj : Even j.1 := by
              by_contra hne
              exact (DFinsupp.mem_support_toFun _ _).mp j.2
                (x.2 j.1 (Nat.not_even_iff_odd.mp hne))
            obtain ⟨t, ht⟩ := hj
            exact congrArg (fun n ↦ (groupCohomology (Rep.trivial (ZMod (r ^ m))
              (Fin N → Fbarˣ) (ZMod (r ^ m))) n : Type)) (by omega : j.1 = 2 * (j.1 / 2)))
            (x.1 j.1)) := by
      apply Subtype.ext
      change x.1 = (evenCohomologySubalgebra (ZMod (r ^ m)) (Fin N → Fbarˣ)).val _
      rw [map_sum (evenCohomologySubalgebra (ZMod (r ^ m)) (Fin N → Fbarˣ)).val]
      conv_lhs => rw [← DirectSum.sum_support_of x.1, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Subalgebra.coe_val, coe_evenOf]
      have hev : Even j.1 := by
        by_contra hne
        exact (DFinsupp.mem_support_toFun _ _).mp j.2 (x.2 j.1 (Nat.not_even_iff_odd.mp hne))
      have h2j : j.1 = 2 * (j.1 / 2) := by obtain ⟨t, ht⟩ := hev; omega
      exact directSum_of_cast_eq h2j (x.1 j.1)
    have hmem : ∀ j : {j // j ∈ x.1.support},
        ∃ P : MvPolynomial (Fin N) (ZMod (r ^ m)),
          torusEvenPolyHom (algClosedGenTwo hm hrF ζ hζ) N P =
            evenOf (ZMod (r ^ m)) (Fin N → Fbarˣ) (j.1 / 2)
              (cast (by
                have hj' : Even j.1 := by
                  by_contra hne
                  exact (DFinsupp.mem_support_toFun _ _).mp j.2
                    (x.2 j.1 (Nat.not_even_iff_odd.mp hne))
                obtain ⟨t, ht⟩ := hj'
                exact congrArg (fun n ↦ (groupCohomology (Rep.trivial (ZMod (r ^ m))
                  (Fin N → Fbarˣ) (ZMod (r ^ m))) n : Type))
                  (by omega : j.1 = 2 * (j.1 / 2)))
                (x.1 j.1)) := fun j ↦ hhomog (j.1 / 2) _
    choose Pj hPj using hmem
    refine ⟨∑ j ∈ x.1.support.attach, Pj j, ?_⟩
    rw [map_sum]
    conv_rhs => rw [hx_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hPj j

/-- **Full Weyl-Invariant Cohomology of `T_N(F̄)`**: for any prime `r`, `m ≥ 1`, and algebraically
closed field `F̄` with `(r : F̄) ≠ 0`, `torusEsymmPolyHom (algClosedGenTwo ζ) N` is a
`ZMod (r^m)`-algebra isomorphism `(ZMod (r^m))[c_1, …, c_N] ≃ₐ H^{2*}(T_N(F̄); ZMod (r^m))^{S_N}`
(`\label{thm:sct-twc-algclosed-weyl}`). -/
@[expose] def torusAlgClosedWeylEquiv {r m : ℕ} [Fact r.Prime] (hm : 1 ≤ m)
    {Fbar : Type} [Field Fbar] [IsAlgClosed Fbar] (hrF : (r : Fbar) ≠ 0)
    (ζ : Fbarˣ) (hζ : orderOf ζ = r ^ m) (N : ℕ) :
    MvPolynomial (Fin N) (ZMod (r ^ m)) ≃ₐ[ZMod (r ^ m)]
      weylInvariantEvenSubalgebra (ZMod (r ^ m)) Fbarˣ N :=
  AlgEquiv.ofBijective (torusEsymmPolyHom (algClosedGenTwo hm hrF ζ hζ) N) <| by
  let eqP := torusAlgClosedPolyEquiv hm hrF ζ hζ N
  refine ⟨torusEsymmPolyHom_injective eqP.injective, fun ⟨x, hx⟩ ↦ ?_⟩
  have hmem : x ∈ (torusEvenPolyHom (algClosedGenTwo hm hrF ζ hζ) N).range :=
    ⟨eqP.symm x, eqP.apply_symm_apply x⟩
  obtain ⟨P, hP⟩ := (range_torusEsymmPolyHom_eq_inf eqP.injective x).mpr ⟨hmem, hx⟩
  exact ⟨P, Subtype.ext hP⟩

end AlgClosedTorus

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.AlgClosedTorus
