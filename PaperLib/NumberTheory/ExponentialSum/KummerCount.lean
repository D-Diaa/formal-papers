module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.Norm.Basic
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension

/-!
# Finite-Field Kummer Root Counting and Cyclic Character Decomposition

This module provides two general finite-field multiplicative-character tools over an arbitrary
finite field $F$:

1. **Order divisibility and primitive roots**: `ExponentialSum.orderOf_mulChar_dvd_card_sub_one`,
   `ExponentialSum.orderOf_mulChar_pos`, `ExponentialSum.natCast_ne_zero_of_dvd_card_sub_one`,
   and `ExponentialSum.exists_isPrimitiveRoot_of_dvd_card_sub_one`.
2. **Finite-field Kummer root counting (`ExponentialSum.sum_natDegree_factors_X_pow_sub_C`)**:
   for a multiplicative character $\eta : F \to \mathbb{C}$ of order $d$, a finite extension
   $L / F$, $c \in L^\times$, and $k > 0$,
   $$
     \sum_{\substack{\gamma \mid X^d - c \\ \deg \gamma \mid k}} \deg \gamma
       = 1 + \sum_{j = 1}^{d - 1} \eta^j(N_{L / F}(c))^k.
   $$
3. **Cyclic pair decomposition (`ExponentialSum.exists_cyclic_pair_decomposition`)**:
   for any $\psi_1, \psi_2 \in \widehat{F^\times}$ with $\psi_1 \ne 1 \lor \psi_2 \ne 1$,
   produces a character $\eta$ of order $d \ge 2$ and $c_1, c_2 \in \mathbb{N}$ such that
   $\psi_1 = \eta^{c_1}$, $\psi_2 = \eta^{c_2}$, and $\gcd(d, \gcd(c_1, c_2)) = 1$.

## Main declarations

- `ExponentialSum.orderOf_mulChar_dvd_card_sub_one`, `ExponentialSum.orderOf_mulChar_pos`,
  `ExponentialSum.natCast_ne_zero_of_dvd_card_sub_one`,
  `ExponentialSum.exists_isPrimitiveRoot_of_dvd_card_sub_one`
- `ExponentialSum.sum_natDegree_factors_X_pow_sub_C`
- `ExponentialSum.exists_cyclic_pair_decomposition`
-/

@[expose] public section

open Polynomial Finset TauCeti
open scoped BigOperators IntermediateField

namespace ExponentialSum

section FiniteFieldKummerCount

private lemma mulChar_pow_card_sub_one_eq_one {F : Type*} [Field F] [Fintype F]
    (χ : MulChar F ℂ) : χ ^ (Fintype.card F - 1) = 1 := by
  classical
  ext u; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← map_pow]
  have hu : u ^ (Fintype.card F - 1) = 1 := by
    simpa [Fintype.card_units] using pow_card_eq_one (x := u)
  rw [show (u : F) ^ (Fintype.card F - 1) = 1 by
    rw [← Units.val_pow_eq_pow_val, hu, Units.val_one], map_one]

/-- `orderOf χ ∣ Fintype.card F - 1` for every multiplicative character of a finite field `F`. -/
theorem orderOf_mulChar_dvd_card_sub_one {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) :
    orderOf χ ∣ Fintype.card F - 1 :=
  orderOf_dvd_of_pow_eq_one (mulChar_pow_card_sub_one_eq_one χ)

/-- `0 < orderOf χ` for every multiplicative character of a finite field `F`. -/
theorem orderOf_mulChar_pos {F : Type*} [Field F] [Finite F] (χ : MulChar F ℂ) :
    0 < orderOf χ := by
  let _ : Fintype F := Fintype.ofFinite F
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨Fintype.card F - 1, Nat.sub_pos_of_lt Fintype.one_lt_card, mulChar_pow_card_sub_one_eq_one χ⟩)

/-- Any divisor `d` of `Fintype.card F - 1` is nonzero in `F` (since `gcd(|F| - 1, char F) = 1`). -/
theorem natCast_ne_zero_of_dvd_card_sub_one {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hd : d ∣ Fintype.card F - 1) : (d : F) ≠ 0 := by
  intro h0
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, _, hcard⟩ := FiniteField.card F p
  have hpd : p ∣ d := (ringChar.spec F d).mp h0
  have hp1 : p ∣ Fintype.card F - 1 := hpd.trans hd
  have hpf : p ∣ Fintype.card F := hcard ▸ dvd_pow_self p (PNat.ne_zero m)
  have h1 : p ∣ 1 := by
    have hsub := Nat.dvd_sub hpf hp1
    rwa [Nat.sub_sub_self (by have := Fintype.one_lt_card (α := F); omega)] at hsub
  exact hp.not_dvd_one h1

/-- Any positive divisor `d` of `Fintype.card F - 1` admits a primitive `d`-th root of unity
in `F`. -/
theorem exists_isPrimitiveRoot_of_dvd_card_sub_one {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hd_pos : 0 < d) (hd : d ∣ Fintype.card F - 1) :
    ∃ ζ : F, IsPrimitiveRoot ζ d := by
  classical
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg_ord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  set ζu : Fˣ := g ^ ((Fintype.card F - 1) / d)
  have hord : orderOf ζu = d := by
    rw [orderOf_pow, hg_ord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
      Nat.div_div_self hd (Nat.sub_pos_of_lt Fintype.one_lt_card).ne']
  exact ⟨(ζu : F), IsPrimitiveRoot.iff_orderOf.mpr (by rwa [orderOf_units])⟩

private lemma exists_nat_pow_eq_of_generator {G : Type*} [Group G] [Finite G] {g : G}
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (v : G) : ∃ r : ℕ, g ^ r = v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg v)
  exact ⟨(k % (orderOf g : ℤ)).toNat, by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k
      (by exact_mod_cast (orderOf_pos g).ne')), zpow_mod_orderOf]⟩

private lemma mulChar_eq_one_iff_pow_div_eq_one {F : Type*} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (u : Fˣ) :
    χ (u : F) = 1 ↔ u ^ ((Fintype.card F - 1) / orderOf χ) = 1 := by
  classical
  set q := Fintype.card F; set d := orderOf χ
  have hd_dvd := orderOf_mulChar_dvd_card_sub_one χ
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hdiv_pos := Nat.div_pos (Nat.le_of_dvd hq1_pos hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hq1_pos)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg_ord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  obtain ⟨m, rfl⟩ := exists_nat_pow_eq_of_generator hg u
  have hχg_ord : orderOf (χ.toUnitHom g) = d := Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one <| Units.ext <| by
      rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one]
      have h1 := congrArg (fun ψ : MulChar F ℂ ↦ ψ g) (pow_orderOf_eq_one χ)
      rwa [MulChar.pow_apply_coe, MulChar.one_apply_coe] at h1)
    (orderOf_dvd_of_pow_eq_one <| MulChar.ext fun v ↦ by
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
      obtain ⟨r, rfl⟩ := exists_nat_pow_eq_of_generator hg v
      have h1 := congrArg Units.val (pow_orderOf_eq_one (χ.toUnitHom g))
      rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one] at h1
      rw [Units.val_pow_eq_pow_val, map_pow, ← pow_mul, mul_comm, pow_mul, h1, one_pow])
  have hL : χ ((g ^ m : Fˣ) : F) = 1 ↔ d ∣ m := by
    rw [show (χ ((g ^ m : Fˣ) : F) = 1) ↔ (χ.toUnitHom g) ^ m = 1 by
      rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, Units.val_pow_eq_pow_val,
        map_pow, MulChar.coe_toUnitHom], ← orderOf_dvd_iff_pow_eq_one, hχg_ord]
  have hmul : d * ((q - 1) / d) = q - 1 := Nat.mul_div_cancel' hd_dvd
  have hR : (g ^ m) ^ ((q - 1) / d) = 1 ↔ d ∣ m := by
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hg_ord]
    exact ⟨fun h ↦ (Nat.mul_dvd_mul_iff_right hdiv_pos).mp (by rwa [hmul]),
      fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht, mul_assoc, mul_comm t, ← mul_assoc, hmul]⟩⟩
  exact hL.trans hR.symm

private lemma card_pow_eq_of_isCyclic {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    [DecidableEq G] {d : ℕ} (hdvd : d ∣ Fintype.card G) (u : G) :
    (univ.filter fun z : G ↦ z ^ d = u).card = if u ^ (Fintype.card G / d) = 1 then d else 0 := by
  classical set N := Fintype.card G; have hN : Nat.card G = N := Nat.card_eq_fintype_card
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
  have hker_card : (univ.filter fun z : G ↦ z ^ d = 1).card = d := by
    have hc := IsCyclic.card_powMonoidHom_ker (G := G) d
    rw [hN, Nat.gcd_eq_right hdvd, Nat.card_eq_fintype_card] at hc
    exact (Fintype.card_subtype _).symm.trans hc
  have heq_sub : (powMonoidHom d : G →* G).range = (powMonoidHom (N / d) : G →* G).ker := by
    refine Subgroup.eq_of_le_of_card_ge (fun x ⟨z, hz⟩ ↦ by
      change x ^ (N / d) = 1; rw [← hz]; change (z ^ d) ^ (N / d) = 1
      rw [← pow_mul, hmul]; exact pow_card_eq_one) ?_
    have hr := IsCyclic.card_powMonoidHom_range (G := G) d
    have hk := IsCyclic.card_powMonoidHom_ker (G := G) (N / d)
    rw [hN, Nat.gcd_eq_right hdvd] at hr
    rw [hN, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd)] at hk; rw [hr, hk]
  split_ifs with hu
  · obtain ⟨z₀, hz₀⟩ := (heq_sub ▸ hu : u ∈ (powMonoidHom d : G →* G).range)
    change z₀ ^ d = u at hz₀
    rw [show (univ.filter fun z : G ↦ z ^ d = u) =
        (univ.filter fun w : G ↦ w ^ d = 1).image (z₀ * ·) by
      ext z; simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun h ↦ ⟨z₀⁻¹ * z, by rw [mul_pow, inv_pow, hz₀, h, inv_mul_cancel],
        mul_inv_cancel_left z₀ z⟩, fun ⟨w, hw, h⟩ ↦ h ▸ by rw [mul_pow, hz₀, hw, mul_one]⟩,
      card_image_of_injective _ (mul_right_injective z₀), hker_card]
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun z _ hzd ↦ hu <| by rw [← hzd, ← pow_mul, hmul]; exact pow_card_eq_one

private lemma nat_geom_sum_mul {a : ℕ} (n : ℕ) (ha : 1 ≤ a) :
    (a - 1) * (∑ i ∈ range n, a ^ i) = a ^ n - 1 := by
  have hz : ((a : ℤ) - 1) * (∑ i ∈ range n, (a : ℤ) ^ i) = (a : ℤ) ^ n - 1 := by
    rw [mul_comm]; exact geom_sum_mul (a : ℤ) n
  zify [ha, Nat.one_le_pow n a ha]; exact_mod_cast hz

private lemma roots_card_factor_in_splittingField {L E : Type*} [Field L] [Field E] [Algebra L E]
    [Finite L] {qL k : ℕ} (hqL_gt : 1 < qL) (hk : 0 < k) (hqL : Nat.card L = qL)
    (hE_fin : Module.finrank L E = k) [IsSplittingField L E (X ^ (qL ^ k) - X : L[X])]
    {γ : L[X]} (hγ_irr : Irreducible γ) (hγ_mon : γ.Monic) :
    (γ.map (algebraMap L E)).roots.card = if γ.natDegree ∣ k then γ.natDegree else 0 := by
  let _ : Fintype L := Fintype.ofFinite L; split_ifs with hdvd
  · have _ : Fact (Irreducible γ) := ⟨hγ_irr⟩
    have _ : FiniteDimensional L (AdjoinRoot γ) := (AdjoinRoot.powerBasis hγ_mon.ne_zero).finite
    have _ : Finite (AdjoinRoot γ) := Module.finite_of_finite L
    let _ : Fintype (AdjoinRoot γ) := Fintype.ofFinite (AdjoinRoot γ)
    have hcard_AR : Nat.card (AdjoinRoot γ) = qL ^ γ.natDegree := by
      have h := Module.card_eq_pow_finrank (K := L) (V := AdjoinRoot γ)
      rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hqL,
        (AdjoinRoot.powerBasis hγ_mon.ne_zero).finrank,
        AdjoinRoot.powerBasis_dim hγ_mon.ne_zero] at h
    have hpow_it : ∀ m, (AdjoinRoot.root γ) ^ (qL ^ (γ.natDegree * m)) = AdjoinRoot.root γ := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, pow_add, pow_mul, ih]
        simpa [← Nat.card_eq_fintype_card, hcard_AR] using FiniteField.pow_card (AdjoinRoot.root γ)
    obtain ⟨m, hm⟩ := hdvd
    have hroot_γ : aeval (AdjoinRoot.root γ) γ = 0 := by
      rw [aeval_def]; exact AdjoinRoot.eval₂_root γ
    have hdvd_sp : γ ∣ X ^ (qL ^ k) - X := by
      rw [minpoly.eq_of_irreducible_of_monic hγ_irr hroot_γ hγ_mon]
      exact minpoly.dvd L _ (by rw [map_sub, aeval_X_pow, aeval_X, hm, hpow_it m, sub_self])
    have hne : ((X ^ (qL ^ k) - X : L[X]).map (algebraMap L E)) ≠ 0 := fun h0 ↦ by
      have h := congrArg natDegree ((Polynomial.map_eq_zero_iff (algebraMap L E).injective).mp h0)
      have hgt := one_lt_pow₀ hqL_gt hk.ne'
      rw [natDegree_X_pow_sub_X hgt, natDegree_zero] at h; omega
    have hsp := (IsSplittingField.splits E (X ^ (qL ^ k) - X : L[X])).of_dvd hne (map_dvd _ hdvd_sp)
    rw [← hsp.natDegree_eq_card_roots, hγ_mon.natDegree_map]
  · by_contra hne0
    obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hne0)
    rw [mem_roots (hγ_mon.map _).ne_zero, IsRoot.def, eval_map, ← aeval_def] at hα
    have hfin : Module.finrank L L⟮α⟯ = γ.natDegree := by
      rw [IntermediateField.adjoin.finrank ⟨γ, hγ_mon, hα⟩,
        ← minpoly.eq_of_irreducible_of_monic hγ_irr hα hγ_mon]
    exact hdvd ⟨Module.finrank L⟮α⟯ E, hE_fin.symm.trans
      ((Module.finrank_mul_finrank L L⟮α⟯ E).symm.trans (by rw [hfin]))⟩

/-- **Finite-field Kummer root-degree identity**: for a multiplicative character $\eta$ of a finite
field $F$ of order $d$, a finite extension $L / F$, $c \in L^\times$, and $k > 0$,
$\sum_{\gamma \mid X^d - c,\; \deg \gamma \mid k} \deg \gamma = 1 + \sum_{j=1}^{d-1}
\eta^j(N_{L/F}(c))^k$. -/
theorem sum_natDegree_factors_X_pow_sub_C {F L : Type*} [Field F] [Finite F] [Field L] [Finite L]
    [DecidableEq L] [Algebra F L] (η : MulChar F ℂ) {c : L} (hc : c ≠ 0) {k : ℕ} (hk : 0 < k) :
    let d := orderOf η
    (∑ γ ∈ (UniqueFactorizationMonoid.normalizedFactors (X ^ d - C c : L[X])).toFinset,
        if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0) =
      1 + ∑ j ∈ Ico 1 d, (((η ^ j) (Algebra.norm F c)) : ℂ) ^ k := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  intro d; set q := Fintype.card F
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hd_pos := orderOf_mulChar_pos η; have hd_dvd := orderOf_mulChar_dvd_card_sub_one η
  have hdL : (d : L) ≠ 0 := by
    rw [← map_natCast (algebraMap F L)]
    exact (_root_.map_ne_zero _).mpr (natCast_ne_zero_of_dvd_card_sub_one hd_dvd)
  set qL := Nat.card L; have hqL_gt : 1 < qL := Finite.one_lt_card
  set E := (X ^ (qL ^ k) - X : L[X]).SplittingField
  obtain ⟨hE_card, hE_fin, _⟩ := natCard_eq_pow_of_isSplittingField_X_pow_sub_X hk
    (inferInstance : IsSplittingField L E (X ^ (qL ^ k) - X : L[X]))
  have _ : Finite E := Nat.finite_of_card_ne_zero (by rw [hE_card]; positivity)
  let _ : Fintype L := Fintype.ofFinite L; let _ : Fintype E := Fintype.ofFinite E
  set P : L[X] := X ^ d - C c; have hsep : P.Separable := separable_X_pow_sub_C c hdL hc
  have hP_mon : P.Monic := monic_X_pow_sub_C c hd_pos.ne'
  set S := (UniqueFactorizationMonoid.normalizedFactors P).toFinset
  have hP_prod : ∏ γ ∈ S, γ = P := by
    rw [prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
      ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hP_mon.ne_zero).mp
        hsep.squarefree), Multiset.map_id',
      UniqueFactorizationMonoid.prod_normalizedFactors_eq hP_mon.ne_zero, hP_mon.normalize_eq_self]
  have hsum_nat : (∑ γ ∈ S, if γ.natDegree ∣ k then γ.natDegree else 0) =
      (P.map (algebraMap L E)).roots.card := by
    have hmap : P.map (algebraMap L E) = ∏ γ ∈ S, γ.map (algebraMap L E) := by
      rw [← hP_prod, Polynomial.map_prod]
    rw [hmap, roots_prod _ _ (by rw [← hmap]; exact (hP_mon.map _).ne_zero),
      Multiset.card_bind, sum_eq_multiset_sum]
    change (S.val.map fun γ ↦ if γ.natDegree ∣ k then γ.natDegree else 0).sum = _
    congr 1; refine Multiset.map_congr rfl fun γ hγ ↦ ?_
    obtain ⟨hγ_irr, hγ_mon, _⟩ :=
      (Polynomial.mem_normalizedFactors_iff hP_mon.ne_zero).mp (Multiset.mem_toFinset.mp hγ)
    exact (roots_card_factor_in_splittingField hqL_gt hk rfl hE_fin hγ_irr hγ_mon).symm
  set cE : E := algebraMap L E c; have hcE_ne : cE ≠ 0 := (_root_.map_ne_zero _).mpr hc
  let _ : DecidableEq E := Classical.decEq E
  have hroots_card : (P.map (algebraMap L E)).roots.card =
      (univ.filter fun z : Eˣ ↦ z ^ d = Units.mk0 cE hcE_ne).card := by
    rw [← Multiset.toFinset_card_of_nodup (nodup_roots hsep.map)]
    have hiff : ∀ z : E, z ∈ (P.map (algebraMap L E)).roots.toFinset ↔ z ^ d = cE := fun z ↦ by
      rw [Multiset.mem_toFinset, mem_roots (hP_mon.map _).ne_zero,
        show P.map (algebraMap L E) = X ^ d - C cE by simp [P, cE], IsRoot.def]; simp [sub_eq_zero]
    refine card_nbij (fun z : E ↦ if hz : z = 0 then 1 else Units.mk0 z hz)
      (fun z hz ↦ by
        rw [mem_coe, hiff] at hz
        have hzne : z ≠ 0 := fun h0 ↦ hcE_ne (by rw [← hz, h0, zero_pow hd_pos.ne'])
        simp only [hzne, ↓reduceDIte, mem_coe, mem_filter, mem_univ, true_and]
        exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using hz))
      (fun z₁ hz₁ z₂ hz₂ heq ↦ by
        rw [mem_coe, hiff] at hz₁ hz₂
        have h1 : z₁ ≠ 0 := fun h0 ↦ hcE_ne (by rw [← hz₁, h0, zero_pow hd_pos.ne'])
        have h2 : z₂ ≠ 0 := fun h0 ↦ hcE_ne (by rw [← hz₂, h0, zero_pow hd_pos.ne'])
        simp only [h1, h2, ↓reduceDIte] at heq; exact congrArg Units.val heq)
      (fun u hu ↦ by
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hu
        exact ⟨u, mem_coe.mpr ((hiff u).mpr
          (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu)), by simp [u.ne_zero]⟩)
  have hcard_Eu : Fintype.card Eˣ = qL ^ k - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hE_card]
  have hqL_eq : qL = q ^ Module.finrank F L := by
    rw [show qL = Fintype.card L from Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := F) (V := L)]
  have hq1_dvd : q - 1 ∣ qL - 1 := ⟨∑ i ∈ range (Module.finrank F L), q ^ i,
    hqL_eq ▸ (nat_geom_sum_mul _ hq_gt.le).symm⟩
  have hgeom_k := (nat_geom_sum_mul k hqL_gt.le).symm
  rw [card_pow_eq_of_isCyclic (by rw [hcard_Eu]; exact hd_dvd.trans (hq1_dvd.trans ⟨_, hgeom_k⟩))]
    at hroots_card
  set u₀ : F := Algebra.norm F c
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hmap := congrArg (algebraMap F L) h0
    rw [map_zero, FiniteField.algebraMap_norm_eq_pow] at hmap; exact pow_ne_zero _ hc hmap
  set u₀u : Fˣ := Units.mk0 u₀ hu₀_ne
  have hpow_equiv : (Units.mk0 cE hcE_ne) ^ (Fintype.card Eˣ / d) = 1 ↔ (η u₀) ^ k = 1 := by
    have hdiv_eq : (qL ^ k - 1) / d =
        ((qL - 1) / (q - 1)) * (∑ i ∈ range k, qL ^ i) * ((q - 1) / d) := by
      have h1 : d * (((qL - 1) / (q - 1)) * (∑ i ∈ range k, qL ^ i) * ((q - 1) / d)) =
          qL ^ k - 1 := by
        calc _ = (d * ((q - 1) / d)) * ((qL - 1) / (q - 1)) * (∑ i ∈ range k, qL ^ i) := by ring
          _ = (qL - 1) * (∑ i ∈ range k, qL ^ i) := by
              rw [Nat.mul_div_cancel' hd_dvd, Nat.mul_div_cancel' hq1_dvd]
          _ = qL ^ k - 1 := hgeom_k.symm
      rw [← h1, Nat.mul_div_cancel_left _ hd_pos]
    have hnormL : algebraMap F L u₀ = c ^ ((qL - 1) / (q - 1)) := by
      simpa [← Nat.card_eq_fintype_card, qL, q, u₀] using
        FiniteField.algebraMap_norm_eq_pow (K := F) (K' := L) (x := c)
    have hc_pow : ∀ i : ℕ, c ^ (qL ^ i) = c := fun i ↦ by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, pow_mul, ih]; simpa [← Nat.card_eq_fintype_card] using FiniteField.pow_card c
    have hpow_geom : c ^ (∑ i ∈ range k, qL ^ i) = c ^ k := by
      rw [← prod_pow_eq_pow_sum, prod_congr rfl fun i _ ↦ hc_pow i]; simp
    have hpow_cE : cE ^ ((qL ^ k - 1) / d) =
        algebraMap F E (((u₀u ^ k) ^ ((q - 1) / d) : Fˣ) : F) := by
      rw [show cE = algebraMap L E c from rfl, ← map_pow,
        show c ^ ((qL ^ k - 1) / d) =
          algebraMap F L (((u₀u ^ k) ^ ((q - 1) / d) : Fˣ) : F) by
          calc c ^ ((qL ^ k - 1) / d)
              = (c ^ (∑ i ∈ range k, qL ^ i)) ^ (((qL - 1) / (q - 1)) * ((q - 1) / d)) := by
                  rw [hdiv_eq, ← pow_mul]; congr 1; ring
            _ = (c ^ ((qL - 1) / (q - 1))) ^ (k * ((q - 1) / d)) := by
                  rw [hpow_geom, ← pow_mul, ← pow_mul]; congr 1; ring
            _ = _ := by rw [← hnormL, ← map_pow]; simp [u₀u, pow_mul],
        ← IsScalarTower.algebraMap_apply F L E]
    have h1 : (Units.mk0 cE hcE_ne) ^ (Fintype.card Eˣ / d) = 1 ↔
        (u₀u ^ k) ^ ((q - 1) / d) = 1 := by
      rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, hcard_Eu, hpow_cE,
        Units.ext_iff, Units.val_one, ← map_one (algebraMap F E)]
      exact (algebraMap F E).injective.eq_iff
    rw [h1, ← mulChar_eq_one_iff_pow_div_eq_one η (u₀u ^ k)]; simp [u₀u, map_pow]
  rw [show (∑ γ ∈ S, if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0) =
      ((∑ γ ∈ S, if γ.natDegree ∣ k then γ.natDegree else 0 : ℕ) : ℂ) by
      push_cast; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp, hsum_nat, hroots_card,
    show ((if (Units.mk0 cE hcE_ne) ^ (Fintype.card Eˣ / d) = 1 then d else 0 : ℕ) : ℂ) =
      if (η u₀) ^ k = 1 then (d : ℂ) else 0 by
      by_cases h : (Units.mk0 cE hcE_ne) ^ (Fintype.card Eˣ / d) = 1 <;>
        [simp [h, hpow_equiv.mp h]; simp [h, mt hpow_equiv.mpr h]]]
  have hζ_pow : ((η u₀) ^ k) ^ d = 1 := by
    rw [← pow_mul, mul_comm k d, pow_mul]
    have h := congrArg (fun ψ : MulChar F ℂ ↦ ψ u₀) (pow_orderOf_eq_one η)
    rw [MulChar.pow_apply' η hd_pos.ne' u₀, MulChar.one_apply (isUnit_iff_ne_zero.mpr hu₀_ne)] at h
    rw [h, one_pow]
  have hgeom_c : (∑ j ∈ range d, ((η u₀) ^ k) ^ j) = if (η u₀) ^ k = 1 then (d : ℂ) else 0 := by
    split_ifs with h1
    · rw [h1]; simp
    · have h := geom_sum_mul ((η u₀) ^ k) d; rw [hζ_pow, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h1)
  rw [← hgeom_c, show range d = insert 0 (Ico 1 d) by ext j; simp; omega,
    sum_insert (by simp), pow_zero]
  congr 1; refine sum_congr rfl fun j hj ↦ ?_
  have hjne : j ≠ 0 := by have := (mem_Ico.mp hj).1; omega
  rw [← pow_mul, mul_comm k j, pow_mul, ← MulChar.pow_apply' η hjne u₀]

/-- **Cyclic pair decomposition of multiplicative characters**: given $\psi_1, \psi_2 \in
\widehat{F^\times}$ not both trivial, there exist a character $\eta$ of order $d \ge 2$ and
$c_1, c_2 \in \mathbb{N}$ such that $\psi_1 = \eta^{c_1}$, $\psi_2 = \eta^{c_2}$, and
$\gcd(d, \gcd(c_1, c_2)) = 1$. -/
theorem exists_cyclic_pair_decomposition {F : Type*} [Field F] [Finite F] {ψ₁ ψ₂ : MulChar F ℂ}
    (hψ : ψ₁ ≠ 1 ∨ ψ₂ ≠ 1) :
    ∃ (η : MulChar F ℂ) (c₁ c₂ : ℕ),
      2 ≤ orderOf η ∧ ψ₁ = η ^ c₁ ∧ ψ₂ = η ^ c₂ ∧
      Nat.gcd (orderOf η) (Nat.gcd c₁ c₂) = 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Fˣ) :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
  have hcyc : IsCyclic (MulChar F ℂ) := by
    let e := (MulChar.mulEquiv_units F ℂ).some
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    exact ⟨e.symm g, fun χ ↦ by
      obtain ⟨k, hk⟩ := hg (e χ)
      exact ⟨k, by
        change (e.symm g) ^ k = χ; change g ^ k = e χ at hk
        rw [← map_zpow, hk, MulEquiv.symm_apply_apply]⟩⟩
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := MulChar F ℂ)
  have hξ_ord : orderOf ξ = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hξ,
      MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
      Nat.card_eq_fintype_card, Fintype.card_units]
  obtain ⟨a₁, ha₁⟩ := exists_nat_pow_eq_of_generator hξ ψ₁
  obtain ⟨a₂, ha₂⟩ := exists_nat_pow_eq_of_generator hξ ψ₂
  set N := Fintype.card F - 1
  have hN_pos : 0 < N := Nat.sub_pos_of_lt Fintype.one_lt_card
  set g := Nat.gcd N (Nat.gcd a₁ a₂)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hN_pos
  have hgN : g ∣ N := Nat.gcd_dvd_left _ _
  have hga₁ : g ∣ a₁ := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hga₂ : g ∣ a₂ := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  set η : MulChar F ℂ := ξ ^ g
  have hη_ord : orderOf η = N / g := by rw [orderOf_pow, hξ_ord, Nat.gcd_eq_right hgN]
  have h1 : ψ₁ = η ^ (a₁ / g) := by rw [← ha₁, ← pow_mul, Nat.mul_div_cancel' hga₁]
  have h2 : ψ₂ = η ^ (a₂ / g) := by rw [← ha₂, ← pow_mul, Nat.mul_div_cancel' hga₂]
  have hgcd : Nat.gcd (N / g) (Nat.gcd (a₁ / g) (a₂ / g)) = 1 := by
    have hmul : g * Nat.gcd (N / g) (Nat.gcd (a₁ / g) (a₂ / g)) = g := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, Nat.mul_div_cancel' hgN,
        Nat.mul_div_cancel' hga₁, Nat.mul_div_cancel' hga₂]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
  have hd_ge2 : 2 ≤ orderOf η := by
    have hd_pos := orderOf_mulChar_pos η
    have hd_ne1 : orderOf η ≠ 1 := fun h1' ↦ by
      have hη1 : η = 1 := orderOf_eq_one_iff.mp h1'
      rcases hψ with h | h
      · exact h (by rw [h1, hη1, one_pow])
      · exact h (by rw [h2, hη1, one_pow])
    omega
  exact ⟨η, a₁ / g, a₂ / g, hd_ge2, h1, h2, hη_ord ▸ hgcd⟩

end FiniteFieldKummerCount

end ExponentialSum
