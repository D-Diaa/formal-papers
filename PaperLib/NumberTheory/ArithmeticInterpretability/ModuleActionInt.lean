/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ArithmeticInterpretability.GroupInterp
public import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar
public import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitarInterpretation
public import Mathlib.RingTheory.Finiteness.Defs

import PaperLib.NumberTheory.ArithmeticInterpretability.SUnitFiniteness
import PaperLib.NumberTheory.ArithmeticInterpretability.FunctionFieldUnit
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Algebra.ZMod

/-!
# First-Order Interpretation of `ℤ` from a Definable Faithful Module Action

This module establishes the core uniform model-theoretic engine for Case 2 of Noskov's solvable
group interpretability theorem, working identically in characteristic `0` and characteristic `p > 0`
and for arbitrary finite-rank finitely generated acting groups `T ≤ Dˣ`:

1. **Uniform Pair-Divisor Finiteness** (`exists_infiniteOrder_finite_pair_sub_one_dvd`):
   For any finitely generated integral domain `D` generated as a subring by a finite subset `s₀`
   contained in a finitely generated infinite subgroup `T ≤ Dˣ`, there exists an infinite-order
   element `u ∈ T` such that for every nonzero `M ∈ D`, only finitely many `t ∈ T` satisfy both
   `(t - 1) ∣ M` and `(t * u - 1) ∣ M`.
   - If some generator in `s₀` is transcendental over the prime field (`ℚ` or `ZMod p`), it gives
     `u` directly via `FunctionField.finite_pair_sub_one_dvd_of_transcendental`.
   - Otherwise `FractionRing D` is a finite extension of the prime field; in char `p` this forces
     `D` to be finite (contradicting `Infinite T`), and in char `0` `FractionRing D` is a number
     field so `SUnitFiniteness.finite_sub_one_dvd_sinteger` applies.

2. **Linear Functional Separation** (`exists_linearMap_ne_zero`):
   For any finitely generated torsion-free module `M` over an integral domain `D` and any nonzero
   `a ∈ M`, there exists a `D`-linear map `f : M →ₗ[D] D` with `f a ≠ 0`.

3. **Garbage-Free Exact Arithmetic-Progression Coding**
   (`interpretable_int_of_definable_module_action`):
   Given a group `G`, a definable nonzero finitely generated `D`-torsion-free `D`-module section
   `e : M ↪ G`, and a surjective homomorphism `π : G →* T` realizing conjugation on `e(M)`, the
   4-parameter definable finite sets
   $$U(a_1, a_2, a_3, s) =
     \{t \in T \mid t, t u \in F(a_1) \wedge t s \in F(a_2) \wedge t s u \in F(a_3)\}$$
   realize exact geometric progressions `{x^1, ..., x^k}` with zero extraneous elements for every
   `x = u^m` (`m ≥ 1`) and `k ≥ 1`. This defines the cyclic subgroup `⟨u⟩ ⊆ T` and divisibility on
   exponents in `G / ker π`, hence interprets `(Language.ring, ℤ)` in `G` via oblong integers.
-/

public section
noncomputable section

open FirstOrder FirstOrder.Language
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open NumberField TauCeti.GlobalNumberFields
open scoped NumberField

namespace Group

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing TauCeti.Group.structureOfGroup

/-! ### Section 1: Uniform Pair-Divisor Finiteness in Finitely Generated Domains -/

private lemma exists_prod_zpow_of_closure_eq_top {H : Type*} [CommGroup H]
    (S : Finset H) (hS : Subgroup.closure (S : Set H) = ⊤) (g : H) :
    ∃ e : ↥S → ℤ, g = ∏ s : ↥S, (s : H) ^ e s := by
  classical
  have hg : g ∈ Subgroup.closure (S : Set H) := by rw [hS]; trivial
  refine Subgroup.closure_induction (p := fun x _ ↦ ∃ e : ↥S → ℤ, x = ∏ s : ↥S, (s : H) ^ e s)
    ?_ ?_ ?_ ?_ hg
  · intro x hx
    refine ⟨Pi.single ⟨x, hx⟩ 1, ?_⟩
    rw [Finset.prod_eq_single ⟨x, hx⟩]
    · simp only [Pi.single_eq_same, zpow_one]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zpow_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · exact ⟨0, by simp⟩
  · rintro x y _ _ ⟨ex, rfl⟩ ⟨ey, rfl⟩
    exact ⟨ex + ey, by simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]⟩
  · rintro x _ ⟨ex, rfl⟩
    exact ⟨-ex, by simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]⟩

private lemma exists_infiniteOrder_of_fg_infinite_commGroup {H : Type*} [CommGroup H]
    [Group.FG H] [Infinite H] :
    ∃ u : H, ∀ n : ℤ, n ≠ 0 → u ^ n ≠ 1 := by
  classical
  by_contra hall
  have htor : ∀ x : H, ∃ k : ℕ, 0 < k ∧ x ^ k = 1 := by
    intro x
    have hx : ¬ (∀ n : ℤ, n ≠ 0 → x ^ n ≠ 1) := fun h ↦ hall ⟨x, h⟩
    have hex : ∃ n : ℤ, n ≠ 0 ∧ x ^ n = 1 := by
      by_contra h
      exact hx fun n hn hpow ↦ h ⟨n, hn, hpow⟩
    obtain ⟨n, hn, hpow⟩ := hex
    refine ⟨n.natAbs, Int.natAbs_pos.mpr hn, ?_⟩
    rcases Int.natAbs_eq n with h | h
    · rwa [h, zpow_natCast] at hpow
    · rw [h, zpow_neg, zpow_natCast, inv_eq_one] at hpow
      exact hpow
  obtain ⟨Sset, hS_cl, hS_fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG H)
  let S : Finset H := hS_fin.toFinset
  have hS : Subgroup.closure (S : Set H) = ⊤ := by
    simpa only [S, Set.Finite.coe_toFinset] using hS_cl
  choose k hk_pos hk_pow using htor
  let f : (∀ s : ↥S, Fin (k s.1)) → H := fun r ↦ ∏ s : ↥S, (s : H) ^ (r s : ℕ)
  have hf_surj : Function.Surjective f := by
    intro g
    obtain ⟨e, rfl⟩ := exists_prod_zpow_of_closure_eq_top S hS g
    let r : ∀ s : ↥S, Fin (k s.1) := fun s ↦
      ⟨(e s % (k s.1 : ℤ)).toNat, by
        have hpos : (0 : ℤ) < (k s.1 : ℤ) := Nat.cast_pos.mpr (hk_pos s.1)
        have h0 : 0 ≤ e s % (k s.1 : ℤ) := Int.emod_nonneg _ hpos.ne'
        have hlt : e s % (k s.1 : ℤ) < (k s.1 : ℤ) := Int.emod_lt_of_pos _ hpos
        omega⟩
    refine ⟨r, Finset.prod_congr rfl fun s _ ↦ ?_⟩
    have hpos : (0 : ℤ) < (k s.1 : ℤ) := Nat.cast_pos.mpr (hk_pos s.1)
    have h0 : 0 ≤ e s % (k s.1 : ℤ) := Int.emod_nonneg _ hpos.ne'
    have hdiv := Int.emod_add_mul_ediv (e s) (k s.1 : ℤ)
    have hcast : ((r s : ℕ) : ℤ) = e s % (k s.1 : ℤ) := Int.toNat_of_nonneg h0
    have hpow_k : (s : H) ^ ((k s.1 : ℤ) * (e s / (k s.1 : ℤ))) = 1 := by
      rw [zpow_mul, zpow_natCast, hk_pow s.1, one_zpow]
    calc
      (s : H) ^ (r s : ℕ) = (s : H) ^ ((r s : ℕ) : ℤ) := (zpow_natCast _ _).symm
      _ = (s : H) ^ (e s % (k s.1 : ℤ)) * 1 := by rw [hcast, mul_one]
      _ = (s : H) ^ (e s % (k s.1 : ℤ)) *
            (s : H) ^ ((k s.1 : ℤ) * (e s / (k s.1 : ℤ))) := by rw [hpow_k]
      _ = (s : H) ^ (e s % (k s.1 : ℤ) + (k s.1 : ℤ) * (e s / (k s.1 : ℤ))) :=
            (zpow_add _ _ _).symm
      _ = (s : H) ^ e s := by rw [hdiv]
  have hfin : Finite H := Finite.of_surjective f hf_surj
  exact not_finite H

private lemma finiteDimensional_fractionRing_of_all_algebraic
    {k₀ D : Type*} [Field k₀] [CommRing D] [IsDomain D]
    [Algebra k₀ (FractionRing D)]
    (s₀ : Finset D) (hs₀ : Subring.closure (s₀ : Set D) = ⊤)
    (halg : ∀ x ∈ s₀, IsAlgebraic k₀ (algebraMap D (FractionRing D) x)) :
    Module.Finite k₀ (FractionRing D) := by
  classical
  set K := FractionRing D
  set ι : D →+* K := algebraMap D K
  set L : IntermediateField k₀ K := IntermediateField.adjoin k₀ (ι '' (s₀ : Set D))
  have hL_fin : Module.Finite k₀ L :=
    IntermediateField.finiteDimensional_adjoin fun y hy ↦ by
      rcases hy with ⟨x, hx, rfl⟩
      exact (halg x (Finset.mem_coe.mp hx)).isIntegral
  have hι_mem : ∀ d : D, ι d ∈ L := by
    have hle : Subring.closure (s₀ : Set D) ≤ L.toSubfield.toSubring.comap ι := by
      rw [Subring.closure_le]
      intro x hx
      exact IntermediateField.subset_adjoin k₀ (ι '' (s₀ : Set D)) ⟨x, hx, rfl⟩
    intro d
    exact hle (hs₀ ▸ trivial)
  have hL_top : L = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors D) y
    have hb0 : ι b ≠ 0 :=
      (map_ne_zero_iff ι (IsFractionRing.injective D K)).mpr (nonZeroDivisors.ne_zero hb)
    have hy : y = ι a * (ι b)⁻¹ := by
      rw [← hab, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
    rw [hy]
    exact L.mul_mem (hι_mem a) (L.inv_mem (hι_mem b))
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq hL_top).trans IntermediateField.topEquiv).toLinearEquiv

private lemma zpow_ne_one_of_transcendental {k₀ D : Type*} [Field k₀] [CommRing D]
    [Algebra k₀ (FractionRing D)] {u : Dˣ}
    (hu : Transcendental k₀ (algebraMap D (FractionRing D) (u : D)))
    {n : ℤ} (hn : n ≠ 0) : u ^ n ≠ 1 := by
  intro h1
  have hk_pos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have hk_pow : u ^ n.natAbs = 1 := by
    rcases Int.natAbs_eq n with h | h
    · rwa [h, zpow_natCast] at h1
    · rw [h, zpow_neg, zpow_natCast, inv_eq_one] at h1
      exact h1
  have hval : (algebraMap D (FractionRing D) (u : D)) ^ n.natAbs = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hk_pow, Units.val_one, map_one]
  refine hu ⟨Polynomial.X ^ n.natAbs - 1, ?_, ?_⟩
  · intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    rw [← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
    omega
  · simp [hval]

/-- **Uniform Pair-Divisor Finiteness**: For any finitely generated integral domain `D` generated as
a subring by a finite set `s₀` inside a finitely generated infinite subgroup `T ≤ Dˣ`, there exists
an infinite-order element `u ∈ T` such that for every nonzero `M ∈ D`, only finitely many `t ∈ T`
satisfy both `(t - 1) ∣ M` and `(t * u - 1) ∣ M` in `D`. -/
theorem exists_infiniteOrder_finite_pair_sub_one_dvd
    {D : Type*} [CommRing D] [IsDomain D]
    (T : Subgroup Dˣ) [Group.FG T] [Infinite T]
    (s₀ : Finset D) (hs₀_sub : ∀ x ∈ s₀, ∃ t ∈ T, (t : D) = x)
    (hs₀_gen : Subring.closure (s₀ : Set D) = ⊤) :
    ∃ u : T, (∀ n : ℤ, n ≠ 0 → u ^ n ≠ 1) ∧
      ∀ {M : D}, M ≠ 0 →
        {t : T | ((t.1 : D) - 1) ∣ M ∧ (((t * u).1 : D) - 1) ∣ M}.Finite := by
  classical
  set K := FractionRing D
  set ι : D →+* K := algebraMap D K
  have hι_inj : Function.Injective ι := IsFractionRing.injective D K
  obtain ⟨p, hCharK⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · -- Characteristic p > 0
    have _ : Fact p.Prime := ⟨hp⟩
    let _ : Algebra (ZMod p) K := ZMod.algebra K p
    by_cases htrans : ∃ x ∈ s₀, Transcendental (ZMod p) (ι x)
    · obtain ⟨x, hx_s₀, hx_trans⟩ := htrans
      obtain ⟨t, htT, htx⟩ := hs₀_sub x hx_s₀
      refine ⟨⟨t, htT⟩, ?_, fun {M} hM ↦ ?_⟩
      · intro n hn hpow
        have h1 : t ^ n = 1 := congrArg Subtype.val hpow
        exact zpow_ne_one_of_transcendental (k₀ := ZMod p) (htx.symm ▸ hx_trans) hn h1
      · have hfin := FunctionField.finite_pair_sub_one_dvd_of_transcendental (k₀ := ZMod p)
          s₀ hs₀_gen hx_trans hM
        have hinj : Function.Injective (Subtype.val : T → Dˣ) := Subtype.val_injective
        refine (hfin.preimage hinj.injOn).subset ?_
        rintro ⟨w, hwT⟩ ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        simpa only [Subgroup.coe_mul, Units.val_mul, htx] using h2
    · exfalso
      have halg : ∀ x ∈ s₀, IsAlgebraic (ZMod p) (ι x) := fun x hx ↦ by
        by_contra hnot
        exact htrans ⟨x, hx, hnot⟩
      have _ : Module.Finite (ZMod p) K :=
        finiteDimensional_fractionRing_of_all_algebraic s₀ hs₀_gen halg
      have _ : Finite K := Module.finite_of_finite (ZMod p)
      have _ : Finite D := Finite.of_injective ι hι_inj
      have _ : Finite Dˣ := Finite.of_injective (Units.val : Dˣ → D) Units.val_injective
      have _ : Finite T := inferInstance
      exact not_finite T
  · -- Characteristic 0
    have _ : CharZero K := CharP.charP_to_charZero K
    by_cases htrans : ∃ x ∈ s₀, Transcendental ℚ (ι x)
    · obtain ⟨x, hx_s₀, hx_trans⟩ := htrans
      obtain ⟨t, htT, htx⟩ := hs₀_sub x hx_s₀
      refine ⟨⟨t, htT⟩, ?_, fun {M} hM ↦ ?_⟩
      · intro n hn hpow
        have h1 : t ^ n = 1 := congrArg Subtype.val hpow
        exact zpow_ne_one_of_transcendental (k₀ := ℚ) (htx.symm ▸ hx_trans) hn h1
      · have hfin := FunctionField.finite_pair_sub_one_dvd_of_transcendental (k₀ := ℚ)
          s₀ hs₀_gen hx_trans hM
        have hinj : Function.Injective (Subtype.val : T → Dˣ) := Subtype.val_injective
        refine (hfin.preimage hinj.injOn).subset ?_
        rintro ⟨w, hwT⟩ ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        simpa only [Subgroup.coe_mul, Units.val_mul, htx] using h2
    · -- Algebraic char 0: K is a number field!
      have halg : ∀ x ∈ s₀, IsAlgebraic ℚ (ι x) := fun x hx ↦ by
        by_contra hnot
        exact htrans ⟨x, hx, hnot⟩
      have _ : Module.Finite ℚ K :=
        finiteDimensional_fractionRing_of_all_algebraic s₀ hs₀_gen halg
      have _ : NumberField K := ⟨⟩
      obtain ⟨u, hu_inf⟩ := exists_infiniteOrder_of_fg_infinite_commGroup (H := T)
      refine ⟨u, hu_inf, fun {M} hM ↦ ?_⟩
      have hs₀_ne : ∀ x ∈ s₀, ι x ≠ 0 := fun x hx ↦ by
        obtain ⟨t, _, rfl⟩ := hs₀_sub x hx
        exact (map_ne_zero_iff ι hι_inj).mpr (Units.ne_zero t)
      let S : Finset (HeightOneSpectrum (𝓞 K)) :=
        s₀.attach.biUnion fun x ↦ (hasFiniteMulSupport_adicAbv (hs₀_ne x.1 x.2)).toFinset
      have hD_int : ∀ d : D, ι d ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K := by
        have hsub : Subring.closure (s₀ : Set D) ≤
            ((S : Set (HeightOneSpectrum (𝓞 K))).integer K).toSubring.comap ι := by
          rw [Subring.closure_le]
          intro x hx v hvS
          have hv_abv : HeightOneSpectrum.adicAbv K v (ι x) = 1 := by
            by_contra hne
            exact hvS (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
              ⟨⟨x, Finset.mem_coe.mp hx⟩, Finset.mem_attach _ _,
                (Set.Finite.mem_toFinset _).mpr hne⟩))
          have hv_val : v.valuation K (ι x) = 1 := (FinitePlace.mk_apply_eq_one_iff v (ι x)).mp (by
            simpa only [FinitePlace.mk_apply, FinitePlace.norm_embedding] using hv_abv)
          exact le_of_eq hv_val
        intro d
        exact hsub (hs₀_gen ▸ trivial)
      have hMK : ι M ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hM
      have hfinK := finite_sub_one_dvd_sinteger S hMK
      let emb : T → Kˣ := fun t ↦ Units.map ι.toMonoidHom t.1
      have hemb_inj : Function.Injective emb := fun t₁ t₂ h ↦
        Subtype.ext (Units.ext (hι_inj (congrArg Units.val h)))
      refine (hfinK.preimage hemb_inj.injOn).subset ?_
      rintro t ⟨⟨q, hq⟩, _⟩
      refine ⟨fun v hvS ↦ ?_, ι q, hD_int q, ?_⟩
      · have hle1 : v.valuation K ((emb t : Kˣ) : K) ≤ 1 := hD_int (t.1 : D) v hvS
        have hle2 : v.valuation K (ι ((t.1⁻¹ : Dˣ) : D)) ≤ 1 := hD_int ((t.1⁻¹ : Dˣ) : D) v hvS
        have hprod : v.valuation K ((emb t : Kˣ) : K) *
            v.valuation K (ι ((t.1⁻¹ : Dˣ) : D)) = 1 := by
          rw [← map_mul]
          change v.valuation K (ι (t.1 : D) * ι ((t.1⁻¹ : Dˣ) : D)) = 1
          rw [← map_mul, Units.mul_inv, map_one, map_one]
        have hge1 : 1 ≤ v.valuation K ((emb t : Kˣ) : K) :=
          calc
            (1 : WithZero (Multiplicative ℤ))
                = v.valuation K ((emb t : Kˣ) : K) * v.valuation K (ι ((t.1⁻¹ : Dˣ) : D)) :=
              hprod.symm
            _ ≤ v.valuation K ((emb t : Kˣ) : K) * 1 := mul_le_mul_right hle2 _
            _ = v.valuation K ((emb t : Kˣ) : K) := mul_one _
        exact le_antisymm hle1 hge1
      · change (ι (t.1 : D) - 1) * ι q = ι M
        rw [← map_one ι, ← map_sub, ← map_mul, ← hq]

/-! ### Section 2: Linear Functional Separation on Torsion-Free Finitely Generated Modules -/

/-- For any finitely generated torsion-free module `M` over an integral domain `D` and any nonzero
element `a ∈ M`, there exists a `D`-linear map `f : M →ₗ[D] D` with `f a ≠ 0`. -/
theorem exists_linearMap_ne_zero {D M : Type*} [CommRing D] [IsDomain D] [AddCommGroup M]
    [Module D M] [Module.Finite D M] [Module.IsTorsionFree D M] {a : M} (ha : a ≠ 0) :
    ∃ f : M →ₗ[D] D, f a ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := D) (M := M)
  let U : Finset M := insert a T
  let good : Finset (Finset M) :=
    U.powerset.filter fun S ↦ a ∈ S ∧ LinearIndependent D (fun x : ↥S ↦ (x : M))
  have ha_good : ({a} : Finset M) ∈ good := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a T),
      Finset.mem_singleton_self a, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨x, hx⟩
    have hxa : x = a := Finset.mem_singleton.mp hx
    subst hxa
    have hsum : g ⟨x, hx⟩ • x = 0 := by
      rw [Finset.univ_unique, Finset.sum_singleton] at hg
      have huniq : (default : ↥({x} : Finset M)) = ⟨x, hx⟩ := Subsingleton.elim _ _
      rwa [huniq] at hg
    exact (smul_eq_zero.mp hsum).resolve_right ha
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image good Finset.card ⟨{a}, ha_good⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hS_mem
  obtain ⟨hSU, haS, hS_li⟩ := hS_mem
  have hclear : ∀ t ∈ T, ∃ c : D, c ≠ 0 ∧ c • t ∈ Submodule.span D (S : Set M) := by
    intro t htT
    by_cases htS : t ∈ S
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span htS⟩
    · have hnot_li : ¬ LinearIndependent D (fun x : ↥(insert t S) ↦ (x : M)) := by
        intro hli'
        have hmem' : insert t S ∈ good := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.insert_subset (Finset.mem_insert_of_mem htT) hSU,
            Finset.mem_insert_of_mem haS, hli'⟩
        have hle := hS_max (insert t S) hmem'
        rw [Finset.card_insert_of_notMem htS] at hle
        omega
      rw [Fintype.not_linearIndependent_iff] at hnot_li
      obtain ⟨g, hsum, ⟨x₀, hx₀⟩, hgx₀⟩ := hnot_li
      let t₀ : ↥(insert t S) := ⟨t, Finset.mem_insert_self t S⟩
      have hsplit : g t₀ • t +
          ∑ x : ↥S, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • (x : M) = 0 := by
        rw [← hsum]
        have huniv : (Finset.univ : Finset ↥(insert t S)) =
            insert t₀ (Finset.univ.image fun x : ↥S ↦
              (⟨x.1, Finset.mem_insert_of_mem x.2⟩ : ↥(insert t S))) := by
          ext ⟨y, hy⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and,
            Subtype.mk.injEq, Subtype.exists, true_iff]
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact Or.inl rfl
          · exact Or.inr ⟨y, hyS, rfl⟩
        have ht₀_not : t₀ ∉ Finset.univ.image (fun x : ↥S ↦
            (⟨x.1, Finset.mem_insert_of_mem x.2⟩ : ↥(insert t S))) := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, not_exists]
          intro y hyS hy
          have hy' : y = t := congrArg (Subtype.val : ↥(insert t S) → M) hy
          exact htS (hy' ▸ hyS)
        rw [huniv, Finset.sum_insert ht₀_not, Finset.sum_image]
        intro x₁ _ x₂ _ h
        exact Subtype.ext (congrArg (Subtype.val : ↥(insert t S) → M) h)
      have hgt0 : g t₀ ≠ 0 := by
        intro h0
        rw [h0, zero_smul, zero_add] at hsplit
        have hall0 := Fintype.linearIndependent_iff.mp hS_li
          (fun x : ↥S ↦ g ⟨x.1, Finset.mem_insert_of_mem x.2⟩) hsplit
        rcases Finset.mem_insert.mp hx₀ with rfl | hx₀S
        · exact hgx₀ h0
        · exact hgx₀ (hall0 ⟨x₀, hx₀S⟩)
      refine ⟨g t₀, hgt0, ?_⟩
      have heq : g t₀ • t = -∑ x : ↥S, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • (x : M) :=
        eq_neg_of_add_eq_zero_left hsplit
      rw [heq]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun x _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span x.2))
  choose c hc0 hcmem using fun t : ↥T ↦ hclear t.1 t.2
  set c₀ : D := ∏ t : ↥T, c t
  have hc₀ : c₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ ↦ hc0 t
  have hc₀_mem : ∀ m : M, c₀ • m ∈ Submodule.span D (S : Set M) := by
    intro m
    have hm : m ∈ Submodule.span D (T : Set M) := by rw [hT]; trivial
    obtain ⟨coeff, _, hcoeff⟩ := Submodule.mem_span_finset.mp hm
    rw [← hcoeff, Finset.smul_sum]
    refine Submodule.sum_mem _ fun t ht ↦ ?_
    have hsplit : c₀ = (∏ s ∈ Finset.univ.erase (⟨t, ht⟩ : ↥T), c s) * c ⟨t, ht⟩ := by
      rw [mul_comm]
      exact (Finset.mul_prod_erase Finset.univ c (Finset.mem_univ _)).symm
    rw [smul_comm, hsplit, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hcmem ⟨t, ht⟩))
  have hrange : Set.range (fun x : ↥S ↦ (x : M)) = (S : Set M) := by
    ext x; simp
  let b : Module.Basis ↥S D (Submodule.span D (S : Set M)) :=
    (Module.Basis.span hS_li).map (LinearEquiv.ofEq _ _ (congrArg (Submodule.span D) hrange))
  let f : M →ₗ[D] D :=
    { toFun := fun m ↦ b.repr ⟨c₀ • m, hc₀_mem m⟩ ⟨a, haS⟩
      map_add' := fun m₁ m₂ ↦ by
        have hadd : (⟨c₀ • (m₁ + m₂), hc₀_mem (m₁ + m₂)⟩ : Submodule.span D (S : Set M)) =
            ⟨c₀ • m₁, hc₀_mem m₁⟩ + ⟨c₀ • m₂, hc₀_mem m₂⟩ := by
          apply Subtype.ext; exact smul_add c₀ m₁ m₂
        rw [hadd, map_add, Finsupp.add_apply]
      map_smul' := fun r m ↦ by
        have hsm : (⟨c₀ • (r • m), hc₀_mem (r • m)⟩ : Submodule.span D (S : Set M)) =
            r • ⟨c₀ • m, hc₀_mem m⟩ := by
          apply Subtype.ext; exact smul_comm c₀ r m
        rw [hsm, map_smul, Finsupp.smul_apply, RingHom.id_apply] }
  refine ⟨f, ?_⟩
  have hba : (⟨c₀ • a, hc₀_mem a⟩ : Submodule.span D (S : Set M)) = c₀ • b ⟨a, haS⟩ := by
    apply Subtype.ext
    change c₀ • a = c₀ • ((Module.Basis.span hS_li ⟨a, haS⟩ : Submodule.span D _) : M)
    rw [Module.Basis.span_apply]
  have hfa : f a = c₀ := by
    change b.repr ⟨c₀ • a, hc₀_mem a⟩ ⟨a, haS⟩ = c₀
    rw [hba, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  rw [hfa]
  exact hc₀

/-! ### Section 3: Exact Segment Coding and Finite-Chain Lemmas -/

private lemma dvd_mul_prod_sub_of_dvd_mul_prod {D ι : Type*} [CommRing D]
    {I : Finset ι} {y s M₀ : D} {f : ι → D}
    (hdvd : (y * s - 1) ∣ M₀ * ∏ j ∈ I, (f j * s - 1)) :
    (y * s - 1) ∣ M₀ * ∏ j ∈ I, (f j - y) := by
  classical
  have hcong : ∀ J : Finset ι,
      (y * s - 1) ∣ (∏ j ∈ J, (y * (f j * s - 1)) - ∏ j ∈ J, (f j - y)) := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | insert a J ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hdecomp : y * (f a * s - 1) * (∏ j ∈ J, (y * (f j * s - 1))) -
          (f a - y) * (∏ j ∈ J, (f j - y)) =
          (y * s - 1) * (f a * ∏ j ∈ J, (y * (f j * s - 1))) +
          (f a - y) * (∏ j ∈ J, (y * (f j * s - 1)) - ∏ j ∈ J, (f j - y)) := by ring
      rw [hdecomp]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)
  have h1 : (y * s - 1) ∣ M₀ * (∏ j ∈ I, (y * (f j * s - 1))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hmul : M₀ * (y ^ I.card * ∏ j ∈ I, (f j * s - 1)) =
        y ^ I.card * (M₀ * ∏ j ∈ I, (f j * s - 1)) := by ring
    rw [hmul]
    exact dvd_mul_of_dvd_right hdvd _
  have h2 : (y * s - 1) ∣
      (M₀ * ∏ j ∈ I, (y * (f j * s - 1)) - M₀ * ∏ j ∈ I, (f j - y)) := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (hcong I) M₀
  have h3 := dvd_sub h1 h2
  have hsimpl : M₀ * ∏ j ∈ I, (y * (f j * s - 1)) -
      (M₀ * ∏ j ∈ I, (y * (f j * s - 1)) - M₀ * ∏ j ∈ I, (f j - y)) =
      M₀ * ∏ j ∈ I, (f j - y) := by ring
  rwa [hsimpl] at h3

private lemma exists_pow_of_finite_closed_chain {T : Type*} [Group T]
    {U : Set T} (hU_fin : U.Finite) {x z : T}
    (hx_inf : ∀ n : ℤ, n ≠ 0 → x ^ n ≠ 1)
    (hxU : x ∈ U) (_hzU : z ∈ U) (hstep : ∀ t ∈ U, t ≠ z → t * x ∈ U) :
    ∃ k : ℕ, 1 ≤ k ∧ z = x ^ k := by
  by_contra hnone
  have hmem : ∀ n : ℕ, x ^ (n + 1) ∈ U := by
    intro n
    induction n with
    | zero => simpa only [zero_add, pow_one] using hxU
    | succ n ih =>
      have hne : x ^ (n + 1) ≠ z := fun heq ↦ hnone ⟨n + 1, Nat.succ_pos n, heq.symm⟩
      rw [pow_succ]
      exact hstep (x ^ (n + 1)) ih hne
  have hinj : Function.Injective (fun n : ℕ ↦ x ^ (n + 1)) := by
    intro m n hmn
    have h1 : x ^ ((m : ℤ) - (n : ℤ)) = 1 := by
      rw [zpow_sub, zpow_natCast, zpow_natCast, mul_inv_eq_one]
      have h' : x ^ m * x = x ^ n * x := by simpa only [pow_succ] using hmn
      exact mul_right_cancel h'
    by_contra hne
    exact hx_inf ((m : ℤ) - (n : ℤ)) (sub_ne_zero.mpr (Nat.cast_injective.ne hne)) h1
  have hsub : Set.range (fun n : ℕ ↦ x ^ (n + 1)) ⊆ U := by
    rintro _ ⟨n, rfl⟩; exact hmem n
  exact (Set.infinite_range_of_injective hinj) (hU_fin.subset hsub)

private lemma exists_exact_segment_coding
    {D M : Type*} [CommRing D] [IsDomain D] [AddCommGroup M]
    [Module D M] [Module.Finite D M] [Module.IsTorsionFree D M]
    {T : Subgroup Dˣ} [Infinite T]
    {u : T} (hu_inf : ∀ n : ℤ, n ≠ 0 → u ^ n ≠ 1)
    (hfin_pair : ∀ {N : D}, N ≠ 0 →
      {t : T | ((t.1 : D) - 1) ∣ N ∧ (((t * u).1 : D) - 1) ∣ N}.Finite)
    {a₀ : M} (ha₀ : a₀ ≠ 0)
    {m k : ℕ} (hm : 1 ≤ m) (_hk : 1 ≤ k) :
    let F : M → Set T := fun a ↦ {t : T | ∃ b : M, ((t.1 : D) - 1) • b = a}
    ∃ a₁ a₂ a₃ : M, ∃ s : T,
      a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₃ ≠ 0 ∧
      ∀ t : T, (t ∈ F a₁ ∧ t * u ∈ F a₁ ∧ t * s ∈ F a₂ ∧ t * s * u ∈ F a₃) ↔
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ t = (u ^ m) ^ j := by
  classical
  intro F
  obtain ⟨lam, hlam_a₀⟩ := exists_linearMap_ne_zero (D := D) (M := M) ha₀
  set M₀ : D := lam a₀
  set x : T := u ^ m
  have hx_pow_ne : ∀ j : ℕ, 1 ≤ j → x ^ j ≠ 1 := fun j hj ↦ by
    have hmul : x ^ j = u ^ ((m * j : ℕ) : ℤ) := by
      rw [zpow_natCast, pow_mul]
    rw [hmul]
    exact hu_inf _ (Nat.cast_ne_zero.mpr (Nat.mul_pos hm hj).ne')
  have hxu_pow_ne : ∀ j : ℕ, 1 ≤ j → x ^ j * u ≠ 1 := fun j hj ↦ by
    have hmul : x ^ j * u = u ^ ((m * j + 1 : ℕ) : ℤ) := by
      rw [zpow_natCast, pow_succ, pow_mul]
    rw [hmul]
    exact hu_inf _ (Nat.cast_ne_zero.mpr (Nat.succ_pos _).ne')
  have hval_sub_ne : ∀ t : T, t ≠ 1 → ((t.1 : D) - 1) ≠ 0 := fun t ht h0 ↦
    ht (Subtype.ext (Units.ext (sub_eq_zero.mp h0)))
  set P₁ : D := ∏ j ∈ Finset.Icc 1 k,
    ((((x ^ j).1 : D) - 1) * ((((x ^ j * u).1 : D) - 1)))
  have hP₁_ne : P₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
    mul_ne_zero (hval_sub_ne _ (hx_pow_ne j (Finset.mem_Icc.mp hj).1))
      (hval_sub_ne _ (hxu_pow_ne j (Finset.mem_Icc.mp hj).1))
  set a₁ : M := P₁ • a₀
  have ha₁ : a₁ ≠ 0 := fun h0 ↦
    (smul_eq_zero.mp h0).elim hP₁_ne ha₀
  have hFu_fin : {t : T | t ∈ F a₁ ∧ t * u ∈ F a₁}.Finite := by
    obtain ⟨lam₁, hlam₁⟩ := exists_linearMap_ne_zero (D := D) (M := M) ha₁
    refine (hfin_pair hlam₁).subset ?_
    rintro t ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩
    exact ⟨⟨lam₁ b₁, by rw [← hb₁, map_smul, smul_eq_mul]⟩,
      ⟨lam₁ b₂, by rw [← hb₂, map_smul, smul_eq_mul]⟩⟩
  set Ggarb : Finset T :=
    hFu_fin.toFinset \ (Finset.Icc 1 k).image (fun j ↦ x ^ j)
  have hBy_fin : ∀ y : T, y ∈ Ggarb →
      {w : T | ((w.1 : D) - 1) ∣ (M₀ * ∏ j ∈ Finset.Icc 1 k, (((x ^ j).1 : D) - (y.1 : D))) ∧
        (((w * u).1 : D) - 1) ∣
          (M₀ * ∏ j ∈ Finset.Icc 1 k, (((x ^ j).1 : D) - (y.1 : D)))}.Finite := by
    intro y hy
    have hy_ne : ∀ j ∈ Finset.Icc 1 k, (((x ^ j).1 : D) - (y.1 : D)) ≠ 0 := by
      intro j hj h0
      have heq : x ^ j = y := Subtype.ext (Units.ext (sub_eq_zero.mp h0))
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨j, hj, heq⟩)
    have hNy : M₀ * ∏ j ∈ Finset.Icc 1 k, (((x ^ j).1 : D) - (y.1 : D)) ≠ 0 :=
      mul_ne_zero hlam_a₀ (Finset.prod_ne_zero_iff.mpr hy_ne)
    exact hfin_pair hNy
  let B₀ : Finset T :=
    (Finset.Icc 1 k).image (fun j ↦ (x ^ j)⁻¹) ∪
    (Finset.Icc 1 k).image (fun j ↦ (x ^ j * u)⁻¹)
  let Bad : Set T :=
    (B₀ : Set T) ∪ ⋃ y ∈ Ggarb, (fun w : T ↦ y⁻¹ * w) ''
      {w : T | ((w.1 : D) - 1) ∣ (M₀ * ∏ j ∈ Finset.Icc 1 k, (((x ^ j).1 : D) - (y.1 : D))) ∧
        (((w * u).1 : D) - 1) ∣
          (M₀ * ∏ j ∈ Finset.Icc 1 k, (((x ^ j).1 : D) - (y.1 : D)))}
  have hBad_fin : Bad.Finite :=
    B₀.finite_toSet.union (Ggarb.finite_toSet.biUnion fun y hy ↦ (hBy_fin y hy).image _)
  obtain ⟨s, hs_not⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff hBad_fin)
  have hs_not_Bad : s ∉ Bad := hs_not.2
  have hs_not_B₀ : s ∉ B₀ := fun h ↦ hs_not_Bad (Or.inl h)
  have hxs_ne : ∀ j ∈ Finset.Icc 1 k, x ^ j * s ≠ 1 := fun j hj h1 ↦ by
    have hs_eq : s = (x ^ j)⁻¹ := eq_inv_of_mul_eq_one_right h1
    exact hs_not_B₀ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, hs_eq.symm⟩))
  have hxsu_ne : ∀ j ∈ Finset.Icc 1 k, x ^ j * s * u ≠ 1 := fun j hj h1 ↦ by
    have h1' : (x ^ j * u) * s = 1 := by
      have hcomm : s * u = u * s := mul_comm s u
      rw [mul_assoc, hcomm, ← mul_assoc] at h1
      exact h1
    have hs_eq : s = (x ^ j * u)⁻¹ := eq_inv_of_mul_eq_one_right h1'
    exact hs_not_B₀ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, hs_eq.symm⟩))
  set P₂ : D := ∏ j ∈ Finset.Icc 1 k, ((((x ^ j * s).1 : D) - 1))
  set P₃ : D := ∏ j ∈ Finset.Icc 1 k, ((((x ^ j * s * u).1 : D) - 1))
  have hP₂_ne : P₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦ hval_sub_ne _ (hxs_ne j hj)
  have hP₃_ne : P₃ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦ hval_sub_ne _ (hxsu_ne j hj)
  set a₂ : M := P₂ • a₀
  set a₃ : M := P₃ • a₀
  have ha₂ : a₂ ≠ 0 := fun h0 ↦ (smul_eq_zero.mp h0).elim hP₂_ne ha₀
  have ha₃ : a₃ ≠ 0 := fun h0 ↦ (smul_eq_zero.mp h0).elim hP₃_ne ha₀
  refine ⟨a₁, a₂, a₃, s, ha₁, ha₂, ha₃, fun t ↦ ?_⟩
  constructor
  · rintro ⟨ht1, htu1, hts2, htsu3⟩
    by_contra hnot
    have ht_garb : t ∈ Ggarb := by
      rw [Finset.mem_sdiff]
      refine ⟨hFu_fin.mem_toFinset.mpr ⟨ht1, htu1⟩, ?_⟩
      intro him
      obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp him
      exact hnot ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hjt.symm⟩
    obtain ⟨b₂, hb₂⟩ := hts2
    obtain ⟨b₃, hb₃⟩ := htsu3
    have hdvd2_raw : ((t.1 : D) * (s.1 : D) - 1) ∣
        M₀ * ∏ j ∈ Finset.Icc 1 k, (((x ^ j).1 : D) * (s.1 : D) - 1) := by
      refine ⟨lam b₂, ?_⟩
      have h1 := congrArg lam hb₂
      simp only [a₂, P₂, map_smul, smul_eq_mul, Subgroup.coe_mul, Units.val_mul] at h1
      change lam a₀ * _ = _
      rw [mul_comm, ← h1]
    have hdvd2 : (((t * s).1 : D) - 1) ∣
        M₀ * ∏ j ∈ Finset.Icc 1 k, (((x ^ j).1 : D) - (t.1 : D)) := by
      simpa only [Subgroup.coe_mul, Units.val_mul] using
        dvd_mul_prod_sub_of_dvd_mul_prod hdvd2_raw
    have hdvd3_raw : ((t.1 : D) * ((s * u).1 : D) - 1) ∣
        M₀ * ∏ j ∈ Finset.Icc 1 k, (((x ^ j).1 : D) * ((s * u).1 : D) - 1) := by
      refine ⟨lam b₃, ?_⟩
      have h1 := congrArg lam hb₃
      simp only [a₃, P₃, map_smul, smul_eq_mul, Subgroup.coe_mul, Units.val_mul, mul_assoc] at h1
      simp only [Subgroup.coe_mul, Units.val_mul]
      change lam a₀ * _ = _
      rw [mul_comm, ← h1]
    have hdvd3 : (((t * s * u).1 : D) - 1) ∣
        M₀ * ∏ j ∈ Finset.Icc 1 k, (((x ^ j).1 : D) - (t.1 : D)) := by
      simpa only [Subgroup.coe_mul, Units.val_mul, mul_assoc] using
        dvd_mul_prod_sub_of_dvd_mul_prod hdvd3_raw
    exact hs_not_Bad (Or.inr (Set.mem_biUnion ht_garb
      ⟨t * s, ⟨hdvd2, hdvd3⟩, by simp⟩))
  · rintro ⟨j, hj1, hjk, rfl⟩
    have hj : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj1, hjk⟩
    have hdvd_mem : ∀ (P : D) (w : T), (((w.1 : D) - 1) ∣ P) → w ∈ F (P • a₀) := by
      rintro P w ⟨q, hq⟩
      exact ⟨q • a₀, by rw [smul_smul, ← hq]⟩
    refine ⟨hdvd_mem P₁ (x ^ j) ?_, hdvd_mem P₁ (x ^ j * u) ?_,
      hdvd_mem P₂ (x ^ j * s) ?_, hdvd_mem P₃ (x ^ j * s * u) ?_⟩
    · exact dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ hj)
    · exact dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ hj)
    · exact Finset.dvd_prod_of_mem _ hj
    · exact Finset.dvd_prod_of_mem _ hj

/-! ### Section 4: First-Order Formulas and Interpretation of `ℤ` -/

section Formulas

variable {G : Type*} [Group G] {P' : Set G}

private noncomputable def modEqTFormula (ta₀ : P') {α : Type*}
    (t₁ t₂ : Language.group[[P']].Term α) : Language.group[[P']].Formula α :=
  let ca₀ := groupConstTerm ta₀ α
  Term.equal (t₁ * ca₀ * t₁⁻¹) (t₂ * ca₀ * t₂⁻¹)

private noncomputable def modMemFFormula (φM' : Language.group[[P']].Formula (Fin 1)) {α : Type*}
    (t ta : Language.group[[P']].Term α) : Language.group[[P']].Formula α :=
  let tb : Language.group[[P']].Term (α ⊕ Unit) := Term.var (Sum.inr ())
  let t' : Language.group[[P']].Term (α ⊕ Unit) := t.relabel Sum.inl
  let ta' : Language.group[[P']].Term (α ⊕ Unit) := ta.relabel Sum.inl
  (substGroupFormula1 φM' tb ⊓ Term.equal (t' * tb * t'⁻¹ * tb⁻¹) ta').iExs Unit

private noncomputable def modMemUFormula (φM' : Language.group[[P']].Formula (Fin 1)) (tu : P')
    {α : Type*} (t ta₁ ta₂ ta₃ ts : Language.group[[P']].Term α) :
    Language.group[[P']].Formula α :=
  let cu := groupConstTerm tu α
  modMemFFormula φM' t ta₁ ⊓
    modMemFFormula φM' (t * cu) ta₁ ⊓
    modMemFFormula φM' (t * ts) ta₂ ⊓
    modMemFFormula φM' (t * ts * cu) ta₃

private noncomputable def modPosChainFormula (φM' : Language.group[[P']].Formula (Fin 1))
    (tu ta₀ : P') {α : Type*} (tx tz : Language.group[[P']].Term α) :
    Language.group[[P']].Formula α :=
  let tx' : Language.group[[P']].Term (α ⊕ Fin 4) := tx.relabel Sum.inl
  let tz' : Language.group[[P']].Term (α ⊕ Fin 4) := tz.relabel Sum.inl
  let w : Fin 4 → Language.group[[P']].Term (α ⊕ Fin 4) := fun i ↦ Term.var (Sum.inr i)
  let tx'' : Language.group[[P']].Term ((α ⊕ Fin 4) ⊕ Unit) := tx'.relabel Sum.inl
  let tz'' : Language.group[[P']].Term ((α ⊕ Fin 4) ⊕ Unit) := tz'.relabel Sum.inl
  let w' : Fin 4 → Language.group[[P']].Term ((α ⊕ Fin 4) ⊕ Unit) :=
    fun i ↦ (w i).relabel Sum.inl
  let ty : Language.group[[P']].Term ((α ⊕ Fin 4) ⊕ Unit) := Term.var (Sum.inr ())
  let stepF : Language.group[[P']].Formula (α ⊕ Fin 4) :=
    ((modMemUFormula φM' tu ty (w' 0) (w' 1) (w' 2) (w' 3)).imp
      ((modEqTFormula ta₀ ty tz'').not.imp
        (modMemUFormula φM' tu (ty * tx'') (w' 0) (w' 1) (w' 2) (w' 3)))).iAlls Unit
  (substGroupFormula1 φM' (w 0) ⊓ (Term.equal (w 0) 1).not ⊓
    substGroupFormula1 φM' (w 1) ⊓ (Term.equal (w 1) 1).not ⊓
    substGroupFormula1 φM' (w 2) ⊓ (Term.equal (w 2) 1).not ⊓
    modMemUFormula φM' tu tx' (w 0) (w 1) (w 2) (w 3) ⊓
    modMemUFormula φM' tu tz' (w 0) (w 1) (w 2) (w 3) ⊓
    stepF).iExs (Fin 4)

private noncomputable def modPosPowFormula (φM' : Language.group[[P']].Formula (Fin 1))
    (tu ta₀ : P') {α : Type*} (tz : Language.group[[P']].Term α) :
    Language.group[[P']].Formula α :=
  modPosChainFormula φM' tu ta₀ (groupConstTerm tu α) tz

private noncomputable def modDomFormula (φM' : Language.group[[P']].Formula (Fin 1))
    (tu ta₀ : P') {α : Type*} (tz : Language.group[[P']].Term α) :
    Language.group[[P']].Formula α :=
  modEqTFormula ta₀ tz 1 ⊔ modPosPowFormula φM' tu ta₀ tz ⊔ modPosPowFormula φM' tu ta₀ tz⁻¹

private noncomputable def modPosDvdFormula (φM' : Language.group[[P']].Formula (Fin 1))
    (tu ta₀ : P') {α : Type*} (tx tz : Language.group[[P']].Term α) :
    Language.group[[P']].Formula α :=
  modPosPowFormula φM' tu ta₀ tx ⊓
    modPosPowFormula φM' tu ta₀ tz ⊓
    modPosChainFormula φM' tu ta₀ tx tz

private noncomputable def modExpDvdFormula (φM' : Language.group[[P']].Formula (Fin 1))
    (tu ta₀ : P') {α : Type*} (tx tz : Language.group[[P']].Term α) :
    Language.group[[P']].Formula α :=
  modEqTFormula ta₀ tz 1 ⊔
    modPosDvdFormula φM' tu ta₀ tx tz ⊔
    modPosDvdFormula φM' tu ta₀ tx tz⁻¹ ⊔
    modPosDvdFormula φM' tu ta₀ tx⁻¹ tz ⊔
    modPosDvdFormula φM' tu ta₀ tx⁻¹ tz⁻¹

private noncomputable def modOblongFormula (φM' : Language.group[[P']].Formula (Fin 1))
    (tu ta₀ : P') {α : Type*} (tm tw : Language.group[[P']].Term α) :
    Language.group[[P']].Formula α :=
  let cu := groupConstTerm tu α
  let tm' : Language.group[[P']].Term (α ⊕ Unit) := tm.relabel Sum.inl
  let tw' : Language.group[[P']].Term (α ⊕ Unit) := tw.relabel Sum.inl
  let tz : Language.group[[P']].Term (α ⊕ Unit) := Term.var (Sum.inr ())
  modExpDvdFormula φM' tu ta₀ tm tw ⊓
    modExpDvdFormula φM' tu ta₀ (tm * cu) tw ⊓
    ((modDomFormula φM' tu ta₀ tz).imp
      ((modExpDvdFormula φM' tu ta₀ tm' tz ⊓
        modExpDvdFormula φM' tu ta₀ (tm' * groupConstTerm tu (α ⊕ Unit)) tz).imp
        (modExpDvdFormula φM' tu ta₀ tw' tz))).iAlls Unit ⊓
    modExpDvdFormula φM' tu ta₀ (tm * tm * cu) (tw * tw * tw * tw * cu)

private noncomputable def modMulFormula (φM' : Language.group[[P']].Formula (Fin 1))
    (tu ta₀ : P') :
    Language.group[[P']].Formula ((Fin 2 × Fin 1) ⊕ Fin 1) :=
  let tx' : Language.group[[P']].Term (((Fin 2 × Fin 1) ⊕ Fin 1) ⊕ Fin 3) :=
    Term.var (Sum.inl (Sum.inl (0, 0)))
  let ty' : Language.group[[P']].Term (((Fin 2 × Fin 1) ⊕ Fin 1) ⊕ Fin 3) :=
    Term.var (Sum.inl (Sum.inl (1, 0)))
  let tz' : Language.group[[P']].Term (((Fin 2 × Fin 1) ⊕ Fin 1) ⊕ Fin 3) :=
    Term.var (Sum.inl (Sum.inr 0))
  let tw : Fin 3 → Language.group[[P']].Term (((Fin 2 × Fin 1) ⊕ Fin 1) ⊕ Fin 3) :=
    fun i ↦ Term.var (Sum.inr i)
  ((Formula.iInf fun i : Fin 3 ↦ modDomFormula φM' tu ta₀ (tw i)) ⊓
    modOblongFormula φM' tu ta₀ (tx' * ty') (tw 0) ⊓
    modOblongFormula φM' tu ta₀ tx' (tw 1) ⊓
    modOblongFormula φM' tu ta₀ ty' (tw 2) ⊓
    modEqTFormula ta₀ (tw 0) (tw 1 * tw 2 * tz' * tz')).iExs (Fin 3)

end Formulas

/-! ### Section 5: Main Interpretability Theorem for Definable Module Actions -/

/-- **Main Uniform Interpretability Theorem for Definable Module Actions**:
Suppose a group `G` contains a definable nonzero finitely generated `D`-torsion-free module section
`e : M ↪ G` over a finitely generated integral domain `D` (generated as a subring by `s₀ ⊆ T`) and
a surjective homomorphism `π : G →* T` onto a finitely generated infinite subgroup `T ≤ Dˣ`
implementing conjugation on `e(M)`. Then `(Language.ring, ℤ)` is first-order interpretable with
parameters in `(Language.group, G)`. -/
theorem interpretable_int_of_definable_module_action
    {G : Type*} [Group G]
    {D : Type*} [CommRing D] [IsDomain D]
    (T : Subgroup Dˣ) [Group.FG T] [Infinite T]
    (s₀ : Finset D) (hs₀_sub : ∀ x ∈ s₀, ∃ t ∈ T, (t : D) = x)
    (hs₀_gen : Subring.closure (s₀ : Set D) = ⊤)
    {M : Type*} [AddCommGroup M] [Module D M] [Module.Finite D M]
    [Module.IsTorsionFree D M] [Nontrivial M]
    (e : M → G) (he_inj : Function.Injective e)
    (he_add : ∀ x y : M, e (x + y) = e x * e y)
    (π : G →* T) (hπ_surj : Function.Surjective π)
    (hconj : ∀ (g : G) (m : M), g * e m * g⁻¹ = e (((π g).1 : D) • m))
    (P : Set G) (φM : Language.group[[P]].Formula (Fin 1))
    (hφM : ∀ v : Fin 1 → G, φM.Realize v ↔ v 0 ∈ Set.range e) :
    Interpretable Language.ring ℤ Language.group G := by
  classical
  have he_zero : e 0 = 1 := by
    have h := he_add 0 0
    rw [add_zero] at h
    exact mul_left_cancel (h.symm.trans (mul_one (e 0)).symm)
  have he_neg : ∀ m : M, e (-m) = (e m)⁻¹ := fun m ↦ by
    have h := he_add (-m) m
    rw [neg_add_cancel, he_zero] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  have hcomm_e : ∀ (g : G) (m : M),
      g * e m * g⁻¹ * (e m)⁻¹ = e ((((π g).1 : D) - 1) • m) := fun g m ↦ by
    rw [hconj g m, ← he_neg m, ← he_add, sub_smul, one_smul, sub_eq_add_neg]
  -- Step 1: Obtain u ∈ T with infinite order and pair-divisor finiteness
  obtain ⟨u, hu_inf, hfin_pair⟩ :=
    exists_infiniteOrder_finite_pair_sub_one_dvd T s₀ hs₀_sub hs₀_gen
  obtain ⟨gu, hgu⟩ := hπ_surj u
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : M)
  have hu_zpow_inj : Function.Injective (fun n : ℤ ↦ u ^ n) := by
    intro m n hmn
    dsimp only at hmn
    by_contra hne
    have h1 : u ^ (m - n) = 1 := by rw [zpow_sub, hmn, mul_inv_cancel]
    exact hu_inf (m - n) (sub_ne_zero.mpr hne) h1
  -- Step 2: Enlarge parameter set P to P' containing gu and e a₀
  let P' : Set G := insert gu (insert (e a₀) P)
  have hPP' : P ⊆ P' := fun x hx ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)
  let tu : P' := ⟨gu, Set.mem_insert _ _⟩
  let ta₀ : P' := ⟨e a₀, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
  let φM' : Language.group[[P']].Formula (Fin 1) :=
    (Language.group.lhomWithConstantsMap (Set.inclusion hPP')).onFormula φM
  have hφM' : ∀ v : Fin 1 → G, φM'.Realize v ↔ v 0 ∈ Set.range e := fun v ↦ by
    rw [LHom.realize_onFormula, hφM]
  -- Step 3: Realization semantics of each building-block formula
  have hreal_eqT : ∀ {α : Type} (t₁ t₂ : Language.group[[P']].Term α) (v : α → G),
      (modEqTFormula ta₀ t₁ t₂).Realize v ↔ π (t₁.realize v) = π (t₂.realize v) := by
    intro α t₁ t₂ v
    simp only [modEqTFormula, Formula.realize_equal, TauCeti.Group.realize_coeff_mul,
      TauCeti.Group.realize_coeff_inv, realize_groupConstTerm]
    change t₁.realize v * e a₀ * (t₁.realize v)⁻¹ = t₂.realize v * e a₀ * (t₂.realize v)⁻¹ ↔ _
    rw [hconj, hconj]
    constructor
    · intro h
      have hm := he_inj h
      have hsub : (((π (t₁.realize v)).1 : D) - ((π (t₂.realize v)).1 : D)) • a₀ = 0 := by
        rw [sub_smul, hm, sub_self]
      have hd : ((π (t₁.realize v)).1 : D) = ((π (t₂.realize v)).1 : D) :=
        sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right ha₀)
      exact Subtype.ext (Units.ext hd)
    · intro h; rw [h]
  let F : M → Set T := fun a ↦ {t : T | ∃ b : M, ((t.1 : D) - 1) • b = a}
  have hreal_F : ∀ {α : Type} (t ta : Language.group[[P']].Term α) (v : α → G) (a : M),
      ta.realize v = e a → ((modMemFFormula φM' t ta).Realize v ↔ π (t.realize v) ∈ F a) := by
    intro α t ta v a hta
    simp only [modMemFFormula, Formula.realize_iExs, Formula.realize_inf,
      realize_substGroupFormula1_iff, hφM', Formula.realize_equal,
      TauCeti.Group.realize_coeff_mul, TauCeti.Group.realize_coeff_inv,
      Term.realize_var, Term.realize_relabel, Sum.elim_inr]
    have ht_eq : ∀ b : Unit → G, t.realize (Sum.elim v b ∘ Sum.inl) = t.realize v := fun _ ↦ rfl
    have hta_eq : ∀ b : Unit → G, ta.realize (Sum.elim v b ∘ Sum.inl) = e a := fun _ ↦ hta
    constructor
    · rintro ⟨b, ⟨m, hm⟩, hEq⟩
      rw [ht_eq b, hta_eq b, ← hm, hcomm_e] at hEq
      exact ⟨m, he_inj hEq⟩
    · rintro ⟨m, hm⟩
      refine ⟨fun _ ↦ e m, ⟨m, rfl⟩, ?_⟩
      rw [ht_eq, hta_eq, hcomm_e, hm]
  have hreal_U : ∀ {α : Type} (t ta₁ ta₂ ta₃ ts : Language.group[[P']].Term α) (v : α → G)
      (a₁ a₂ a₃ : M), ta₁.realize v = e a₁ → ta₂.realize v = e a₂ → ta₃.realize v = e a₃ →
      ((modMemUFormula φM' tu t ta₁ ta₂ ta₃ ts).Realize v ↔
        π (t.realize v) ∈ F a₁ ∧ π (t.realize v) * u ∈ F a₁ ∧
        π (t.realize v) * π (ts.realize v) ∈ F a₂ ∧
        π (t.realize v) * π (ts.realize v) * u ∈ F a₃) := by
    intro α t ta₁ ta₂ ta₃ ts v a₁ a₂ a₃ h1 h2 h3
    simp only [modMemUFormula, Formula.realize_inf]
    rw [hreal_F t ta₁ v a₁ h1, hreal_F _ ta₁ v a₁ h1, hreal_F _ ta₂ v a₂ h2,
      hreal_F _ ta₃ v a₃ h3]
    simp only [TauCeti.Group.realize_coeff_mul, realize_groupConstTerm, map_mul]
    have hπu : π (tu : G) = u := hgu
    rw [hπu]
    tauto
  have hreal_posChain_fwd : ∀ {α : Type} (tx tz : Language.group[[P']].Term α) (v : α → G),
      (∀ n : ℤ, n ≠ 0 → (π (tx.realize v)) ^ n ≠ 1) →
      (modPosChainFormula φM' tu ta₀ tx tz).Realize v →
      ∃ k : ℕ, 1 ≤ k ∧ π (tz.realize v) = (π (tx.realize v)) ^ k := by
    intro α tx tz v hx_inf hch
    rw [modPosChainFormula, Formula.realize_iExs] at hch
    obtain ⟨w, hw⟩ := hch
    simp only [Formula.realize_inf, realize_substGroupFormula1_iff, hφM',
      Formula.realize_not, Formula.realize_equal, TauCeti.Group.realize_coeff_one,
      Term.realize_var, Sum.elim_inr] at hw
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a₁, ha₁_eq⟩, ha₁_ne1⟩, ⟨a₂, ha₂_eq⟩⟩, _⟩, ⟨a₃, ha₃_eq⟩⟩, _⟩,
      hxU⟩, hzU⟩, hstep⟩ := hw
    have ha₁_ne : a₁ ≠ 0 := fun h0 ↦ ha₁_ne1 (by rw [← ha₁_eq, h0, he_zero])
    have hw0 : (Term.var (Sum.inr (0 : Fin 4)) : Language.group[[P']].Term (α ⊕ Fin 4)).realize
        (Sum.elim v w) = e a₁ := ha₁_eq.symm
    have hw1 : (Term.var (Sum.inr (1 : Fin 4)) : Language.group[[P']].Term (α ⊕ Fin 4)).realize
        (Sum.elim v w) = e a₂ := ha₂_eq.symm
    have hw2 : (Term.var (Sum.inr (2 : Fin 4)) : Language.group[[P']].Term (α ⊕ Fin 4)).realize
        (Sum.elim v w) = e a₃ := ha₃_eq.symm
    rw [hreal_U _ _ _ _ _ _ a₁ a₂ a₃ hw0 hw1 hw2] at hxU hzU
    set Uset : Set T := {t : T | t ∈ F a₁ ∧ t * u ∈ F a₁ ∧
      t * π (w 3) ∈ F a₂ ∧ t * π (w 3) * u ∈ F a₃}
    have hUset_fin : Uset.Finite := by
      obtain ⟨lam₁, hlam₁⟩ := exists_linearMap_ne_zero (D := D) (M := M) ha₁_ne
      refine (hfin_pair hlam₁).subset ?_
      rintro t ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, _, _⟩
      exact ⟨⟨lam₁ b₁, by rw [← hb₁, map_smul, smul_eq_mul]⟩,
        ⟨lam₁ b₂, by rw [← hb₂, map_smul, smul_eq_mul]⟩⟩
    have hxU' : π (tx.realize v) ∈ Uset := by
      simp only [Term.realize_relabel, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr, Function.comp_def] at hxU
      exact hxU
    have hzU' : π (tz.realize v) ∈ Uset := by
      simp only [Term.realize_relabel, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr, Function.comp_def] at hzU
      exact hzU
    have hstep' : ∀ t ∈ Uset, t ≠ π (tz.realize v) → t * π (tx.realize v) ∈ Uset := by
      intro t htU htz
      obtain ⟨y, rfl⟩ := hπ_surj t
      rw [Formula.realize_iAlls] at hstep
      have hy := hstep (fun _ ↦ y)
      rw [Formula.realize_imp, Formula.realize_imp, Formula.realize_not, hreal_eqT] at hy
      have hw0' : ((Term.var (Sum.inr (0 : Fin 4)) : Language.group[[P']].Term (α ⊕ Fin 4)).relabel
          Sum.inl).realize (Sum.elim (Sum.elim v w) (fun _ : Unit ↦ y)) = e a₁ := ha₁_eq.symm
      have hw1' : ((Term.var (Sum.inr (1 : Fin 4)) : Language.group[[P']].Term (α ⊕ Fin 4)).relabel
          Sum.inl).realize (Sum.elim (Sum.elim v w) (fun _ : Unit ↦ y)) = e a₂ := ha₂_eq.symm
      have hw2' : ((Term.var (Sum.inr (2 : Fin 4)) : Language.group[[P']].Term (α ⊕ Fin 4)).relabel
          Sum.inl).realize (Sum.elim (Sum.elim v w) (fun _ : Unit ↦ y)) = e a₃ := ha₃_eq.symm
      rw [hreal_U _ _ _ _ _ _ a₁ a₂ a₃ hw0' hw1' hw2',
        hreal_U _ _ _ _ _ _ a₁ a₂ a₃ hw0' hw1' hw2'] at hy
      simp only [TauCeti.Group.realize_coeff_mul, map_mul, Term.realize_var, Sum.elim_inr,
        Term.realize_relabel, Function.comp_def, Sum.elim_inl] at hy
      exact hy htU htz
    exact exists_pow_of_finite_closed_chain hUset_fin hx_inf hxU' hzU' hstep'
  have hreal_posChain_bwd : ∀ {α : Type} (tx tz : Language.group[[P']].Term α) (v : α → G)
      {m k : ℕ}, 1 ≤ m → 1 ≤ k →
      π (tx.realize v) = u ^ m → π (tz.realize v) = (u ^ m) ^ k →
      (modPosChainFormula φM' tu ta₀ tx tz).Realize v := by
    intro α tx tz v m k hm hk htx htz
    obtain ⟨a₁, a₂, a₃, s, ha₁, ha₂, ha₃, hseg⟩ :=
      exists_exact_segment_coding (D := D) (M := M) (T := T) hu_inf hfin_pair ha₀ hm hk
    obtain ⟨gs, hgs⟩ := hπ_surj s
    rw [modPosChainFormula, Formula.realize_iExs]
    let w : Fin 4 → G := ![e a₁, e a₂, e a₃, gs]
    refine ⟨w, ?_⟩
    simp only [Formula.realize_inf, realize_substGroupFormula1_iff, hφM',
      Formula.realize_not, Formula.realize_equal, TauCeti.Group.realize_coeff_one,
      Term.realize_var, Sum.elim_inr]
    have hw0 : (Term.var (Sum.inr (0 : Fin 4)) : Language.group[[P']].Term (α ⊕ Fin 4)).realize
        (Sum.elim v w) = e a₁ := rfl
    have hw1 : (Term.var (Sum.inr (1 : Fin 4)) : Language.group[[P']].Term (α ⊕ Fin 4)).realize
        (Sum.elim v w) = e a₂ := rfl
    have hw2 : (Term.var (Sum.inr (2 : Fin 4)) : Language.group[[P']].Term (α ⊕ Fin 4)).realize
        (Sum.elim v w) = e a₃ := rfl
    have hne1 : ∀ a : M, a ≠ 0 → e a ≠ 1 := fun a ha h1 ↦ ha (he_inj (h1.trans he_zero.symm))
    rw [hreal_U _ _ _ _ _ _ a₁ a₂ a₃ hw0 hw1 hw2, hreal_U _ _ _ _ _ _ a₁ a₂ a₃ hw0 hw1 hw2]
    have hπw3 : π (w 3) = s := hgs
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨a₁, rfl⟩, hne1 a₁ ha₁⟩, ⟨a₂, rfl⟩⟩, hne1 a₂ ha₂⟩, ⟨a₃, rfl⟩⟩,
      hne1 a₃ ha₃⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [Term.realize_relabel, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        Function.comp_def, hπw3]
      rw [hseg]
      exact ⟨1, le_rfl, hk, by rw [htx, pow_one]⟩
    · simp only [Term.realize_relabel, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        Function.comp_def, hπw3]
      rw [hseg]
      exact ⟨k, hk, le_rfl, htz⟩
    · rw [Formula.realize_iAlls]
      intro y
      rw [Formula.realize_imp, Formula.realize_imp, Formula.realize_not, hreal_eqT]
      have hw0' : ((Term.var (Sum.inr (0 : Fin 4)) : Language.group[[P']].Term (α ⊕ Fin 4)).relabel
          Sum.inl).realize (Sum.elim (Sum.elim v w) y) = e a₁ := rfl
      have hw1' : ((Term.var (Sum.inr (1 : Fin 4)) : Language.group[[P']].Term (α ⊕ Fin 4)).relabel
          Sum.inl).realize (Sum.elim (Sum.elim v w) y) = e a₂ := rfl
      have hw2' : ((Term.var (Sum.inr (2 : Fin 4)) : Language.group[[P']].Term (α ⊕ Fin 4)).relabel
          Sum.inl).realize (Sum.elim (Sum.elim v w) y) = e a₃ := rfl
      rw [hreal_U _ _ _ _ _ _ a₁ a₂ a₃ hw0' hw1' hw2',
        hreal_U _ _ _ _ _ _ a₁ a₂ a₃ hw0' hw1' hw2']
      intro hyU hyne
      have hyU' : π (y ()) ∈ F a₁ ∧ π (y ()) * u ∈ F a₁ ∧
          π (y ()) * s ∈ F a₂ ∧ π (y ()) * s * u ∈ F a₃ := by
        simpa only [Term.realize_var, Sum.elim_inr, Term.realize_relabel, Function.comp_def,
          Sum.elim_inl, hπw3] using hyU
      obtain ⟨j, hj1, hjk, hyj⟩ := (hseg (π (y ()))).mp hyU'
      have hjlt : j < k := lt_of_le_of_ne hjk fun heq ↦
        hyne (by
          simp only [Term.realize_var, Term.realize_relabel, Sum.elim_inl, Sum.elim_inr,
            Function.comp_def]
          rw [hyj, heq, htz])
      have hnext : π (y () * tx.realize v) ∈ F a₁ ∧ π (y () * tx.realize v) * u ∈ F a₁ ∧
          π (y () * tx.realize v) * s ∈ F a₂ ∧ π (y () * tx.realize v) * s * u ∈ F a₃ := by
        rw [hseg]
        exact ⟨j + 1, Nat.succ_pos j, hjlt, by rw [map_mul, hyj, htx, pow_succ]⟩
      simpa only [TauCeti.Group.realize_coeff_mul, Term.realize_var, Sum.elim_inr,
        Term.realize_relabel, Function.comp_def, Sum.elim_inl, hπw3] using hnext
  have hreal_posPow : ∀ {α : Type} (tz : Language.group[[P']].Term α) (v : α → G),
      (modPosPowFormula φM' tu ta₀ tz).Realize v ↔
        ∃ k : ℕ, 1 ≤ k ∧ π (tz.realize v) = u ^ k := by
    intro α tz v
    have htu_eq : π ((groupConstTerm tu α).realize v) = u := by
      rw [realize_groupConstTerm]; exact hgu
    constructor
    · intro h
      have h1 := hreal_posChain_fwd _ tz v (by rw [htu_eq]; exact hu_inf) h
      simpa only [htu_eq] using h1
    · rintro ⟨k, hk, htz⟩
      exact hreal_posChain_bwd _ tz v le_rfl hk (by rw [htu_eq, pow_one])
        (by rw [pow_one]; exact htz)
  have hreal_dom : ∀ {α : Type} (tz : Language.group[[P']].Term α) (v : α → G),
      (modDomFormula φM' tu ta₀ tz).Realize v ↔ ∃ n : ℤ, π (tz.realize v) = u ^ n := by
    intro α tz v
    simp only [modDomFormula, Formula.realize_sup, hreal_eqT, TauCeti.Group.realize_coeff_one,
      map_one, hreal_posPow, TauCeti.Group.realize_coeff_inv, map_inv]
    constructor
    · rintro ((h0 | ⟨k, _, hk⟩) | ⟨k, _, hk⟩)
      · exact ⟨0, by rw [h0, zpow_zero]⟩
      · exact ⟨(k : ℤ), by rw [hk, zpow_natCast]⟩
      · exact ⟨-(k : ℤ), by rw [zpow_neg, zpow_natCast, ← hk, inv_inv]⟩
    · rintro ⟨n, hn⟩
      rcases lt_trichotomy n 0 with hlt | rfl | hgt
      · right
        refine ⟨(-n).toNat, by omega, ?_⟩
        rw [hn, ← zpow_neg, ← zpow_natCast]
        congr 1; omega
      · exact Or.inl (Or.inl (by rw [hn, zpow_zero]))
      · left; right
        refine ⟨n.toNat, by omega, ?_⟩
        rw [hn, ← zpow_natCast]
        congr 1; omega
  have hreal_posDvd : ∀ {α : Type} (tx tz : Language.group[[P']].Term α) (v : α → G),
      (modPosDvdFormula φM' tu ta₀ tx tz).Realize v ↔
        ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ π (tx.realize v) = u ^ m ∧
          π (tz.realize v) = u ^ n ∧ m ∣ n := by
    intro α tx tz v
    simp only [modPosDvdFormula, Formula.realize_inf, hreal_posPow]
    constructor
    · rintro ⟨⟨⟨m, hm, htx⟩, ⟨n, hn, htz⟩⟩, hch⟩
      have hx_inf : ∀ r : ℤ, r ≠ 0 → (π (tx.realize v)) ^ r ≠ 1 := by
        intro r hr
        rw [htx, ← zpow_natCast, ← zpow_mul]
        exact hu_inf _ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne') hr)
      obtain ⟨k, hk, hzk⟩ := hreal_posChain_fwd tx tz v hx_inf hch
      rw [htz, htx, ← pow_mul] at hzk
      have hmn : (n : ℤ) = ((m * k : ℕ) : ℤ) :=
        hu_zpow_inj (by dsimp only; rw [zpow_natCast, zpow_natCast]; exact hzk)
      exact ⟨m, n, hm, hn, htx, htz, ⟨k, Nat.cast_injective hmn⟩⟩
    · rintro ⟨m, n, hm, hn, htx, htz, ⟨k, hmk⟩⟩
      have hk : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hmk
        omega
      refine ⟨⟨⟨m, hm, htx⟩, ⟨n, hn, htz⟩⟩, ?_⟩
      exact hreal_posChain_bwd tx tz v hm hk htx (by rw [htz, hmk, pow_mul])
  have hreal_expDvd : ∀ {α : Type} (tx tz : Language.group[[P']].Term α) (v : α → G)
      {m n : ℤ}, π (tx.realize v) = u ^ m → π (tz.realize v) = u ^ n →
      ((modExpDvdFormula φM' tu ta₀ tx tz).Realize v ↔ m ∣ n) := by
    intro α tx tz v m n htx htz
    have hpos_iff : ∀ (a b : ℤ),
        (∃ m₀ n₀ : ℕ, 1 ≤ m₀ ∧ 1 ≤ n₀ ∧ u ^ a = u ^ m₀ ∧ u ^ b = u ^ n₀ ∧ m₀ ∣ n₀) ↔
          (0 < a ∧ 0 < b ∧ a ∣ b) := by
      intro a b
      constructor
      · rintro ⟨m₀, n₀, hm₀, hn₀, ha, hb, hdvd⟩
        have ha' : a = (m₀ : ℤ) := hu_zpow_inj (by dsimp only; rw [ha, zpow_natCast])
        have hb' : b = (n₀ : ℤ) := hu_zpow_inj (by dsimp only; rw [hb, zpow_natCast])
        rw [ha', hb']
        exact ⟨Nat.cast_pos.mpr hm₀, Nat.cast_pos.mpr hn₀, Int.ofNat_dvd.mpr hdvd⟩
      · rintro ⟨ha, hb, hdvd⟩
        refine ⟨a.toNat, b.toNat, by omega, by omega, ?_, ?_, ?_⟩
        · rw [← zpow_natCast]; congr 1; omega
        · rw [← zpow_natCast]; congr 1; omega
        · rw [← Int.ofNat_dvd, Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb.le]
          exact hdvd
    simp only [modExpDvdFormula, Formula.realize_sup, hreal_eqT, TauCeti.Group.realize_coeff_one,
      map_one, hreal_posDvd, TauCeti.Group.realize_coeff_inv, map_inv, htx, htz, ← zpow_neg,
      hpos_iff]
    have h0_iff : u ^ n = 1 ↔ n = 0 :=
      ⟨fun h ↦ hu_zpow_inj (h.trans (zpow_zero u).symm), fun h ↦ by rw [h, zpow_zero]⟩
    rw [h0_iff]
    constructor
    · rintro ((((rfl | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩)
      · exact dvd_zero m
      · exact h
      · exact dvd_neg.mp h
      · exact neg_dvd.mp h
      · exact neg_dvd.mp (dvd_neg.mp h)
    · intro hdvd
      by_cases hn0 : n = 0
      · exact Or.inl (Or.inl (Or.inl (Or.inl hn0)))
      · have hm0 : m ≠ 0 := fun h ↦ hn0 (zero_dvd_iff.mp (h ▸ hdvd))
        rcases lt_or_gt_of_ne hm0 with hm_lt | hm_gt <;>
          rcases lt_or_gt_of_ne hn0 with hn_lt | hn_gt
        · exact Or.inr ⟨by omega, by omega, neg_dvd.mpr (dvd_neg.mpr hdvd)⟩
        · exact Or.inl (Or.inr ⟨by omega, hn_gt, neg_dvd.mpr hdvd⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hm_gt, by omega, dvd_neg.mpr hdvd⟩))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hm_gt, hn_gt, hdvd⟩)))
  have hreal_oblong : ∀ {α : Type} (tm tw : Language.group[[P']].Term α) (v : α → G)
      {m w : ℤ}, π (tm.realize v) = u ^ m → π (tw.realize v) = u ^ w →
      ((modOblongFormula φM' tu ta₀ tm tw).Realize v ↔ w = m * (m + 1)) := by
    intro α tm tw v m w hm hw
    have htu_eq : ∀ {β : Type} (v' : β → G), π ((groupConstTerm tu β).realize v') = u :=
      fun _ ↦ by rw [realize_groupConstTerm]; exact hgu
    have hm1 : π ((tm * groupConstTerm tu α).realize v) = u ^ (m + 1) := by
      rw [TauCeti.Group.realize_coeff_mul, map_mul, hm, htu_eq, zpow_add_one]
    have h2m1 : π ((tm * tm * groupConstTerm tu α).realize v) = u ^ (2 * m + 1) := by
      rw [TauCeti.Group.realize_coeff_mul, TauCeti.Group.realize_coeff_mul, map_mul, map_mul,
        hm, htu_eq, two_mul, zpow_add_one, zpow_add]
    have h4w1 : π ((tw * tw * tw * tw * groupConstTerm tu α).realize v) = u ^ (4 * w + 1) := by
      simp only [TauCeti.Group.realize_coeff_mul, map_mul, hw, htu_eq]
      rw [show (4 * w + 1 : ℤ) = w + w + w + w + 1 by ring, zpow_add_one, zpow_add, zpow_add,
        zpow_add]
    simp only [modOblongFormula, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
      hreal_expDvd tm tw v hm hw, hreal_expDvd _ tw v hm1 hw, hreal_expDvd _ _ v h2m1 h4w1,
      BaumslagSolitarOne.eq_mul_add_one_iff]
    refine ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, fun z hmz hm1z ↦ ?_, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, fun gz hdom ↦ ?_⟩, h4⟩⟩
    · obtain ⟨gz0, hgz0⟩ := hπ_surj (u ^ z)
      have hall := h3 (fun _ : Unit ↦ gz0)
      have hdom : (modDomFormula φM' tu ta₀ (Term.var (Sum.inr ()))).Realize
          (Sum.elim v (fun _ : Unit ↦ gz0)) := by
        rw [hreal_dom]; exact ⟨z, hgz0⟩
      have htm' : π ((tm.relabel (Sum.inl : α → α ⊕ Unit)).realize
          (Sum.elim v (fun _ : Unit ↦ gz0))) = u ^ m := by
        simpa only [Term.realize_relabel, Sum.elim_inl, Function.comp_def] using hm
      have htw' : π ((tw.relabel (Sum.inl : α → α ⊕ Unit)).realize
          (Sum.elim v (fun _ : Unit ↦ gz0))) = u ^ w := by
        simpa only [Term.realize_relabel, Sum.elim_inl, Function.comp_def] using hw
      have htm1' : π ((tm.relabel (Sum.inl : α → α ⊕ Unit) *
          groupConstTerm tu (α ⊕ Unit)).realize (Sum.elim v (fun _ : Unit ↦ gz0))) =
            u ^ (m + 1) := by
        rw [TauCeti.Group.realize_coeff_mul, map_mul, htm', htu_eq, zpow_add_one]
      have htz' : π ((Term.var (Sum.inr ()) : Language.group[[P']].Term (α ⊕ Unit)).realize
          (Sum.elim v (fun _ : Unit ↦ gz0))) = u ^ z := hgz0
      have hres := hall hdom
      rw [hreal_expDvd _ _ _ htm' htz', hreal_expDvd _ _ _ htm1' htz',
        hreal_expDvd _ _ _ htw' htz'] at hres
      exact hres ⟨hmz, hm1z⟩
    · obtain ⟨z, hz⟩ := (hreal_dom _ _).mp hdom
      have htm' : π ((tm.relabel (Sum.inl : α → α ⊕ Unit)).realize (Sum.elim v gz)) = u ^ m := by
        simpa only [Term.realize_relabel, Sum.elim_inl, Function.comp_def] using hm
      have htw' : π ((tw.relabel (Sum.inl : α → α ⊕ Unit)).realize (Sum.elim v gz)) = u ^ w := by
        simpa only [Term.realize_relabel, Sum.elim_inl, Function.comp_def] using hw
      have htm1' : π ((tm.relabel (Sum.inl : α → α ⊕ Unit) *
          groupConstTerm tu (α ⊕ Unit)).realize (Sum.elim v gz)) = u ^ (m + 1) := by
        rw [TauCeti.Group.realize_coeff_mul, map_mul, htm', htu_eq, zpow_add_one]
      rw [hreal_expDvd _ _ _ htm' hz, hreal_expDvd _ _ _ htm1' hz, hreal_expDvd _ _ _ htw' hz]
      exact fun ⟨hmz, hm1z⟩ ↦ h3 z hmz hm1z
  -- Step 4: Assemble the 1-dimensional interpretation of (Language.ring, ℤ) in (Language.group, G)
  let domF : Language.group[[P']].Formula (Fin 1) := modDomFormula φM' tu ta₀ (Term.var 0)
  let eqF : Language.group[[P']].Formula (Fin 1 ⊕ Fin 1) :=
    modEqTFormula ta₀ (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0))
  let coord : {v : Fin 1 → G // domF.Realize v} → ℤ :=
    fun x ↦ ((hreal_dom (Term.var 0) x.1).mp x.2).choose
  have hcoord_spec : ∀ x : {v : Fin 1 → G // domF.Realize v}, π (x.1 0) = u ^ (coord x) :=
    fun x ↦ ((hreal_dom (Term.var 0) x.1).mp x.2).choose_spec
  have hcoord_surj : Function.Surjective coord := fun n ↦ by
    refine ⟨⟨fun _ ↦ gu ^ n, (hreal_dom (Term.var 0) _).mpr
      ⟨n, by rw [Term.realize_var, map_zpow, hgu]⟩⟩, ?_⟩
    apply hu_zpow_inj
    have h1 := hcoord_spec ⟨fun _ ↦ gu ^ n, (hreal_dom (Term.var 0) _).mpr
      ⟨n, by rw [Term.realize_var, map_zpow, hgu]⟩⟩
    simpa only [map_zpow, hgu] using h1.symm
  have heq_iff : ∀ x y : {v : Fin 1 → G // domF.Realize v},
      eqF.Realize (Sum.elim x.1 y.1) ↔ coord x = coord y := fun x y ↦ by
    rw [hreal_eqT]
    change π (x.1 0) = π (y.1 0) ↔ coord x = coord y
    rw [hcoord_spec x, hcoord_spec y]
    exact hu_zpow_inj.eq_iff
  let funF : ∀ {l : ℕ}, Language.ring.Functions l →
      Language.group[[P']].Formula ((Fin l × Fin 1) ⊕ Fin 1)
    | _, .add => modEqTFormula ta₀
        (Term.var (Sum.inl (0, 0)) * Term.var (Sum.inl (1, 0))) (Term.var (Sum.inr 0))
    | _, .mul => modMulFormula φM' tu ta₀
    | _, .neg => modEqTFormula ta₀ (Term.var (Sum.inl (0, 0)))⁻¹ (Term.var (Sum.inr 0))
    | _, .zero => modEqTFormula ta₀ 1 (Term.var (Sum.inr 0))
    | _, .one => modEqTFormula ta₀ (groupConstTerm tu _) (Term.var (Sum.inr 0))
  have hfun_iff : ∀ {l : ℕ} (f : Language.ring.Functions l)
      (x : Fin l → {v : Fin 1 → G // domF.Realize v})
      (y : {v : Fin 1 → G // domF.Realize v}),
      (funF f).Realize (Sum.elim (fun p : Fin l × Fin 1 ↦ (x p.1).1 p.2) y.1) ↔
        Structure.funMap f (fun i ↦ coord (x i)) = coord y := by
    intro l f x y
    cases f with
    | add =>
      rw [hreal_eqT]
      simp only [TauCeti.Group.realize_coeff_mul, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        map_mul, hcoord_spec, ← zpow_add, FirstOrder.Ring.CompatibleRing.funMap_add]
      exact hu_zpow_inj.eq_iff
    | neg =>
      rw [hreal_eqT]
      simp only [TauCeti.Group.realize_coeff_inv, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        map_inv, hcoord_spec, ← zpow_neg, FirstOrder.Ring.CompatibleRing.funMap_neg]
      exact hu_zpow_inj.eq_iff
    | zero =>
      rw [hreal_eqT]
      simp only [TauCeti.Group.realize_coeff_one, Term.realize_var, Sum.elim_inr,
        map_one, hcoord_spec, FirstOrder.Ring.CompatibleRing.funMap_zero]
      rw [← zpow_zero u]
      exact hu_zpow_inj.eq_iff
    | one =>
      rw [hreal_eqT]
      simp only [realize_groupConstTerm, Term.realize_var, Sum.elim_inr,
        hcoord_spec, FirstOrder.Ring.CompatibleRing.funMap_one]
      have h1 : π (tu : G) = u ^ (1 : ℤ) := by rw [zpow_one]; exact hgu
      rw [h1]
      exact hu_zpow_inj.eq_iff
    | mul =>
      rw [FirstOrder.Ring.CompatibleRing.funMap_mul]
      set mx : ℤ := coord (x 0)
      set my : ℤ := coord (x 1)
      set mz : ℤ := coord y
      let v₀ := Sum.elim (fun p : Fin 2 × Fin 1 ↦ (x p.1).1 p.2) y.1
      have htx' : ∀ w : Fin 3 → G,
          π ((Term.var (Sum.inl (Sum.inl (0, 0))) : Language.group[[P']].Term _).realize
            (Sum.elim v₀ w)) = u ^ mx := fun _ ↦ hcoord_spec (x 0)
      have hty' : ∀ w : Fin 3 → G,
          π ((Term.var (Sum.inl (Sum.inl (1, 0))) : Language.group[[P']].Term _).realize
            (Sum.elim v₀ w)) = u ^ my := fun _ ↦ hcoord_spec (x 1)
      have hxy' : ∀ w : Fin 3 → G,
          π ((Term.var (Sum.inl (Sum.inl (0, 0))) * Term.var (Sum.inl (Sum.inl (1, 0))) :
            Language.group[[P']].Term _).realize (Sum.elim v₀ w)) = u ^ (mx + my) := fun w ↦ by
        rw [TauCeti.Group.realize_coeff_mul, map_mul, htx' w, hty' w, ← zpow_add]
      change (modMulFormula φM' tu ta₀).Realize v₀ ↔ mx * my = mz
      rw [modMulFormula, Formula.realize_iExs]
      constructor
      · rintro ⟨w, hw⟩
        simp only [Formula.realize_inf, Formula.realize_iInf] at hw
        obtain ⟨⟨⟨⟨hdom, h0⟩, h1⟩, h2⟩, heq⟩ := hw
        have hw_ex : ∀ i : Fin 3, ∃ n : ℤ, π (w i) = u ^ n := fun i ↦ (hreal_dom _ _).mp (hdom i)
        choose mw hmw using hw_ex
        have hmw_t : ∀ i : Fin 3,
            π ((Term.var (Sum.inr i) : Language.group[[P']].Term _).realize (Sum.elim v₀ w)) =
              u ^ mw i := fun i ↦ hmw i
        have hm0 := (hreal_oblong _ _ _ (hxy' w) (hmw_t 0)).mp h0
        have hm1 := (hreal_oblong _ _ _ (htx' w) (hmw_t 1)).mp h1
        have hm2 := (hreal_oblong _ _ _ (hty' w) (hmw_t 2)).mp h2
        rw [hreal_eqT] at heq
        simp only [v₀, TauCeti.Group.realize_coeff_mul, Term.realize_var, Sum.elim_inr,
          Sum.elim_inl, map_mul, hmw, hcoord_spec y, ← zpow_add] at heq
        have hsum : mw 0 = mw 1 + mw 2 + mz + mz := hu_zpow_inj heq
        nlinarith
      · intro hmul
        let mw : Fin 3 → ℤ := ![(mx + my) * (mx + my + 1), mx * (mx + 1), my * (my + 1)]
        let w : Fin 3 → G := fun i ↦ gu ^ (mw i)
        have hmw : ∀ i : Fin 3, π (w i) = u ^ (mw i) := fun i ↦ by
          simp only [w, map_zpow, hgu]
        have hmw_t : ∀ i : Fin 3,
            π ((Term.var (Sum.inr i) : Language.group[[P']].Term _).realize (Sum.elim v₀ w)) =
              u ^ mw i := fun i ↦ hmw i
        refine ⟨w, ?_⟩
        simp only [Formula.realize_inf, Formula.realize_iInf]
        refine ⟨⟨⟨⟨fun i ↦ (hreal_dom _ _).mpr ⟨mw i, hmw i⟩,
          (hreal_oblong _ _ _ (hxy' w) (hmw_t 0)).mpr rfl⟩,
          (hreal_oblong _ _ _ (htx' w) (hmw_t 1)).mpr rfl⟩,
          (hreal_oblong _ _ _ (hty' w) (hmw_t 2)).mpr rfl⟩, ?_⟩
        rw [hreal_eqT]
        simp only [v₀, TauCeti.Group.realize_coeff_mul, Term.realize_var, Sum.elim_inr,
          Sum.elim_inl, map_mul, hmw, hcoord_spec y, ← zpow_add]
        congr 1
        change (mx + my) * (mx + my + 1) = mx * (mx + 1) + my * (my + 1) + mz + mz
        rw [← hmul]; ring
  exact Interpretable.of_isInterpretableIn
    ⟨Interpretation.ofAtomic 1 domF eqF coord hcoord_surj heq_iff funF hfun_iff
      (fun R ↦ Empty.elim R) (fun R ↦ Empty.elim R)⟩

end Group
