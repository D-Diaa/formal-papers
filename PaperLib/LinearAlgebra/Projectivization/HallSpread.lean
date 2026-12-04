/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.LinearSet.BaerInvolution
public import PaperLib.LinearAlgebra.Projectivization.OppositeRegulus

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import PaperLib.LinearAlgebra.Projectivization.SubspaceParallelism

/-!
# Regular Spreads, Bruck–Bose Regulus Switching, and Hall Spreads in $\mathrm{PG}(3, F)$

This module develops semilinear invariance and geometric characterizations of regular spreads and
reguli in $\mathrm{PG}(3, F)$, the Segre–Lunardon regularity theorem, Bruck–Bose Hall spreads via
regulus switching, non-regularity of Hall spreads for $|F| \ge 3$, and an explicit finite witness
over `ZMod 3`.

## Main definitions

* `Projectivization.switchRegulus`: replacing a regulus `R` inside a spread `S` by its opposite
  regulus `oppositeRegulus R`, with `Projectivization.switchRegulus_def` and
  `Projectivization.mem_switchRegulus_iff`.

## Main results

* `Projectivization.IsRegulus.map_semilinearEquiv`,
  `Projectivization.IsRegularSpread.map_semilinearEquiv`: transport of axiomatic reguli and
  regular spreads along semilinear equivalences.
* `Projectivization.isRegularSpread_two_iff`: over a finite field `F`, a family `S` of
  `2`-subspaces is a regular `1`-spread if and only if `S` is a `2`-spread in `dim_F V = 4` and
  every `2`-subspace `L ∉ S` meets `S` in a regulus.
* `Projectivization.disjoint_oppositeRegulus_of_subset`, `Projectivization.isSpread_switchRegulus`,
  `Projectivization.switchRegulus_inter_self`,
  `Projectivization.ncard_inter_le_two_of_isRegulus_ne`: disjointness of `S` and
  `oppositeRegulus R`, preservation of `1`-spreads under regulus switching, exact intersection
  `switchRegulus S R ∩ S = S \ R`, and the intersection bound `|(R₁ ∩ R₂)| ≤ 2` for distinct
  reguli.
* `Projectivization.isRegularSpread_segreSpread`: every Segre–Lunardon spread
  `segreSpread σ τ ℓ` in `dim_E V = 4` is a regular `1`-spread (without finiteness hypotheses).
* `Projectivization.not_isRegularSpread_switchRegulus`: switching a regulus inside a regular
  `1`-spread over a finite field with `3 ≤ Nat.card F` produces a non-regular spread.
* `Projectivization.exists_hallSpread_zmod_three`: concrete witness on `Fin 4 → ZMod 3`.

## References

* R. H. Bruck and R. C. Bose, *The construction of translation planes from projective spaces*,
  J. Algebra **1** (1964), 85–102, DOI `10.1016/0021-8693(64)90010-9`.
* P. Dembowski, *Finite Geometries*, Springer, 1968, DOI `10.1007/978-3-642-62012-6`.
* J. W. P. Hirschfeld, *Finite Projective Spaces of Three Dimensions*, Oxford University Press,
  1986.
* G. Lunardon, *Normal spreads*, Geom. Dedicata **75** (1999), 245–261.
* B. Segre, *Teoria di Galois, fibrazioni proiettive e geometrie non desarguesiane*, Ann. Mat.
  Pura Appl. **64** (1964), 1–76.

## Tags

projective space, spread, regulus, regular spread, Hall spread, Segre-Lunardon spread
-/

public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

/-! ### 1. Semilinear Transport of Reguli and Regular Spreads -/

section SemilinearTransport

variable {F K V W : Type*} [Field F] [Field K] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module K W]

private lemma map_symm_map_semilinear {σ : F →+* K} {σ' : K →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : V ≃ₛₗ[σ] W) (L : Submodule F V) :
    (L.map e.toLinearMap).map e.symm.toLinearMap = L := by
  ext x; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ (e.symm_apply_apply u ▸ h) ▸ hu,
    fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩

private lemma map_semilinear_injective {σ : F →+* K} {σ' : K →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : V ≃ₛₗ[σ] W) :
    Function.Injective (Submodule.map e.toLinearMap) := fun L₁ L₂ h ↦ by
  rw [← map_symm_map_semilinear e L₁, ← map_symm_map_semilinear e L₂, h]

private lemma finrank_map_semilinearEquiv {σ : F →+* K} {σ' : K →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : V ≃ₛₗ[σ] W) (L : Submodule F V) :
    Module.finrank K (L.map e.toLinearMap) = Module.finrank F L := by
  have heq : (IsCollineation.semilinearMapEquiv e).subspaceOrderIso L.projectivization =
      (L.map e.toLinearMap).projectivization := by
    apply SetLike.ext; intro p
    induction p using Projectivization.ind with | h w hw =>
    rw [IsCollineation.mem_subspaceOrderIso_iff, semilinearMapEquiv_symm, semilinearMapEquiv_mk,
      Submodule.mk_mem_projectivization_iff, Submodule.mk_mem_projectivization_iff,
      Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨fun hwL ↦ ⟨e.symm w, hwL, e.apply_symm_apply w⟩,
      fun ⟨u, hu, huw⟩ ↦ by simpa [← huw] using hu⟩
  by_cases hfin : Module.Finite F L
  · have _ : Module.Finite F L.projectivization.submodule := by
      rwa [Subspace.submodule.apply_symm_apply]
    have h := (IsCollineation.semilinearMapEquiv e).finrank_subspaceOrderIso L.projectivization
    rwa [heq, Subspace.submodule.apply_symm_apply, Subspace.submodule.apply_symm_apply] at h
  · have hnot : ¬ Module.Finite K (L.map e.toLinearMap) := fun hM ↦ hfin <| by
      have h1 : Module.Finite K ((L.map e.toLinearMap).projectivization).submodule := by
        rwa [Subspace.submodule.apply_symm_apply]
      rw [← heq, (IsCollineation.semilinearMapEquiv e).finite_subspaceOrderIso_iff,
        Subspace.submodule.apply_symm_apply] at h1
      exact h1
    let _ : Module.Free F L := Module.Free.of_divisionRing F L
    let _ : Module.Free K ↥(L.map e.toLinearMap) := Module.Free.of_divisionRing K _
    rw [Module.finrank_of_not_finite hnot, Module.finrank_of_not_finite hfin]

private lemma finrank_ambient_eq_of_semilinearEquiv {σ : F →+* K} {σ' : K →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : V ≃ₛₗ[σ] W) :
    Module.finrank K W = Module.finrank F V := by
  have htop : (⊤ : Submodule F V).map e.toLinearMap = ⊤ := by
    rw [Submodule.eq_top_iff']; intro w
    exact ⟨e.symm w, trivial, e.apply_symm_apply w⟩
  have h := finrank_map_semilinearEquiv e ⊤
  rwa [htop, finrank_top, finrank_top] at h

private lemma not_disjoint_map_semilinearEquiv_iff {σ : F →+* K} {σ' : K →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : V ≃ₛₗ[σ] W) (A B : Submodule F V) :
    ¬ Disjoint (A.map e.toLinearMap) (B.map e.toLinearMap) ↔ ¬ Disjoint A B := by
  refine not_congr ⟨fun hdisj ↦ ?_, fun hdisj ↦ ?_⟩
  · rw [Submodule.disjoint_def] at hdisj ⊢
    intro v hvA hvB
    exact e.injective (by simpa using hdisj (e v) ⟨v, hvA, rfl⟩ ⟨v, hvB, rfl⟩)
  · rw [Submodule.disjoint_def] at hdisj ⊢
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have ha' : a = b := e.injective hab.symm; subst ha'
    simp [hdisj a ha hb]

private lemma map_semilinearEquiv_regulusMember {σ : F →+* K} {σ' : K →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : V ≃ₛₗ[σ] W)
    (U₁ U₂ U₃ : Submodule F V) (c : F) :
    (regulusMember U₁ U₂ U₃ c).map e.toLinearMap =
      regulusMember (U₁.map e.toLinearMap) (U₂.map e.toLinearMap)
        (U₃.map e.toLinearMap) (σ c) := by
  ext w
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_regulusMember_iff]
  constructor
  · rintro ⟨v, ⟨u₁, hu₁, u₂, hu₂, rfl, hu₃⟩, rfl⟩
    exact ⟨e u₁, ⟨u₁, hu₁, rfl⟩, e u₂, ⟨u₂, hu₂, rfl⟩,
      by simp [e.map_smulₛₗ], ⟨u₁ + u₂, hu₃, map_add _ _ _⟩⟩
  · rintro ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, rfl, v₃, hv₃, hv₃_eq⟩
    have heq : u₁ + u₂ = v₃ := e.injective (by simpa [map_add] using hv₃_eq.symm)
    exact ⟨u₁ + c • u₂, ⟨u₁, hu₁, u₂, hu₂, rfl, heq ▸ hv₃⟩, by simp [e.map_smulₛₗ]⟩

private lemma map_semilinearEquiv_regulusOfThree {σ : F →+* K} {σ' : K →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : V ≃ₛₗ[σ] W) (U₁ U₂ U₃ : Submodule F V) :
    (Submodule.map e.toLinearMap) '' regulusOfThree U₁ U₂ U₃ =
      regulusOfThree (U₁.map e.toLinearMap) (U₂.map e.toLinearMap) (U₃.map e.toLinearMap) := by
  ext M
  simp only [Set.mem_image, mem_regulusOfThree_iff]
  constructor
  · rintro ⟨_, rfl | ⟨c, rfl⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨σ c, (map_semilinearEquiv_regulusMember e U₁ U₂ U₃ c).symm⟩
  · rintro (rfl | ⟨c, rfl⟩)
    · exact ⟨U₂, Or.inl rfl, rfl⟩
    · refine ⟨regulusMember U₁ U₂ U₃ (σ' c), Or.inr ⟨σ' c, rfl⟩, ?_⟩
      rw [map_semilinearEquiv_regulusMember, RingHomInvPair.comp_apply_eq₂]

/-- Transport of `IsRegulus` along a semilinear equivalence. -/
theorem IsRegulus.map_semilinearEquiv {σ : F →+* K} {σ' : K →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] {t : ℕ} {R : Set (Submodule F V)}
    (hR : IsRegulus t R) (e : V ≃ₛₗ[σ] W) :
    IsRegulus t ((Submodule.map e.toLinearMap) '' R) := by
  let eF : F ≃ K :=
    ⟨σ, σ', fun _ ↦ RingHomInvPair.comp_apply_eq, fun _ ↦ RingHomInvPair.comp_apply_eq₂⟩
  have hfinF : Finite F := hR.2.2.2.2.2
  have hfinK : Finite K := Finite.of_equiv F eF
  rw [isRegulus_iff]
  refine ⟨hR.1.map_semilinearEquiv e, hR.2.1,
    by rw [finrank_ambient_eq_of_semilinearEquiv e, hR.2.2.1],
    by rw [Set.ncard_image_of_injective R (map_semilinear_injective e), hR.2.2.2.1,
      Nat.card_congr eF], ?_, hfinK⟩
  intro L' hL' ⟨W₁, hW₁, W₂, hW₂, W₃, hW₃, h12, h13, h23, hm₁, hm₂, hm₃⟩ W₀ hW₀
  rcases hW₁ with ⟨U₁, hU₁, rfl⟩
  rcases hW₂ with ⟨U₂, hU₂, rfl⟩
  rcases hW₃ with ⟨U₃, hU₃, rfl⟩
  rcases hW₀ with ⟨U₀, hU₀, rfl⟩
  let L : Submodule F V := L'.map e.symm.toLinearMap
  have hL_eq : L.map e.toLinearMap = L' := map_symm_map_semilinear e.symm L'
  have hL : Module.finrank F L = 2 := by rw [finrank_map_semilinearEquiv, hL']
  rw [← hL_eq] at hm₁ hm₂ hm₃ ⊢
  rw [not_disjoint_map_semilinearEquiv_iff] at hm₁ hm₂ hm₃ ⊢
  exact hR.2.2.2.2.1 L hL ⟨U₁, hU₁, U₂, hU₂, U₃, hU₃,
    fun h ↦ h12 (congrArg (Submodule.map e.toLinearMap) h),
    fun h ↦ h13 (congrArg (Submodule.map e.toLinearMap) h),
    fun h ↦ h23 (congrArg (Submodule.map e.toLinearMap) h), hm₁, hm₂, hm₃⟩ U₀ hU₀

/-- Transport of `IsRegularSpread` along a semilinear equivalence. -/
theorem IsRegularSpread.map_semilinearEquiv {σ : F →+* K} {σ' : K →+* F}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] {t : ℕ} {S : Set (Submodule F V)}
    (hS : IsRegularSpread t S) (e : V ≃ₛₗ[σ] W) :
    IsRegularSpread t ((Submodule.map e.toLinearMap) '' S) := by
  rw [isRegularSpread_iff]
  refine ⟨hS.1.map_semilinearEquiv e, hS.2.1,
    by rw [finrank_ambient_eq_of_semilinearEquiv e, hS.2.2.1], ?_⟩
  rintro _ _ _ ⟨U₁, hU₁, rfl⟩ ⟨U₂, hU₂, rfl⟩ ⟨U₃, hU₃, rfl⟩ h12 h13 h23
  rw [← map_semilinearEquiv_regulusOfThree e U₁ U₂ U₃]
  exact Set.image_mono (hS.2.2.2 hU₁ hU₂ hU₃
    (fun h ↦ h12 (congrArg (Submodule.map e.toLinearMap) h))
    (fun h ↦ h13 (congrArg (Submodule.map e.toLinearMap) h))
    (fun h ↦ h23 (congrArg (Submodule.map e.toLinearMap) h)))

end SemilinearTransport

private lemma exists_three_mem_of_three_le_ncard {α : Type*} {s : Set α} (hs : 3 ≤ s.ncard) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (s := s) (by omega)
  have hc1 : 2 ≤ (s \ {a}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (s := s \ {a}) (by omega)
  have hc2 : 1 ≤ ((s \ {a}) \ {b}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hb]; omega
  obtain ⟨c, hc⟩ := Set.nonempty_of_ncard_ne_zero (s := (s \ {a}) \ {b}) (by omega)
  exact ⟨a, ha, b, hb.1, c, hc.1.1, Ne.symm hb.2, Ne.symm hc.1.2, Ne.symm hc.2⟩

/-! ### 2. Geometric Characterization of Regular 1-Spreads -/

section RegularSpreadTwo

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

private lemma ncard_submodule_sdiff_zero [Finite V] (M : Submodule F V) :
    ((M : Set V) \ {0}).ncard = Nat.card F ^ Module.finrank F M - 1 := by
  let _ : Finite M := Subtype.finite
  rw [Set.ncard_sdiff_singleton_of_mem (M.zero_mem : (0 : V) ∈ (M : Set V)),
    ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, Module.natCard_eq_pow_finrank (K := F)]

private lemma ncard_meet_of_isSpread_two (hV : Module.finrank F V = 4)
    {S : Set (Submodule F V)} (hS : IsSpread 2 S) {L : Submodule F V}
    (hL : Module.finrank F L = 2) (hLnot : L ∉ S) :
    {U ∈ S | ¬ Disjoint L U}.ncard = Nat.card F + 1 := by
  classical
  have _ : FiniteDimensional F V :=
    Module.finite_of_finrank_eq_succ (show Module.finrank F V = 3 + 1 from hV)
  let _ : Finite V := Module.finite_of_finite F
  let _ : Finite (Submodule F V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let R : Set (Submodule F V) := {U ∈ S | ¬ Disjoint L U}
  have hRfin : R.Finite := Set.toFinite R
  -- Step 1: Every `U ∈ R` meets `L` in a `1`-dimensional subspace.
  have hdim_one : ∀ U ∈ R, Module.finrank F ↥(L ⊓ U) = 1 := fun U hUR ↦ by
    have hUS := hUR.1
    have hmeet := hUR.2
    have hUdim := hS.1.1 U hUS
    have hne : L ≠ U := fun h ↦ hLnot (h ▸ hUS)
    have hpos : 0 < Module.finrank F ↥(L ⊓ U) := by
      have hne_bot : L ⊓ U ≠ ⊥ := fun h0 ↦ hmeet (disjoint_iff.mpr h0)
      have hlt_dim := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hne_bot)
      rwa [finrank_bot] at hlt_dim
    have hle : Module.finrank F ↥(L ⊓ U) ≤ 2 := hL ▸ Submodule.finrank_mono inf_le_left
    have hne2 : Module.finrank F ↥(L ⊓ U) ≠ 2 := fun h2 ↦ by
      have h1 : L ⊓ U = L := Submodule.eq_of_le_of_finrank_eq inf_le_left (h2.trans hL.symm)
      have h2' : L ⊓ U = U := Submodule.eq_of_le_of_finrank_eq inf_le_right (h2.trans hUdim.symm)
      exact hne (h1.symm.trans h2')
    omega
  -- Step 2: The nonzero vectors of `L` are partitioned by `((L ⊓ U : Set V) \ {0})` for `U ∈ R`.
  have hcov : ((L : Set V) \ {0}) =
      ⋃ U ∈ R, ((L ⊓ U : Submodule F V) : Set V) \ {0} := by
    ext v
    simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, Set.mem_iUnion,
      Submodule.mem_inf, exists_prop]
    refine ⟨fun ⟨hvL, hv0⟩ ↦ ?_, fun ⟨_, _, ⟨hvL, _⟩, hv0⟩ ↦ ⟨hvL, hv0⟩⟩
    obtain ⟨U, hUS, hvU⟩ := hS.2 v hv0
    have hmeet : ¬ Disjoint L U := fun hd ↦ hv0 (Submodule.disjoint_def.mp hd v hvL hvU)
    exact ⟨U, ⟨hUS, hmeet⟩, ⟨hvL, hvU⟩, hv0⟩
  have hdisj : R.PairwiseDisjoint (fun U ↦ ((L ⊓ U : Submodule F V) : Set V) \ {0}) := by
    intro U₁ hU₁ U₂ hU₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro v ⟨⟨_, hv₁⟩, hv0⟩ ⟨⟨_, hv₂⟩, _⟩
    exact hv0 (Submodule.disjoint_def.mp (hS.1.2 hU₁.1 hU₂.1 hne) v hv₁ hv₂)
  -- Step 3: Count nonzero vectors on both sides and cancel `|F| - 1 > 0`.
  have hcard_union : ((L : Set V) \ {0}).ncard = R.ncard * (Nat.card F - 1) := by
    rw [hcov, hRfin.ncard_biUnion (fun _ _ ↦ Set.toFinite _) hdisj,
      finsum_mem_eq_finite_toFinset_sum _ hRfin]
    have hterm : ∀ U ∈ hRfin.toFinset,
        (((L ⊓ U : Submodule F V) : Set V) \ {0}).ncard = Nat.card F - 1 := fun U hU ↦ by
      rw [ncard_submodule_sdiff_zero, hdim_one U (hRfin.mem_toFinset.mp hU), pow_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card R hRfin]
  rw [ncard_submodule_sdiff_zero, hL] at hcard_union
  have hfac : Nat.card F ^ 2 - 1 = (Nat.card F + 1) * (Nat.card F - 1) := by
    rw [← one_pow 2, Nat.sq_sub_sq, one_pow]
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hpos : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt hq
  exact Nat.eq_of_mul_eq_mul_right hpos (hcard_union.symm.trans hfac)

/-- **Geometric characterization of regular `1`-spreads**: over a finite field `F`, a set `S`
of `2`-subspaces of `V` is a regular `1`-spread if and only if `S` is a `2`-spread in dimension `4`
and every `2`-subspace `L ∉ S` meets `S` in the lines of a regulus. -/
theorem isRegularSpread_two_iff {S : Set (Submodule F V)} :
    IsRegularSpread 2 S ↔
      IsSpread 2 S ∧ Module.finrank F V = 4 ∧
        ∀ L : Submodule F V, Module.finrank F L = 2 → L ∉ S →
          IsRegulus 2 {U ∈ S | ¬ Disjoint L U} := by
  classical
  constructor
  · intro hS
    rcases isRegularSpread_iff.mp hS with ⟨hSp, _, hV, hreg⟩
    have hV4 : Module.finrank F V = 4 := by omega
    have _ : FiniteDimensional F V :=
      Module.finite_of_finrank_eq_succ (show Module.finrank F V = 3 + 1 from hV4)
    let _ : Finite V := Module.finite_of_finite F
    refine ⟨hSp, hV4, fun L hL hLnot ↦ ?_⟩
    -- Step 1: Count `R_L` (`|F| + 1 ≥ 3`) and pick three distinct members `U₁, U₂, U₃ ∈ R_L`.
    let R_L : Set (Submodule F V) := {U ∈ S | ¬ Disjoint L U}
    have hcard : R_L.ncard = Nat.card F + 1 := ncard_meet_of_isSpread_two hV4 hSp hL hLnot
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    obtain ⟨U₁, hU₁, U₂, hU₂, U₃, hU₃, h12, h13, h23⟩ :=
      exists_three_mem_of_three_le_ncard (s := R_L) (by omega)
    -- Step 2: By regularity, `regulusOfThree U₁ U₂ U₃ ⊆ S`; show it lies inside `R_L`.
    have hReg : IsRegulus 2 (regulusOfThree U₁ U₂ U₃) :=
      isRegulus_regulusOfThree le_rfl hV (hSp.1.1 U₁ hU₁.1) (hSp.1.1 U₂ hU₂.1)
        (hSp.1.1 U₃ hU₃.1) (hSp.1.2 hU₁.1 hU₂.1 h12) (hSp.1.2 hU₁.1 hU₃.1 h13)
        (hSp.1.2 hU₂.1 hU₃.1 h23)
    have hRsubS : regulusOfThree U₁ U₂ U₃ ⊆ S := hreg hU₁.1 hU₂.1 hU₃.1 h12 h13 h23
    have hmU₁ : U₁ ∈ regulusOfThree U₁ U₂ U₃ :=
      mem_regulusOfThree_self_left (sup_eq_top_of_disjoint_of_finrank_eq hV (hSp.1.1 U₂ hU₂.1)
        (hSp.1.1 U₃ hU₃.1) (hSp.1.2 hU₂.1 hU₃.1 h23) ▸ le_top)
    have hmU₂ : U₂ ∈ regulusOfThree U₁ U₂ U₃ := mem_regulusOfThree_self_mid U₁ U₂ U₃
    have hmU₃ : U₃ ∈ regulusOfThree U₁ U₂ U₃ :=
      mem_regulusOfThree_self_right (sup_eq_top_of_disjoint_of_finrank_eq hV (hSp.1.1 U₁ hU₁.1)
        (hSp.1.1 U₂ hU₂.1) (hSp.1.2 hU₁.1 hU₂.1 h12) ▸ le_top)
    have hsub : regulusOfThree U₁ U₂ U₃ ⊆ R_L := fun W hW ↦ ⟨hRsubS hW,
      hReg.2.2.2.2.1 L hL ⟨U₁, hmU₁, U₂, hmU₂, U₃, hmU₃, h12, h13, h23,
        hU₁.2, hU₂.2, hU₃.2⟩ W hW⟩
    -- Step 3: Conclude `regulusOfThree U₁ U₂ U₃ = R_L` by equal cardinality.
    have heq : regulusOfThree U₁ U₂ U₃ = R_L :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [hReg.2.2.2.1, hcard]) (Set.toFinite R_L)
    change IsRegulus 2 R_L
    rw [← heq]; exact hReg
  · rintro ⟨hSp, hV4, hLreg⟩
    have hV : Module.finrank F V = 2 * 2 := by omega
    have _ : FiniteDimensional F V :=
      Module.finite_of_finrank_eq_succ (show Module.finrank F V = 3 + 1 from hV4)
    rw [isRegularSpread_iff]
    refine ⟨hSp, le_rfl, hV, fun U₁ U₂ U₃ hU₁ hU₂ hU₃ h12 h13 h23 ↦ ?_⟩
    -- Step 4: For distinct `U₁, U₂, U₃ ∈ S`, build a transversal line `L` meeting all three.
    have h₁ := hSp.1.1 U₁ hU₁
    have h₂ := hSp.1.1 U₂ hU₂
    have h₃ := hSp.1.1 U₃ hU₃
    have h₁₂ := hSp.1.2 hU₁ hU₂ h12
    have h₁₃ := hSp.1.2 hU₁ hU₃ h13
    have h₂₃ := hSp.1.2 hU₂ hU₃ h23
    have hU₁_ne : U₁ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at h₁; omega
    obtain ⟨u₁v, hu₁v, hu₁v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU₁_ne
    let u₁ : U₁ := ⟨u₁v, hu₁v⟩
    have hu₁0 : u₁ ≠ 0 := fun h ↦ hu₁v0 (congrArg Subtype.val h)
    let φ := regulusTransferEquiv hV h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
    let L : Submodule F V := F ∙ (u₁ : V) ⊔ F ∙ (φ u₁ : V)
    have hLdim : Module.finrank F L = 2 :=
      finrank_span_regulusTransfer hV h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hu₁0
    have hm1 : ¬ Disjoint L U₁ :=
      not_disjoint_transversalLine_regulusOfThree hV h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hu₁0
        (mem_regulusOfThree_self_left
          (sup_eq_top_of_disjoint_of_finrank_eq hV h₂ h₃ h₂₃ ▸ le_top))
    have hm2 : ¬ Disjoint L U₂ :=
      not_disjoint_transversalLine_regulusOfThree hV h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hu₁0
        (mem_regulusOfThree_self_mid U₁ U₂ U₃)
    have hm3 : ¬ Disjoint L U₃ :=
      not_disjoint_transversalLine_regulusOfThree hV h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hu₁0
        (mem_regulusOfThree_self_right
          (sup_eq_top_of_disjoint_of_finrank_eq hV h₁ h₂ h₁₂ ▸ le_top))
    -- Step 5: Verify `L ∉ S`, so `{U ∈ S | ¬ Disjoint L U}` is a regulus containing `U₁, U₂, U₃`.
    have hLnot : L ∉ S := fun hLS ↦ by
      have hLU₁ : L = U₁ := by
        by_contra hne
        exact hm1 (hSp.1.2 hLS hU₁ hne)
      have hφ0 : (φ u₁ : V) ≠ 0 :=
        fun h ↦ hu₁0 (φ.injective (Subtype.ext (h.trans (congrArg Subtype.val (map_zero φ)).symm)))
      have hφ_in_L : (φ u₁ : V) ∈ L := Submodule.mem_sup_right (Submodule.subset_span rfl)
      rw [hLU₁] at hφ_in_L
      exact hφ0 (Submodule.disjoint_def.mp h₁₂ _ hφ_in_L (φ u₁).2)
    have hReg := hLreg L hLdim hLnot
    have heq := eq_regulusOfThree_of_isRegulus hReg ⟨hU₁, hm1⟩ ⟨hU₂, hm2⟩ ⟨hU₃, hm3⟩ h12 h13 h23
    rw [← heq]
    exact fun W hW ↦ hW.1

end RegularSpreadTwo

/-! ### 3. Bruck–Bose Regulus Switching and Hall Spreads -/

section SwitchRegulus

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- **Regulus switching (Hall spread construction)**: replacing a regulus `R` inside a spread `S`
by its opposite regulus `oppositeRegulus R`. -/
@[expose] def switchRegulus (S R : Set (Submodule F V)) : Set (Submodule F V) :=
  (S \ R) ∪ oppositeRegulus R

/-- Definitional unfolding of `Projectivization.switchRegulus`. -/
theorem switchRegulus_def (S R : Set (Submodule F V)) :
    switchRegulus S R = (S \ R) ∪ oppositeRegulus R := rfl

/-- Membership characterization of `Projectivization.switchRegulus`. -/
@[simp, grind =]
theorem mem_switchRegulus_iff (S R : Set (Submodule F V)) (W : Submodule F V) :
    W ∈ switchRegulus S R ↔ (W ∈ S ∧ W ∉ R) ∨ W ∈ oppositeRegulus R := Iff.rfl

/-- Any partial `1`-spread `S` containing a regulus `R` is disjoint from `oppositeRegulus R`. -/
theorem disjoint_oppositeRegulus_of_subset {S R : Set (Submodule F V)}
    (hS : IsPartialSpread 2 S) (hR : IsRegulus 2 R) (hRS : R ⊆ S) :
    Disjoint S (oppositeRegulus R) := by
  rw [Set.disjoint_left]
  intro U hUS hUOpp
  have _ : Finite F := (isRegulus_iff.mp hR).2.2.2.2.2
  obtain ⟨W₁, hW₁, W₂, hW₂, _, _, hne12, _, _⟩ := exists_three_mem_of_isRegulus hR
  have hm₁ := (mem_oppositeRegulus_iff R U).mp hUOpp |>.2 W₁ hW₁
  have hm₂ := (mem_oppositeRegulus_iff R U).mp hUOpp |>.2 W₂ hW₂
  have h1 : U = W₁ := by
    by_contra hne
    exact hm₁ (hS.2 hUS (hRS hW₁) hne)
  have h2 : U = W₂ := by
    by_contra hne
    exact hm₂ (hS.2 hUS (hRS hW₂) hne)
  exact hne12 (h1.symm.trans h2)

/-- Switching a regulus `R ⊆ S` inside a `1`-spread `S` of $\mathrm{PG}(3, F)$ produces a
`1`-spread `switchRegulus S R`. -/
theorem isSpread_switchRegulus {S R : Set (Submodule F V)} (hS : IsSpread 2 S)
    (hR : IsRegulus 2 R) (hRS : R ⊆ S) :
    IsSpread 2 (switchRegulus S R) := by
  have _ : Finite F := (isRegulus_iff.mp hR).2.2.2.2.2
  have _ : FiniteDimensional F V :=
    Module.finite_of_finrank_eq_succ (show Module.finrank F V = 3 + 1 by
      have hV := (isRegulus_iff.mp hR).2.2.1; omega)
  exact isSpread_sdiff_union_oppositeRegulus hS hR hRS

/-- Switching a regulus `R ⊆ S` retains exact intersection `switchRegulus S R ∩ S = S \ R`. -/
theorem switchRegulus_inter_self {S R : Set (Submodule F V)}
    (hS : IsPartialSpread 2 S) (hR : IsRegulus 2 R) (hRS : R ⊆ S) :
    switchRegulus S R ∩ S = S \ R := by
  rw [switchRegulus_def, Set.union_inter_distrib_right, Set.inter_eq_left.mpr Set.sdiff_subset,
    Set.disjoint_iff_inter_eq_empty.mp (disjoint_oppositeRegulus_of_subset hS hR hRS).symm,
    Set.union_empty]

/-- Two distinct reguli in $\mathrm{PG}(2t - 1, F)$ share at most two members. -/
theorem ncard_inter_le_two_of_isRegulus_ne {t : ℕ} {R₁ R₂ : Set (Submodule F V)}
    (hR₁ : IsRegulus t R₁) (hR₂ : IsRegulus t R₂) (hne : R₁ ≠ R₂) :
    (R₁ ∩ R₂).ncard ≤ 2 := by
  have _ : Finite F := (isRegulus_iff.mp hR₁).2.2.2.2.2
  have _ : FiniteDimensional F V :=
    Module.finite_of_finrank_eq_succ (show Module.finrank F V = (2 * t - 1) + 1 by
      have ht := (isRegulus_iff.mp hR₁).2.1
      have hV := (isRegulus_iff.mp hR₁).2.2.1
      omega)
  by_contra! hlt
  obtain ⟨U₁, hU₁, U₂, hU₂, U₃, hU₃, h12, h13, h23⟩ :=
    exists_three_mem_of_three_le_ncard (s := R₁ ∩ R₂) hlt
  have heq₁ := eq_regulusOfThree_of_isRegulus hR₁ hU₁.1 hU₂.1 hU₃.1 h12 h13 h23
  have heq₂ := eq_regulusOfThree_of_isRegulus hR₂ hU₁.2 hU₂.2 hU₃.2 h12 h13 h23
  exact hne (heq₁.trans heq₂.symm)

end SwitchRegulus

/-! ### 4. Segre–Lunardon Regularity and Non-Regularity of Hall Spreads -/

section SegreRegularAndHall

private lemma linearIndependent_pair_of_mk_ne {E V : Type*} [Field E] [AddCommGroup V]
    [Module E V] {p q : V} (hp : p ≠ 0) (hq : q ≠ 0)
    (hne : Projectivization.mk E p hp ≠ Projectivization.mk E q hq) :
    LinearIndependent E ![p, q] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have hc1 : c 1 = 0 := by
    by_contra h1
    apply hne.symm
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨-((c 1)⁻¹ * c 0), ?_⟩
    dsimp at hc
    have hq_eq : c 1 • q = -(c 0 • p) := eq_neg_of_add_eq_zero_right hc
    have h := congrArg ((c 1)⁻¹ • ·) hq_eq
    rw [neg_smul]
    simpa [smul_smul, inv_mul_cancel₀ h1, smul_neg] using h.symm
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_smul, add_zero, smul_eq_zero] at hc
    exact hc.resolve_right hp
  intro i; fin_cases i <;> [exact hc0; exact hc1]

private lemma mem_segreSpreadSubspace_of_eq_add_tau {E V : Type*} [Field E] [AddCommGroup V]
    [Module E V] {σ : E ≃+* E} {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ']
    [RingHomInvPair σ' σ.toRingHom] (τ : V ≃ₛₗ[σ.toRingHom] V)
    {P : ℙ E V} {q : V} (hq0 : q ≠ 0) (hm : mk E q hq0 = P) (a : E)
    {w : fixedSubmodule σ τ} (hw : (w : V) = a • q + σ a • τ q) :
    w ∈ segreSpreadSubspace σ τ P := by
  refine mem_segreSpreadSubspace_iff.mpr ?_
  rw [hw, submodule_transversalLine, ← hm, semilinearMapEquiv_mk, submodule_mk, submodule_mk]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)))
    (Submodule.mem_sup_right (Submodule.smul_mem _ (σ a) (Submodule.mem_span_singleton_self _)))

/-- **Segre–Lunardon regularity theorem**: in `dim_E V = 4`, the Segre–Lunardon `2`-spread
`segreSpread σ τ ℓ` on `fixedSubmodule σ τ` over `K := (σ : E →+* E).eqLocusField (RingHom.id E)`
is a regular `1`-spread (`IsRegularSpread 2 (segreSpread σ τ ℓ)`). -/
theorem isRegularSpread_segreSpread {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (hV : Module.finrank E V = 4) {σ : E ≃+* E}
    (hσ : Function.Involutive σ) (hσ_ne : σ ≠ RingEquiv.refl E) {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom] {τ : V ≃ₛₗ[σ.toRingHom] V}
    (hτ : Function.Involutive τ) {ℓ : Subspace E V} (hℓ : Module.finrank E ℓ.submodule = 2)
    (hdisj : Disjoint ℓ.submodule (Subspace.map τ.toLinearMap τ.injective ℓ).submodule) :
    IsRegularSpread 2 (segreSpread σ τ ℓ) := by
  classical
  have _ : FiniteDimensional E V :=
    Module.finite_of_finrank_eq_succ (show Module.finrank E V = 3 + 1 from hV)
  let K := (σ : E →+* E).eqLocusField (RingHom.id E)
  have hdim_fix : Module.finrank K (fixedSubmodule σ τ) = 4 := by
    rw [finrank_fixedSubmodule hσ hσ_ne hτ, hV]
  have _ : FiniteDimensional K (fixedSubmodule σ τ) :=
    Module.finite_of_finrank_eq_succ (show Module.finrank K (fixedSubmodule σ τ) = 3 + 1
      from hdim_fix)
  have hSp : IsSpread 2 (segreSpread σ τ ℓ) := isSpread_segreSpread hV hσ_ne hτ hℓ hdisj
  -- Step 1: Establish the direct-sum decomposition `V = ℓ ⊕ τ(ℓ)`.
  have hcompl : IsCompl ℓ.submodule (Subspace.map τ.toLinearMap τ.injective ℓ).submodule := by
    refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq ℓ.submodule
      (Subspace.map τ.toLinearMap τ.injective ℓ).submodule
    have hmap_dim : Module.finrank E (Subspace.map τ.toLinearMap τ.injective ℓ).submodule = 2 := by
      have heq : Subspace.map τ.toLinearMap τ.injective ℓ =
          (IsCollineation.semilinearMapEquiv τ).subspaceOrderIso ℓ := by
        apply SetLike.ext; intro p
        rw [Subspace.mem_map_iff, (IsCollineation.semilinearMapEquiv τ).mem_subspaceOrderIso_iff,
          semilinearMapEquiv_symm]
        exact ⟨fun ⟨q, hq, hqp⟩ ↦ by
            have hq' := congrArg (semilinearMapEquiv τ).symm hqp
            rw [← semilinearMapEquiv_apply τ q, Equiv.symm_apply_apply,
              semilinearMapEquiv_symm] at hq'
            exact hq' ▸ hq,
          fun hq ↦ ⟨semilinearMapEquiv τ.symm p, hq, (semilinearMapEquiv τ).apply_symm_apply p⟩⟩
      rw [heq, (IsCollineation.semilinearMapEquiv τ).finrank_subspaceOrderIso, hℓ]
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hℓ, hmap_dim] at hgrass
    omega
  rw [isRegularSpread_iff]
  refine ⟨hSp, le_rfl, by omega, ?_⟩
  rintro _ _ _ ⟨P₁, hP₁ℓ, rfl⟩ ⟨P₂, hP₂ℓ, rfl⟩ ⟨P₃, hP₃ℓ, rfl⟩ hU₁₂ hU₁₃ hU₂₃ W hW
  have hP₁₂ : P₁ ≠ P₂ := fun h ↦ hU₁₂ (h ▸ rfl)
  have hP₁₃ : P₁ ≠ P₃ := fun h ↦ hU₁₃ (h ▸ rfl)
  have hP₂₃ : P₂ ≠ P₃ := fun h ↦ hU₂₃ (h ▸ rfl)
  rcases (mem_regulusOfThree_iff _ _ _ W).mp hW with rfl | ⟨c, rfl⟩
  · exact ⟨P₂, hP₂ℓ, rfl⟩
  · -- Step 2: Rescale representatives `q₁ ∈ P₁, q₂ ∈ P₂` with `q₁ + q₂ = p₃` and form `P_c`.
    let p₁ := P₁.rep; let p₂ := P₂.rep; let p₃ := P₃.rep
    have hp₁0 : p₁ ≠ 0 := P₁.rep_ne_zero
    have hp₂0 : p₂ ≠ 0 := P₂.rep_ne_zero
    have hp₃0 : p₃ ≠ 0 := P₃.rep_ne_zero
    have hp₁ℓ : p₁ ∈ ℓ.submodule :=
      (Subspace.mem_submodule_iff ℓ hp₁0).mpr (by rw [P₁.mk_rep]; exact hP₁ℓ)
    have hp₂ℓ : p₂ ∈ ℓ.submodule :=
      (Subspace.mem_submodule_iff ℓ hp₂0).mpr (by rw [P₂.mk_rep]; exact hP₂ℓ)
    have hp₃ℓ : p₃ ∈ ℓ.submodule :=
      (Subspace.mem_submodule_iff ℓ hp₃0).mpr (by rw [P₃.mk_rep]; exact hP₃ℓ)
    have hli12 : LinearIndependent E ![p₁, p₂] :=
      linearIndependent_pair_of_mk_ne hp₁0 hp₂0 (by rwa [P₁.mk_rep, P₂.mk_rep])
    let v : Fin 2 → ℓ.submodule := ![⟨p₁, hp₁ℓ⟩, ⟨p₂, hp₂ℓ⟩]
    have hli_v : LinearIndependent E v := LinearIndependent.of_comp ℓ.submodule.subtype <| by
      convert hli12 using 1; ext i; fin_cases i <;> rfl
    have hsp_v : ⊤ ≤ Submodule.span E (Set.range v) := le_of_eq <| Eq.symm <|
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli_v, Fintype.card_fin, hℓ])
    let b := Module.Basis.mk hli_v hsp_v
    have hp₃_rep : (⟨p₃, hp₃ℓ⟩ : ℓ.submodule) =
        b.repr ⟨p₃, hp₃ℓ⟩ 0 • ⟨p₁, hp₁ℓ⟩ + b.repr ⟨p₃, hp₃ℓ⟩ 1 • ⟨p₂, hp₂ℓ⟩ := by
      have hs := (b.sum_repr ⟨p₃, hp₃ℓ⟩).symm
      rw [Fin.sum_univ_two] at hs
      simpa [b, v] using hs
    let a₁ : E := b.repr ⟨p₃, hp₃ℓ⟩ 0
    let a₂ : E := b.repr ⟨p₃, hp₃ℓ⟩ 1
    have hp₃_val : p₃ = a₁ • p₁ + a₂ • p₂ := congrArg Subtype.val hp₃_rep
    have ha₁0 : a₁ ≠ 0 := fun ha ↦ hP₂₃.symm <| by
      rw [ha, zero_smul, zero_add] at hp₃_val
      rw [← P₂.mk_rep, ← P₃.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨a₂, by change a₂ • p₂ = p₃; exact hp₃_val.symm⟩
    have ha₂0 : a₂ ≠ 0 := fun ha ↦ hP₁₃.symm <| by
      rw [ha, zero_smul, add_zero] at hp₃_val
      rw [← P₁.mk_rep, ← P₃.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨a₁, by change a₁ • p₁ = p₃; exact hp₃_val.symm⟩
    let q₁ : V := a₁ • p₁; let q₂ : V := a₂ • p₂
    have hq₁0 : q₁ ≠ 0 := smul_ne_zero ha₁0 hp₁0
    have hq₂0 : q₂ ≠ 0 := smul_ne_zero ha₂0 hp₂0
    have hq₁ℓ : q₁ ∈ ℓ.submodule := ℓ.submodule.smul_mem a₁ hp₁ℓ
    have hq₂ℓ : q₂ ∈ ℓ.submodule := ℓ.submodule.smul_mem a₂ hp₂ℓ
    have hmk_q₁ : mk E q₁ hq₁0 = P₁ := by
      rw [← P₁.mk_rep, mk_eq_mk_iff']; exact ⟨a₁, rfl⟩
    have hmk_q₂ : mk E q₂ hq₂0 = P₂ := by
      rw [← P₂.mk_rep, mk_eq_mk_iff']; exact ⟨a₂, rfl⟩
    have hq_sum : q₁ + q₂ = p₃ := hp₃_val.symm
    have hli_q : LinearIndependent E ![q₁, q₂] :=
      linearIndependent_pair_of_mk_ne hq₁0 hq₂0 (by rwa [hmk_q₁, hmk_q₂])
    let q_c : V := q₁ + (c : E) • q₂
    have hqc0 : q_c ≠ 0 := fun h0 ↦
      one_ne_zero (Fintype.linearIndependent_iff.mp hli_q ![1, (c : E)]
        (by simpa [Fin.sum_univ_two] using h0) 0)
    have hqcℓ : q_c ∈ ℓ.submodule :=
      ℓ.submodule.add_mem hq₁ℓ (ℓ.submodule.smul_mem (c : E) hq₂ℓ)
    let P_c : ℙ E V := mk E q_c hqc0
    have hP_cℓ : P_c ∈ ℓ := (Subspace.mem_submodule_iff ℓ hqc0).mp hqcℓ
    let U₁ := segreSpreadSubspace σ τ P₁
    let U₂ := segreSpreadSubspace σ τ P₂
    let U₃ := segreSpreadSubspace σ τ P₃
    let W_c := segreSpreadSubspace σ τ P_c
    have hU₁d : Module.finrank K U₁ = 2 := finrank_segreSpreadSubspace hσ_ne hτ hdisj hP₁ℓ
    have hU₂d : Module.finrank K U₂ = 2 := finrank_segreSpreadSubspace hσ_ne hτ hdisj hP₂ℓ
    have hU₃d : Module.finrank K U₃ = 2 := finrank_segreSpreadSubspace hσ_ne hτ hdisj hP₃ℓ
    have hWcd : Module.finrank K W_c = 2 := finrank_segreSpreadSubspace hσ_ne hτ hdisj hP_cℓ
    have hd₁₂ : Disjoint U₁ U₂ := hSp.1.2 ⟨P₁, hP₁ℓ, rfl⟩ ⟨P₂, hP₂ℓ, rfl⟩ hU₁₂
    have hd₁₃ : Disjoint U₁ U₃ := hSp.1.2 ⟨P₁, hP₁ℓ, rfl⟩ ⟨P₃, hP₃ℓ, rfl⟩ hU₁₃
    have hd₂₃ : Disjoint U₂ U₃ := hSp.1.2 ⟨P₂, hP₂ℓ, rfl⟩ ⟨P₃, hP₃ℓ, rfl⟩ hU₂₃
    -- Step 3: Show `W_c ≤ regulusMember U₁ U₂ U₃ c` using `V = ℓ ⊕ τ(ℓ)`.
    have hle : W_c ≤ regulusMember U₁ U₂ U₃ c := fun w hw ↦ by
      have hw_mem := mem_segreSpreadSubspace_iff.mp hw
      rw [submodule_transversalLine, semilinearMapEquiv_mk, submodule_mk, submodule_mk,
        Submodule.mem_sup] at hw_mem
      obtain ⟨_, ha, _, hb, hw_eq⟩ := hw_mem
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ha
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hb
      have hw_τ : τ (w : V) = (w : V) := mem_fixedSubmodule_iff.mp w.2
      have hτ_lhs : τ (a • q_c + b • τ q_c) = σ b • q_c + σ a • τ q_c := by
        rw [map_add, τ.map_smulₛₗ, τ.map_smulₛₗ, hτ q_c, add_comm]; rfl
      have huniq :=
        (Submodule.existsUnique_add_of_isCompl hcompl (w : V)).choose_spec.choose_spec
      have hsum2 : σ b • q_c + σ a • τ q_c = ↑w := by
        rw [← hτ_lhs, hw_eq, hw_τ]
      have hu1 := huniq.2 ⟨a • q_c, ℓ.submodule.smul_mem a hqcℓ⟩
        ⟨b • τ q_c, by
          rw [Subspace.submodule_map]
          exact Submodule.smul_mem _ b ⟨q_c, hqcℓ, rfl⟩⟩ hw_eq
      have hu2 := huniq.2 ⟨σ b • q_c, ℓ.submodule.smul_mem (σ b) hqcℓ⟩
        ⟨σ a • τ q_c, by
          rw [Subspace.submodule_map]
          exact Submodule.smul_mem _ (σ a) ⟨q_c, hqcℓ, rfl⟩⟩ hsum2
      have hb_eq : b = σ a := by
        have hR : b • τ q_c = σ a • τ q_c := congrArg Subtype.val (hu1.2.trans hu2.2.symm)
        have hτqc0 : τ q_c ≠ 0 := fun h0 ↦ hqc0 (τ.injective (h0.trans (map_zero τ).symm))
        exact sub_eq_zero.mp
          ((smul_eq_zero.mp (by rw [sub_smul, hR, sub_self])).resolve_right hτqc0)
      let u₁ : fixedSubmodule σ τ :=
        ⟨a • q₁ + τ (a • q₁), mem_fixedSubmodule_iff.mpr (by rw [map_add, hτ, add_comm])⟩
      let u₂ : fixedSubmodule σ τ :=
        ⟨a • q₂ + τ (a • q₂), mem_fixedSubmodule_iff.mpr (by rw [map_add, hτ, add_comm])⟩
      have hu1v : (u₁ : V) = a • q₁ + σ a • τ q₁ := by
        change a • q₁ + τ (a • q₁) = _; rw [τ.map_smulₛₗ]; rfl
      have hu2v : (u₂ : V) = a • q₂ + σ a • τ q₂ := by
        change a • q₂ + τ (a • q₂) = _; rw [τ.map_smulₛₗ]; rfl
      have hu₁ : u₁ ∈ U₁ := mem_segreSpreadSubspace_of_eq_add_tau τ hq₁0 hmk_q₁ a hu1v
      have hu₂ : u₂ ∈ U₂ := mem_segreSpreadSubspace_of_eq_add_tau τ hq₂0 hmk_q₂ a hu2v
      have hu₃ : u₁ + u₂ ∈ U₃ := mem_segreSpreadSubspace_of_eq_add_tau τ P₃.rep_ne_zero P₃.mk_rep a
        (by
          rw [Submodule.coe_add, hu1v, hu2v, show P₃.rep = p₃ from rfl, ← hq_sum, smul_add,
            map_add, smul_add]
          abel)
      have hw_comb : w = u₁ + c • u₂ := Subtype.ext <| by
        have hcσ : σ (c : E) = (c : E) := RingHom.mem_eqLocusField.mp c.2
        have hcsmul : ((c • u₂ : fixedSubmodule σ τ) : V) = (c : E) • (u₂ : V) := rfl
        have hτ_qc : τ q_c = τ q₁ + (c : E) • τ q₂ := by
          have h1 : τ (q₁ + (c : E) • q₂) = τ q₁ + τ ((c : E) • q₂) := map_add τ q₁ ((c : E) • q₂)
          have h2 : τ ((c : E) • q₂) = σ (c : E) • τ q₂ := τ.map_smulₛₗ (c : E) q₂
          change τ (q₁ + (c : E) • q₂) = _
          rw [h1, h2, hcσ]
        rw [Submodule.coe_add, hcsmul, hu1v, hu2v, ← hw_eq, hb_eq,
          show q_c = q₁ + (c : E) • q₂ from rfl, hτ_qc, smul_add, smul_add, smul_add,
          smul_comm a (c : E) q₂, smul_comm (σ a) (c : E) (τ q₂)]
        abel
      exact (mem_regulusMember_iff U₁ U₂ U₃ c w).mpr ⟨u₁, hu₁, u₂, hu₂, hw_comb, hu₃⟩
    -- Step 4: Conclude equality by `finrank K = 2`.
    have hreg_dim : Module.finrank K (regulusMember U₁ U₂ U₃ c) = 2 :=
      finrank_regulusMember (by omega) hU₁d hU₂d hU₃d hd₁₂ hd₁₃ hd₂₃ c
    have heq : regulusMember U₁ U₂ U₃ c = W_c :=
      (Submodule.eq_of_le_of_finrank_eq hle (hWcd.trans hreg_dim.symm)).symm
    change regulusMember U₁ U₂ U₃ c ∈ segreSpread σ τ ℓ
    rw [heq]
    exact ⟨P_c, hP_cℓ, rfl⟩

/-- **Non-regularity of Hall spreads**: switching a regulus `R ⊆ S` inside a regular `1`-spread
`S` of $\mathrm{PG}(3, F)$ over a finite field `F` with `3 ≤ |F|` yields a spread
`switchRegulus S R` that is **not** regular. -/
theorem not_isRegularSpread_switchRegulus {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hq : 3 ≤ Nat.card F)
    {S R : Set (Submodule F V)} (hS : IsRegularSpread 2 S) (hR : IsRegulus 2 R) (hRS : R ⊆ S) :
    ¬ IsRegularSpread 2 (switchRegulus S R) := by
  classical
  let _ : Finite V := Module.finite_of_finite F
  let _ : Finite (Submodule F V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  intro hS'
  let S' := switchRegulus S R
  have hSp : IsSpread 2 S := hS.1
  have hSp' : IsSpread 2 S' := isSpread_switchRegulus hSp hR hRS
  have hV4 : Module.finrank F V = 4 := by have := hS.2.2.1; omega
  have hOpp : IsRegulus 2 (oppositeRegulus R) := isRegulus_oppositeRegulus hR
  -- Step 1: Pick `W ∈ S \ R`, `L₁ ∈ oppositeRegulus R`, and a nonzero vector `p₁ ∈ L₁`.
  have hS_card : S.ncard = Nat.card F ^ 2 + 1 := hSp.ncard_of_finrank_four hV4
  have hR_card : R.ncard = Nat.card F + 1 := hR.2.2.2.1
  have hSdiff_card : (S \ R).ncard = Nat.card F ^ 2 - Nat.card F := by
    rw [Set.ncard_sdiff hRS, hS_card, hR_card]; omega
  have hSdiff_pos : 0 < (S \ R).ncard := by
    rw [hSdiff_card]
    have hqsq : Nat.card F < Nat.card F ^ 2 := by nlinarith
    omega
  obtain ⟨W, hWSdiff⟩ := Set.nonempty_of_ncard_ne_zero hSdiff_pos.ne'
  obtain ⟨L₁, hL₁Opp, _, _, _, _, _, _, _⟩ := exists_three_mem_of_isRegulus hOpp
  have hL₁dim : Module.finrank F L₁ = 2 := (isPartialSpread_iff.mp hOpp.1).1 L₁ hL₁Opp
  have hWdim : Module.finrank F W = 2 := hSp.1.1 W hWSdiff.1
  have hWL₁_ne : W ≠ L₁ := fun h ↦
    Set.disjoint_left.mp (disjoint_oppositeRegulus_of_subset hSp.1 hR hRS) hWSdiff.1 (h ▸ hL₁Opp)
  have hWL₁_disj : Disjoint W L₁ :=
    hSp'.1.2 (Or.inl hWSdiff) (Or.inr hL₁Opp) hWL₁_ne
  have hL₁_bot : L₁ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hL₁dim; omega
  obtain ⟨p₁, hp₁L₁, hp₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL₁_bot
  -- Step 2: Count nonzero intersections with `(F ∙ p₁) ⊔ L'` (`L' ≠ L₁`) to pick `w₀ ∈ W`.
  let T : Set (Submodule F V) := oppositeRegulus R \ {L₁}
  have hTfin : T.Finite := Set.toFinite T
  have hT_card : T.ncard = Nat.card F := by
    rw [Set.ncard_sdiff_singleton_of_mem hL₁Opp, hOpp.2.2.2.1]; omega
  let badSet : Submodule F V → Set V := fun L' ↦
    ((W ⊓ ((F ∙ p₁) ⊔ L') : Submodule F V) : Set V) \ {0}
  have hbad_dim : ∀ L' ∈ T, Module.finrank F ↥(W ⊓ ((F ∙ p₁) ⊔ L')) ≤ 1 := fun L' hL'T ↦ by
    have hL'Opp : L' ∈ oppositeRegulus R := hL'T.1
    have hL'dim : Module.finrank F L' = 2 := (isPartialSpread_iff.mp hOpp.1).1 L' hL'Opp
    have hL₁L' : L₁ ≠ L' := Ne.symm (by simpa using hL'T.2)
    have hp₁_not : p₁ ∉ L' := fun hm ↦
      hp₁0 (Submodule.disjoint_def.mp ((isPartialSpread_iff.mp hOpp.1).2 hL₁Opp hL'Opp hL₁L')
        p₁ hp₁L₁ hm)
    have hHdim : Module.finrank F ↥((F ∙ p₁) ⊔ L') = 3 := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ p₁) L'
      have hinf0 : (F ∙ p₁) ⊓ L' = ⊥ := (Submodule.eq_bot_iff _).mpr fun v hv ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv.1
        by_cases ha0 : a = 0
        · simp [ha0]
        · exfalso; apply hp₁_not
          have h := L'.smul_mem a⁻¹ hv.2
          rwa [smul_smul, inv_mul_cancel₀ ha0, one_smul] at h
      rw [hinf0, finrank_bot, add_zero, finrank_span_singleton hp₁0, hL'dim] at hgrass
      omega
    have hnot_le : ¬ W ≤ (F ∙ p₁) ⊔ L' := fun hle ↦ by
      have hWL' : W ≠ L' := fun h ↦ Set.disjoint_left.mp
        (disjoint_oppositeRegulus_of_subset hSp.1 hR hRS) hWSdiff.1 (h ▸ hL'Opp)
      have hWL'_disj : Disjoint W L' :=
        hSp'.1.2 (Or.inl hWSdiff) (Or.inr hL'Opp) hWL'
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W L'
      rw [disjoint_iff.mp hWL'_disj, finrank_bot, add_zero, hWdim, hL'dim] at hgrass
      have hsup_le := Submodule.finrank_mono (sup_le hle le_sup_right : W ⊔ L' ≤ (F ∙ p₁) ⊔ L')
      omega
    have hlt : W ⊓ ((F ∙ p₁) ⊔ L') < W := lt_of_le_of_ne inf_le_left fun heq ↦
      hnot_le (heq ▸ inf_le_right)
    have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have hbad_card : ∀ L' ∈ T, (badSet L').ncard ≤ Nat.card F - 1 := fun L' hL'T ↦ by
    rw [ncard_submodule_sdiff_zero]
    have h1 := hbad_dim L' hL'T
    have hle : Nat.card F ^ Module.finrank F ↥(W ⊓ ((F ∙ p₁) ⊔ L')) ≤ Nat.card F := by
      simpa [pow_one] using Nat.pow_le_pow_right (by omega) h1
    omega
  have hunion_card : (⋃ L' ∈ T, badSet L').ncard ≤ Nat.card F * (Nat.card F - 1) := by
    refine (hTfin.ncard_biUnion_le badSet).trans ?_
    rw [finsum_mem_eq_finite_toFinset_sum _ hTfin]
    calc ∑ L' ∈ hTfin.toFinset, (badSet L').ncard
      _ ≤ ∑ _L' ∈ hTfin.toFinset, (Nat.card F - 1) :=
          Finset.sum_le_sum fun L' hL' ↦ hbad_card L' (hTfin.mem_toFinset.mp hL')
      _ = T.ncard * (Nat.card F - 1) := by
          rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card T hTfin]
      _ = Nat.card F * (Nat.card F - 1) := by rw [hT_card]
  have hW_card : ((W : Set V) \ {0}).ncard = Nat.card F ^ 2 - 1 := by
    rw [ncard_submodule_sdiff_zero, hWdim]
  have hlt_card : (⋃ L' ∈ T, badSet L').ncard < ((W : Set V) \ {0}).ncard := by
    rw [hW_card]
    have hq_sq : Nat.card F * (Nat.card F - 1) = Nat.card F ^ 2 - Nat.card F := by
      rw [Nat.mul_sub_left_distrib, mul_one, sq]
    omega
  obtain ⟨w₀, hw₀W, hw₀_not⟩ :
      ∃ w₀ ∈ (W : Set V) \ {0}, w₀ ∉ ⋃ L' ∈ T, badSet L' :=
    Set.exists_mem_notMem_of_ncard_lt_ncard hlt_card (Set.toFinite _)
  have hw₀0 : w₀ ≠ 0 := hw₀W.2
  have hw₀_notin : ∀ L' ∈ T, w₀ ∉ ((F ∙ p₁) ⊔ L') := fun L' hL'T hw_mem ↦
    hw₀_not (Set.mem_biUnion hL'T ⟨⟨hw₀W.1, hw_mem⟩, hw₀0⟩)
  -- Step 3: Form `M := (F ∙ p₁) ⊔ (F ∙ w₀) ∉ S'`, which meets `L₁` and `W` and avoids `T`.
  let M : Submodule F V := (F ∙ p₁) ⊔ (F ∙ w₀)
  have hw₀_not_p₁ : w₀ ∉ F ∙ p₁ := fun hm ↦
    hw₀0 (Submodule.disjoint_def.mp hWL₁_disj w₀ hw₀W.1
      (by obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hm; exact L₁.smul_mem a hp₁L₁))
  have hMdim : Module.finrank F M = 2 := by
    rw [Submodule.finrank_sup_span_singleton hw₀_not_p₁, finrank_span_singleton hp₁0]
  have hM_meet_L₁ : ¬ Disjoint M L₁ := fun hd ↦
    hp₁0 (Submodule.disjoint_def.mp hd p₁ (Submodule.mem_sup_left (Submodule.subset_span rfl))
      hp₁L₁)
  have hM_meet_W : ¬ Disjoint M W := fun hd ↦
    hw₀0 (Submodule.disjoint_def.mp hd w₀ (Submodule.mem_sup_right (Submodule.subset_span rfl))
      hw₀W.1)
  have hMnot : M ∉ S' := fun hMS' ↦ by
    have hML₁ : M = L₁ := by
      by_contra hne; exact hM_meet_L₁ (hSp'.1.2 hMS' (Or.inr hL₁Opp) hne)
    have hMW : M = W := by
      by_contra hne; exact hM_meet_W (hSp'.1.2 hMS' (Or.inl hWSdiff) hne)
    exact hWL₁_ne (hMW.symm.trans hML₁)
  have hM_disj_T : ∀ L' ∈ T, Disjoint M L' := fun L' hL'T ↦ by
    rw [Submodule.disjoint_def]
    intro v hvM hvL'
    rw [Submodule.mem_sup] at hvM
    obtain ⟨_, ha, _, hb, hv_eq⟩ := hvM
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hb
    have hb0 : b = 0 := by
      by_contra hbne
      apply hw₀_notin L' hL'T
      have h1 : b • w₀ = v - a • p₁ := eq_sub_of_add_eq' hv_eq
      have hw_eq : w₀ = b⁻¹ • (v - a • p₁) := by
        rw [← h1, smul_smul, inv_mul_cancel₀ hbne, one_smul]
      rw [hw_eq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_right hvL')
        (Submodule.mem_sup_left (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self p₁))))
    rw [hb0, zero_smul, add_zero] at hv_eq
    rw [← hv_eq] at hvL' ⊢
    exact Submodule.disjoint_def.mp
      ((isPartialSpread_iff.mp hOpp.1).2 hL₁Opp hL'T.1 (Ne.symm (by simpa using hL'T.2)))
      _ (L₁.smul_mem a hp₁L₁) hvL'
  -- Step 4: Since `S'` is regular, `R_M` is a regulus with `R_M \ {L₁} ⊆ S \ R`, forcing `L₁ ∈ S`.
  have hRM_reg : IsRegulus 2 {U ∈ S' | ¬ Disjoint M U} :=
    (isRegularSpread_two_iff.mp hS').2.2 M hMdim hMnot
  let R_M : Set (Submodule F V) := {U ∈ S' | ¬ Disjoint M U}
  have hRM_sub : R_M \ {L₁} ⊆ S \ R := fun U ⟨⟨hUS', hMU⟩, hUL₁⟩ ↦ by
    rcases hUS' with hU | hUOpp
    · exact hU
    · exact absurd (hM_disj_T U ⟨hUOpp, hUL₁⟩) hMU
  have hRM_diff_card : 3 ≤ (R_M \ {L₁}).ncard := by
    have hL₁_in : L₁ ∈ R_M := ⟨Or.inr hL₁Opp, hM_meet_L₁⟩
    rw [Set.ncard_sdiff_singleton_of_mem hL₁_in, hRM_reg.2.2.2.1]
    omega
  obtain ⟨W₁, hW₁, W₂, hW₂, W₃, hW₃, h12, h13, h23⟩ :=
    exists_three_mem_of_three_le_ncard hRM_diff_card
  have heq_RM : R_M = regulusOfThree W₁ W₂ W₃ :=
    eq_regulusOfThree_of_isRegulus hRM_reg hW₁.1 hW₂.1 hW₃.1 h12 h13 h23
  have hRM_in_S : R_M ⊆ S := by
    rw [heq_RM]
    exact hS.2.2.2 (hRM_sub hW₁).1 (hRM_sub hW₂).1 (hRM_sub hW₃).1 h12 h13 h23
  exact Set.disjoint_left.mp (disjoint_oppositeRegulus_of_subset hSp.1 hR hRS)
    (hRM_in_S ⟨Or.inr hL₁Opp, hM_meet_L₁⟩) hL₁Opp

end SegreRegularAndHall

/-! ### 5. Concrete Hall Spread Witness over `ZMod 3` -/

section ConcreteWitness

local instance (priority := low) instHallRingHomInvPair {R₁ R₂ : Type*} [Field R₁] [Field R₂]
    (e : R₁ ≃+* R₂) : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e

local instance (priority := low) instHallRingHomInvPairSymm {R₁ R₂ : Type*} [Field R₁] [Field R₂]
    (e : R₁ ≃+* R₂) : RingHomInvPair e.symm.toRingHom e.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm e

/-- Concrete witness in $\mathrm{PG}(3, 3)$: `Fin 4 → ZMod 3` admits a regular `1`-spread `S`, a
regulus `R ⊆ S`, and a non-regular Hall spread `switchRegulus S R`. -/
theorem exists_hallSpread_zmod_three :
    ∃ S R : Set (Submodule (ZMod 3) (Fin 4 → ZMod 3)),
      IsRegularSpread 2 S ∧ IsRegulus 2 R ∧ R ⊆ S ∧
      IsSpread 2 (switchRegulus S R) ∧ ¬ IsRegularSpread 2 (switchRegulus S R) := by
  classical
  -- Step 1: Construct a regular Segre–Lunardon spread over `GaloisField 3 2`.
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let E := GaloisField 3 2
  have hcardE : Nat.card E = 3 ^ (1 * 2) := by
    simpa using GaloisField.card 3 2 (by decide)
  have hqinv : FiniteField.IsQuadraticInvolution (iterateFrobenius E 3 1) :=
    FiniteField.isQuadraticInvolution_iterateFrobenius hcardE
  let σ : E ≃+* E :=
    { toFun := iterateFrobenius E 3 1
      invFun := iterateFrobenius E 3 1
      left_inv := hqinv.involutive
      right_inv := hqinv.involutive
      map_mul' := (iterateFrobenius E 3 1).map_mul
      map_add' := (iterateFrobenius E 3 1).map_add }
  have hσ : Function.Involutive σ := hqinv.involutive
  have hσ_ne : σ ≠ RingEquiv.refl E := fun h ↦
    hqinv.ne_id (RingHom.ext fun x ↦ DFunLike.congr_fun h x)
  let τ : (Fin 4 → E) ≃ₛₗ[σ.toRingHom] (Fin 4 → E) :=
    { toFun := fun v i ↦ σ (v (![2, 3, 0, 1] i))
      invFun := fun v i ↦ σ (v (![2, 3, 0, 1] i))
      left_inv := fun v ↦ by ext i; fin_cases i <;> exact hσ _
      right_inv := fun v ↦ by ext i; fin_cases i <;> exact hσ _
      map_add' := fun u v ↦ by ext i; simp [map_add]
      map_smul' := fun c v ↦ by ext i; simp [RingEquiv.toRingHom_eq_coe, map_mul] }
  have hτ : Function.Involutive τ := τ.left_inv
  let ℓ : Subspace E (Fin 4 → E) :=
    (Submodule.span E {Pi.single (0 : Fin 4) (1 : E), Pi.single (1 : Fin 4) 1}).projectivization
  have hℓ_sub : ℓ.submodule =
      Submodule.span E {Pi.single (0 : Fin 4) (1 : E), Pi.single (1 : Fin 4) 1} :=
    Subspace.submodule.apply_symm_apply _
  have hℓ_mem_iff : ∀ v : Fin 4 → E, v ∈ ℓ.submodule ↔ v 2 = 0 ∧ v 3 = 0 := fun v ↦ by
    rw [hℓ_sub, ← Set.singleton_union, Submodule.span_union, Submodule.mem_sup]
    constructor
    · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      simp
    · intro ⟨hv2, hv3⟩
      refine ⟨v 0 • Pi.single 0 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
        v 1 • Pi.single 1 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
      ext i; fin_cases i <;> simp [hv2, hv3]
  have hℓ_dim : Module.finrank E ℓ.submodule = 2 := by
    let b0 : Fin 2 → (Fin 4 → E) := ![Pi.single 0 1, Pi.single 1 1]
    have hli : LinearIndependent E b0 := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      fin_cases i <;> [simpa [b0] using congrFun hc 0; simpa [b0] using congrFun hc 1]
    have hsp : ℓ.submodule = Submodule.span E (Set.range b0) := by
      rw [hℓ_sub]; congr 1; ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two, b0]
      tauto
    rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
  have hℓ_disj : Disjoint ℓ.submodule (Subspace.map τ.toLinearMap τ.injective ℓ).submodule := by
    rw [Submodule.disjoint_def]; intro v hv1 hv2
    rw [hℓ_mem_iff] at hv1
    rw [Subspace.submodule_map, Submodule.mem_map] at hv2
    obtain ⟨u, hu, rfl⟩ := hv2
    rw [hℓ_mem_iff] at hu
    ext i; fin_cases i
    · change σ (u 2) = 0; rw [hu.1, map_zero]
    · change σ (u 3) = 0; rw [hu.2, map_zero]
    · exact hv1.1
    · exact hv1.2
  have hS0 : IsRegularSpread 2 (segreSpread σ τ ℓ) :=
    isRegularSpread_segreSpread (by rw [Module.finrank_fin_fun]) hσ hσ_ne hτ hℓ_dim hℓ_disj
  -- Step 2: Transport along a semilinear equivalence `fixedSubmodule σ τ ≃ₛₗ (Fin 4 → ZMod 3)`.
  let K := (σ : E →+* E).eqLocusField (RingHom.id E)
  have hcardK_sq : Nat.card E = Nat.card K ^ 2 := by
    change Nat.card E = Nat.card ((iterateFrobenius E 3 1).eqLocusField (RingHom.id E)) ^ 2
    exact hqinv.natCard_eq_natCard_eqLocusField_sq
  have hcardK_pow : Nat.card K ^ 2 = 3 ^ 2 := by
    rw [← hcardK_sq, hcardE]
  have hcardK : Nat.card K = 3 := Nat.pow_left_injective (by decide) hcardK_pow
  let _ : Finite K := Subtype.finite
  let _ := Fintype.ofFinite K
  let f : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_zmod, hcardK]⟩
  let eK : K ≃+* ZMod 3 := (RingEquiv.ofBijective f hf_bij).symm
  have hdim_fix : Module.finrank K (fixedSubmodule σ τ) = 4 := by
    rw [finrank_fixedSubmodule hσ hσ_ne hτ, Module.finrank_fin_fun]
  have _ : FiniteDimensional K (fixedSubmodule σ τ) :=
    Module.finite_of_finrank_eq_succ (show Module.finrank K (fixedSubmodule σ τ) = 3 + 1
      from hdim_fix)
  let b : Module.Basis (Fin 4) K (fixedSubmodule σ τ) :=
    (Module.finBasis K (fixedSubmodule σ τ)).reindex (finCongr hdim_fix)
  let eV : fixedSubmodule σ τ ≃ₛₗ[eK.toRingHom] (Fin 4 → ZMod 3) :=
    { toFun := fun u i ↦ eK (b.repr u i)
      invFun := fun v ↦ ∑ j : Fin 4, eK.symm (v j) • b j
      left_inv := fun u ↦ by
        simp only [RingEquiv.symm_apply_apply]
        exact b.sum_repr u
      right_inv := fun v ↦ by
        ext i
        change eK (b.repr (∑ j : Fin 4, eK.symm (v j) • b j) i) = v i
        have hrepr : b.repr (∑ j : Fin 4, eK.symm (v j) • b j) =
            ∑ j : Fin 4, Finsupp.single j (eK.symm (v j)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
            mul_one]
        rw [hrepr]
        simp [Finsupp.single_apply]
      map_add' := fun u₁ u₂ ↦ by
        ext i
        change eK (b.repr (u₁ + u₂) i) = eK (b.repr u₁ i) + eK (b.repr u₂ i)
        rw [map_add, Finsupp.coe_add, Pi.add_apply, map_add]
      map_smul' := fun c u ↦ by
        ext i
        change eK (b.repr (c • u) i) = eK c * eK (b.repr u i)
        rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul] }
  -- Step 3: Extract three lines in `S` and switch the regulus they span.
  let S : Set (Submodule (ZMod 3) (Fin 4 → ZMod 3)) :=
    (Submodule.map eV.toLinearMap) '' segreSpread σ τ ℓ
  have hS : IsRegularSpread 2 S := hS0.map_semilinearEquiv eV
  have hS_card : S.ncard = 10 := by
    have heq := hS.1.ncard_of_finrank_four (by simp)
    rw [Nat.card_zmod] at heq; omega
  obtain ⟨U₁, hU₁, U₂, hU₂, U₃, hU₃, h12, h13, h23⟩ :=
    exists_three_mem_of_three_le_ncard (s := S) (by omega)
  let R := regulusOfThree U₁ U₂ U₃
  have hR : IsRegulus 2 R :=
    isRegulus_regulusOfThree le_rfl (by simp) (hS.1.1.1 U₁ hU₁) (hS.1.1.1 U₂ hU₂)
      (hS.1.1.1 U₃ hU₃) (hS.1.1.2 hU₁ hU₂ h12) (hS.1.1.2 hU₁ hU₃ h13)
      (hS.1.1.2 hU₂ hU₃ h23)
  have hRS : R ⊆ S := hS.2.2.2 hU₁ hU₂ hU₃ h12 h13 h23
  refine ⟨S, R, hS, hR, hRS, isSpread_switchRegulus hS.1 hR hRS,
    not_isRegularSpread_switchRegulus (by rw [Nat.card_zmod]) hS hR hRS⟩

end ConcreteWitness

end Projectivization
