/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Frobenius.CartierJumpingFoundation.CartierModuleReduction

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.Module

/-!
# DCC up to Nilpotence for Finitely Generated Cartier Modules

This module completes the proof of the descending chain condition up to nilpotence for finitely
generated Cartier modules of positive level $k \ge 1$ over arbitrary Noetherian $F$-finite
commutative rings of prime characteristic $p$ (Blickle--Böckle 2011, Theorem 4.13; Blickle 2013,
Proposition 2.13), and specializes it to the ideal operator $I \mapsto (h \cdot I)^{[1/p^k]}$ on
Noetherian $F$-finite regular rings.

## Main results

* `PaperLib.Ring.CartierAction.hasDCCUpToNilpotence`: every finitely generated Cartier module of
  positive level $k \ge 1$ over a Noetherian $F$-finite commutative ring of prime characteristic
  $p$ satisfies DCC up to nilpotence.
* `PaperLib.Ideal.frobeniusRoot_mul_dcc_up_to_nilpotence`: specialization to descending chains of
  ideals $J_0 \supseteq J_1 \supseteq \cdots$ satisfying $(h \cdot J_n)^{[1/p^k]} \subseteq J_n$
  in a Noetherian $F$-finite ring with flat Frobenius.

## References

* M. Blickle and G. Böckle, *Cartier modules: finiteness results*,
  J. Reine Angew. Math. **661** (2011), 85–123, Theorem 4.13, doi:10.1515/CRELLE.2011.087.
* M. Blickle, *Test ideals via algebras of $p^{-e}$-linear maps*,
  J. Algebraic Geom. **22** (2013), no. 1, 49–83, Proposition 2.13,
  doi:10.1090/S1056-3911-2012-00576-1.
* O. Gabber, *Notes on some $t$-structures*, in: *Geometric Aspects of Dwork Theory*, Vol. II,
  de Gruyter, Berlin (2004), 711–734, Lemma 13.1, ISBN 978-3-11-017478-6.

## Tags

Frobenius, Cartier module, descending chain condition, nilpotence, F-finite ring
-/

public section

namespace PaperLib

universe u

namespace Ring

namespace CartierAction

section DomainInduction

private lemma finite_localizedModule_fractionRing {A : Type*} [CommRing A] [IsDomain A]
    {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module.Finite (FractionRing A) (LocalizedModule (nonZeroDivisors A) M) := by
  classical
  let K := FractionRing A
  let ι : M →ₗ[A] LocalizedModule (nonZeroDivisors A) M :=
    LocalizedModule.mkLinearMap (nonZeroDivisors A) M
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  refine Module.Finite.of_fg_top ⟨s.image ι, ?_⟩
  rw [eq_top_iff]
  intro z _
  induction z using LocalizedModule.induction_on with
  | h m t =>
    have hm : m ∈ Submodule.span A (s : Set M) := by rw [hs]; trivial
    have hmk : LocalizedModule.mk m t =
        (algebraMap A K t.1)⁻¹ • ι m := by
      have htK : algebraMap A K t.1 ≠ 0 := by
        intro h0
        exact nonZeroDivisors.ne_zero t.2
          (FaithfulSMul.algebraMap_injective A K (h0.trans (map_zero _).symm))
      apply (smul_right_injective (LocalizedModule (nonZeroDivisors A) M) htK)
      dsimp only
      rw [← mul_smul, mul_inv_cancel₀ htK, one_smul]
      change algebraMap A K t.1 • LocalizedModule.mk m t = LocalizedModule.mk m 1
      rw [algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp [Submonoid.smul_def]
    rw [hmk]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · intro x hx
      exact Submodule.subset_span (Finset.mem_image_of_mem ι hx)
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      rw [map_smul, ← algebraMap_smul K a (ι x)]
      exact Submodule.smul_mem _ _ hx

private lemma finrank_localizedModule_fin_fun {A : Type*} [CommRing A] [IsDomain A] (s : ℕ) :
    Module.finrank (FractionRing A) (LocalizedModule (nonZeroDivisors A) (Fin s → A)) = s := by
  let K := FractionRing A
  let f : (Fin s → A) →ₗ[A] (Fin s → K) :=
    { toFun := fun v i ↦ algebraMap A K (v i)
      map_add' := fun u v ↦ by ext i; exact map_add (algebraMap A K) (u i) (v i)
      map_smul' := fun r v ↦ by
        ext i
        change algebraMap A K (r * v i) = r • algebraMap A K (v i)
        rw [map_mul, ← algebraMap_smul K, smul_eq_mul] }
  let g0 : LocalizedModule (nonZeroDivisors A) (Fin s → A) →ₗ[A] (Fin s → K) :=
    LocalizedModule.lift (nonZeroDivisors A) f fun t ↦ by
      rw [Module.End.isUnit_iff]
      have htK : algebraMap A K t.1 ≠ 0 := by
        intro h0
        exact nonZeroDivisors.ne_zero t.2
          (FaithfulSMul.algebraMap_injective A K (h0.trans (map_zero _).symm))
      refine ⟨fun u v h ↦ ?_, fun v ↦ ?_⟩
      · ext i
        have hi := congrFun h i
        exact mul_left_cancel₀ htK (by simpa [algebraMap_smul] using hi)
      · refine ⟨fun i ↦ (algebraMap A K t.1)⁻¹ * v i, ?_⟩
        ext i
        change t.1 • ((algebraMap A K t.1)⁻¹ * v i) = v i
        rw [← algebraMap_smul K, smul_eq_mul, mul_inv_cancel_left₀ htK]
  have hg0_mk1 : ∀ w : Fin s → A, g0 (LocalizedModule.mk w 1) = f w := fun w ↦ by
    simp [g0]
  have hlift : ∀ (w : Fin s → A) (r : nonZeroDivisors A),
      g0 (LocalizedModule.mk w r) = (algebraMap A K r.1)⁻¹ • f w := fun w r ↦ by
    have hrK : algebraMap A K r.1 ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero r.2
        (FaithfulSMul.algebraMap_injective A K (h0.trans (map_zero _).symm))
    apply smul_right_injective (Fin s → K) hrK
    dsimp only
    rw [← mul_smul, mul_inv_cancel₀ hrK, one_smul, algebraMap_smul,
      ← LinearMap.map_smul, LocalizedModule.smul'_mk]
    have hmk : LocalizedModule.mk (r.1 • w) r = LocalizedModule.mk w 1 := by
      rw [LocalizedModule.mk_eq]; exact ⟨1, by simp [Submonoid.smul_def]⟩
    rw [hmk]
    exact hg0_mk1 w
  let g : LocalizedModule (nonZeroDivisors A) (Fin s → A) →ₗ[K] (Fin s → K) :=
    { toFun := g0
      map_add' := fun x y ↦ map_add g0 x y
      map_smul' := fun c x ↦ by
        obtain ⟨⟨a, t⟩, hc⟩ := IsLocalization.surj (nonZeroDivisors A) c
        have htK : algebraMap A K t.1 ≠ 0 := by
          intro h0
          exact nonZeroDivisors.ne_zero t.2
            (FaithfulSMul.algebraMap_injective A K (h0.trans (map_zero _).symm))
        have hc_eq : c = algebraMap A K a * (algebraMap A K t.1)⁻¹ := by
          rw [← hc, mul_assoc, mul_inv_cancel₀ htK, mul_one]
        induction x using LocalizedModule.induction_on with
        | h v u =>
          have hsmul : c • LocalizedModule.mk v u = LocalizedModule.mk (a • v) (t * u) := by
            apply smul_right_injective (LocalizedModule (nonZeroDivisors A) (Fin s → A)) htK
            dsimp only
            rw [← mul_smul, mul_comm (algebraMap A K t.1) c, hc, algebraMap_smul,
              algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.smul'_mk,
              LocalizedModule.mk_eq]
            refine ⟨1, ?_⟩
            simp only [Submonoid.smul_def, one_smul, Submonoid.coe_mul, ← mul_smul]
            congr 1
            ring
          rw [hsmul, hlift, hlift, hc_eq, map_smul, ← algebraMap_smul K a (f v),
            Submonoid.coe_mul, map_mul, mul_inv]
          ext i
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
  have hg_bij : Function.Bijective g := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using LocalizedModule.induction_on with
      | h w r =>
        change g0 (LocalizedModule.mk w r) = 0 at hx
        rw [hlift] at hx
        have hrK : algebraMap A K r.1 ≠ 0 := by
          intro h0
          exact nonZeroDivisors.ne_zero r.2
            (FaithfulSMul.algebraMap_injective A K (h0.trans (map_zero _).symm))
        have hfw : f w = 0 := by
          have := congrArg (algebraMap A K r.1 • ·) hx
          simpa [← mul_smul, mul_inv_cancel₀ hrK] using this
        have hw0 : w = 0 := by
          ext i
          have hi := congrFun hfw i
          exact FaithfulSMul.algebraMap_injective A K (hi.trans (map_zero _).symm)
        rw [hw0, LocalizedModule.zero_mk]
    · intro v
      obtain ⟨d, hd0, hcl⟩ := exists_common_denom (A := A) v
      choose a ha using hcl
      refine ⟨LocalizedModule.mk a ⟨d, mem_nonZeroDivisors_of_ne_zero hd0⟩, ?_⟩
      change g0 (LocalizedModule.mk a ⟨d, _⟩) = v
      rw [hlift]
      have hdK : algebraMap A K d ≠ 0 := by
        intro h0
        exact hd0 (FaithfulSMul.algebraMap_injective A K (h0.trans (map_zero _).symm))
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, f, LinearMap.coe_mk, AddHom.coe_mk]
      rw [ha i, inv_mul_cancel_left₀ hdK]
  rw [(LinearEquiv.ofBijective g hg_bij).finrank_eq, Module.finrank_fin_fun]

private lemma finrank_localizedModule_le_of_inj {A : Type*} [CommRing A] [IsDomain A]
    {N : Type*} [AddCommGroup N] [Module A N] [Module.Finite A N]
    {V : Type*} [AddCommGroup V] [Module (FractionRing A) V] [Module.Finite (FractionRing A) V]
    [Module A V] [IsScalarTower A (FractionRing A) V]
    (j : N →ₗ[A] V) (hj : Function.Injective j) :
    Module.finrank (FractionRing A) (LocalizedModule (nonZeroDivisors A) N) ≤
      Module.finrank (FractionRing A) V := by
  let K := FractionRing A
  have _ : Module.Finite K (LocalizedModule (nonZeroDivisors A) N) :=
    finite_localizedModule_fractionRing
  let g0 : LocalizedModule (nonZeroDivisors A) N →ₗ[A] V :=
    LocalizedModule.lift (nonZeroDivisors A) j fun t ↦ by
      rw [Module.End.isUnit_iff]
      have htK : algebraMap A K t.1 ≠ 0 := by
        intro h0
        exact nonZeroDivisors.ne_zero t.2
          (FaithfulSMul.algebraMap_injective A K (h0.trans (map_zero _).symm))
      refine ⟨fun u v h ↦ ?_, fun v ↦ ?_⟩
      · exact smul_right_injective V htK (by simpa [algebraMap_smul] using h)
      · refine ⟨(algebraMap A K t.1)⁻¹ • v, ?_⟩
        change t.1 • ((algebraMap A K t.1)⁻¹ • v) = v
        rw [← algebraMap_smul K, ← mul_smul, mul_inv_cancel₀ htK, one_smul]
  have hg0_mk1 : ∀ z : N, g0 (LocalizedModule.mk z 1) = j z := fun z ↦ by
    simp [g0]
  have hlift : ∀ (z : N) (r : nonZeroDivisors A),
      g0 (LocalizedModule.mk z r) = (algebraMap A K r.1)⁻¹ • j z := fun z r ↦ by
    have hrK : algebraMap A K r.1 ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero r.2
        (FaithfulSMul.algebraMap_injective A K (h0.trans (map_zero _).symm))
    apply smul_right_injective V hrK
    dsimp only
    rw [← mul_smul, mul_inv_cancel₀ hrK, one_smul, algebraMap_smul,
      ← LinearMap.map_smul, LocalizedModule.smul'_mk]
    have hmk : LocalizedModule.mk (r.1 • z) r = LocalizedModule.mk z 1 := by
      rw [LocalizedModule.mk_eq]; exact ⟨1, by simp [Submonoid.smul_def]⟩
    rw [hmk]
    exact hg0_mk1 z
  let g : LocalizedModule (nonZeroDivisors A) N →ₗ[K] V :=
    { toFun := g0
      map_add' := fun x y ↦ map_add g0 x y
      map_smul' := fun c x ↦ by
        obtain ⟨⟨a, t⟩, hc⟩ := IsLocalization.surj (nonZeroDivisors A) c
        have htK : algebraMap A K t.1 ≠ 0 := by
          intro h0
          exact nonZeroDivisors.ne_zero t.2
            (FaithfulSMul.algebraMap_injective A K (h0.trans (map_zero _).symm))
        have hc_eq : c = algebraMap A K a * (algebraMap A K t.1)⁻¹ := by
          rw [← hc, mul_assoc, mul_inv_cancel₀ htK, mul_one]
        induction x using LocalizedModule.induction_on with
        | h w u =>
          have hsmul : c • LocalizedModule.mk w u = LocalizedModule.mk (a • w) (t * u) := by
            apply smul_right_injective (LocalizedModule (nonZeroDivisors A) N) htK
            dsimp only
            rw [← mul_smul, mul_comm (algebraMap A K t.1) c, hc, algebraMap_smul,
              algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.smul'_mk,
              LocalizedModule.mk_eq]
            refine ⟨1, ?_⟩
            simp only [Submonoid.smul_def, one_smul, Submonoid.coe_mul, ← mul_smul]
            congr 1
            ring
          rw [hsmul, hlift, hlift, hc_eq, map_smul, ← algebraMap_smul K a (j w),
            Submonoid.coe_mul, map_mul, mul_inv, ← mul_smul, ← mul_smul]
          simp only [RingHom.id_apply]
          congr 1
          ring }
  have hg_inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using LocalizedModule.induction_on with
    | h w r =>
      have hrK : algebraMap A K r.1 ≠ 0 := by
        intro h0
        exact nonZeroDivisors.ne_zero r.2
          (FaithfulSMul.algebraMap_injective A K (h0.trans (map_zero _).symm))
      change g0 (LocalizedModule.mk w r) = 0 at hx
      rw [hlift] at hx
      have hjw : j w = 0 := by
        have := congrArg (algebraMap A K r.1 • ·) hx
        simpa [← mul_smul, mul_inv_cancel₀ hrK] using this
      have hw0 : w = 0 := hj (hjw.trans (map_zero j).symm)
      rw [hw0, LocalizedModule.zero_mk]
  exact LinearMap.finrank_le_finrank_of_injective hg_inj

/-- **Domain case of DCC up to nilpotence**: over a Noetherian `F`-finite integral domain `A` of
characteristic `p`, assuming all finitely generated torsion Cartier `A`-modules of level `k ≥ 1`
satisfy DCC up to nilpotence, every finitely generated Cartier `A`-module of level `k` satisfies
DCC up to nilpotence. -/
private lemma hasDCCUpToNilpotence_domain
    {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (p k : ℕ) [Fact p.Prime] [CharP A p] (hk : 1 ≤ k) (hfin : (frobenius A p).Finite)
    (htors : ∀ (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N]
      (CN : CartierAction A p k N), Module.IsTorsion A N → CN.HasDCCUpToNilpotence)
    {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (C : CartierAction A p k M) : C.HasDCCUpToNilpotence := by
  classical
  let K := FractionRing A
  have hp0 : p ≠ 0 := Nat.Prime.ne_zero Fact.out
  have hq : 2 ≤ p ^ k := by
    have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
    calc
      2 ≤ p ^ 1 := by simpa using hp2
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  have hinj_AK : Function.Injective (algebraMap A K) := FaithfulSMul.algebraMap_injective A K
  have _ : CharP K p := charP_of_injective_algebraMap hinj_AK p
  have hfin_K : (frobenius K p).Finite := frobenius_finite_fractionRing p hfin
  -- Obtain a generic Cartier frame on `A` and a nonzero Cartier operator `ψ₁` on `K`.
  obtain ⟨m_fr, d₀, u_fr, ψ_fr, hd₀, hframe⟩ := exists_generic_cartierFrame p hfin k
  have hex_j0 : ∃ j₀ : Fin m_fr, ψ_fr j₀ 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : d₀ * 1 = 0 := by
      rw [hframe 1]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hall j, zero_pow (by omega), zero_mul]
    exact hd₀ (by simpa using h0)
  obtain ⟨j₀, hj₀⟩ := hex_j0
  let ψ₁ : Ring.CartierOperator K p k := (ψ_fr j₀).localize hp0 (nonZeroDivisors A) K
  have hψ₁_ne : ∃ z : K, ψ₁ z ≠ 0 := by
    refine ⟨1, ?_⟩
    have h1 : ψ₁ 1 = algebraMap A K (ψ_fr j₀ 1) := by
      simpa using (ψ_fr j₀).localize_algebraMap hp0 (nonZeroDivisors A) K 1
    rw [h1]
    intro h0
    exact hj₀ (hinj_AK (h0.trans (map_zero _).symm))
  -- Strong induction on the generic rank `r`.
  suffices hind : ∀ r : ℕ, ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
      (C : CartierAction A p k M),
      Module.finrank K (LocalizedModule (nonZeroDivisors A) M) ≤ r → C.HasDCCUpToNilpotence from
    hind (Module.finrank K (LocalizedModule (nonZeroDivisors A) M)) M C le_rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ihr =>
    intro M _ _ _ C hrank
    have _ : Module.Finite K (LocalizedModule (nonZeroDivisors A) M) :=
      finite_localizedModule_fractionRing
    -- Base case: generic rank 0 means `M` is torsion.
    by_cases hrank0 : Module.finrank K (LocalizedModule (nonZeroDivisors A) M) = 0
    · refine htors M C ?_
      intro x
      have hsub : Subsingleton (LocalizedModule (nonZeroDivisors A) M) :=
        Module.finrank_zero_iff.mp hrank0
      have h0 : LocalizedModule.mk x (1 : nonZeroDivisors A) = 0 := Subsingleton.elim _ _
      rw [← LocalizedModule.zero_mk (1 : nonZeroDivisors A), LocalizedModule.mk_eq] at h0
      obtain ⟨c, hc⟩ := h0
      exact ⟨c, by simpa using hc⟩
    -- Step 1: reduce to torsion-free `M` by modding out `Mtors`.
    let Mtors : Submodule A M :=
      { carrier := {x : M | ∃ a : nonZeroDivisors A, a.1 • x = 0}
        add_mem' := fun {x y} ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, by
          simp only [Submonoid.coe_mul, smul_add]
          rw [mul_smul, smul_comm a.1 b.1 x, ha, smul_zero, zero_add, mul_smul, hb, smul_zero]⟩
        zero_mem' := ⟨1, smul_zero _⟩
        smul_mem' := fun c x ⟨a, ha⟩ ↦ ⟨a, by rw [smul_comm, ha, smul_zero]⟩ }
    have hMtors_stab : C.IsStable Mtors := by
      rw [C.isStable_iff]
      rintro i x ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [← C.map_pow_smul i a.1 x]
      have hpow : a.1 ^ (p ^ k) • x = 0 := by
        have hsplit : p ^ k = (p ^ k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
        rw [hsplit, pow_succ, mul_smul, ha, smul_zero]
      rw [hpow, map_zero]
    have hMtors_dcc : (C.restrict Mtors hMtors_stab).HasDCCUpToNilpotence := by
      refine htors Mtors (C.restrict Mtors hMtors_stab) ?_
      rintro ⟨x, a, ha⟩
      exact ⟨a, Subtype.ext ha⟩
    suffices htf : ∀ (M' : Type u) [AddCommGroup M'] [Module A M'] [Module.Finite A M']
        (C' : CartierAction A p k M'),
        Module.finrank K (LocalizedModule (nonZeroDivisors A) M') ≤ r →
        (∀ (a : A) (x : M'), a ≠ 0 → a • x = 0 → x = 0) →
        C'.HasDCCUpToNilpotence by
      refine C.hasDCCUpToNilpotence_of_submodule Mtors hMtors_stab hMtors_dcc ?_
      refine htf (M ⧸ Mtors) (C.quotient Mtors hMtors_stab) ?_ ?_
      · -- `finrank K (LocalizedModule (M ⧸ Mtors)) ≤ finrank K (LocalizedModule M) ≤ r`
        have _ : Module.Finite K (LocalizedModule (nonZeroDivisors A) (M ⧸ Mtors)) :=
          finite_localizedModule_fractionRing
        let qK : LocalizedModule (nonZeroDivisors A) M →ₗ[K]
            LocalizedModule (nonZeroDivisors A) (M ⧸ Mtors) :=
          LocalizedModule.map (nonZeroDivisors A) Mtors.mkQ
        have hqK_surj : Function.Surjective qK := by
          intro y
          induction y using LocalizedModule.induction_on with
          | h q t =>
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Mtors q
            exact ⟨LocalizedModule.mk x t, by
              change LocalizedModule.map (nonZeroDivisors A) Mtors.mkQ (LocalizedModule.mk x t) = _
              rw [LocalizedModule.map_mk]; rfl⟩
        exact (LinearMap.finrank_le_finrank_of_surjective hqK_surj).trans hrank
      · intro a q ha hq
        induction q using Submodule.Quotient.induction_on with
        | _ x =>
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
          rw [Submodule.Quotient.mk_eq_zero]
          obtain ⟨b, hb⟩ := hq
          exact ⟨⟨b.1 * a, mul_mem b.2 (mem_nonZeroDivisors_of_ne_zero ha)⟩, by
            simpa [mul_smul] using hb⟩
    -- Now prove DCC up to nilpotence for a torsion-free `M` of generic rank `r₀ ≤ r`.
    intro M _ _ _ C hrank htf_M
    have _ : Module.Finite K (LocalizedModule (nonZeroDivisors A) M) :=
      finite_localizedModule_fractionRing
    let r₀ := Module.finrank K (LocalizedModule (nonZeroDivisors A) M)
    by_cases hr₀0 : r₀ = 0
    · refine htors M C ?_
      intro x
      have hsub : Subsingleton (LocalizedModule (nonZeroDivisors A) M) :=
        Module.finrank_zero_iff.mp hr₀0
      have h0 : LocalizedModule.mk x (1 : nonZeroDivisors A) = 0 := Subsingleton.elim _ _
      rw [← LocalizedModule.zero_mk (1 : nonZeroDivisors A), LocalizedModule.mk_eq] at h0
      obtain ⟨c, hc⟩ := h0
      exact ⟨c, by simpa using hc⟩
    -- Step 2: construct `e : Fin r₀ → M`, injective `j : M →ₗ[A] (Fin r₀ → K)`, and `d_M ≠ 0`.
    let B₀ : Module.Basis (Fin r₀) K (LocalizedModule (nonZeroDivisors A) M) :=
      Module.finBasis K (LocalizedModule (nonZeroDivisors A) M)
    have hbasis_lift : ∀ a : Fin r₀, ∃ (e : M) (t : nonZeroDivisors A),
        LocalizedModule.mk e (1 : nonZeroDivisors A) = algebraMap A K t.1 • B₀ a := fun a ↦ by
      induction hBa : B₀ a using LocalizedModule.induction_on with
      | h m t =>
        refine ⟨m, t, ?_⟩
        rw [algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
        exact ⟨1, by simp [Submonoid.smul_def]⟩
    choose e_vec t_vec ht_vec using hbasis_lift
    let u_units : Fin r₀ → Kˣ := fun a ↦
      Units.mk0 (algebraMap A K (t_vec a).1) fun h0 ↦
        nonZeroDivisors.ne_zero (t_vec a).2 (hinj_AK (h0.trans (map_zero _).symm))
    let B : Module.Basis (Fin r₀) K (LocalizedModule (nonZeroDivisors A) M) := B₀.unitsSMul u_units
    have hB_eq : ∀ a : Fin r₀, B a = LocalizedModule.mk (e_vec a) 1 := fun a ↦ by
      simp only [B, Module.Basis.unitsSMul_apply, u_units, Units.smul_def, Units.val_mk0]
      exact (ht_vec a).symm
    let j : M →ₗ[A] (Fin r₀ → K) :=
      (B.equivFun.toLinearMap.restrictScalars A).comp
        (LocalizedModule.mkLinearMap (nonZeroDivisors A) M)
    have hj_apply : ∀ x : M, j x = B.equivFun (LocalizedModule.mk x 1) := fun _ ↦ rfl
    have hj_smul : ∀ (c : A) (x : M) (a : Fin r₀),
        j (c • x) a = algebraMap A K c * j x a := fun c x a ↦ by
      rw [map_smul, Pi.smul_apply, ← algebraMap_smul K, smul_eq_mul]
    have hj_inj : Function.Injective j := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have h0 : LocalizedModule.mk x (1 : nonZeroDivisors A) = 0 :=
        B.equivFun.injective (hx.trans (map_zero B.equivFun).symm)
      rw [← LocalizedModule.zero_mk (1 : nonZeroDivisors A), LocalizedModule.mk_eq] at h0
      obtain ⟨c, hc⟩ := h0
      exact htf_M c.1 x (nonZeroDivisors.ne_zero c.2) (by simpa [Submonoid.smul_def] using hc)
    have hj_e : ∀ a : Fin r₀, j (e_vec a) = Pi.single a (1 : K) := fun a ↦ by
      ext b
      rw [hj_apply, ← hB_eq a, Module.Basis.equivFun_self]
      simp [Pi.single_apply, eq_comm]
    -- Find `d_M ≠ 0` such that `d_M • M ⊆ span A (range e_vec)`.
    obtain ⟨sM, hsM⟩ := Module.Finite.fg_top (R := A) (M := M)
    obtain ⟨d_M, hd_M, hcl_M⟩ := exists_common_denom (A := A)
      (fun p' : sM × Fin r₀ ↦ j p'.1.1 p'.2)
    have hdM_span : ∀ x : M, ∃ y : Fin r₀ → A, d_M • x = ∑ a : Fin r₀, y a • e_vec a := by
      intro x
      have hx : x ∈ Submodule.span A (sM : Set M) := by rw [hsM]; trivial
      have hex_y : ∀ z ∈ Submodule.span A (sM : Set M),
          ∃ y : Fin r₀ → A, ∀ a : Fin r₀, algebraMap A K (y a) = algebraMap A K d_M * j z a := by
        intro z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · intro m hm
          choose y hy using fun a : Fin r₀ ↦ hcl_M (⟨m, hm⟩, a)
          exact ⟨y, hy⟩
        · exact ⟨0, fun a ↦ by simp⟩
        · rintro m₁ m₂ _ _ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
          refine ⟨y₁ + y₂, fun a ↦ ?_⟩
          simp [map_add, hy₁ a, hy₂ a, mul_add]
        · rintro c m _ ⟨y, hy⟩
          refine ⟨c • y, fun a ↦ ?_⟩
          rw [Pi.smul_apply, smul_eq_mul, map_mul, hy a, hj_smul]
          ring
      obtain ⟨y, hy⟩ := hex_y x hx
      refine ⟨y, hj_inj ?_⟩
      ext a
      rw [hj_smul, map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single a]
      · rw [hj_smul, hj_e, Pi.single_eq_same, mul_one, hy a]
      · intro b _ hba
        rw [hj_smul, hj_e, Pi.single_eq_of_ne (Ne.symm hba), mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hdM_K : algebraMap A K d_M ≠ 0 := fun h0 ↦ hd_M (hinj_AK (h0.trans (map_zero _).symm))
    -- Step 3: represent each `C.op i` via a matrix `Cmat i : Fin r₀ → Fin r₀ → K`.
    have hex_mat : ∀ (i : Fin C.numOps) (a b : Fin r₀),
        ∃ c : K, ∀ x : A, j (C.op i (x • e_vec b)) a = ψ₁ (c * algebraMap A K x) := by
      intro i a b
      have hcoord : ∀ x : A, ∃ y : A,
          algebraMap A K y = algebraMap A K d_M * j (C.op i (x • e_vec b)) a := by
        intro x
        obtain ⟨y, hy⟩ := hdM_span (C.op i (x • e_vec b))
        refine ⟨y a, ?_⟩
        have hja := congrFun (congrArg j hy) a
        rw [hj_smul, map_sum, Finset.sum_apply] at hja
        rw [Finset.sum_eq_single a] at hja
        · rw [hj_smul, hj_e, Pi.single_eq_same, mul_one] at hja
          exact hja.symm
        · intro c _ hca
          rw [hj_smul, hj_e, Pi.single_eq_of_ne (Ne.symm hca), mul_zero]
        · intro h; exact absurd (Finset.mem_univ a) h
      choose φFun hφFun using hcoord
      let φ : Ring.CartierOperator A p k :=
        { toFun := φFun
          map_zero' := hinj_AK (by rw [hφFun, zero_smul, map_zero, map_zero, Pi.zero_apply,
            mul_zero, map_zero])
          map_add' := fun x y ↦ hinj_AK (by
            rw [map_add, hφFun, hφFun, hφFun, add_smul, map_add, map_add, Pi.add_apply, mul_add])
          map_pow_mul' := fun c x ↦ hinj_AK (by
            rw [map_mul, hφFun, hφFun, mul_smul, C.map_pow_smul, hj_smul]
            ring) }
      let Φ : Ring.CartierOperator K p k :=
        (algebraMap A K d_M)⁻¹ • (φ.localize hp0 (nonZeroDivisors A) K)
      obtain ⟨w, hw⟩ := exists_eq_mulRight_of_ne_zero p hfin_K k ψ₁ hψ₁_ne Φ
      refine ⟨w, fun x ↦ ?_⟩
      have hΦx : Φ (algebraMap A K x) = j (C.op i (x • e_vec b)) a := by
        rw [Ring.CartierOperator.smul_apply, φ.localize_algebraMap hp0 (nonZeroDivisors A) K x]
        change (algebraMap A K d_M)⁻¹ * algebraMap A K (φFun x) = _
        rw [hφFun x, inv_mul_cancel_left₀ hdM_K]
      rw [← hΦx, hw]
    choose Cmat hCmat using hex_mat
    -- Prove the universal matrix formula: `j (C.op i x) a = ψ₁ (∑ b, Cmat i a b * j x b)`.
    have hOp_eq : ∀ (i : Fin C.numOps) (x : M) (a : Fin r₀),
        j (C.op i x) a = ψ₁ (∑ b : Fin r₀, Cmat i a b * j x b) := by
      intro i x a
      obtain ⟨y, hy⟩ := hdM_span x
      have hy_j : ∀ b : Fin r₀, algebraMap A K d_M * j x b = algebraMap A K (y b) := fun b ↦ by
        have hjb := congrFun (congrArg j hy) b
        rw [hj_smul, map_sum, Finset.sum_apply] at hjb
        rw [Finset.sum_eq_single b] at hjb
        · rw [hj_smul, hj_e, Pi.single_eq_same, mul_one] at hjb
          exact hjb
        · intro c _ hcb
          rw [hj_smul, hj_e, Pi.single_eq_of_ne (Ne.symm hcb), mul_zero]
        · intro h; exact absurd (Finset.mem_univ b) h
      have hpow_x : d_M ^ (p ^ k) • x = ∑ b : Fin r₀, (d_M ^ (p ^ k - 1) * y b) • e_vec b := by
        have hsplit : p ^ k = (p ^ k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
        calc
          d_M ^ (p ^ k) • x = d_M ^ (p ^ k - 1) • (d_M • x) := by
            conv_lhs => rw [hsplit, pow_succ, mul_smul]
          _ = d_M ^ (p ^ k - 1) • ∑ b : Fin r₀, y b • e_vec b := by rw [hy]
          _ = ∑ b : Fin r₀, (d_M ^ (p ^ k - 1) * y b) • e_vec b := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [mul_smul]
      have hLHS : algebraMap A K d_M * j (C.op i x) a =
          ∑ b : Fin r₀, ψ₁ (Cmat i a b * algebraMap A K (d_M ^ (p ^ k - 1) * y b)) := by
        have h1 : d_M • C.op i x = ∑ b : Fin r₀, C.op i ((d_M ^ (p ^ k - 1) * y b) • e_vec b) := by
          rw [← C.map_pow_smul i d_M x, hpow_x, map_sum]
        have h2 := congrFun (congrArg j h1) a
        rw [hj_smul, map_sum, Finset.sum_apply] at h2
        rw [h2]
        refine Finset.sum_congr rfl fun b _ ↦ hCmat i a b _
      have hRHS : algebraMap A K d_M * ψ₁ (∑ b : Fin r₀, Cmat i a b * j x b) =
          ∑ b : Fin r₀, ψ₁ (Cmat i a b * algebraMap A K (d_M ^ (p ^ k - 1) * y b)) := by
        rw [← ψ₁.map_pow_mul (algebraMap A K d_M), Finset.mul_sum, ← ψ₁.coe_toAddMonoidHom,
          map_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        congr 1
        have hsplit : p ^ k = (p ^ k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
        rw [map_mul, map_pow, ← hy_j b]
        conv_lhs => rw [hsplit, pow_succ]
        ring
      exact mul_left_cancel₀ hdM_K (hLHS.trans hRHS.symm)
    -- Define the `K`-linear maps `L_i` and their joint image subspace `W ≤ (Fin r₀ → K)`.
    let L : Fin C.numOps → (Fin r₀ → K) →ₗ[K] (Fin r₀ → K) := fun i ↦
      { toFun := fun v a ↦ ∑ b : Fin r₀, Cmat i a b * v b
        map_add' := fun u v ↦ by
          ext a; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          ext a
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring }
    let W : Submodule K (Fin r₀ → K) := ⨆ i : Fin C.numOps, LinearMap.range (L i)
    -- Step 4: take an arbitrary descending `C`-stable chain `J` in `M`.
    rw [C.hasDCCUpToNilpotence_def]
    intro J hJ_anti hJ_stab
    -- Stabilize the `K`-dimension of `V n = span K (j '' J n)`.
    let V : ℕ → Submodule K (Fin r₀ → K) := fun n ↦ Submodule.span K (j '' (J n : Set M))
    have hV_anti : Antitone V := fun _ _ h ↦ Submodule.span_mono (Set.image_mono (hJ_anti h))
    have hfin_anti : Antitone (fun n ↦ Module.finrank K (V n)) :=
      fun _ _ h ↦ Submodule.finrank_mono (hV_anti h)
    have hstab_dim : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → Module.finrank K (V n) = Module.finrank K (V N₀) := by
      let S : Set ℕ := Set.range (fun n ↦ Module.finrank K (V n))
      have hSne : S.Nonempty := ⟨_, 0, rfl⟩
      obtain ⟨N₀, hN₀⟩ := Nat.sInf_mem hSne
      dsimp only at hN₀
      refine ⟨N₀, fun n hn ↦ le_antisymm (hfin_anti hn) ?_⟩
      rw [hN₀]
      exact Nat.sInf_le ⟨n, rfl⟩
    obtain ⟨N₀, hN₀⟩ := hstab_dim
    -- If `finrank K (V N₀) < r₀`, restrict to `J N₀` and apply inner IH `ihr`!
    by_cases hV_lt : Module.finrank K (V N₀) < r₀
    · let jN : J N₀ →ₗ[A] V N₀ :=
        { toFun := fun x ↦ ⟨j x.1, Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩
          map_add' := fun x y ↦ Subtype.ext (map_add j x.1 y.1)
          map_smul' := fun c x ↦ Subtype.ext (map_smul j c x.1) }
      have hjN_inj : Function.Injective jN := fun x y h ↦
        Subtype.ext (hj_inj (congrArg Subtype.val h))
      have hrank_JN : Module.finrank K (LocalizedModule (nonZeroDivisors A) (J N₀)) < r := by
        have hle : Module.finrank K (LocalizedModule (nonZeroDivisors A) (J N₀)) ≤
            Module.finrank K (V N₀) := finrank_localizedModule_le_of_inj jN hjN_inj
        exact lt_of_le_of_lt hle (lt_of_lt_of_le hV_lt hrank)
      have hDCC_JN : (C.restrict (J N₀) (hJ_stab N₀)).HasDCCUpToNilpotence :=
        ihr _ hrank_JN (J N₀) (C.restrict (J N₀) (hJ_stab N₀)) le_rfl
      let J' : ℕ → Submodule A (J N₀) := fun n ↦ (J (N₀ + n)).comap (J N₀).subtype
      have hJ'_anti : Antitone J' := fun _ _ h ↦
        Submodule.comap_mono (hJ_anti (Nat.add_le_add_left h N₀))
      have hJ'_stab : ∀ n, (C.restrict (J N₀) (hJ_stab N₀)).IsStable (J' n) := fun n ↦ by
        rw [isStable_def]
        refine Submodule.map_le_iff_le_comap.mp ?_
        rw [C.map_subtype_phi_restrict (J N₀) (hJ_stab N₀)]
        have hmap_le : (J' n).map (J N₀).subtype ≤ J (N₀ + n) := Submodule.map_comap_le _ _
        exact (C.phi_mono hmap_le).trans ((C.isStable_def _).mp (hJ_stab (N₀ + n)))
      obtain ⟨N₁, e₁, hNe⟩ := (hasDCCUpToNilpotence_def _).mp hDCC_JN J' hJ'_anti hJ'_stab
      refine ⟨N₀ + N₁, e₁, fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hmap_eq : (J' N₁).map (J N₀).subtype = J (N₀ + N₁) := by
        ext z
        simp only [J', Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hJ_anti (Nat.le_add_right N₀ N₁) hz, hz⟩⟩
      rw [← hmap_eq, ← C.map_subtype_phiIter_restrict (J N₀) (hJ_stab N₀)]
      have hle := Submodule.map_mono (f := (J N₀).subtype)
        (hNe (N₁ + m) (Nat.le_add_right N₁ m))
      refine hle.trans ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [Nat.add_assoc]
      exact hx
    -- Otherwise `finrank K (V n) = r₀` for all `n ≥ N₀`, so `V n = ⊤`, hence `M ⧸ J n` is torsion.
    have hV_top : ∀ n, N₀ ≤ n → V n = ⊤ := fun n hn ↦ by
      have hle₀ : Module.finrank K (V N₀) ≤ r₀ := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (V N₀)
      have heq : Module.finrank K (V n) = Module.finrank K (Fin r₀ → K) := by
        rw [Module.finrank_fin_fun, hN₀ n hn]
        omega
      exact Submodule.eq_top_of_finrank_eq heq
    -- Now split into Case A (`W = ⊤`) and Case B (`W < ⊤`).
    by_cases hW_top : W = ⊤
    · -- **Case A (`W = ⊤`)**: uniform test-element bound on annihilator ideals `I_n = (J n :_A M)`.
      have hex_w : ∀ a : Fin r₀, ∃ w : Fin C.numOps → (Fin r₀ → K),
          ∑ i : Fin C.numOps, L i (w i) = Pi.single a (1 : K) := fun a ↦ by
        have hmem : Pi.single a (1 : K) ∈ ⨆ i : Fin C.numOps, LinearMap.range (L i) := by
          change Pi.single a (1 : K) ∈ W
          rw [hW_top]; trivial
        have hle_fin : (⨆ i : Fin C.numOps, LinearMap.range (L i)) ≤
            { carrier := {v : Fin r₀ → K | ∃ w : Fin C.numOps → (Fin r₀ → K), ∑ i, L i (w i) = v}
              zero_mem' := ⟨0, by simp⟩
              add_mem' := fun {v₁ v₂} ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦
                ⟨w₁ + w₂, by simp [map_add, Finset.sum_add_distrib, hw₁, hw₂]⟩
              smul_mem' := fun c v ⟨w, hw⟩ ↦
                ⟨fun i ↦ c • w i, by simp [map_smul, ← Finset.smul_sum, hw]⟩ } := by
          refine iSup_le fun i _ ⟨u, hu⟩ ↦ ?_
          refine ⟨fun j ↦ if j = i then u else 0, ?_⟩
          rw [Finset.sum_eq_single i]
          · simp [hu]
          · intro j _ hji; simp [hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        exact hle_fin hmem
      choose w hw using hex_w
      obtain ⟨d₁, hd₁, hcl₁⟩ := exists_common_denom (A := A)
        (fun p' : Fin r₀ × Fin C.numOps × Fin r₀ ↦ w p'.1 p'.2.1 p'.2.2)
      choose wA hwA using hcl₁
      let m_vec : Fin r₀ → Fin C.numOps → M := fun a i ↦ ∑ b : Fin r₀, wA (a, i, b) • e_vec b
      have hjm : ∀ a i, j (m_vec a i) = algebraMap A K d₁ • w a i := fun a i ↦ by
        ext b
        dsimp only [m_vec]
        rw [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single b]
        · rw [hj_smul, hj_e, Pi.single_eq_same, mul_one, hwA (a, i, b)]
        · intro c _ hcb
          rw [hj_smul, hj_e, Pi.single_eq_of_ne (Ne.symm hcb), mul_zero]
        · intro h; exact absurd (Finset.mem_univ b) h
      have hsum_op : ∀ (a : Fin r₀) (x : A),
          ψ_fr j₀ (x * d₁) • e_vec a = ∑ i : Fin C.numOps, C.op i (x • m_vec a i) := by
        intro a x
        apply hj_inj
        ext c
        rw [hj_smul, hj_e, map_sum, Finset.sum_apply]
        have hRHS : ∑ i : Fin C.numOps, j (C.op i (x • m_vec a i)) c =
            ψ₁ (algebraMap A K (x * d₁) * (Pi.single a (1 : K) : Fin r₀ → K) c) := by
          have hterm : ∀ i : Fin C.numOps,
              j (C.op i (x • m_vec a i)) c =
                ψ₁ (algebraMap A K (x * d₁) * L i (w a i) c) := fun i ↦ by
            rw [hOp_eq i (x • m_vec a i) c]
            congr 1
            have hxm : ∀ b : Fin r₀, j (x • m_vec a i) b =
                algebraMap A K x * (algebraMap A K d₁ * w a i b) := fun b ↦ by
              rw [hj_smul, hjm a i, Pi.smul_apply, smul_eq_mul]
            simp_rw [hxm]
            change ∑ b : Fin r₀, Cmat i c b *
                (algebraMap A K x * (algebraMap A K d₁ * w a i b)) =
              algebraMap A K (x * d₁) * ∑ b : Fin r₀, Cmat i c b * w a i b
            rw [map_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            ring
          simp_rw [hterm]
          rw [← ψ₁.coe_toAddMonoidHom, ← map_sum, ← Finset.mul_sum]
          congr 2
          simpa [Finset.sum_apply] using congrFun (hw a) c
        rw [hRHS]
        by_cases hca : c = a
        · subst hca
          simp only [Pi.single_eq_same, mul_one]
          exact ((ψ_fr j₀).localize_algebraMap hp0 (nonZeroDivisors A) K (x * d₁)).symm
        · simp [Pi.single_eq_of_ne hca]
      -- Express each `ψ_fr l` in terms of `ψ₁` on `K`, then clear denominators with `d₂ ≠ 0`.
      have hex_vK : ∀ l : Fin m_fr, ∃ vK : K,
          ∀ z : K, (ψ_fr l).localize hp0 (nonZeroDivisors A) K z = ψ₁ (vK * z) := fun l ↦
        exists_eq_mulRight_of_ne_zero p hfin_K k ψ₁ hψ₁_ne
          ((ψ_fr l).localize hp0 (nonZeroDivisors A) K)
      choose vK hvK using hex_vK
      obtain ⟨d₂, hd₂, hcl₂⟩ := exists_common_denom (A := A) vK
      choose vA hvA using hcl₂
      have hv_eq : ∀ (l : Fin m_fr) (x : A),
          d₂ * ψ_fr l x = ψ_fr j₀ (d₂ ^ (p ^ k - 1) * vA l * x) := fun l x ↦ by
        apply hinj_AK
        have hsplit : p ^ k = (p ^ k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
        rw [map_mul, ← (ψ_fr l).localize_algebraMap hp0 (nonZeroDivisors A) K x, hvK l,
          ← (ψ_fr j₀).localize_algebraMap hp0 (nonZeroDivisors A) K (d₂ ^ (p ^ k - 1) * vA l * x)]
        change algebraMap A K d₂ * ψ₁ (vK l * algebraMap A K x) =
          ψ₁ (algebraMap A K (d₂ ^ (p ^ k - 1) * vA l * x))
        rw [← ψ₁.map_pow_mul (algebraMap A K d₂)]
        congr 1
        rw [map_mul, map_mul, map_pow, hvA l]
        conv_lhs => rw [hsplit, pow_succ]
        ring
      -- Build the scaled generic Cartier frame `ψ_tilde l x = d_M * d₂ * ψ_fr l (d₁ * x)`.
      let ψ_tilde : Fin m_fr → Ring.CartierOperator A p k := fun l ↦
        { toFun := fun x ↦ d_M * d₂ * ψ_fr l (d₁ * x)
          map_zero' := by simp
          map_add' := fun x y ↦ by rw [mul_add, (ψ_fr l).map_add, mul_add]
          map_pow_mul' := fun c x ↦ by
            rw [show d₁ * (c ^ (p ^ k) * x) = c ^ (p ^ k) * (d₁ * x) by ring,
              (ψ_fr l).map_pow_mul]
            ring }
      have hframe_tilde : ∀ x : A,
          ((d_M * d₂) ^ (p ^ k) * d₀ * d₁) * x =
            ∑ l : Fin m_fr, (ψ_tilde l x) ^ (p ^ k) * u_fr l := fun x ↦ by
        calc
          ((d_M * d₂) ^ (p ^ k) * d₀ * d₁) * x
              = (d_M * d₂) ^ (p ^ k) * (d₀ * (d₁ * x)) := by ring
          _ = (d_M * d₂) ^ (p ^ k) * ∑ l : Fin m_fr, (ψ_fr l (d₁ * x)) ^ (p ^ k) * u_fr l := by
              rw [hframe (d₁ * x)]
          _ = ∑ l : Fin m_fr, (ψ_tilde l x) ^ (p ^ k) * u_fr l := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              change (d_M * d₂) ^ (p ^ k) * ((ψ_fr l (d₁ * x)) ^ (p ^ k) * u_fr l) =
                (d_M * d₂ * ψ_fr l (d₁ * x)) ^ (p ^ k) * u_fr l
              rw [show (d_M * d₂ * ψ_fr l (d₁ * x)) ^ (p ^ k) =
                  (d_M * d₂) ^ (p ^ k) * (ψ_fr l (d₁ * x)) ^ (p ^ k) from mul_pow _ _ _, mul_assoc]
      have hd_tilde : (d_M * d₂) ^ (p ^ k) * d₀ * d₁ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hd_M hd₂)) hd₀) hd₁
      obtain ⟨c₁, hc₁, htest⟩ :=
        exists_testElem_of_generic_cartierFrame hq hd_tilde u_fr ψ_tilde hframe_tilde
      -- Show `c₁ ^ 3 • M ≤ J n` for every `n ≥ N₀`.
      have hc₁_le : ∀ n, N₀ ≤ n → ∀ x : M, c₁ ^ 3 • x ∈ J n := by
        intro n hn
        let In : Ideal A :=
          { carrier := {r : A | ∀ m : M, r • m ∈ J n}
            add_mem' := fun hx hy m ↦ by rw [add_smul]; exact (J n).add_mem (hx m) (hy m)
            zero_mem' := fun m ↦ by rw [zero_smul]; exact (J n).zero_mem
            smul_mem' := fun c r hr m ↦ by
              change (c * r) • m ∈ J n
              rw [mul_smul]
              exact (J n).smul_mem c (hr m) }
        have hIn_ne : In ≠ ⊥ := by
          have hex_sa : ∀ a : Fin r₀, ∃ s : A, s ≠ 0 ∧ s • e_vec a ∈ J n := fun a ↦ by
            have hmem : Pi.single a (1 : K) ∈ V n := by rw [hV_top n hn]; trivial
            dsimp only [V] at hmem
            rw [Submodule.mem_span_iff_exists_finset_subset] at hmem
            obtain ⟨f, t, ht_sub, _, hf⟩ := hmem
            have hex_pre : ∀ v : t, ∃ m : M, m ∈ J n ∧ j m = v.1 := fun v ↦ ht_sub v.2
            choose m_pre hm_pre_mem hm_pre_j using hex_pre
            obtain ⟨s, hs0, hcl_s⟩ := exists_common_denom (A := A) (fun v : t ↦ f v.1)
            choose c_s hc_s using hcl_s
            refine ⟨s, hs0, ?_⟩
            have heq : s • e_vec a = ∑ v ∈ t.attach, c_s v • m_pre v := by
              apply hj_inj
              rw [map_smul, hj_e, map_sum, ← hf, ← algebraMap_smul K s, Finset.smul_sum,
                ← Finset.sum_attach t]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [map_smul, hm_pre_j v, ← algebraMap_smul K (c_s v), hc_s v, mul_smul]
            rw [heq]
            exact Submodule.sum_mem _ fun v _ ↦ (J n).smul_mem _ (hm_pre_mem v)
          choose s_a hs_a0 hs_a_mem using hex_sa
          intro hbot
          have hprod0 : d_M * ∏ a : Fin r₀, s_a a ≠ 0 :=
            mul_ne_zero hd_M (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hs_a0 a)
          have hprod_mem : d_M * ∏ a : Fin r₀, s_a a ∈ In := by
            intro m
            obtain ⟨y, hy⟩ := hdM_span m
            have heq : (d_M * ∏ a : Fin r₀, s_a a) • m =
                ∑ a : Fin r₀, (y a * ∏ b ∈ Finset.univ.erase a, s_a b) • (s_a a • e_vec a) := by
              rw [mul_comm d_M, mul_smul, hy, Finset.smul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a), ← mul_smul, ← mul_smul]
              congr 1
              ring
            rw [heq]
            exact Submodule.sum_mem _ fun a _ ↦ (J n).smul_mem _ (hs_a_mem a)
          rw [hbot] at hprod_mem
          exact hprod0 hprod_mem
        have hIn_stab : ∀ l : Fin m_fr, (ψ_tilde l).imageIdeal In ≤ In := by
          intro l z hz
          obtain ⟨r, hr, rfl⟩ := ((ψ_tilde l).mem_imageIdeal_iff In z).mp hz
          intro m
          obtain ⟨y, hy⟩ := hdM_span m
          have he_mem : ∀ a : Fin r₀, (d₂ * ψ_fr l (d₁ * r)) • e_vec a ∈ J n := fun a ↦ by
            rw [hv_eq l (d₁ * r),
              show d₂ ^ (p ^ k - 1) * vA l * (d₁ * r) = (d₂ ^ (p ^ k - 1) * vA l * r) * d₁ by ring,
              hsum_op a]
            refine Submodule.sum_mem _ fun i _ ↦ ?_
            have hmem_m : (d₂ ^ (p ^ k - 1) * vA l * r) • m_vec a i ∈ J n := by
              rw [mul_smul]
              exact (J n).smul_mem _ (hr (m_vec a i))
            exact (C.isStable_iff (J n)).mp (hJ_stab n) i _ hmem_m
          have heq : ψ_tilde l r • m =
              ∑ a : Fin r₀, y a • ((d₂ * ψ_fr l (d₁ * r)) • e_vec a) := by
            change (d_M * d₂ * ψ_fr l (d₁ * r)) • m = _
            rw [show d_M * d₂ * ψ_fr l (d₁ * r) = (d₂ * ψ_fr l (d₁ * r)) * d_M by ring,
              mul_smul, hy, Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [smul_comm]
          rw [heq]
          exact Submodule.sum_mem _ fun a _ ↦ (J n).smul_mem _ (he_mem a)
        exact htest In hIn_ne hIn_stab
      -- Pass to the torsion quotient `M ⧸ L₀` where `L₀ = ⨆ e, C.PhiIter e (c₁^3 • ⊤)`.
      let S₀ : Submodule A M := (⊤ : Submodule A M).map (LinearMap.lsmul A M (c₁ ^ 3))
      let L₀ : Submodule A M := ⨆ e : ℕ, C.PhiIter e S₀
      have hL₀_stab : C.IsStable L₀ := C.isStable_iSup_phiIter S₀
      have hL₀_le : ∀ n, N₀ ≤ n → L₀ ≤ J n := fun n hn ↦ by
        refine C.iSup_phiIter_le_of_isStable ?_ (hJ_stab n)
        rintro _ ⟨x, _, rfl⟩
        exact hc₁_le n hn x
      have hQtors : Module.IsTorsion A (M ⧸ L₀) := by
        intro q
        refine ⟨⟨c₁ ^ 3, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero 3 hc₁)⟩, ?_⟩
        induction q using Submodule.Quotient.induction_on with
        | _ x =>
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          refine Submodule.mem_iSup_of_mem 0 ?_
          rw [C.phiIter_zero]
          exact Submodule.mem_map.mpr ⟨x, Submodule.mem_top, rfl⟩
      have hQ_dcc : (C.quotient L₀ hL₀_stab).HasDCCUpToNilpotence :=
        htors (M ⧸ L₀) (C.quotient L₀ hL₀_stab) hQtors
      let JQ : ℕ → Submodule A (M ⧸ L₀) := fun n ↦ (J (N₀ + n)).map L₀.mkQ
      have hJQ_anti : Antitone JQ := fun _ _ h ↦
        Submodule.map_mono (hJ_anti (Nat.add_le_add_left h N₀))
      have hJQ_stab : ∀ n, (C.quotient L₀ hL₀_stab).IsStable (JQ n) := fun n ↦ by
        rw [isStable_def, ← C.map_mkQ_phi L₀ hL₀_stab]
        exact Submodule.map_mono ((C.isStable_def _).mp (hJ_stab (N₀ + n)))
      obtain ⟨N₁, e₁, hNe⟩ := (hasDCCUpToNilpotence_def _).mp hQ_dcc JQ hJQ_anti hJQ_stab
      refine ⟨N₀ + N₁, e₁, fun n hn x hx ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hmkQ : L₀.mkQ x ∈ (J (N₀ + (N₁ + m))).map L₀.mkQ := by
        have hmem : L₀.mkQ x ∈ (C.PhiIter e₁ (J (N₀ + N₁))).map L₀.mkQ :=
          Submodule.mem_map_of_mem hx
        rw [C.map_mkQ_phiIter L₀ hL₀_stab] at hmem
        exact hNe (N₁ + m) (Nat.le_add_right N₁ m) hmem
      obtain ⟨y, hy, hxy⟩ := hmkQ
      have hdiff : x - y ∈ L₀ := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change L₀.mkQ (x - y) = 0
        rw [map_sub, sub_eq_zero, hxy]
      have hEq : x = y + (x - y) := by abel
      rw [hEq, Nat.add_assoc]
      exact (J (N₀ + (N₁ + m))).add_mem hy
        (hL₀_le (N₀ + (N₁ + m)) (Nat.le_add_right N₀ (N₁ + m)) hdiff)
    · -- **Case B (`W < ⊤`)**: factor through `Fin s → A` with `s = finrank K W < r₀ ≤ r`.
      let s := Module.finrank K W
      have hs_lt : s < r := by
        have hlt_r0 : s < r₀ := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_lt hW_top
        exact lt_of_lt_of_le hlt_r0 hrank
      let BW₀ : Module.Basis (Fin s) K W := Module.finBasis K W
      obtain ⟨dW, hdW, hclW⟩ := exists_common_denom (A := A)
        (fun p' : Fin s × Fin r₀ ↦ (BW₀ p'.1).1 p'.2)
      choose vA hvA using hclW
      have hdW_K : algebraMap A K dW ≠ 0 := fun h0 ↦ hdW (hinj_AK (h0.trans (map_zero _).symm))
      let BW : Module.Basis (Fin s) K W :=
        BW₀.unitsSMul (fun _ ↦ Units.mk0 (algebraMap A K dW) hdW_K)
      have hBW_val : ∀ (β : Fin s) (a : Fin r₀), (BW β).1 a = algebraMap A K (vA (β, a)) := by
        intro β a
        simp only [BW, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
          Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
        exact (hvA (β, a)).symm
      let α : W ≃ₗ[K] (Fin s → K) := BW.equivFun
      have hα_recon : ∀ (z : W) (a : Fin r₀),
          z.1 a = ∑ β : Fin s, α z β * algebraMap A K (vA (β, a)) := fun z a ↦ by
        have hsum := BW.sum_equivFun z
        have ha := congrFun (congrArg Subtype.val hsum) a
        rw [Submodule.coe_sum, Finset.sum_apply] at ha
        rw [← ha]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, hBW_val β a]
        rfl
      have hL_mem_W : ∀ (i : Fin C.numOps) (v : Fin r₀ → K), L i v ∈ W := fun i v ↦
        Submodule.mem_iSup_of_mem i ⟨v, rfl⟩
      -- Clear denominators of `α ⟨L i (j m), _⟩ β` across the finite generators `sM` of `M`.
      obtain ⟨d₃, hd₃, hcl₃⟩ := exists_common_denom (A := A)
        (fun p' : Fin C.numOps × sM × Fin s ↦
          α ⟨L p'.1 (j p'.2.1.1), hL_mem_W p'.1 (j p'.2.1.1)⟩ p'.2.2)
      have hex_T : ∀ (i : Fin C.numOps) (x : M), ∃ y : Fin s → A, ∀ β : Fin s,
          algebraMap A K (y β) = algebraMap A K d₃ * α ⟨L i (j x), hL_mem_W i (j x)⟩ β := by
        intro i x
        have hx : x ∈ Submodule.span A (sM : Set M) := by rw [hsM]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · intro m hm
          choose y hy using fun β : Fin s ↦ hcl₃ (i, ⟨m, hm⟩, β)
          exact ⟨y, hy⟩
        · refine ⟨0, fun β ↦ ?_⟩
          have h0 : (⟨L i (j 0), hL_mem_W i (j 0)⟩ : W) = 0 := Subtype.ext (by simp)
          rw [Pi.zero_apply, map_zero, h0, map_zero, Pi.zero_apply, mul_zero]
        · rintro m₁ m₂ _ _ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
          refine ⟨y₁ + y₂, fun β ↦ ?_⟩
          have hadd : (⟨L i (j (m₁ + m₂)), hL_mem_W i (j (m₁ + m₂))⟩ : W) =
              ⟨L i (j m₁), hL_mem_W i (j m₁)⟩ + ⟨L i (j m₂), hL_mem_W i (j m₂)⟩ :=
            Subtype.ext (by simp [map_add])
          rw [Pi.add_apply, map_add, hadd, map_add, Pi.add_apply, mul_add, hy₁ β, hy₂ β]
        · rintro c m _ ⟨y, hy⟩
          refine ⟨c • y, fun β ↦ ?_⟩
          have hsm : (⟨L i (j (c • m)), hL_mem_W i (j (c • m))⟩ : W) =
              algebraMap A K c • ⟨L i (j m), hL_mem_W i (j m)⟩ :=
            Subtype.ext (by simp [map_smul, algebraMap_smul])
          rw [hsm, map_smul, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, map_mul, hy β]
          ring
      choose TFun hTFun using hex_T
      let T : Fin C.numOps → M →ₗ[A] (Fin s → A) := fun i ↦
        { toFun := TFun i
          map_add' := fun x y ↦ by
            ext β
            apply hinj_AK
            have hadd : (⟨L i (j (x + y)), hL_mem_W i (j (x + y))⟩ : W) =
                ⟨L i (j x), hL_mem_W i (j x)⟩ + ⟨L i (j y), hL_mem_W i (j y)⟩ :=
              Subtype.ext (by simp [map_add])
            rw [Pi.add_apply, map_add, hTFun, hTFun, hTFun, hadd, map_add, Pi.add_apply, mul_add]
          map_smul' := fun c x ↦ by
            ext β
            apply hinj_AK
            have hsm : (⟨L i (j (c • x)), hL_mem_W i (j (c • x))⟩ : W) =
                algebraMap A K c • ⟨L i (j x), hL_mem_W i (j x)⟩ :=
              Subtype.ext (by simp [map_smul, algebraMap_smul])
            rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, hTFun, hTFun, hsm,
              map_smul, Pi.smul_apply, smul_eq_mul]
            ring }
      let Ψ₁ : (Fin s → A) →+ M :=
        { toFun := fun y ↦ ∑ a : Fin r₀, ψ_fr j₀ (∑ β : Fin s, y β * vA (β, a)) • e_vec a
          map_zero' := by simp
          map_add' := fun y₁ y₂ ↦ by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← add_smul, ← (ψ_fr j₀).map_add, ← Finset.sum_add_distrib]
            congr 2
            refine Finset.sum_congr rfl fun β _ ↦ by simp [add_mul] }
      have hΨ₁_pow : ∀ (c : A) (y : Fin s → A), Ψ₁ (c ^ (p ^ k) • y) = c • Ψ₁ y := fun c y ↦ by
        simp only [Ψ₁, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← mul_smul, ← (ψ_fr j₀).map_pow_mul c, Finset.mul_sum]
        congr 2
        refine Finset.sum_congr rfl fun β _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
      have hΨ₁_T : ∀ (i : Fin C.numOps) (x : M), Ψ₁ (T i x) = C.op i (d₃ • x) := fun i x ↦ by
        apply hj_inj
        ext a
        have hLHS : j (Ψ₁ (T i x)) a =
            ψ₁ (∑ β : Fin s, algebraMap A K (T i x β) * algebraMap A K (vA (β, a))) := by
          dsimp only [Ψ₁, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [map_sum, Finset.sum_apply]
          rw [Finset.sum_eq_single a]
          · rw [hj_smul, hj_e, Pi.single_eq_same, mul_one,
              ← (ψ_fr j₀).localize_algebraMap hp0 (nonZeroDivisors A) K, map_sum]
            congr 1
            refine Finset.sum_congr rfl fun β _ ↦ map_mul _ _ _
          · intro b _ hba
            rw [hj_smul, hj_e, Pi.single_eq_of_ne (Ne.symm hba), mul_zero]
          · intro h; exact absurd (Finset.mem_univ a) h
        rw [hLHS, hOp_eq i (d₃ • x) a]
        congr 1
        have hsum_eq : ∑ β : Fin s, algebraMap A K (T i x β) * algebraMap A K (vA (β, a)) =
            algebraMap A K d₃ * L i (j x) a := by
          change _ = algebraMap A K d₃ * (⟨L i (j x), hL_mem_W i (j x)⟩ : W).1 a
          rw [hα_recon, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          change algebraMap A K (TFun i x β) * algebraMap A K (vA (β, a)) = _
          rw [hTFun i x β, mul_assoc]
        rw [hsum_eq]
        change algebraMap A K d₃ * (∑ b : Fin r₀, Cmat i a b * j x b) =
          ∑ b : Fin r₀, Cmat i a b * j (d₃ • x) b
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hj_smul]
        ring
      -- Build the lower-rank Cartier action `Ctilde` on `Fin s → A`.
      let Ctilde : CartierAction A p k (Fin s → A) :=
        { numOps := C.numOps
          op := fun i ↦ (T i).toAddMonoidHom.comp Ψ₁
          map_pow_smul' := fun i c y ↦ by
            change T i (Ψ₁ (c ^ (p ^ k) • y)) = c • T i (Ψ₁ y)
            rw [hΨ₁_pow c y, map_smul] }
      have hDCC_tilde : Ctilde.HasDCCUpToNilpotence :=
        ihr s hs_lt (Fin s → A) Ctilde (by rw [finrank_localizedModule_fin_fun])
      let Jtilde : ℕ → Submodule A (Fin s → A) := fun n ↦ ⨆ i : Fin C.numOps, (J n).map (T i)
      have hJtilde_anti : Antitone Jtilde := fun _ _ h ↦
        iSup_mono fun i ↦ Submodule.map_mono (hJ_anti h)
      have hJtilde_stab : ∀ n, Ctilde.IsStable (Jtilde n) := fun n ↦ by
        rw [isStable_iff]
        intro i y hy
        -- Every `y ∈ Jtilde n` satisfies `Ψ₁ y ∈ J n`.
        have hΨ_mem : ∀ z ∈ Jtilde n, Ψ₁ z ∈ J n := by
          intro z hz
          let Tadd : AddSubmonoid (Fin s → A) :=
            { carrier := {w | Ψ₁ w ∈ J n}
              zero_mem' := by dsimp [Set.mem_ofPred_eq]; rw [map_zero]; exact (J n).zero_mem
              add_mem' := fun {w₁ w₂} h₁ h₂ ↦ by
                dsimp [Set.mem_ofPred_eq] at h₁ h₂ ⊢
                rw [map_add]
                exact (J n).add_mem h₁ h₂ }
          have hle : (Jtilde n).toAddSubmonoid ≤ Tadd := by
            dsimp only [Jtilde]
            rw [iSup, Submodule.toAddSubmonoid_sSup]
            refine sSup_le ?_
            rintro _ ⟨_, ⟨i', rfl⟩, rfl⟩ _ ⟨x, hx, rfl⟩
            change Ψ₁ (T i' x) ∈ J n
            rw [hΨ₁_T i' x]
            exact (C.isStable_iff (J n)).mp (hJ_stab n) i' _ ((J n).smul_mem d₃ hx)
          exact hle hz
        exact Submodule.mem_iSup_of_mem i ⟨Ψ₁ y, hΨ_mem y hy, rfl⟩
      obtain ⟨N, e, hNe⟩ :=
        (hasDCCUpToNilpotence_def _).mp hDCC_tilde Jtilde hJtilde_anti hJtilde_stab
      -- Define `Ψ₁_img` and `QIter`, and pull the stabilization back to `M`.
      let Ψ₁_img : Submodule A (Fin s → A) → Submodule A M := fun U ↦
        { carrier := Ψ₁ '' (U : Set (Fin s → A))
          zero_mem' := ⟨0, U.zero_mem, map_zero Ψ₁⟩
          add_mem' := by
            rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
            exact ⟨y₁ + y₂, U.add_mem hy₁ hy₂, map_add Ψ₁ y₁ y₂⟩
          smul_mem' := by
            rintro c _ ⟨y, hy, rfl⟩
            exact ⟨c ^ (p ^ k) • y, U.smul_mem (c ^ (p ^ k)) hy, hΨ₁_pow c y⟩ }
      let Q : Submodule A M → Submodule A M := fun U ↦ C.Phi (U.map (LinearMap.lsmul A M d₃))
      let QIter : ℕ → Submodule A M → Submodule A M := fun t U ↦ Q^[t] U
      have hQ_mono : ∀ {U₁ U₂ : Submodule A M}, U₁ ≤ U₂ → Q U₁ ≤ Q U₂ := fun h ↦
        C.phi_mono (Submodule.map_mono h)
      have hΨ_img_mono : ∀ {U₁ U₂ : Submodule A (Fin s → A)}, U₁ ≤ U₂ → Ψ₁_img U₁ ≤ Ψ₁_img U₂ := by
        intro U₁ U₂ h
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨y, h hy, rfl⟩
      have hΨ_Jtilde : ∀ n, Q (J n) = Ψ₁_img (Jtilde n) := fun n ↦ by
        refine le_antisymm ?_ ?_
        · dsimp only [Q]
          rw [C.phi_def]
          refine iSup_le fun i z hz ↦ ?_
          obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := (C.mem_opImage_iff i _ z).mp hz
          exact ⟨T i x, Submodule.mem_iSup_of_mem i ⟨x, hx, rfl⟩, hΨ₁_T i x⟩
        · rintro _ ⟨y, hy, rfl⟩
          let Tadd : AddSubmonoid (Fin s → A) :=
            { carrier := {w | Ψ₁ w ∈ Q (J n)}
              zero_mem' := by dsimp [Set.mem_ofPred_eq]; rw [map_zero]; exact (Q (J n)).zero_mem
              add_mem' := fun {w₁ w₂} h₁ h₂ ↦ by
                dsimp [Set.mem_ofPred_eq] at h₁ h₂ ⊢
                rw [map_add]
                exact (Q (J n)).add_mem h₁ h₂ }
          have hle : (Jtilde n).toAddSubmonoid ≤ Tadd := by
            dsimp only [Jtilde]
            rw [iSup, Submodule.toAddSubmonoid_sSup]
            refine sSup_le ?_
            rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ _ ⟨x, hx, rfl⟩
            change Ψ₁ (T i x) ∈ Q (J n)
            rw [hΨ₁_T i x]
            exact C.op_mem_phi i ⟨x, hx, rfl⟩
          exact hle hy
      have hΨ_Ctilde : ∀ U : Submodule A (Fin s → A),
          Q (Ψ₁_img U) ≤ Ψ₁_img (Ctilde.Phi U) := fun U ↦ by
        dsimp only [Q]
        rw [C.phi_def]
        refine iSup_le fun i z hz ↦ ?_
        obtain ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩ := (C.mem_opImage_iff i _ z).mp hz
        refine ⟨Ctilde.op i y, Ctilde.op_mem_phi i hy, ?_⟩
        exact hΨ₁_T i (Ψ₁ y)
      have hQIter_le_Ψ : ∀ t : ℕ, QIter (t + 1) (J N) ≤ Ψ₁_img (Ctilde.PhiIter t (Jtilde N)) := by
        intro t
        induction t with
        | zero =>
          dsimp only [QIter]
          rw [Ctilde.phiIter_zero, Function.iterate_one, hΨ_Jtilde N]
        | succ t iht =>
          dsimp only [QIter] at iht ⊢
          rw [Function.iterate_succ_apply', Ctilde.phiIter_succ]
          exact (hQ_mono iht).trans (hΨ_Ctilde (Ctilde.PhiIter t (Jtilde N)))
      have hQIter_le_J : ∀ n, N ≤ n → QIter (e + 1) (J N) ≤ J n := fun n hn ↦ by
        refine (hQIter_le_Ψ e).trans ((hΨ_img_mono (hNe n hn)).trans ?_)
        rw [← hΨ_Jtilde n]
        refine (C.phi_mono ?_).trans ((C.isStable_def _).mp (hJ_stab n))
        rintro _ ⟨x, hx, rfl⟩
        exact (J n).smul_mem d₃ hx
      -- Key 6-line induction: `d₃ ^ t • C.PhiIter t U ≤ QIter t U`.
      have hd₃_phiIter : ∀ (t : ℕ) (U : Submodule A M),
          (C.PhiIter t U).map (LinearMap.lsmul A M (d₃ ^ t)) ≤ QIter t U := by
        intro t U
        induction t with
        | zero =>
          rintro _ ⟨x, hx, rfl⟩
          dsimp only [QIter]
          rw [C.phiIter_zero] at hx
          simpa using hx
        | succ t iht =>
          rw [phiIter_succ, C.phi_def, Submodule.map_iSup]
          refine iSup_le fun i ↦ ?_
          rintro _ ⟨z, hz, rfl⟩
          obtain ⟨x, hx, rfl⟩ := (C.mem_opImage_iff i _ z).mp hz
          dsimp only [QIter]
          rw [Function.iterate_succ_apply']
          change d₃ ^ (t + 1) • C.op i x ∈ Q (QIter t U)
          rw [← C.map_pow_smul i (d₃ ^ (t + 1)) x]
          have hexp : (t + 1) * (p ^ k) = 1 + t + ((t + 1) * (p ^ k) - t - 1) := by
            have hmul : (t + 1) * 2 ≤ (t + 1) * (p ^ k) := Nat.mul_le_mul_left (t + 1) hq
            omega
          have hpow_eq : (d₃ ^ (t + 1)) ^ (p ^ k) • x =
              d₃ • (d₃ ^ ((t + 1) * (p ^ k) - t - 1) • (d₃ ^ t • x)) := by
            rw [← mul_smul, ← mul_smul]
            congr 1
            conv_lhs => rw [← pow_mul, hexp, pow_add, pow_add, pow_one]
            ring
          rw [hpow_eq]
          refine C.op_mem_phi i ⟨_, ?_, rfl⟩
          exact (QIter t U).smul_mem _ (iht ⟨x, hx, rfl⟩)
      -- Combine with `htors` on `M₀ ⧸ L₀` where `M₀ = C.PhiIter (e + 1) (J N)`.
      let M₀ : Submodule A M := C.PhiIter (e + 1) (J N)
      have hM₀_stab : C.IsStable M₀ := by
        rw [C.isStable_def]
        change C.Phi (C.PhiIter (e + 1) (J N)) ≤ C.PhiIter (e + 1) (J N)
        rw [← C.phiIter_succ]
        exact C.phiIter_anti_of_isStable (hJ_stab N) (Nat.le_succ (e + 1))
      let C₀ := C.restrict M₀ hM₀_stab
      let S₀ : Submodule A M₀ := (⊤ : Submodule A M₀).map (LinearMap.lsmul A M₀ (d₃ ^ (e + 1)))
      let L₀ : Submodule A M₀ := ⨆ t : ℕ, C₀.PhiIter t S₀
      have hL₀_stab : C₀.IsStable L₀ := C₀.isStable_iSup_phiIter S₀
      have hL₀_le : ∀ n, N ≤ n → L₀.map M₀.subtype ≤ J n := fun n hn ↦ by
        have hS₀_le : S₀ ≤ (J n).comap M₀.subtype := by
          rintro _ ⟨x, _, rfl⟩
          exact hQIter_le_J n hn (hd₃_phiIter (e + 1) (J N) ⟨x.1, x.2, rfl⟩)
        have hJn_stab : C₀.IsStable ((J n).comap M₀.subtype) := by
          rw [C₀.isStable_def]
          refine Submodule.map_le_iff_le_comap.mp ?_
          rw [C.map_subtype_phi_restrict M₀ hM₀_stab]
          exact (C.phi_mono (Submodule.map_comap_le _ _)).trans ((C.isStable_def _).mp (hJ_stab n))
        have hle := C₀.iSup_phiIter_le_of_isStable hS₀_le hJn_stab
        rintro _ ⟨x, hx, rfl⟩
        exact hle hx
      have hQtors : Module.IsTorsion A (M₀ ⧸ L₀) := by
        intro q
        refine ⟨⟨d₃ ^ (e + 1), mem_nonZeroDivisors_of_ne_zero (pow_ne_zero (e + 1) hd₃)⟩, ?_⟩
        induction q using Submodule.Quotient.induction_on with
        | _ x =>
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          refine Submodule.mem_iSup_of_mem 0 ?_
          rw [C₀.phiIter_zero]
          exact Submodule.mem_map.mpr ⟨x, Submodule.mem_top, rfl⟩
      have hQ_dcc : (C₀.quotient L₀ hL₀_stab).HasDCCUpToNilpotence :=
        htors (M₀ ⧸ L₀) (C₀.quotient L₀ hL₀_stab) hQtors
      let JQ : ℕ → Submodule A (M₀ ⧸ L₀) :=
        fun n ↦ ((J (N + n)).comap M₀.subtype).map L₀.mkQ
      have hJQ_anti : Antitone JQ := fun _ _ h ↦
        Submodule.map_mono (Submodule.comap_mono (hJ_anti (Nat.add_le_add_left h N)))
      have hJQ_stab : ∀ n, (C₀.quotient L₀ hL₀_stab).IsStable (JQ n) := fun n ↦ by
        rw [isStable_def, ← C₀.map_mkQ_phi L₀ hL₀_stab]
        refine Submodule.map_mono ?_
        refine Submodule.map_le_iff_le_comap.mp ?_
        rw [C.map_subtype_phi_restrict M₀ hM₀_stab]
        exact (C.phi_mono (Submodule.map_comap_le _ _)).trans
          ((C.isStable_def _).mp (hJ_stab (N + n)))
      obtain ⟨N₁, e₁, hNe₁⟩ := (hasDCCUpToNilpotence_def _).mp hQ_dcc JQ hJQ_anti hJQ_stab
      refine ⟨N + N₁, e₁ + (e + 1), fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hstep : C.PhiIter (e + 1) (J (N + N₁)) ≤
          ((J (N + N₁)).comap M₀.subtype).map M₀.subtype := by
        intro x hx
        have hxM₀ : x ∈ M₀ := C.phiIter_mono (e + 1) (hJ_anti (Nat.le_add_right N N₁)) hx
        have hxJ : x ∈ J (N + N₁) := C.phiIter_le_of_isStable (hJ_stab (N + N₁)) (e + 1) hx
        exact ⟨⟨x, hxM₀⟩, hxJ, rfl⟩
      rw [C.phiIter_add]
      refine (C.phiIter_mono e₁ hstep).trans ?_
      rw [← C.map_subtype_phiIter_restrict M₀ hM₀_stab]
      rintro _ ⟨x, hx, rfl⟩
      have hmkQ : L₀.mkQ x ∈ ((J (N + (N₁ + m))).comap M₀.subtype).map L₀.mkQ := by
        have hmem : L₀.mkQ x ∈ (C₀.PhiIter e₁ ((J (N + N₁)).comap M₀.subtype)).map L₀.mkQ :=
          Submodule.mem_map_of_mem hx
        rw [C₀.map_mkQ_phiIter L₀ hL₀_stab] at hmem
        exact hNe₁ (N₁ + m) (Nat.le_add_right N₁ m) hmem
      obtain ⟨y, hy, hxy⟩ := hmkQ
      have hdiff : x - y ∈ L₀ := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change L₀.mkQ (x - y) = 0
        rw [map_sub, sub_eq_zero, hxy]
      have hEq : x.1 = y.1 + (x - y).1 := by simp
      change x.1 ∈ J (N + N₁ + m)
      rw [hEq, Nat.add_assoc]
      exact (J (N + (N₁ + m))).add_mem hy
        (hL₀_le (N + (N₁ + m)) (Nat.le_add_right N (N₁ + m)) ⟨x - y, hdiff, rfl⟩)

end DomainInduction

/-! ### Main theorems -/

/-- **DCC up to nilpotence for finitely generated Cartier modules** (Blickle--Böckle 2011,
Theorem 4.13; Blickle 2013, Proposition 2.13): every finitely generated Cartier module of positive
level `k ≥ 1` over a Noetherian `F`-finite commutative ring `R` of prime characteristic `p`
satisfies the descending chain condition up to nilpotence. -/
theorem hasDCCUpToNilpotence {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p k : ℕ) [Fact p.Prime] [CharP R p] (hk : 1 ≤ k) (hfin : (frobenius R p).Finite)
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (C : CartierAction R p k M) : C.HasDCCUpToNilpotence :=
  hasDCCUpToNilpotence_of_domain_case p k
    (fun _ _ _ _ _ hfinA htorsA _ _ _ _ CA ↦
      hasDCCUpToNilpotence_domain p k hk hfinA htorsA CA)
    hfin C

end CartierAction

end Ring

namespace Ideal

/-- **Cartier ideal stabilization (Blickle--Böckle 2011 / Blickle 2013)**: over any Noetherian
`F`-finite commutative ring `R` of prime characteristic `p` with flat Frobenius, every descending
chain of ideals `J 0 ≥ J 1 ≥ ...` satisfying `(span {h} * J n).frobeniusRoot p k ≤ J n` for a
fixed `h : R` and `k ≥ 1` stabilizes up to a finite iterate of
`I ↦ (span {h} * I).frobeniusRoot p k`. -/
theorem frobeniusRoot_mul_dcc_up_to_nilpotence {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p k : ℕ) [Fact p.Prime] [CharP R p] (hk : 1 ≤ k)
    (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite) (h : R)
    (J : ℕ → _root_.Ideal R) (hJ_anti : Antitone J)
    (hJ_stab : ∀ n, (_root_.Ideal.span {h} * J n).frobeniusRoot p k ≤ J n) :
    ∃ N e : ℕ, ∀ n, N ≤ n →
      ((fun I : _root_.Ideal R ↦ (_root_.Ideal.span {h} * I).frobeniusRoot p k)^[e] (J N)) ≤
        J n := by
  obtain ⟨F⟩ := Ring.exists_cartierFrame p hflat hfin k
  let C : Ring.CartierAction R p k R :=
    { numOps := F.n
      op := fun i ↦ ((F.ops i).mulRight h).toAddMonoidHom
      map_pow_smul' := fun i r x ↦ ((F.ops i).mulRight h).map_pow_mul r x }
  have hPhi_eq : ∀ I : _root_.Ideal R,
      C.Phi I = (_root_.Ideal.span {h} * I).frobeniusRoot p k := fun I ↦ by
    rw [F.frobeniusRoot_eq_iSup, C.phi_def]
    refine iSup_congr fun i ↦ le_antisymm ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (C.mem_opImage_iff i I y).mp hy
      exact ((F.ops i).mem_imageIdeal_iff _ _).mpr
        ⟨h * x, _root_.Ideal.mul_mem_mul (_root_.Ideal.subset_span rfl) hx,
          ((F.ops i).mulRight_apply h x).symm⟩
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := ((F.ops i).mem_imageIdeal_iff _ _).mp hy
      have hz_mul : ∃ x ∈ I, h * x = z := by
        have hle : _root_.Ideal.span {h} * I ≤ Submodule.map (LinearMap.lsmul R R h) I := by
          rw [_root_.Ideal.mul_le]
          intro a ha b hb
          rw [_root_.Ideal.mem_span_singleton] at ha
          obtain ⟨c, rfl⟩ := ha
          exact Submodule.mem_map.mpr ⟨c * b, I.mul_mem_left c hb, by
            change h * (c * b) = h * c * b
            ring⟩
        obtain ⟨x, hx, hEq⟩ := Submodule.mem_map.mp (hle hz)
        exact ⟨x, hx, hEq⟩
      obtain ⟨x, hx, rfl⟩ := hz_mul
      exact (C.mem_opImage_iff i I _).mpr ⟨x, hx, (F.ops i).mulRight_apply h x⟩
  have hPhiIter_eq : ∀ (e : ℕ) (I : _root_.Ideal R),
      C.PhiIter e I =
        ((fun L : _root_.Ideal R ↦ (_root_.Ideal.span {h} * L).frobeniusRoot p k)^[e] I) := by
    intro e I
    induction e with
    | zero => exact C.phiIter_zero I
    | succ e ih =>
      rw [Ring.CartierAction.phiIter_succ, ih, Function.iterate_succ_apply', hPhi_eq]
  have hC_stab : ∀ n, C.IsStable (J n) := fun n ↦ by
    rw [C.isStable_def, hPhi_eq]
    exact hJ_stab n
  obtain ⟨N, e, hNe⟩ :=
    (C.hasDCCUpToNilpotence_def.mp (C.hasDCCUpToNilpotence p k hk hfin)) J hJ_anti hC_stab
  refine ⟨N, e, fun n hn ↦ ?_⟩
  rw [← hPhiIter_eq e (J N)]
  exact hNe n hn

end Ideal

end PaperLib
