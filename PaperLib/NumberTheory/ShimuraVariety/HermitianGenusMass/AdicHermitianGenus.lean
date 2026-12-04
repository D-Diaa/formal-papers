/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.GenusInvariance

import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.LinearAlgebra.BilinearForm.FiniteClasses
import TauCeti.LinearAlgebra.QuadraticForm.PosDef
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Borel–Minkowski–Hermite Genus Class Finiteness over General CM Extensions

Let $E / F$ be a CM quadratic extension ($[E : F] = 2$, $\sigma \ne 1$, $F$ totally real, $E$
totally complex) and let $(V, H)$ be a finite-dimensional Hermitian space over $(E / F, \sigma)$
(`PaperLib.UnitaryShimura.CMHermitianSpace`). Building on `GenusInvariance` and Hermite reduction
for positive-definite integral bilinear forms
(`LinearMap.BilinForm.exists_finset_forall_exists_toMatrix_mem`), following H. Braun (*Ann. of
Math.* (2) **42** (1941), 831–868), A. Borel (*Publ. Math. Inst. Hautes Études Sci.* **16** (1963),
5–30), and G. Shimura (CBMS **93**, 1997, §17), this module proves under standard Lean axioms (`0`
megatheorems):

1. **Unconditional Borel–Minkowski–Hermite finiteness of `CMHermitianGenusClass H L`**:
   `finite_cmHermitianGenusClass_of_isTotallyPosDef` proves `Finite (CMHermitianGenusClass H L)`
   for every totally positive-definite `CMHermitianSpace` and every full $\mathcal{O}_E$-lattice
   $L \subseteq V$ (with no self-duality or non-dyadic hypothesis).

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Complex Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura
  AdicLatticeGluing GenusInvariance
open scoped Matrix NumberField TensorProduct nonZeroDivisors AdicLatticeGluing GenusInvariance

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.AdicHermitianGenus
section GenusClassFiniteness

private theorem exists_nonzero_int_mul_mem_ringOfIntegers_gcf {K : Type*} [Field K] [NumberField K]
    (x : K) : ∃ d : ℤ, d ≠ 0 ∧ (d : K) * x ∈ Set.range (algebraMap (𝓞 K) K) := by
  obtain ⟨⟨y, s, d, hd, hsd⟩, hy_eq⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) x
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp hd, y, ?_⟩
  have h1 : algebraMap (𝓞 K) K y = x * algebraMap (𝓞 K) K s := hy_eq.symm
  rw [h1, ← hsd, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K, eq_intCast, mul_comm]


private theorem exists_dual_vectors_of_nondegenerate {K W ι : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite ι] [DecidableEq ι]
    (B : LinearMap.BilinForm K W) (hsymm : ∀ x y : W, B x y = B y x)
    (hndeg : ∀ x : W, (∀ y : W, B x y = 0) → x = 0)
    (b : Module.Basis ι K W) :
    ∃ u : ι → W, ∀ i j : ι, B (b i) (u j) = if i = j then 1 else 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let evalB : W →ₗ[K] (ι → K) :=
    { toFun := fun w i ↦ B (b i) w
      map_add' := fun w₁ w₂ ↦ funext fun i ↦ map_add (B (b i)) w₁ w₂
      map_smul' := fun c w ↦ funext fun i ↦ map_smul (B (b i)) c w }
  have heval_inj : Function.Injective evalB := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    refine hndeg w fun y ↦ ?_
    rw [← b.sum_repr y, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hwi : B (b i) w = 0 := congrFun (LinearMap.mem_ker.mp hw) i
    rw [map_smul, smul_eq_mul, hsymm w (b i), hwi, mul_zero]
  let endo : W →ₗ[K] W := b.equivFun.symm.toLinearMap.comp evalB
  have hendo_surj : Function.Surjective endo :=
    LinearMap.injective_iff_surjective.mp (b.equivFun.symm.injective.comp heval_inj)
  have heval_surj : Function.Surjective evalB := fun f ↦ by
    obtain ⟨w, hw⟩ := hendo_surj (b.equivFun.symm f)
    exact ⟨w, b.equivFun.symm.injective hw⟩
  choose u hu using fun j : ι ↦ heval_surj (Pi.single (M := fun _ : ι ↦ K) j 1)
  refine ⟨u, fun i j ↦ ?_⟩
  have hij := congrFun (hu j) i
  change B (b i) (u j) = Pi.single (M := fun _ : ι ↦ K) j (1 : K) i at hij
  rw [hij, Pi.single_apply, eq_comm]

private theorem exists_zBasis_and_qBasis_of_isFullOELattice {E V : Type*} [Field E] [NumberField E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module ℚ V] [IsScalarTower ℚ E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    {M : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) M) :
    ∃ (bZ : Module.Basis (Fin (Module.finrank ℚ V)) ℤ M)
      (bQ : Module.Basis (Fin (Module.finrank ℚ V)) ℚ V),
      ∀ i : Fin (Module.finrank ℚ V), bQ i = (bZ i).1 := by
  have : FiniteDimensional ℚ V := Module.Finite.trans E V
  have : Module.Finite (𝓞 E) M := hfull.2
  have : IsScalarTower ℤ (𝓞 E) M := ⟨fun n s x ↦ by
    rw [← Int.cast_smul_eq_zsmul (𝓞 E) n s, smul_eq_mul, mul_smul,
      Int.cast_smul_eq_zsmul (𝓞 E) n (s • x)]⟩
  have : Module.Finite ℤ M := Module.Finite.trans (𝓞 E) M
  have hcoe_zsmul : ∀ (n : ℤ) (x : M), (n • x).1 = (n : ℚ) • x.1 := fun n x ↦ by
    rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℚ n x.1]
  have : Module.IsTorsionFree ℤ M := ⟨fun n hn x y hxy ↦ by
    apply Subtype.ext
    have hval := congrArg Subtype.val hxy
    rw [hcoe_zsmul, hcoe_zsmul] at hval
    have hn0 : n ≠ 0 := fun h0 ↦ by
      have hreg : (0 : ℤ) = 1 := hn.left (by simp [h0])
      omega
    exact (smul_right_inj (Int.cast_ne_zero.mpr hn0)).mp hval⟩
  let ιM := Module.Free.ChooseBasisIndex ℤ M
  let bM : Module.Basis ιM ℤ M := Module.Free.chooseBasis ℤ M
  have hlinQ : LinearIndependent ℚ (fun i : ιM ↦ (bM i).1) := by
    rw [Fintype.linearIndependent_iff]
    intro q hq i
    let Dq : ℕ := ∏ j : ιM, (q j).den
    have hDq_ne : (Dq : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (q j).pos).ne'
    have hmul_int : ∀ j : ιM, ∃ m : ℤ, (Dq : ℚ) * q j = (m : ℚ) := fun j ↦ by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun t ↦ (q t).den) (Finset.mem_univ j)
      refine ⟨(q j).num * (k : ℤ), ?_⟩
      have hcast : (Dq : ℚ) = ((q j).den : ℚ) * (k : ℚ) := by exact_mod_cast hk
      rw [hcast, mul_right_comm, mul_comm ((q j).den : ℚ) (q j), Rat.mul_den_eq_num,
        Int.cast_mul, Int.cast_natCast]
    choose m hm using hmul_int
    have hsumM : ∑ j : ιM, m j • bM j = 0 := Subtype.ext <| by
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      have hscaled : (Dq : ℚ) • ∑ j : ιM, q j • (bM j).1 = 0 := by rw [hq, smul_zero]
      rw [Finset.smul_sum] at hscaled
      refine (Finset.sum_congr rfl (fun j _ ↦ ?_)).trans hscaled
      rw [hcoe_zsmul, ← hm j, mul_smul]
    have hmi : m i = 0 := Fintype.linearIndependent_iff.mp bM.linearIndependent m hsumM i
    have h0 : (Dq : ℚ) * q i = 0 := by rw [hm i, hmi, Int.cast_zero]
    exact (mul_eq_zero.mp h0).resolve_left hDq_ne
  have hspanQ : Submodule.span ℚ (Set.range fun i : ιM ↦ (bM i).1) = ⊤ := by
    let S : Submodule ℚ V := Submodule.span ℚ (Set.range fun i : ιM ↦ (bM i).1)
    have hM_le : (M : Set V) ⊆ S := fun v hv ↦ by
      have hval := congrArg Subtype.val (bM.sum_repr ⟨v, hv⟩)
      rw [Submodule.coe_sum] at hval
      change ∑ i : ιM, (bM.repr ⟨v, hv⟩ i • bM i).1 = v at hval
      rw [← hval]
      refine S.sum_mem fun i _ ↦ ?_
      rw [hcoe_zsmul]
      exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    let SE : Submodule E V :=
      { carrier := S
        zero_mem' := S.zero_mem
        add_mem' := S.add_mem
        smul_mem' := fun a {v} hv ↦ by
          change a • v ∈ S
          have hE_M : ∀ u ∈ M, a • u ∈ S := fun u hu ↦ by
            obtain ⟨d, hd, r, hr⟩ := exists_nonzero_int_mul_mem_ringOfIntegers_gcf a
            have hrel : a • u = ((d : ℚ)⁻¹ : ℚ) • (r • u) := by
              rw [← algebraMap_smul E r u, hr, ← IsScalarTower.algebraMap_smul E ((d : ℚ)⁻¹),
                ← mul_smul, map_inv₀, map_intCast, ← mul_assoc,
                inv_mul_cancel₀ (Int.cast_ne_zero.mpr hd), one_mul]
            rw [hrel]
            exact S.smul_mem _ (hM_le (M.smul_mem r hu))
          induction hv using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨i, rfl⟩ := hx
            exact hE_M (bM i).1 (bM i).2
          | zero =>
            rw [smul_zero]
            exact S.zero_mem
          | add _ _ _ _ hx hy =>
            rw [smul_add]
            exact S.add_mem hx hy
          | smul q x _ hx =>
            rw [← IsScalarTower.algebraMap_smul E q x, smul_comm,
              IsScalarTower.algebraMap_smul E q]
            exact S.smul_mem q hx }
    have hSE_top : SE = ⊤ := eq_top_iff.mpr (hfull.1 ▸ Submodule.span_le.mpr hM_le)
    rw [eq_top_iff]
    intro v _
    have hvSE : v ∈ SE := hSE_top ▸ Submodule.mem_top
    exact hvSE
  let bQ₀ : Module.Basis ιM ℚ V := Module.Basis.mk hlinQ hspanQ.ge
  let e : ιM ≃ Fin (Module.finrank ℚ V) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis bQ₀).symm
  refine ⟨bM.reindex e, bQ₀.reindex e, fun i ↦ ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, Module.Basis.mk_apply]

private theorem exists_uniform_ratTraceForm_denom
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsScalarTower ℚ F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V]
    [Module F V] [IsScalarTower F E V] [Module ℚ V] [IsScalarTower ℚ E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L) :
    ∃ D₁ : ℕ, 0 < D₁ ∧ ∀ L' : Submodule (𝓞 E) V, InSameCMHermitianGenus H L L' →
      ∀ x ∈ L', ∀ y ∈ L', ∃ m : ℤ, (m : ℚ) = (D₁ : ℚ) * ratTraceForm H x y := by
  let _ : Module (𝓞 F) V := Module.compHom V (algebraMap (𝓞 F) F)
  have : IsScalarTower (𝓞 F) F V := ⟨fun r a v ↦ mul_smul (algebraMap (𝓞 F) F r) a v⟩
  have : IsScalarTower (𝓞 F) (𝓞 E) V := ⟨fun r s v ↦ by
    change (r • s) • v = algebraMap (𝓞 F) F r • (s • v)
    rw [Algebra.smul_def, ← algebraMap_smul E, map_mul, mul_smul, algebraMap_smul E s v,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, IsScalarTower.algebraMap_apply (𝓞 F) F E]
    exact algebraMap_smul E (algebraMap (𝓞 F) F r) (s • v)⟩
  have : Module.Finite (𝓞 E) L := hfull.2
  have : IsScalarTower ℤ (𝓞 E) L := ⟨fun n s x ↦ by
    rw [← Int.cast_smul_eq_zsmul (𝓞 E) n s, smul_eq_mul, mul_smul,
      Int.cast_smul_eq_zsmul (𝓞 E) n (s • x)]⟩
  have : Module.Finite ℤ L := Module.Finite.trans (𝓞 E) L
  obtain ⟨m, w, hw_span⟩ := Module.Finite.exists_fin (R := ℤ) (M := L)
  choose dPair hdPair_ne hdPair_mem using fun p : Fin m × Fin m ↦
    exists_nonzero_int_mul_mem_ringOfIntegers_gcf (H.symmFForm (w p.1).1 (w p.2).1)
  let D : ℤ := ∏ p : Fin m × Fin m, dPair p
  let D₁ : ℕ := D.natAbs
  have hD₁_pos : 0 < D₁ := Int.natAbs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun p _ ↦ hdPair_ne p)
  have hD_L : ∀ x ∈ L, ∀ y ∈ L,
      (D : F) * H.symmFForm x y ∈ Set.range (algebraMap (𝓞 F) F) := fun x hx y hy ↦ by
    obtain ⟨cx, hcx⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hw_span ▸ Submodule.mem_top : (⟨x, hx⟩ : L) ∈ _)
    obtain ⟨cy, hcy⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hw_span ▸ Submodule.mem_top : (⟨y, hy⟩ : L) ∈ _)
    have hx_eq : x = ∑ i ∈ cx.support, (cx i • w i).1 := by
      have hv := congrArg Subtype.val hcx
      rw [Finsupp.sum, Submodule.coe_sum] at hv
      exact hv.symm
    have hy_eq : y = ∑ j ∈ cy.support, (cy j • w j).1 := by
      have hv := congrArg Subtype.val hcy
      rw [Finsupp.sum, Submodule.coe_sum] at hv
      exact hv.symm
    rw [hx_eq, map_sum, LinearMap.sum_apply, Finset.mul_sum]
    refine Subring.sum_mem (algebraMap (𝓞 F) F).range fun i _ ↦ ?_
    rw [hy_eq, map_sum, Finset.mul_sum]
    refine Subring.sum_mem (algebraMap (𝓞 F) F).range fun j _ ↦ ?_
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem dPair (Finset.mem_univ (i, j))
    obtain ⟨r, hr⟩ := hdPair_mem (i, j)
    have hcoe_z : ∀ (n : ℤ) (u : L), (n • u).1 = (n : F) • u.1 := fun n u ↦ by
      rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul F n u.1]
    rw [hcoe_z, hcoe_z, map_smul, LinearMap.map_smul, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul]
    refine ⟨(cx i : 𝓞 F) * (cy j : 𝓞 F) * (q : 𝓞 F) * r, ?_⟩
    have hDF_eq : (D : F) = (dPair (i, j) : F) * (q : F) := by exact_mod_cast hq
    rw [map_mul, map_mul, map_mul, map_intCast, map_intCast, map_intCast, hr, hDF_eq]
    ring
  refine ⟨D₁, hD₁_pos, fun L' hgen x hx y hy ↦ ?_⟩
  have hD₁_F : (D₁ : F) * H.symmFForm x y ∈ Set.range (algebraMap (𝓞 F) F) := by
    rw [mem_ringOfIntegers_iff_forall_adicCompletionIntegers]
    intro 𝔭
    obtain ⟨f𝔭, _, hquad𝔭, hlat𝔭⟩ := hgen 𝔭
    have hpol_preserve : ∀ z₁ z₂ : 𝔭.adicCompletion F ⊗[F] V,
        H.symmFForm.baseChange (𝔭.adicCompletion F) (f𝔭 z₁) (f𝔭 z₂) =
          H.symmFForm.baseChange (𝔭.adicCompletion F) z₁ z₂ := fun z₁ z₂ ↦ by
      rw [← polar_quadFForm_baseChange hσ H, ← polar_quadFForm_baseChange hσ H]
      dsimp only [QuadraticMap.polar]
      rw [← map_add f𝔭, hquad𝔭, hquad𝔭, hquad𝔭]
    have hD_adic_L : ∀ z₁ ∈ adicBaseLattice F 𝔭 L, ∀ z₂ ∈ adicBaseLattice F 𝔭 L,
        (D : 𝔭.adicCompletion F) *
          H.symmFForm.baseChange (𝔭.adicCompletion F) z₁ z₂ ∈
          𝔭.adicCompletionIntegers F := by
      intro z₁ hz₁
      rw [adicBaseLattice_def] at hz₁
      induction hz₁ using Submodule.span_induction with
      | mem _ hu₁ =>
        obtain ⟨u₁, hu₁L, rfl⟩ := hu₁
        intro z₂ hz₂
        rw [adicBaseLattice_def] at hz₂
        induction hz₂ using Submodule.span_induction with
        | mem _ hu₂ =>
          obtain ⟨u₂, hu₂L, rfl⟩ := hu₂
          rw [LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one]
          obtain ⟨r, hr⟩ := hD_L u₁ hu₁L u₂ hu₂L
          have hcast : (D : 𝔭.adicCompletion F) *
              algebraMap F (𝔭.adicCompletion F) (H.symmFForm u₁ u₂) =
              algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F r) := by
            rw [hr, map_mul, map_intCast]
          rw [hcast,
            HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers]
          exact (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) r).2
        | zero =>
          rw [map_zero, mul_zero]
          exact zero_mem _
        | add _ _ _ _ h₁ h₂ =>
          rw [map_add, mul_add]
          exact add_mem h₁ h₂
        | smul o w₂ _ hw₂ =>
          change (D : 𝔭.adicCompletion F) *
              H.symmFForm.baseChange (𝔭.adicCompletion F) _
                ((o : 𝔭.adicCompletion F) • w₂) ∈ _
          rw [LinearMap.map_smul, smul_eq_mul, mul_left_comm]
          exact mul_mem o.2 hw₂
      | zero =>
        intro _ _
        rw [map_zero, LinearMap.zero_apply, mul_zero]
        exact zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        intro z₂ hz₂
        rw [map_add, LinearMap.add_apply, mul_add]
        exact add_mem (h₁ z₂ hz₂) (h₂ z₂ hz₂)
      | smul o w₁ _ hw₁ =>
        intro z₂ hz₂
        change (D : 𝔭.adicCompletion F) *
            H.symmFForm.baseChange (𝔭.adicCompletion F) ((o : 𝔭.adicCompletion F) • w₁) z₂ ∈ _
        rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm]
        exact mul_mem o.2 (hw₁ z₂ hz₂)
    have hzx : f𝔭.symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] x) ∈ adicBaseLattice F 𝔭 L := by
      rw [← hlat𝔭, f𝔭.apply_symm_apply]
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    have hzy : f𝔭.symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] y) ∈ adicBaseLattice F 𝔭 L := by
      rw [← hlat𝔭, f𝔭.apply_symm_apply]
      exact Submodule.subset_span ⟨y, hy, rfl⟩
    have hm := hD_adic_L _ hzx _ hzy
    rw [← hpol_preserve, f𝔭.apply_symm_apply, f𝔭.apply_symm_apply,
      LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one] at hm
    rcases Int.natAbs_eq D with hD_abs | hD_abs
    · have hcast : (D : 𝔭.adicCompletion F) = (D₁ : 𝔭.adicCompletion F) := by
        change (D : 𝔭.adicCompletion F) = ((D.natAbs : ℕ) : 𝔭.adicCompletion F)
        rw [← Int.cast_natCast, ← hD_abs]
      rw [map_mul, map_natCast, ← hcast]
      exact hm
    · have hcast : (D₁ : 𝔭.adicCompletion F) = -(D : 𝔭.adicCompletion F) := by
        have h1 : (D : 𝔭.adicCompletion F) = -((D.natAbs : ℕ) : 𝔭.adicCompletion F) := by
          rw [← Int.cast_natCast, ← Int.cast_neg, ← hD_abs]
        change ((D.natAbs : ℕ) : 𝔭.adicCompletion F) = _
        rw [h1, neg_neg]
      rw [map_mul, map_natCast, hcast, neg_mul]
      exact neg_mem hm
  obtain ⟨r, hr⟩ := hD₁_F
  have htr : (D₁ : ℚ) * ratTraceForm H x y = Algebra.trace ℚ F (algebraMap (𝓞 F) F r) := by
    rw [ratTraceForm_eq_trace_symmFForm, ← smul_eq_mul, Nat.cast_smul_eq_nsmul ℚ D₁,
      ← map_nsmul, ← Nat.cast_smul_eq_nsmul F D₁, smul_eq_mul, ← hr]
  have hint : IsIntegral ℤ (Algebra.trace ℚ F (algebraMap (𝓞 F) F r)) :=
    Algebra.isIntegral_trace r.isIntegral_coe
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [eq_intCast, ← htr] at hm
  exact ⟨m, hm⟩

private theorem exists_uniform_dual_clearing
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsScalarTower ℚ F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module ℚ V] [IsScalarTower ℚ E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L) :
    ∃ D₂ : ℕ, 0 < D₂ ∧ ∀ L' : Submodule (𝓞 E) V, InSameCMHermitianGenus H L L' →
      ∀ v : V, (∀ y ∈ L', ratTraceForm H v y ∈ Set.range (algebraMap ℤ ℚ)) →
        (D₂ : ℚ) • v ∈ L' := by
  have : IsScalarTower ℚ F V := ⟨fun q a v ↦ by
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_smul E _ v, map_mul, mul_smul,
      IsScalarTower.algebraMap_smul E a v, ← IsScalarTower.algebraMap_apply ℚ F E,
      IsScalarTower.algebraMap_smul E q]⟩
  have : FiniteDimensional F V := Module.Finite.trans E V
  let OF_sub : Submodule (𝓞 F) F := Submodule.span (𝓞 F) {(1 : F)}
  have hOF_full : IsFullOELattice (E := F) OF_sub := by
    refine ⟨eq_top_iff.mpr fun x _ ↦ ?_, inferInstance⟩
    have h1 : (1 : F) ∈ OF_sub := Submodule.subset_span (Set.mem_singleton 1)
    have hx : x = x • (1 : F) := (mul_one x).symm
    rw [hx]
    exact Submodule.smul_mem _ x (Submodule.subset_span h1)
  obtain ⟨bZ_F, bQ_F, hb_F⟩ := exists_zBasis_and_qBasis_of_isFullOELattice (E := F) hOF_full
  have htraceF_ndeg : ∀ x : F, (∀ y : F, Algebra.traceForm ℚ F x y = 0) → x = 0 := by
    intro x hx
    by_contra hx0
    have h1 := hx x⁻¹
    rw [Algebra.traceForm_apply, mul_inv_cancel₀ hx0, ← map_one (algebraMap ℚ F),
      Algebra.trace_algebraMap, nsmul_eq_mul, mul_one] at h1
    exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne') h1
  obtain ⟨uF, huF⟩ := exists_dual_vectors_of_nondegenerate (Algebra.traceForm ℚ F)
    (fun x y ↦ by rw [Algebra.traceForm_apply, Algebra.traceForm_apply, mul_comm]) htraceF_ndeg bQ_F
  choose dF hdF_ne hdF_mem using fun j : Fin (Module.finrank ℚ F) ↦
    exists_nonzero_int_mul_mem_ringOfIntegers_gcf (uF j)
  let DF_int : ℤ := ∏ j : Fin (Module.finrank ℚ F), dF j
  let DF : ℕ := DF_int.natAbs
  have hDF_pos : 0 < DF := Int.natAbs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hdF_ne j)
  have hDF_uF : ∀ j : Fin (Module.finrank ℚ F),
      (DF : F) * uF j ∈ Set.range (algebraMap (𝓞 F) F) := fun j ↦ by
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem dF (Finset.mem_univ j)
    obtain ⟨r, hr⟩ := hdF_mem j
    have hprod_F : (DF_int : F) = (dF j : F) * (q : F) := by exact_mod_cast hq
    rcases Int.natAbs_eq DF_int with habs | habs
    · refine ⟨(q : 𝓞 F) * r, ?_⟩
      have hcast : (DF : F) = (DF_int : F) := by
        change ((DF_int.natAbs : ℕ) : F) = (DF_int : F)
        rw [← Int.cast_natCast, ← habs]
      rw [map_mul, map_intCast, hr, hcast, hprod_F]
      ring
    · refine ⟨-(q : 𝓞 F) * r, ?_⟩
      have hcast : (DF : F) = -(DF_int : F) := by
        have h1 : (DF_int : F) = -((DF_int.natAbs : ℕ) : F) := by
          rw [← Int.cast_natCast, ← Int.cast_neg, ← habs]
        change ((DF_int.natAbs : ℕ) : F) = _
        rw [h1, neg_neg]
      rw [map_mul, map_neg, map_intCast, hr, hcast, hprod_F]
      ring
  have hclear_F : ∀ x : F,
      (∀ r : 𝓞 F, Algebra.trace ℚ F (algebraMap (𝓞 F) F r * x) ∈ Set.range (algebraMap ℤ ℚ)) →
        (DF : F) * x ∈ Set.range (algebraMap (𝓞 F) F) := fun x hx ↦ by
    have hcoord : ∀ j : Fin (Module.finrank ℚ F),
        ∃ m : ℤ, (m : ℚ) = (DF : ℚ) * bQ_F.repr x j := fun j ↦ by
      obtain ⟨r, hr⟩ := hDF_uF j
      obtain ⟨m, hm⟩ := hx r
      refine ⟨m, ?_⟩
      rw [eq_intCast] at hm
      rw [hm, hr]
      have hrep : Algebra.trace ℚ F (uF j * x) = bQ_F.repr x j := by
        conv_lhs => rw [← bQ_F.sum_repr x]
        rw [Finset.mul_sum, map_sum]
        have hterm : ∀ i : Fin (Module.finrank ℚ F),
            Algebra.trace ℚ F (uF j * (bQ_F.repr x i • bQ_F i)) =
              if i = j then bQ_F.repr x j else 0 := fun i ↦ by
          rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul,
            show Algebra.trace ℚ F (uF j * bQ_F i) = Algebra.traceForm ℚ F (bQ_F i) (uF j) by
              rw [Algebra.traceForm_apply, mul_comm],
            huF i j]
          split_ifs with hij
          · rw [hij, mul_one]
          · rw [mul_zero]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
      rw [← hrep, mul_assoc, ← smul_eq_mul, Nat.cast_smul_eq_nsmul F DF, map_nsmul,
        ← Nat.cast_smul_eq_nsmul ℚ DF, smul_eq_mul]
    choose m hm using hcoord
    have hx_exp : (DF : F) * x = ∑ j : Fin (Module.finrank ℚ F),
        (m j : F) * (bZ_F j).1 := by
      conv_lhs => rw [← bQ_F.sum_repr x]
      rw [← smul_eq_mul, Nat.cast_smul_eq_nsmul F DF, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Nat.cast_smul_eq_nsmul ℚ DF, ← mul_smul, ← hm j, hb_F j,
        Int.cast_smul_eq_zsmul ℚ (m j), ← Int.cast_smul_eq_zsmul F (m j), smul_eq_mul]
    rw [hx_exp]
    refine Subring.sum_mem (algebraMap (𝓞 F) F).range fun j _ ↦ ?_
    obtain ⟨rj, hrj⟩ := Submodule.mem_span_singleton.mp (bZ_F j).2
    rw [Algebra.smul_def, mul_one] at hrj
    exact ⟨(m j : 𝓞 F) * rj, by rw [map_mul, map_intCast, hrj]⟩
  have hspan_F_L : Submodule.span F (L : Set V) = ⊤ := span_F_eq_top_of_span_E_eq_top hfull.1
  obtain ⟨sF, hsF_sub, _, hsF_ind⟩ := exists_linearIndependent F (L : Set V)
  have hsF_top : Submodule.span F (Set.range (Subtype.val : sF → V)) = ⊤ := by
    rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ← hspan_F_L]
  let bVF : Module.Basis sF F V := Module.Basis.mk hsF_ind hsF_top.ge
  let _ : Fintype sF := FiniteDimensional.fintypeBasisIndex bVF
  let _ : DecidableEq sF := Classical.decEq sF
  obtain ⟨uV, huV⟩ := exists_dual_vectors_of_nondegenerate H.symmFForm
    (fun x y ↦ (symmFForm_isSymm hσ H).eq x y)
    (fun x hx ↦ symmFForm_nondegenerate hσ H hx) bVF
  obtain ⟨bZ_L, bQ_L, hb_L⟩ := exists_zBasis_and_qBasis_of_isFullOELattice (E := E) hfull
  have hex_clear_uV : ∀ j : sF, ∃ d : ℕ, 0 < d ∧ (d : ℚ) • uV j ∈ L := fun j ↦ by
    let d_j : ℕ := ∏ k : Fin (Module.finrank ℚ V), (bQ_L.repr (uV j) k).den
    have hd_pos : 0 < d_j := Finset.prod_pos fun k _ ↦ (bQ_L.repr (uV j) k).pos
    have hmul_int : ∀ k : Fin (Module.finrank ℚ V),
        ∃ m : ℤ, (d_j : ℚ) * bQ_L.repr (uV j) k = (m : ℚ) := fun k ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun t ↦ (bQ_L.repr (uV j) t).den)
        (Finset.mem_univ k)
      refine ⟨(bQ_L.repr (uV j) k).num * (q : ℤ), ?_⟩
      have hcast : (d_j : ℚ) = ((bQ_L.repr (uV j) k).den : ℚ) * (q : ℚ) := by exact_mod_cast hq
      rw [hcast, mul_right_comm, mul_comm ((bQ_L.repr (uV j) k).den : ℚ), Rat.mul_den_eq_num,
        Int.cast_mul, Int.cast_natCast]
    choose m hm using hmul_int
    refine ⟨d_j, hd_pos, ?_⟩
    have hu_exp : (d_j : ℚ) • uV j = ∑ k : Fin (Module.finrank ℚ V), m k • (bZ_L k).1 := by
      conv_lhs => rw [← bQ_L.sum_repr (uV j)]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_smul, hm k, hb_L k, Int.cast_smul_eq_zsmul ℚ (m k)]
    rw [hu_exp]
    exact L.sum_mem fun k _ ↦ zsmul_mem (bZ_L k).2 (m k)
  choose dL hdL_pos hdL_mem using hex_clear_uV
  let DL : ℕ := ∏ j : sF, dL j
  have hDL_pos : 0 < DL := Finset.prod_pos fun j _ ↦ hdL_pos j
  have hDL_uV : ∀ j : sF, (DL : F) • uV j ∈ L := fun j ↦ by
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem dL (Finset.mem_univ j)
    have hDL_eq : DL = q * dL j := hq.trans (mul_comm _ _)
    have hcast : (DL : F) • uV j = q • ((dL j : ℚ) • uV j) := by
      rw [Nat.cast_smul_eq_nsmul F DL, hDL_eq, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ (dL j)]
    rw [hcast]
    exact nsmul_mem (hdL_mem j) q
  refine ⟨DL * DF, Nat.mul_pos hDL_pos hDF_pos, fun L' hgen v hv ↦ ?_⟩
  let w : V := (DF : ℚ) • v
  have hw_F : ∀ y ∈ L', H.symmFForm w y ∈ Set.range (algebraMap (𝓞 F) F) := fun y hy ↦ by
    have hsmul : H.symmFForm w y = (DF : F) * H.symmFForm v y := by
      dsimp only [w]
      rw [Nat.cast_smul_eq_nsmul ℚ DF, ← Nat.cast_smul_eq_nsmul F DF, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
    rw [hsmul]
    refine hclear_F (H.symmFForm v y) fun r ↦ ?_
    let rE : 𝓞 E := algebraMap (𝓞 F) (𝓞 E) r
    have htr_eq : Algebra.trace ℚ F (algebraMap (𝓞 F) F r * H.symmFForm v y) =
        ratTraceForm H v (rE • y) := by
      rw [ratTraceForm_eq_trace_symmFForm]
      congr 1
      rw [← algebraMap_smul E rE y,
        show algebraMap (𝓞 E) E rE = algebraMap F E (algebraMap (𝓞 F) F r) by
          rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
            IsScalarTower.algebraMap_apply (𝓞 F) F E],
        algebraMap_smul E, LinearMap.map_smul, smul_eq_mul]
    rw [htr_eq]
    exact hv (rE • y) (L'.smul_mem rE hy)
  have hgoal_eq : ((DL * DF : ℕ) : ℚ) • v = (DL : F) • w := by
    dsimp only [w]
    rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul ℚ DL, Nat.cast_smul_eq_nsmul F DL]
  rw [hgoal_eq, mem_iff_forall_one_tmul_mem_adicBaseLattice (F := F) (E := E)]
  intro 𝔭
  obtain ⟨f𝔭, _, hquad𝔭, hlat𝔭⟩ := hgen 𝔭
  have hpol_preserve : ∀ z₁ z₂ : 𝔭.adicCompletion F ⊗[F] V,
      H.symmFForm.baseChange (𝔭.adicCompletion F) (f𝔭 z₁) (f𝔭 z₂) =
        H.symmFForm.baseChange (𝔭.adicCompletion F) z₁ z₂ := fun z₁ z₂ ↦ by
    rw [← polar_quadFForm_baseChange hσ H, ← polar_quadFForm_baseChange hσ H]
    dsimp only [QuadraticMap.polar]
    rw [← map_add f𝔭, hquad𝔭, hquad𝔭, hquad𝔭]
  rw [← f𝔭.apply_symm_apply ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] ((DL : F) • w)), hlat𝔭]
  let w𝔭 : 𝔭.adicCompletion F ⊗[F] V := f𝔭.symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] w)
  have hw𝔭_smul : f𝔭.symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] ((DL : F) • w)) = DL • w𝔭 := by
    rw [TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul F DL, map_nsmul]
  rw [hw𝔭_smul]
  let b𝔭 := bVF.baseChange (𝔭.adicCompletion F)
  have hw𝔭_exp : DL • w𝔭 =
      ∑ j : sF, H.symmFForm.baseChange (𝔭.adicCompletion F) w𝔭
        ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] ((DL : F) • uV j)) •
          ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] bVF j) := by
    have hrep : w𝔭 = ∑ j : sF, b𝔭.repr w𝔭 j • b𝔭 j := (b𝔭.sum_repr w𝔭).symm
    have hpair_j : ∀ j : sF,
        H.symmFForm.baseChange (𝔭.adicCompletion F) w𝔭 ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] uV j) =
          b𝔭.repr w𝔭 j := fun j ↦ by
      conv_lhs => rw [hrep]
      rw [map_sum, LinearMap.sum_apply]
      have hterm : ∀ i : sF,
          H.symmFForm.baseChange (𝔭.adicCompletion F) (b𝔭.repr w𝔭 i • b𝔭 i)
              ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] uV j) =
            if i = j then b𝔭.repr w𝔭 j else 0 := fun i ↦ by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, Module.Basis.baseChange_apply,
          LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one, huV i j]
        split_ifs with hij
        · rw [hij, map_one, mul_one]
        · rw [map_zero, mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
    conv_lhs => rw [hrep]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Module.Basis.baseChange_apply, ← hpair_j j, TensorProduct.tmul_smul,
      Nat.cast_smul_eq_nsmul F DL, map_nsmul,
      ← Nat.cast_smul_eq_nsmul (𝔭.adicCompletion F) DL, smul_assoc,
      Nat.cast_smul_eq_nsmul (𝔭.adicCompletion F) DL]
  rw [hw𝔭_exp]
  refine (adicBaseLattice F 𝔭 L).sum_mem fun j _ ↦ ?_
  have hcoeff_mem : H.symmFForm.baseChange (𝔭.adicCompletion F) w𝔭
      ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] ((DL : F) • uV j)) ∈ 𝔭.adicCompletionIntegers F := by
    rw [← hpol_preserve, f𝔭.apply_symm_apply]
    have hfu : f𝔭 ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] ((DL : F) • uV j)) ∈
        adicBaseLattice F 𝔭 L' :=
      (hlat𝔭 _).mpr (Submodule.subset_span ⟨(DL : F) • uV j, hDL_uV j, rfl⟩)
    have hL'_adic : ∀ t ∈ adicBaseLattice F 𝔭 L',
        H.symmFForm.baseChange (𝔭.adicCompletion F) ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] w) t ∈
          𝔭.adicCompletionIntegers F := fun t ht ↦ by
      rw [adicBaseLattice_def] at ht
      induction ht using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨y, hyL', rfl⟩ := hy
        obtain ⟨r, hr⟩ := hw_F y hyL'
        rw [LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one, ← hr,
          HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers]
        exact (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) r).2
      | zero =>
        rw [map_zero]
        exact zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        rw [map_add]
        exact add_mem h₁ h₂
      | smul o t₀ _ ht₀ =>
        change H.symmFForm.baseChange (𝔭.adicCompletion F) _
            ((o : 𝔭.adicCompletion F) • t₀) ∈ _
        rw [LinearMap.map_smul, smul_eq_mul]
        exact mul_mem o.2 ht₀
    exact hL'_adic _ hfu
  have hb_mem : (1 : 𝔭.adicCompletion F) ⊗ₜ[F] bVF j ∈ adicBaseLattice F 𝔭 L := by
    rw [Module.Basis.mk_apply]
    exact Submodule.subset_span ⟨j.1, hsF_sub j.2, rfl⟩
  exact (adicBaseLattice F 𝔭 L).smul_mem ⟨_, hcoeff_mem⟩ hb_mem

/-- Integral quadratic form `v ↦ ∑ i, ∑ j, v i * M₀ i j * v j` attached to `M₀`. -/
@[expose]
def matQuadZ {N : ℕ} (M₀ : Matrix (Fin N) (Fin N) ℤ) : QuadraticForm ℤ (Fin N → ℤ) :=
  LinearMap.BilinMap.toQuadraticMapLinearMap ℤ ℤ (Fin N → ℤ)
    (LinearMap.mk₂ ℤ (fun v w ↦ ∑ i : Fin N, ∑ j : Fin N, v i * M₀ i j * w j)
      (fun v₁ v₂ w ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun c v w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun v w₁ w₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
      (fun c v w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring))

/-- Coordinate evaluation of `matQuadZ M₀ v`. -/
@[scoped simp]
theorem matQuadZ_apply {N : ℕ} (M₀ : Matrix (Fin N) (Fin N) ℤ) (v : Fin N → ℤ) :
    matQuadZ M₀ v = ∑ i : Fin N, ∑ j : Fin N, v i * M₀ i j * v j := rfl

/-- **Borel–Minkowski–Hermite Genus Class Finiteness**: over any CM quadratic extension `E / F`
(`σ ≠ 1`) of a totally real number field `F`, for any finite-dimensional totally positive-definite
`CMHermitianSpace F E σ V` and any full `𝓞 E`-lattice `L ⊆ V`, the global isometry quotient
`CMHermitianGenusClass H L` is finite. -/
theorem finite_cmHermitianGenusClass_of_isTotallyPosDef
    {F E V : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef)
    (L : Submodule (𝓞 E) V) (hfull : IsFullOELattice (E := E) L) :
    Finite (CMHermitianGenusClass H L) := by
  let _ : Module ℚ V := Module.compHom V (algebraMap ℚ E)
  have : IsScalarTower ℚ E V := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  have : FiniteDimensional ℚ V := Module.Finite.trans E V
  have hall_pos : ∀ φ : E →+* ℂ, H.IsPosDefAt φ :=
    (H.isTotallyPosDef_iff_forall_complexEmbedding).mp hpos
  let N : ℕ := Module.finrank ℚ V
  obtain ⟨D₁, hD₁_pos, hD₁_spec⟩ := exists_uniform_ratTraceForm_denom hσ H L hfull
  obtain ⟨D₂, hD₂_pos, hD₂_spec⟩ := exists_uniform_dual_clearing hσ H L hfull
  have hD₁_q_pos : (0 : ℚ) < (D₁ : ℚ) := Nat.cast_pos.mpr hD₁_pos
  have hD₁_q_ne : (D₁ : ℚ) ≠ 0 := hD₁_q_pos.ne'
  have hcoe_z : ∀ (M : Submodule (𝓞 E) V) (n : ℤ) (x : M), (n • x).1 = (n : ℚ) • x.1 := by
    intro M n x
    rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℚ n x.1]
  let formZ : ∀ L' : CMHermitianGenus H L, LinearMap.BilinForm ℤ L'.1 := fun L' ↦
    LinearMap.mk₂ ℤ
      (fun x y ↦ (hD₁_spec L'.1 L'.2 x.1 x.2 y.1 y.2).choose)
      (fun x₁ x₂ y ↦ Int.cast_injective (α := ℚ) <| by
        rw [Int.cast_add, (hD₁_spec L'.1 L'.2 (x₁ + x₂).1 (x₁ + x₂).2 y.1 y.2).choose_spec,
          (hD₁_spec L'.1 L'.2 x₁.1 x₁.2 y.1 y.2).choose_spec,
          (hD₁_spec L'.1 L'.2 x₂.1 x₂.2 y.1 y.2).choose_spec, Submodule.coe_add, map_add,
          LinearMap.add_apply, mul_add])
      (fun n x y ↦ Int.cast_injective (α := ℚ) <| by
        dsimp only [smul_eq_mul]
        rw [Int.cast_mul, (hD₁_spec L'.1 L'.2 (n • x).1 (n • x).2 y.1 y.2).choose_spec,
          (hD₁_spec L'.1 L'.2 x.1 x.2 y.1 y.2).choose_spec, hcoe_z, map_smul,
          LinearMap.smul_apply, smul_eq_mul]
        ring)
      (fun x y₁ y₂ ↦ Int.cast_injective (α := ℚ) <| by
        rw [Int.cast_add, (hD₁_spec L'.1 L'.2 x.1 x.2 (y₁ + y₂).1 (y₁ + y₂).2).choose_spec,
          (hD₁_spec L'.1 L'.2 x.1 x.2 y₁.1 y₁.2).choose_spec,
          (hD₁_spec L'.1 L'.2 x.1 x.2 y₂.1 y₂.2).choose_spec, Submodule.coe_add, map_add,
          mul_add])
      (fun n x y ↦ Int.cast_injective (α := ℚ) <| by
        dsimp only [smul_eq_mul]
        rw [Int.cast_mul, (hD₁_spec L'.1 L'.2 x.1 x.2 (n • y).1 (n • y).2).choose_spec,
          (hD₁_spec L'.1 L'.2 x.1 x.2 y.1 y.2).choose_spec, hcoe_z, map_smul, smul_eq_mul]
        ring)
  have hformZ_spec : ∀ (L' : CMHermitianGenus H L) (x y : L'.1),
      ((formZ L' x y : ℤ) : ℚ) = (D₁ : ℚ) * ratTraceForm H x.1 y.1 := fun L' x y ↦
    (hD₁_spec L'.1 L'.2 x.1 x.2 y.1 y.2).choose_spec
  have hformZ_symm : ∀ L' : CMHermitianGenus H L, (formZ L').IsSymm := fun L' ↦
    LinearMap.BilinForm.isSymm_def.mpr fun x y ↦ Int.cast_injective (α := ℚ) <| by
      rw [hformZ_spec, hformZ_spec, (ratTraceForm_isSymm hσ H).eq x.1 y.1]
  have hformZ_pos : ∀ L' : CMHermitianGenus H L, (formZ L').toQuadraticMap.PosDef := by
    intro L' x hx
    have hx1 : x.1 ≠ 0 := fun h0 ↦ hx (Subtype.ext h0)
    have hq : (0 : ℚ) < ((formZ L' x x : ℤ) : ℚ) := by
      rw [hformZ_spec]
      exact mul_pos hD₁_q_pos (ratTraceForm_pos_of_isTotallyPosDef H hpos hx1)
    exact Int.cast_pos.mp hq
  let D_bound : ℤ := ((D₁ * D₂ : ℕ) : ℤ) ^ N
  obtain ⟨S, hS⟩ := LinearMap.BilinForm.exists_finset_forall_exists_toMatrix_mem N D_bound
  have hex_good_basis : ∀ L' : CMHermitianGenus H L,
      ∃ (bZ : Module.Basis (Fin N) ℤ L'.1) (bQ : Module.Basis (Fin N) ℚ V),
        (∀ i : Fin N, bQ i = (bZ i).1) ∧ LinearMap.BilinForm.toMatrix bZ (formZ L') ∈ S := by
    intro L'
    have hfull' : IsFullOELattice (E := E) L'.1 :=
      isFullOELattice_of_inSameCMHermitianGenus hσ H hfull L'.2
    obtain ⟨bZ₀, bQ₀, hb₀⟩ := exists_zBasis_and_qBasis_of_isFullOELattice (E := E) hfull'
    obtain ⟨u, hu⟩ := exists_dual_vectors_of_nondegenerate (ratTraceForm H)
      (fun x y ↦ (ratTraceForm_isSymm hσ H).eq x y)
      (fun x hx ↦ ratTraceForm_nondegenerate hσ H hx) bQ₀
    have hw_mem : ∀ j : Fin N, (D₂ : ℚ) • u j ∈ L'.1 := fun j ↦
      hD₂_spec L'.1 L'.2 (u j) fun y hy ↦ by
        have hy_val := congrArg Subtype.val (bZ₀.sum_repr ⟨y, hy⟩)
        rw [Submodule.coe_sum] at hy_val
        change ∑ i : Fin N, (bZ₀.repr ⟨y, hy⟩ i • bZ₀ i).1 = y at hy_val
        rw [← hy_val]
        have hsum : ratTraceForm H (u j) (∑ i : Fin N, (bZ₀.repr ⟨y, hy⟩ i • bZ₀ i).1) =
            (bZ₀.repr ⟨y, hy⟩ j : ℚ) := by
          rw [map_sum]
          have hterm : ∀ i : Fin N,
              ratTraceForm H (u j) (bZ₀.repr ⟨y, hy⟩ i • bZ₀ i).1 =
                if i = j then (bZ₀.repr ⟨y, hy⟩ j : ℚ) else 0 := fun i ↦ by
            rw [hcoe_z, map_smul, smul_eq_mul, ← hb₀ i, (ratTraceForm_isSymm hσ H).eq (u j),
              hu i j]
            split_ifs with hij
            · rw [hij, mul_one]
            · rw [mul_zero]
          simp_rw [hterm]
          rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
        exact ⟨bZ₀.repr ⟨y, hy⟩ j, by rw [eq_intCast, hsum]⟩
    let wL' : Fin N → L'.1 := fun j ↦ ⟨(D₂ : ℚ) • u j, hw_mem j⟩
    let G : Matrix (Fin N) (Fin N) ℤ := LinearMap.BilinForm.toMatrix bZ₀ (formZ L')
    let C : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun k j ↦ bZ₀.repr (wL' j) k
    have hGC : G * C = ((D₁ * D₂ : ℕ) : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ) := by
      ext i j
      apply Int.cast_injective (α := ℚ)
      rw [Matrix.mul_apply, Int.cast_sum]
      have hlhs : ∑ k : Fin N, ((G i k * C k j : ℤ) : ℚ) =
          (D₁ : ℚ) * ratTraceForm H (bQ₀ i) (wL' j).1 := by
        have hw_val : (wL' j).1 = ∑ k : Fin N, (bZ₀.repr (wL' j) k : ℚ) • bQ₀ k := by
          have hv := congrArg Subtype.val (bZ₀.sum_repr (wL' j))
          rw [Submodule.coe_sum] at hv
          rw [← hv]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hcoe_z, hb₀ k]
        rw [hw_val, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [G, C]
        rw [Int.cast_mul, LinearMap.BilinForm.toMatrix_apply, hformZ_spec, Matrix.of_apply,
          map_smul, smul_eq_mul, hb₀ i, hb₀ k]
        ring
      rw [hlhs, show (wL' j).1 = (D₂ : ℚ) • u j from rfl, map_smul, smul_eq_mul, hu i j,
        Matrix.smul_apply, Matrix.one_apply]
      split_ifs with hij
      · rw [mul_one, smul_eq_mul, mul_one, Int.cast_natCast, Nat.cast_mul]
      · rw [mul_zero, mul_zero, smul_zero, Int.cast_zero]
    have hdet_le : G.det ≤ D_bound := by
      by_cases hle0 : G.det ≤ 0
      · exact hle0.trans (by positivity)
      · have hgt0 : 0 < G.det := lt_of_not_ge hle0
        have hdet_mul := congrArg Matrix.det hGC
        rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet_mul
        have hnat_mul := congrArg Int.natAbs hdet_mul
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hnat_mul
        have hnat_le : G.det.natAbs ≤ (D₁ * D₂) ^ N :=
          Nat.le_of_dvd (pow_pos (Nat.mul_pos hD₁_pos hD₂_pos) N) ⟨C.det.natAbs, hnat_mul.symm⟩
        have hG_eq : G.det = (G.det.natAbs : ℤ) := (Int.natAbs_of_nonneg hgt0.le).symm
        simpa only [← hG_eq, Nat.cast_pow, D_bound] using Int.ofNat_le.mpr hnat_le
    obtain ⟨bZ, hbZ_mem⟩ := hS (formZ L') (hformZ_symm L') (hformZ_pos L') bZ₀ hdet_le
    have hlin_bQ : LinearIndependent ℚ (fun i : Fin N ↦ (bZ i).1) := by
      rw [Fintype.linearIndependent_iff]
      intro q hq i
      let Dq : ℕ := ∏ k : Fin N, (q k).den
      have hDq_ne : (Dq : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.prod_pos fun k _ ↦ (q k).pos).ne'
      have hmul_int : ∀ k : Fin N, ∃ m : ℤ, (Dq : ℚ) * q k = (m : ℚ) := fun k ↦ by
        obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun t ↦ (q t).den) (Finset.mem_univ k)
        refine ⟨(q k).num * (r : ℤ), ?_⟩
        have hc : (Dq : ℚ) = ((q k).den : ℚ) * (r : ℚ) := by exact_mod_cast hr
        rw [hc, mul_right_comm, mul_comm ((q k).den : ℚ), Rat.mul_den_eq_num,
          Int.cast_mul, Int.cast_natCast]
      choose m hm using hmul_int
      have hsumZ : ∑ k : Fin N, m k • bZ k = 0 := Subtype.ext <| by
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        have hsc : (Dq : ℚ) • ∑ k : Fin N, q k • (bZ k).1 = 0 := by rw [hq, smul_zero]
        rw [Finset.smul_sum] at hsc
        refine (Finset.sum_congr rfl (fun k _ ↦ ?_)).trans hsc
        rw [hcoe_z, ← hm k, mul_smul]
      have hmi : m i = 0 := Fintype.linearIndependent_iff.mp bZ.linearIndependent m hsumZ i
      have h0 : (Dq : ℚ) * q i = 0 := by rw [hm i, hmi, Int.cast_zero]
      exact (mul_eq_zero.mp h0).resolve_left hDq_ne
    have hspan_bQ : (⊤ : Submodule ℚ V) ≤
        Submodule.span ℚ (Set.range fun i : Fin N ↦ (bZ i).1) := by
      rw [← bQ₀.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [hb₀ j]
      have hval := congrArg Subtype.val (bZ.sum_repr (bZ₀ j))
      rw [Submodule.coe_sum] at hval
      rw [← hval]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [hcoe_z]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let bQ : Module.Basis (Fin N) ℚ V := Module.Basis.mk hlin_bQ hspan_bQ
    exact ⟨bZ, bQ, fun i ↦ Module.Basis.mk_apply _ _ i, hbZ_mem⟩
  choose bZ_fn bQ_fn hb_fn hmem_fn using fun c : CMHermitianGenusClass H L ↦
    hex_good_basis (Quotient.out c)
  let ιE := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  let ω : Module.Basis ιE ℤ (𝓞 E) := Module.Free.chooseBasis ℤ (𝓞 E)
  let R_bound : ιE → ℝ := fun α ↦
    Finset.univ.sup' Finset.univ_nonempty fun φ : E →+* ℂ ↦
      ‖φ (algebraMap (𝓞 E) E (ω α))‖ ^ 2
  let K_bound : ιE → ℕ := fun α ↦ ⌈R_bound α⌉₊
  have hK_ge : ∀ (α : ιE) (φ : E →+* ℂ),
      ‖φ (algebraMap (𝓞 E) E (ω α))‖ ^ 2 ≤ (K_bound α : ℝ) := fun α φ ↦
    (Finset.le_sup' (fun ψ : E →+* ℂ ↦ ‖ψ (algebraMap (𝓞 E) E (ω α))‖ ^ 2)
      (Finset.mem_univ φ)).trans (Nat.le_ceil _)
  have hmatQuad_eq : ∀ (L' : CMHermitianGenus H L) (bZ : Module.Basis (Fin N) ℤ L'.1) (x : L'.1),
      matQuadZ (LinearMap.BilinForm.toMatrix bZ (formZ L')) (bZ.equivFun x) = formZ L' x x := by
    intro L' bZ x
    rw [matQuadZ_apply]
    have hx_eq : x = ∑ i : Fin N, bZ.repr x i • bZ i := (bZ.sum_repr x).symm
    have h1 : formZ L' x x = formZ L' (∑ i : Fin N, bZ.repr x i • bZ i) x :=
      congrArg (fun u ↦ formZ L' u x) hx_eq
    rw [h1, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : formZ L' (bZ.repr x i • bZ i) x =
        formZ L' (bZ.repr x i • bZ i) (∑ j : Fin N, bZ.repr x j • bZ j) :=
      congrArg (formZ L' (bZ.repr x i • bZ i)) hx_eq
    rw [h2, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.BilinForm.toMatrix_apply, bZ.equivFun_apply, map_smul,
      LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  let Spos : Set (Matrix (Fin N) (Fin N) ℤ) :=
    {M₀ : Matrix (Fin N) (Fin N) ℤ | M₀ ∈ S ∧ (matQuadZ M₀).PosDef}
  have hSpos_fin : Spos.Finite := S.finite_toSet.subset fun _ h ↦ h.1
  let TargetSet : Set (Matrix (Fin N) (Fin N) ℤ × (ιE → Fin N → Fin N → ℤ)) :=
    ⋃ (M₀ : Matrix (Fin N) (Fin N) ℤ) (_ : M₀ ∈ Spos),
      {M₀} ×ˢ
        {f : ιE → Fin N → Fin N → ℤ |
          ∀ (α : ιE) (i : Fin N), matQuadZ M₀ (f α i) ≤ (K_bound α : ℤ) * M₀ i i}
  have hTarget_fin : TargetSet.Finite := by
    refine hSpos_fin.biUnion fun M₀ hM₀ ↦ (Set.finite_singleton M₀).prod ?_
    have hpi : (Set.pi Set.univ fun α : ιE ↦ Set.pi Set.univ fun i : Fin N ↦
        {v : Fin N → ℤ | matQuadZ M₀ v ≤ (K_bound α : ℤ) * M₀ i i}).Finite :=
      Set.Finite.pi fun α ↦ Set.Finite.pi fun i ↦
        QuadraticMap.PosDef.finite_setOf_apply_le hM₀.2 ((K_bound α : ℤ) * M₀ i i)
    exact hpi.subset fun f hf α _ i _ ↦ hf α i
  have : Finite TargetSet := hTarget_fin.to_subtype
  have hM_spos : ∀ c : CMHermitianGenusClass H L,
      LinearMap.BilinForm.toMatrix (bZ_fn c) (formZ (Quotient.out c)) ∈ Spos := fun c ↦ by
    refine ⟨hmem_fn c, fun v hv ↦ ?_⟩
    let x : (Quotient.out c).1 := (bZ_fn c).equivFun.symm v
    have hx : x ≠ 0 := fun h0 ↦ hv <| by
      have h1 := congrArg (bZ_fn c).equivFun h0
      rw [map_zero] at h1
      exact ((bZ_fn c).equivFun.apply_symm_apply v).symm.trans h1
    change 0 < matQuadZ _ v
    rw [← (bZ_fn c).equivFun.apply_symm_apply v, hmatQuad_eq]
    exact hformZ_pos (Quotient.out c) x hx
  have hact_mem : ∀ c : CMHermitianGenusClass H L,
      (LinearMap.BilinForm.toMatrix (bZ_fn c) (formZ (Quotient.out c)),
        fun (α : ιE) (i : Fin N) ↦ (bZ_fn c).equivFun ((ω α) • bZ_fn c i)) ∈ TargetSet := by
    intro c
    let Lc := Quotient.out c
    let bc := bZ_fn c
    let Mc := LinearMap.BilinForm.toMatrix bc (formZ Lc)
    refine Set.mem_iUnion₂.mpr ⟨Mc, hM_spos c, Set.mem_singleton Mc, fun α i ↦ ?_⟩
    change matQuadZ Mc (bc.equivFun ((ω α) • bc i)) ≤ (K_bound α : ℤ) * Mc i i
    dsimp only [Mc]
    rw [hmatQuad_eq, LinearMap.BilinForm.toMatrix_apply]
    have hreal_form : ∀ u : Lc.1,
        ((formZ Lc u u : ℤ) : ℝ) =
          (D₁ : ℝ) * ∑ ψ : E →ₐ[ℚ] ℂ, (ψ (H.form u.1 u.1)).re := fun u ↦ by
      have hcast : ((ratTraceForm H u.1 u.1 : ℚ) : ℂ) =
          ∑ ψ : E →ₐ[ℚ] ℂ, ψ (H.form u.1 u.1) := by
        rw [ratTraceForm_apply]
        exact trace_eq_sum_embeddings (K := ℚ) (L := E) (E := ℂ)
      have htr_re := congrArg Complex.re hcast
      rw [Complex.ratCast_re, Complex.re_sum] at htr_re
      have hqr := congrArg (Rat.cast : ℚ → ℝ) (hformZ_spec Lc u u)
      rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, htr_re] at hqr
      exact hqr
    have hle_real : ((formZ Lc ((ω α) • bc i) ((ω α) • bc i) : ℤ) : ℝ) ≤
        (((K_bound α : ℤ) * formZ Lc (bc i) (bc i) : ℤ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_natCast, hreal_form, hreal_form, ← mul_assoc,
        mul_comm (K_bound α : ℝ) (D₁ : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg D₁)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ψ _ ↦ ?_
      have hnonneg : 0 ≤ (ψ (H.form (bc i).1 (bc i).1)).re := by
        by_cases h0 : (bc i).1 = 0
        · rw [h0, H.form_zero_left, map_zero, Complex.zero_re]
        · exact (hall_pos ψ.toRingHom (bc i).1 h0).le
      have hsmul_re : (ψ (H.form ((ω α) • bc i).1 ((ω α) • bc i).1)).re =
          ‖ψ.toRingHom (algebraMap (𝓞 E) E (ω α))‖ ^ 2 * (ψ (H.form (bc i).1 (bc i).1)).re := by
        rw [Submodule.coe_smul, ← algebraMap_smul E (ω α), H.form_smul_left, H.form_smul_right]
        change (ψ.toRingHom (algebraMap (𝓞 E) E (ω α) *
          (σ (algebraMap (𝓞 E) E (ω α)) * H.form (bc i).1 (bc i).1))).re = _
        rw [← mul_assoc, map_mul, map_mul, cm_complexEmbedding_conj hσ ψ.toRingHom,
          RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
        rfl
      rw [hsmul_re]
      exact mul_le_mul_of_nonneg_right (hK_ge α ψ.toRingHom) hnonneg
    exact Int.cast_le.mp hle_real
  let encode : CMHermitianGenusClass H L → TargetSet := fun c ↦ ⟨_, hact_mem c⟩
  refine Finite.of_injective encode fun c₁ c₂ henc ↦ ?_
  have hpair := Prod.ext_iff.mp (congrArg Subtype.val henc)
  dsimp only [encode] at hpair
  have hM_eq : LinearMap.BilinForm.toMatrix (bZ_fn c₁) (formZ (Quotient.out c₁)) =
      LinearMap.BilinForm.toMatrix (bZ_fn c₂) (formZ (Quotient.out c₂)) := hpair.1
  have hact_eq : ∀ (α : ιE) (i k : Fin N),
      (bZ_fn c₁).repr ((ω α) • bZ_fn c₁ i) k = (bZ_fn c₂).repr ((ω α) • bZ_fn c₂ i) k := by
    intro α i k
    simpa only [Module.Basis.equivFun_apply] using congrFun (congrFun (congrFun hpair.2 α) i) k
  let L₁ := (Quotient.out c₁).1
  let L₂ := (Quotient.out c₂).1
  let bZ₁ := bZ_fn c₁
  let bZ₂ := bZ_fn c₂
  let bQ₁ := bQ_fn c₁
  let bQ₂ := bQ_fn c₂
  let ΦQ : V ≃ₗ[ℚ] V := bQ₁.equiv bQ₂ (Equiv.refl (Fin N))
  have hΦQ_b : ∀ i : Fin N, ΦQ (bQ₁ i) = bQ₂ i := fun i ↦ by simp [ΦQ]
  have hmem_iff_z : ∀ (M : Submodule (𝓞 E) V) (bZ : Module.Basis (Fin N) ℤ M)
      (bQ : Module.Basis (Fin N) ℚ V), (∀ i : Fin N, bQ i = (bZ i).1) →
      ∀ v : V, v ∈ M ↔ ∀ i : Fin N, ∃ m : ℤ, (m : ℚ) = bQ.repr v i := by
    intro M bZ bQ hb v
    constructor
    · intro hv i
      refine ⟨bZ.repr ⟨v, hv⟩ i, ?_⟩
      have hsum : v = ∑ k : Fin N, (bZ.repr ⟨v, hv⟩ k : ℚ) • bQ k := by
        have hval := congrArg Subtype.val (bZ.sum_repr ⟨v, hv⟩)
        rw [Submodule.coe_sum] at hval
        change ∑ k : Fin N, (bZ.repr ⟨v, hv⟩ k • bZ k).1 = v at hval
        refine hval.symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [hcoe_z, hb k]
      conv_rhs => rw [hsum]
      rw [← bQ.equivFun_apply, map_sum, Finset.sum_apply]
      have hterm : ∀ k : Fin N,
          bQ.equivFun ((bZ.repr ⟨v, hv⟩ k : ℚ) • bQ k) i =
            if k = i then (bZ.repr ⟨v, hv⟩ i : ℚ) else 0 := fun k ↦ by
        rw [map_smul, Pi.smul_apply, bQ.equivFun_apply, bQ.repr_self, smul_eq_mul,
          Finsupp.single_apply]
        split_ifs with hki
        · rw [hki, mul_one]
        · rw [mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
    · intro hcoord
      choose m hm using hcoord
      rw [← bQ.sum_repr v]
      refine M.sum_mem fun i _ ↦ ?_
      rw [← hm i, hb i, ← hcoe_z M (m i) (bZ i)]
      exact (m i • bZ i).2
  have hΦQ_lat : ∀ v : V, ΦQ v ∈ L₂ ↔ v ∈ L₁ := fun v ↦ by
    rw [hmem_iff_z L₂ bZ₂ bQ₂ (hb_fn c₂) (ΦQ v), hmem_iff_z L₁ bZ₁ bQ₁ (hb_fn c₁) v]
    refine forall_congr' fun i ↦ ?_
    have hrepr_eq : bQ₂.repr (ΦQ v) i = bQ₁.repr v i := by
      conv_lhs => rw [← bQ₁.sum_repr v]
      rw [← bQ₂.equivFun_apply, map_sum, map_sum, Finset.sum_apply]
      have hterm : ∀ k : Fin N,
          bQ₂.equivFun (ΦQ (bQ₁.repr v k • bQ₁ k)) i =
            if k = i then bQ₁.repr v i else 0 := fun k ↦ by
        rw [ΦQ.map_smul, hΦQ_b k, map_smul, Pi.smul_apply, bQ₂.equivFun_apply, bQ₂.repr_self,
          smul_eq_mul, Finsupp.single_apply]
        split_ifs with hki
        · rw [hki, mul_one]
        · rw [mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
    rw [hrepr_eq]
  have hΦQ_ω : ∀ (α : ιE) (v : V),
      ΦQ (algebraMap (𝓞 E) E (ω α) • v) = algebraMap (𝓞 E) E (ω α) • ΦQ v := by
    intro α v
    have hon_b : ∀ i : Fin N,
        ΦQ (algebraMap (𝓞 E) E (ω α) • bQ₁ i) = algebraMap (𝓞 E) E (ω α) • ΦQ (bQ₁ i) := fun i ↦ by
      have hexp : ∀ (M : Submodule (𝓞 E) V) (bZ : Module.Basis (Fin N) ℤ M)
          (bQ : Module.Basis (Fin N) ℚ V), (∀ k : Fin N, bQ k = (bZ k).1) →
          algebraMap (𝓞 E) E (ω α) • bQ i =
            ∑ k : Fin N, (bZ.repr ((ω α) • bZ i) k : ℚ) • bQ k := by
        intro M bZ bQ hb
        rw [hb i, algebraMap_smul]
        have hval := congrArg Subtype.val (bZ.sum_repr ((ω α) • bZ i))
        rw [Submodule.coe_sum, Submodule.coe_smul] at hval
        rw [← hval]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hcoe_z, hb k]
      rw [hexp L₁ bZ₁ bQ₁ (hb_fn c₁), map_sum, hΦQ_b i, hexp L₂ bZ₂ bQ₂ (hb_fn c₂)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ΦQ.map_smul, hΦQ_b k, hact_eq α i k]
    conv_lhs => rw [← bQ₁.sum_repr v]
    conv_rhs => rw [← bQ₁.sum_repr v]
    rw [Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomm : ∀ (q : ℚ) (u : V),
        algebraMap (𝓞 E) E (ω α) • (q • u) = q • (algebraMap (𝓞 E) E (ω α) • u) := fun q u ↦ by
      change algebraMap (𝓞 E) E (ω α) • (algebraMap ℚ E q • u) =
        algebraMap ℚ E q • (algebraMap (𝓞 E) E (ω α) • u)
      rw [smul_comm]
    rw [hcomm, ΦQ.map_smul, hon_b i, ΦQ.map_smul, hcomm]
  have hΦQ_OE : ∀ (r : 𝓞 E) (v : V),
      ΦQ (algebraMap (𝓞 E) E r • v) = algebraMap (𝓞 E) E r • ΦQ v := fun r v ↦ by
    rw [← ω.sum_repr r, map_sum]
    have hsmul_sum : ∀ (f : ιE → E) (u : V), (∑ α : ιE, f α) • u = ∑ α : ιE, f α • u := by
      intro f u
      induction (Finset.univ : Finset ιE) using Finset.induction_on with
      | empty => simp
      | insert α s hα ih => rw [Finset.sum_insert hα, add_smul, Finset.sum_insert hα, ih]
    rw [hsmul_sum, map_sum, hsmul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hzc : ∀ (n : ℤ) (s : 𝓞 E) (u : V),
        algebraMap (𝓞 E) E (n • s) • u = (n : ℚ) • (algebraMap (𝓞 E) E s • u) := fun n s u ↦ by
      rw [zsmul_eq_mul, map_mul, map_intCast, mul_smul,
        ← IsScalarTower.algebraMap_smul E (n : ℚ), map_intCast]
    rw [hzc, ΦQ.map_smul, hΦQ_ω α v, hzc]
  have hΦQ_E : ∀ (a : E) (v : V), ΦQ (a • v) = a • ΦQ v := fun a v ↦ by
    obtain ⟨d, hd, r, hr⟩ := exists_nonzero_int_mul_mem_ringOfIntegers_gcf a
    have hd_q : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
    apply (smul_right_inj hd_q).mp
    have hscale : ∀ u : V, (d : ℚ) • (a • u) = algebraMap (𝓞 E) E r • u := fun u ↦ by
      change algebraMap ℚ E (d : ℚ) • (a • u) = _
      rw [map_intCast, ← mul_smul, ← hr]
    rw [← ΦQ.map_smul, hscale v, hΦQ_OE r v, hscale (ΦQ v)]
  let Φ : V ≃ₗ[E] V :=
    { toFun := ΦQ
      invFun := ΦQ.symm
      left_inv := ΦQ.left_inv
      right_inv := ΦQ.right_inv
      map_add' := ΦQ.map_add
      map_smul' := hΦQ_E }
  have hΦ_rat : ∀ x y : V, ratTraceForm H (Φ x) (Φ y) = ratTraceForm H x y := by
    have hon_b : ∀ i j : Fin N,
        ratTraceForm H (bQ₂ i) (bQ₂ j) = ratTraceForm H (bQ₁ i) (bQ₁ j) := fun i j ↦ by
      have hq := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hM_eq i) j)
      rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply,
        hformZ_spec, hformZ_spec, ← hb_fn c₁ i, ← hb_fn c₁ j, ← hb_fn c₂ i, ← hb_fn c₂ j] at hq
      exact mul_left_cancel₀ hD₁_q_ne hq.symm
    intro x y
    have hx_eq : x = ∑ i : Fin N, bQ₁.repr x i • bQ₁ i := (bQ₁.sum_repr x).symm
    have hy_eq : y = ∑ j : Fin N, bQ₁.repr y j • bQ₁ j := (bQ₁.sum_repr y).symm
    have hlhs : ratTraceForm H (Φ x) (Φ y) =
        ∑ i : Fin N, ∑ j : Fin N,
          bQ₁.repr x i * bQ₁.repr y j * ratTraceForm H (bQ₂ i) (bQ₂ j) := by
      conv_lhs => rw [hx_eq, hy_eq]
      change ratTraceForm H (ΦQ (∑ i, bQ₁.repr x i • bQ₁ i))
        (ΦQ (∑ j, bQ₁.repr y j • bQ₁ j)) = _
      rw [map_sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ΦQ.map_smul, ΦQ.map_smul, hΦQ_b i, hΦQ_b j, map_smul, LinearMap.map_smul,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have hrhs : ratTraceForm H x y =
        ∑ i : Fin N, ∑ j : Fin N,
          bQ₁.repr x i * bQ₁.repr y j * ratTraceForm H (bQ₁ i) (bQ₁ j) := by
      conv_lhs => rw [hx_eq]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [hy_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hon_b i j]
  have hΦ_form : ∀ x y : V, H.form (Φ x) (Φ y) = H.form x y := fun x y ↦ by
    let δ : E := H.form (Φ x) (Φ y) - H.form x y
    have hδ0 : δ = 0 := by
      by_contra hδ_ne
      have htr_all : ∀ a : E, Algebra.trace ℚ E (a * δ) = 0 := fun a ↦ by
        dsimp only [δ]
        rw [mul_sub, map_sub, sub_eq_zero, ← H.form_smul_left, ← H.form_smul_left,
          ← ratTraceForm_apply, ← ratTraceForm_apply, ← Φ.map_smul]
        exact hΦ_rat (a • x) y
      have h1 := htr_all δ⁻¹
      rw [inv_mul_cancel₀ hδ_ne, ← map_one (algebraMap ℚ E), Algebra.trace_algebraMap,
        nsmul_eq_mul, mul_one] at h1
      exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := E)).ne') h1
    exact sub_eq_zero.mp hδ0
  rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
  exact Quotient.sound ⟨Φ, hΦ_form, hΦQ_lat⟩

end GenusClassFiniteness

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.AdicHermitianGenus
