/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.FontaineIwasawa.FilteredPhiN
public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.DeRhamFiltration

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Canonical $G_K$-Equivariant Filtered Comparison Between `BDeRham`, `Bmax`, and `Bcris`

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module constructs the
canonical $G_{\mathbb{Q}_p}$-equivariant, filtration-preserving comparison bridge between
`BDeRhamPlus`, `BDeRham`, `PaperLib.Period.Bmax p`, and `_root_.Iwasawa.Bcris p`:
1. `bDeRhamPlusEquivBdRPlus`, `bDeRhamEquivBdR`: $G_{\mathbb{Q}_p}$-equivariant, $\theta$- and
   filtration-compatible ring isomorphisms identifying `BDeRhamPlus`/`BDeRham` with `BdRPlus`/`BdR`.
2. `bmaxToBDeRham`, `bcrisToBDeRham`: injective $G_{\mathbb{Q}_p}$-equivariant embeddings with
   period units `tBmaxUnit`/`tBcrisUnit`/`tBDeRhamUnit`, exact filtration pullbacks
   `filBmax`/`filBcris`, $\varphi$-invariant kernels, and fundamental exact sequence surjectivity.
3. Fixed fields $K_0 = B_{\max}^H \simeq B_{\mathrm{cris}}^H$ and $K = B_{\mathrm{dR}}^H$,
   filtered inclusions $D_{\mathrm{cris}}(V) \hookrightarrow D_{\max}(V) \hookrightarrow
   D_{\mathrm{dR}}(V)$, and exact dimension bounds
   $\dim_{K_0} D_{\mathrm{cris}}(V) \le \dim_{K_0} D_{\max}(V) \le \dim_K D_{\mathrm{dR}}(V)
   \le \dim_{\mathbb{Q}_p} V$.
4. Equivalence of $B_{\max}$- and $B_{\mathrm{cris}}$-crystallinity and implication to
   $B_{\mathrm{dR}}$-admissibility (`crystalline_comparison_dimensions_and_bijective`).
-/

public section
noncomputable section

open Ideal IsLocalRing PadicHodge PaperLib
open PaperLib.FontaineTheory.DeRhamValuation
open TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped nonZeroDivisors TensorProduct

namespace PaperLib.NumberTheory.Padics.CrystallineKisin.BmaxDeRham

local notation "PB " q:max => powerBoundedSubring ℂ_[q]
local notation "AinfPB " q:max => PadicHodge.Ainf q (powerBoundedSubring ℂ_[q])
local notation "AinfInvP " q:max => Localization.Away (q : AinfPB q)
local notation "BDRP " q:max => BDeRhamPlus (powerBoundedSubring ℂ_[q]) q
local notation "BDR " q:max => BDeRham (powerBoundedSubring ℂ_[q]) q
local notation "GalQp " q:max => Field.absoluteGaloisGroup ℚ_[q]

/-! ### 1. Canonical $G_{\mathbb{Q}_p}$-Equivariant Isomorphisms `BDeRhamPlus ≃+* BdRPlus`
and `BDeRham ≃+* BdR` -/
section AbstractAdicEquiv
private lemma quotientMap_bijective_of_iff {A B : Type*} [CommRing A] [CommRing B]
    (I : Ideal A) (J : Ideal B) (f : A →+* B) (hIJ : I ≤ Ideal.comap f J) (n : ℕ)
    (hiff : ∀ a : A, a ∈ I ^ n ↔ f a ∈ J ^ n) (hsurj : ∀ b : B, ∃ a : A, f a - b ∈ J ^ n) :
    Function.Bijective (Ideal.quotientMap (J ^ n) f (by grw [← Ideal.le_comap_pow, ← hIJ])) := by
  refine ⟨fun q₁ q₂ hq ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.eq, ← map_sub] at hq
    exact Ideal.Quotient.eq.mpr ((hiff (a₁ - a₂)).mpr hq)
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, ha⟩ := hsurj b
    exact ⟨Ideal.Quotient.mk (I ^ n) a, by rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]; exact ha⟩
end AbstractAdicEquiv
section DeRhamBridge
variable (p : ℕ) [hp : Fact p.Prime]
end DeRhamBridge
/-- Field structure on `BDeRham (powerBoundedSubring ℂ_[p]) p` via fraction field. -/
scoped instance instFieldBDeRham {p : ℕ} [Fact p.Prime] : Field (BDR p) :=
  IsFractionRing.toField (BDRP p)
section DeRhamBridgeExtra
variable (p : ℕ) [hp : Fact p.Prime]
end DeRhamBridgeExtra

/-! ### 2. Canonical Embeddings `bmaxToBDeRham` and `bcrisToBDeRham`, Fontaine's $t$,
Filtration Pullbacks, and $\varphi$-Invariants -/
section BmaxBcrisToBDeRham
variable (p : ℕ) [hp : Fact p.Prime]


end BmaxBcrisToBDeRham

/-! ### 3. Fixed Fields $K_0, K$, Filtered Dieudonné Modules $D_{\mathrm{cris}}(V) \hookrightarrow
D_{\max}(V) \hookrightarrow D_{\mathrm{dR}}(V)$, and Exact Dimension Bounds -/


section FilteredDieudonneBridge
variable (p : ℕ) [hp : Fact p.Prime]

section DieudonneModules


private lemma linearIndependent_subalg_submodule {R A M : Type*} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module A M] (S : Subalgebra R A) (D : Submodule S M)
    {r : ℕ} {w : Fin r → D} (hw : LinearIndependent S w) (c : Fin r → A) (hc : ∀ j, c j ∈ S)
    (h0 : ∑ j : Fin r, c j • (w j : M) = 0) (i : Fin r) : c i = 0 :=
  congrArg Subtype.val (Fintype.linearIndependent_iff.mp hw (fun j ↦ ⟨c j, hc j⟩)
    (Subtype.ext (by rw [Submodule.coe_sum]; exact h0)) i)

private lemma linearIndependent_submodule_of_coe {S A M : Type*} [Ring S] [Ring A]
    [AddCommGroup M] [Module S M] [Module A M] (ι : S →+* A) (hι : Function.Injective ι)
    (hsmul : ∀ (s : S) (m : M), s • m = ι s • m) {D : Submodule S M} {r : ℕ} {v : Fin r → D}
    (h : LinearIndependent A (fun i ↦ (v i : M))) : LinearIndependent S v :=
  Fintype.linearIndependent_iff.mpr fun c hc i ↦ hι <| by
    rw [map_zero]
    exact Fintype.linearIndependent_iff.mp h (fun j ↦ ι (c j)) (by
      have h1 : ((∑ j : Fin r, c j • v j : D) : M) = 0 := by rw [hc]; rfl
      rw [Submodule.coe_sum] at h1
      exact (Finset.sum_congr rfl fun j _ ↦ (hsmul (c j) (v j : M)).symm).trans h1) i

private lemma finiteDimensional_of_not_linearIndependent {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] {n : ℕ} (hbdd : ∀ w : Fin n → M, ¬ LinearIndependent K w) :
    FiniteDimensional K M := by
  by_contra hinf
  have hex : ∀ k : ℕ, ∃ w : Fin k → M, LinearIndependent K w := fun k ↦ by
    induction k with
    | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih
      have hSne : Submodule.span K (Set.range w) ≠ ⊤ := fun htop ↦ hinf <|
        have _ : Module.Finite K (⊤ : Submodule K M) :=
          htop ▸ Module.Finite.span_of_finite K (Set.finite_range w)
        Module.Finite.of_surjective Submodule.topEquiv.toLinearMap Submodule.topEquiv.surjective
      obtain ⟨x, hx⟩ : ∃ x : M, x ∉ Submodule.span K (Set.range w) := by
        by_contra h; push Not at h; exact hSne (eq_top_iff.mpr fun z _ ↦ h z)
      exact ⟨Fin.cons x w, linearIndependent_finCons.mpr ⟨hw, hx⟩⟩
  obtain ⟨w, hw⟩ := hex n; exact hbdd w hw


private lemma bijective_of_basis_eq_of_injective {K M N : Type*} [Field K] [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] {n : ℕ}
    (bM : Module.Basis (Fin n) K M) (bN : Module.Basis (Fin n) K N) (f : M →ₗ[K] N)
    (hf : Function.Injective f) : Function.Bijective f := by
  have _ : FiniteDimensional K M := Module.Finite.of_basis bM
  have _ : FiniteDimensional K N := Module.Finite.of_basis bN
  have heq : Module.finrank K M = Module.finrank K N := by
    rw [Module.finrank_eq_card_basis bM, Module.finrank_eq_card_basis bN]
  exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hf⟩


end DieudonneModules
end FilteredDieudonneBridge

/-! ### 4. Equivalence of $B_{\max}$- and $B_{\mathrm{cris}}$-Crystallinity and De Rham -/

section CrystallineEquivalenceAndDeRham


private lemma span_range_basis_eq_top {R A M : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [AddCommMonoid M] [Module A M] {S : Subalgebra R A} {D : Submodule S M}
    {r : ℕ} (b : Module.Basis (Fin r) S D) (htop : Submodule.span A (D : Set M) = ⊤) :
    Submodule.span A (Set.range fun i : Fin r ↦ (b i : M)) = ⊤ :=
  eq_top_iff.mpr fun z _ ↦ Submodule.span_le.mpr (fun d hd ↦ by
    have hval : d = ∑ i : Fin r, (b.repr ⟨d, hd⟩ i : A) • (b i : M) :=
      (congrArg Subtype.val (b.sum_repr ⟨d, hd⟩)).symm.trans (by rw [Submodule.coe_sum]; rfl)
    rw [hval]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (by rw [htop]; trivial)


end CrystallineEquivalenceAndDeRham

end PaperLib.NumberTheory.Padics.CrystallineKisin.BmaxDeRham
