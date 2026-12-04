module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.FittingIdeal.Determinant
public import TauCeti.RingTheory.FittingIdeal.LocalRing
public import TauCeti.RingTheory.FittingIdeal.Prod
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Iwasawa.KolyvaginCohomologySystem.LocalSingularDual
public import PaperLib.NumberTheory.Selmer.Duality
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.EulerSystemBound
public import PaperLib.RingTheory.DiscreteValuationRing.TorsionHeight

import Mathlib.Algebra.Module.PID
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Length

/-!
# Kolyvagin Systems, Core-Rank-One Selmer Transversality, and Dual Selmer Fitting/Length Bounds

Textbook theory of Kolyvagin derivatives, transgression descent from CM abelian prime towers,
core-rank-one Selmer transversality, and DVR Fitting-ideal / length upper bounds for dual Selmer
groups (Kolyvagin 1990, Rubin 2000, Mazur--Rubin 2004, Skinner--Urban 2014,
Liu--Tian--Xiao--Zhang--Zhu 2022), proved under standard Lean axioms:
(1) `CmCyclicPrimeTower`, derivative telescoping and Galois invariance, `cmDescentEquiv`,
`cmKolyvaginClass`; (2) `transverseSelmerModify`, `selmerCoreRank`, `IsCoreRankOne`, core-rank
invariance, strict rank drop by `1`, core-vertex `dim_k = 1`; (3) DVR Fitting identity
`Fitt₀^O(M) = 𝔪_O ^ (length O M).toNat`, `TransverseKolyvaginClasses`, inductive dual Selmer
length/Fitting bounds, `ℤ_[ℓ]` synthesis, and concrete `ℚ` and `ℤ_[5]` witnesses.

## References

* V. A. Kolyvagin, *Euler systems*, Progr. Math. **87** (1990), 435--483,
  doi:10.1007/978-0-8176-4575-5_11.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. **147** (2000), Ch. IV--V,
  doi:10.1515/9781400865208, MR1749177.
* B. Mazur and K. Rubin, *Kolyvagin systems*, Mem. Amer. Math. Soc. **168** (2004), no. 799,
  doi:10.1090/memo/0799, MR2031496.
* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*, Invent. Math.
  **195** (2014), 1--277, doi:10.1007/s00222-013-0448-1, MR3148103.
* Y. Liu, Y. Tian, L. Xiao, W. Zhang, and X. Zhu, *On the Beilinson--Bloch--Kato conjecture for
  Rankin--Selberg motives*, Invent. Math. **228** (2022), 107--375,
  doi:10.1007/s00222-021-01088-4, MR4392458.
-/

public section

noncomputable section

namespace PaperLib.KolyvaginSystemRank

open IsLocalRing PaperLib.KolyvaginCohomologySystem Module _root_.NumberTheory Submodule
open TauCeti.ContCohomology TensorProduct
open PaperLib.EulerSystemBound
open scoped DirectSum Pointwise Polynomial

/-! ### Section 1: Kolyvagin Derivative Classes and Transgression Descent -/

section KolyvaginDerivativeDescent

/-- A **CM-Field Cyclic Prime Tower**: a `CmAbelianExtensionTower G Q` with cyclic prime
generators `gen q` of orders dividing `deg q`, fixing `E[S]` away from `q`, and providing coset
transversals `{gen q ^ i | i < deg q}` for `U(S) / U(insert q S)`. -/
structure CmCyclicPrimeTower (G : Type*) [Group G] [TopologicalSpace G] (Q : Type*)
    extends CmAbelianExtensionTower G Q where
  /-- Chosen lift `σ_q ∈ G` of the cyclic generator for prime `q`. -/
  gen : Q → G
  /-- Order `d_q` of the cyclic prime layer `E[q] / E`. -/
  deg : Q → ℕ
  deg_pos : ∀ q : Q, 0 < deg q
  gen_mem_of_notMem : ∀ {S : Finset Q} {q : Q}, q ∉ S → gen q ∈ subgroup S
  gen_pow_mem : ∀ (S : Finset Q) (q : Q), gen q ^ deg q ∈ subgroup S
  generated_by_gens : ∀ (S : Finset Q) (g : G),
    g ∈ Subgroup.closure (Set.image gen (S : Set Q) ∪ (subgroup S : Set G))
  transversal_equiv : ∀ [DecidableEq Q] (S : Finset Q) (q : Q) (hq : q ∉ S),
    ∃ e : (subgroup S ⧸ toCmAbelianExtensionTower.relSubgroup (Finset.subset_insert q S)) ≃
        Fin (deg q),
      ∀ i : Fin (deg q),
        (QuotientGroup.mk
          (⟨gen q ^ (i : ℕ), Subgroup.pow_mem _ (gen_mem_of_notMem hq) _⟩ : subgroup S) :
          subgroup S ⧸ toCmAbelianExtensionTower.relSubgroup (Finset.subset_insert q S)) =
          e.symm i

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [DistribMulAction G T] [ContinuousSMul G T]

private lemma h1_smul_zero (N : Subgroup G) [N.Normal] (g : G) : g • (0 : H1 N T) = 0 := by
  rw [← explicitConj1_apply_eq_smul, map_zero]
private lemma h1_smul_add (N : Subgroup G) [N.Normal] (g : G) (x y : H1 N T) :
    g • (x + y) = g • x + g • y := by simp only [← explicitConj1_apply_eq_smul, map_add]
private lemma h1_smul_sum {ι : Type*} (N : Subgroup G) [N.Normal] (g : G) (s : Finset ι)
    (f : ι → H1 N T) : g • ∑ i ∈ s, f i = ∑ i ∈ s, g • f i := by
  simp only [← explicitConj1_apply_eq_smul, map_sum]
private lemma h1_smul_nsmul (N : Subgroup G) [N.Normal] (g : G) (n : ℕ) (x : H1 N T) :
    g • (n • x) = n • (g • x) := by simp only [← explicitConj1_apply_eq_smul, map_nsmul]

/-- Cyclic norm operator `N_{σ, d} = ∑_{i < d} σ^i` acting on `H¹(N, T)`. -/
def cmCyclicNormOp (N : Subgroup G) [N.Normal] (σ : G) (d : ℕ) : H1 N T →+ H1 N T where
  toFun x := ∑ i ∈ Finset.range d, explicitConj1 N (σ ^ i) x
  map_zero' := by simp only [map_zero, Finset.sum_const_zero]
  map_add' x y := by simp only [map_add, Finset.sum_add_distrib]

/-- Single-prime Kolyvagin derivative operator `D_{σ, d} = ∑_{i < d} i • σ^i` on `H¹(N, T)`. -/
def cmKolyvaginDerivOp (N : Subgroup G) [N.Normal] (σ : G) (d : ℕ) : H1 N T →+ H1 N T where
  toFun x := ∑ i ∈ Finset.range d, i • explicitConj1 N (σ ^ i) x
  map_zero' := by simp only [map_zero, smul_zero, Finset.sum_const_zero]
  map_add' x y := by
    simp only [map_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => nsmul_add _ _ _

lemma cmCyclicNormOp_apply (N : Subgroup G) [N.Normal] (σ : G) (d : ℕ) (x : H1 N T) :
    cmCyclicNormOp N σ d x = ∑ i ∈ Finset.range d, (σ ^ i) • x := by
  simp only [cmCyclicNormOp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, explicitConj1_apply_eq_smul]

lemma cmKolyvaginDerivOp_apply (N : Subgroup G) [N.Normal] (σ : G) (d : ℕ) (x : H1 N T) :
    cmKolyvaginDerivOp N σ d x = ∑ i ∈ Finset.range d, i • ((σ ^ i) • x) := by
  simp only [cmKolyvaginDerivOp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, explicitConj1_apply_eq_smul]

/-- **Kolyvagin Single-Prime Telescoping Identity** on `H¹(N, T)`:
`(σ - 1) D_{σ, d}(x) = d • (σ^d • x) - (σ^d • x - x) - N_{σ, d}(x)`. -/
theorem cmKolyvaginDeriv_telescoping (N : Subgroup G) [N.Normal] (σ : G) (d : ℕ) (x : H1 N T) :
    σ • cmKolyvaginDerivOp N σ d x - cmKolyvaginDerivOp N σ d x =
      d • ((σ ^ d) • x) - ((σ ^ d) • x - x) - cmCyclicNormOp N σ d x := by
  rw [cmKolyvaginDerivOp_apply, cmCyclicNormOp_apply]
  induction d with
  | zero => simp [h1_smul_zero]
  | succ d ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h1_smul_add, h1_smul_nsmul, ← mul_smul,
      ← pow_succ']
    have hsub : (σ • ∑ i ∈ Finset.range d, i • (σ ^ i) • x + d • (σ ^ (d + 1)) • x) -
        ((∑ i ∈ Finset.range d, i • (σ ^ i) • x) + d • (σ ^ d) • x) =
        (σ • ∑ i ∈ Finset.range d, i • (σ ^ i) • x - ∑ i ∈ Finset.range d, i • (σ ^ i) • x) +
          (d • (σ ^ (d + 1)) • x - d • (σ ^ d) • x) := by abel
    rw [hsub, ih, succ_nsmul]; abel

/-- Telescoping when `σ^d ∈ N`: `σ • D_{σ, d}(x) - D_{σ, d}(x) = d • x - N_{σ, d}(x)`. -/
theorem cmKolyvaginDeriv_telescoping_of_pow_mem (N : Subgroup G) [N.Normal] {σ : G} {d : ℕ}
    (hpow : σ ^ d ∈ N) (x : H1 N T) :
    σ • cmKolyvaginDerivOp N σ d x - cmKolyvaginDerivOp N σ d x =
      d • x - cmCyclicNormOp N σ d x := by
  rw [cmKolyvaginDeriv_telescoping, smul_eq_self_of_mem N ⟨σ ^ d, hpow⟩ x, sub_self, sub_zero]

private def cmDerivEnd {Q : Type*} (tower : CmCyclicPrimeTower G Q) (S : Finset Q) (q : Q) :
    AddMonoid.End (H1 (tower.subgroup S) T) :=
  cmKolyvaginDerivOp (T := T) (tower.subgroup S) (tower.gen q) (tower.deg q)
private lemma cmDerivEnd_commute {Q : Type*} (tower : CmCyclicPrimeTower G Q) (S : Finset Q)
    (q₁ q₂ : Q) :
    Commute (cmDerivEnd (T := T) tower S q₁) (cmDerivEnd (T := T) tower S q₂) := by
  refine AddMonoidHom.ext fun x ↦ ?_
  change cmKolyvaginDerivOp (tower.subgroup S) (tower.gen q₁) (tower.deg q₁)
      (cmKolyvaginDerivOp (tower.subgroup S) (tower.gen q₂) (tower.deg q₂) x) =
    cmKolyvaginDerivOp (tower.subgroup S) (tower.gen q₂) (tower.deg q₂)
      (cmKolyvaginDerivOp (tower.subgroup S) (tower.gen q₁) (tower.deg q₁) x)
  simp only [cmKolyvaginDerivOp_apply, h1_smul_sum, Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h1_smul_nsmul, h1_smul_nsmul, tower.toCmAbelianExtensionTower.smul_comm_of_abelian S,
    smul_comm i j]
private lemma cmDerivEnd_pairwise {Q : Type*} (tower : CmCyclicPrimeTower G Q) (S D : Finset Q) :
    (D : Set Q).Pairwise (Function.onFun Commute (cmDerivEnd (T := T) tower S)) :=
  fun q₁ _ q₂ _ _ ↦ cmDerivEnd_commute tower S q₁ q₂
private def cmProdDerivEnd {Q : Type*} (tower : CmCyclicPrimeTower G Q) (S D : Finset Q) :
    AddMonoid.End (H1 (tower.subgroup S) T) :=
  D.noncommProd (cmDerivEnd (T := T) tower S) (cmDerivEnd_pairwise tower S D)

/-- Multi-prime Kolyvagin derivative operator `D_D = ∏_{q ∈ D} D_{σ_q, d_q}` on `H¹(U(S), T)`. -/
def cmKolyvaginProdDerivOp {Q : Type*} (tower : CmCyclicPrimeTower G Q) (S D : Finset Q) :
    H1 (tower.subgroup S) T →+ H1 (tower.subgroup S) T := cmProdDerivEnd (T := T) tower S D
lemma cmKolyvaginProdDerivOp_empty {Q : Type*} (tower : CmCyclicPrimeTower G Q) (S : Finset Q)
    (x : H1 (tower.subgroup S) T) : cmKolyvaginProdDerivOp tower S ∅ x = x := by
  have h : cmProdDerivEnd (T := T) tower S ∅ = 1 := Finset.noncommProd_empty _ _
  change (cmProdDerivEnd (T := T) tower S ∅) x = x; rw [h]; rfl
lemma cmKolyvaginProdDerivOp_insert {Q : Type*} [DecidableEq Q] (tower : CmCyclicPrimeTower G Q)
    (S D : Finset Q) {q : Q} (hq : q ∉ D) (x : H1 (tower.subgroup S) T) :
    cmKolyvaginProdDerivOp tower S (insert q D) x =
      cmKolyvaginDerivOp (tower.subgroup S) (tower.gen q) (tower.deg q)
        (cmKolyvaginProdDerivOp tower S D x) := by
  have h : cmProdDerivEnd (T := T) tower S (insert q D) =
      cmDerivEnd (T := T) tower S q * cmProdDerivEnd (T := T) tower S D :=
    Finset.noncommProd_insert_of_notMem D q _ _ hq
  change (cmProdDerivEnd (T := T) tower S (insert q D)) x = _; rw [h]; rfl
private lemma cmKolyvaginProdDerivOp_smul_comm {Q : Type*}
    (tower : CmCyclicPrimeTower G Q) (S D : Finset Q) (g : G) (x : H1 (tower.subgroup S) T) :
    g • cmKolyvaginProdDerivOp tower S D x = cmKolyvaginProdDerivOp tower S D (g • x) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [cmKolyvaginProdDerivOp_empty]
  | insert q D hq ih =>
    rw [cmKolyvaginProdDerivOp_insert _ _ _ hq, cmKolyvaginProdDerivOp_insert _ _ _ hq, ← ih]
    simp only [cmKolyvaginDerivOp_apply, h1_smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h1_smul_nsmul, tower.toCmAbelianExtensionTower.smul_comm_of_abelian S]
private lemma cmTowerRes_cmKolyvaginProdDerivOp {Q : Type*}
    (tower : CmCyclicPrimeTower G Q) {S₁ S₂ : Finset Q} (h : S₁ ⊆ S₂) (D : Finset Q)
    (x : H1 (tower.subgroup S₁) T) :
    tower.toCmAbelianExtensionTower.cmTowerRes h (cmKolyvaginProdDerivOp tower S₁ D x) =
      cmKolyvaginProdDerivOp tower S₂ D (tower.toCmAbelianExtensionTower.cmTowerRes h x) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [cmKolyvaginProdDerivOp_empty]
  | insert q D hq ih =>
    rw [cmKolyvaginProdDerivOp_insert _ _ _ hq, cmKolyvaginProdDerivOp_insert _ _ _ hq, ← ih]
    simp only [cmKolyvaginDerivOp_apply, map_sum, map_nsmul,
      tower.toCmAbelianExtensionTower.cmTowerRes_smul_conj]
private lemma cmEvalPolyConj_cmKolyvaginProdDerivOp {O Q : Type*} [CommRing O]
    [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]
    (tower : CmCyclicPrimeTower G Q) (S D : Finset Q) (P : O[X]) (g : G)
    (x : H1 (tower.subgroup S) T) :
    cmKolyvaginProdDerivOp tower S D (cmEvalPolyConj (tower.subgroup S) P g x) =
      cmEvalPolyConj (tower.subgroup S) P g (cmKolyvaginProdDerivOp tower S D x) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [cmKolyvaginProdDerivOp_empty]
  | insert q D hq ih =>
    rw [cmKolyvaginProdDerivOp_insert _ _ _ hq, cmKolyvaginProdDerivOp_insert _ _ _ hq, ih]
    simp only [cmKolyvaginDerivOp_apply, cmEvalPolyConj_apply, Polynomial.sum, map_sum,
      Finset.smul_sum, map_nsmul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_cmCoeffSmul, tower.toCmAbelianExtensionTower.smul_comm_of_abelian S]

private lemma cmTowerRes_comp_cmTowerCor_cyclic {Q : Type*} [DecidableEq Q]
    (tower : CmCyclicPrimeTower G Q) (S : Finset Q) {q : Q} (hq : q ∉ S)
    (x : H1 (tower.subgroup (insert q S)) T) :
    tower.toCmAbelianExtensionTower.cmTowerRes (Finset.subset_insert q S)
        (tower.toCmAbelianExtensionTower.cmTowerCor (Finset.subset_insert q S) x) =
      cmCyclicNormOp (tower.subgroup (insert q S)) (tower.gen q) (tower.deg q) x := by
  obtain ⟨e, he⟩ := tower.transversal_equiv S q hq
  let _ : Fintype
      (tower.subgroup S ⧸ tower.toCmAbelianExtensionTower.relSubgroup (Finset.subset_insert q S)) :=
    Fintype.ofEquiv (Fin (tower.deg q)) e.symm
  let t : (tower.subgroup S ⧸
      tower.toCmAbelianExtensionTower.relSubgroup (Finset.subset_insert q S)) →
        tower.subgroup S :=
    fun u ↦ ⟨tower.gen q ^ ((e u : Fin (tower.deg q)) : ℕ),
      Subgroup.pow_mem _ (tower.gen_mem_of_notMem hq) _⟩
  have ht : ∀ u, (QuotientGroup.mk (t u) : tower.subgroup S ⧸
      tower.toCmAbelianExtensionTower.relSubgroup (Finset.subset_insert q S)) = u := fun u ↦ by
    simpa only [t, Equiv.symm_apply_apply] using he (e u)
  rw [tower.toCmAbelianExtensionTower.cmTowerRes_comp_cmTowerCor_eq_sum
    (Finset.subset_insert q S) t ht x, cmCyclicNormOp_apply,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ (tower.gen q ^ i) • x) (tower.deg q)]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

omit [IsTopologicalGroup G] in
private lemma nsmul_H1_eq_zero_of_forall {N : Subgroup G} {M : ℕ}
    (hT : ∀ t : T, M • t = 0) (y : H1 N T) : M • y = 0 := by
  induction y using QuotientAddGroup.induction_on with
  | _ c =>
    rw [← QuotientAddGroup.mk_nsmul, H1pi_eq_zero_iff, mem_B1_iff]
    exact ⟨0, fun u ↦ by
      change (u : G) • (0 : T) - 0 = M • (c : N → T) u; rw [smul_zero, sub_self, hT]⟩

omit [IsTopologicalGroup G] in
private lemma cmCoeffSmul_natCast_eq_nsmul {O : Type*} [CommRing O] [Module O T]
    [SMulCommClass G O T] [ContinuousConstSMul O T] (N : Subgroup G) (M : ℕ) (y : H1 N T) :
    cmCoeffSmul (M : O) y = M • y := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.cast_succ, cmCoeffSmul_add, cmCoeffSmul_one, ih, succ_nsmul]

/-- **Galois Invariance of Kolyvagin Derivative Classes** (Rubin 2000, Lemma 4.4.2):
for a `CmEulerClasses` modulo `M` (`∀ t : T, M • t = 0`) over a `CmCyclicPrimeTower` where
`M ∣ deg q` and `(M : O) ∣ (eulerPoly q).eval 1` for all `q`, the multi-prime Kolyvagin derivative
`D_S(c_S) ∈ H¹(U(S), T)` lies in `H1ConjInvariants G T (tower.subgroup S)`. -/
theorem cmKolyvaginDeriv_mem_H1ConjInvariants {O Q : Type*} [CommRing O] [DecidableEq Q]
    [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]
    (tower : CmCyclicPrimeTower G Q) {frob : Q → G} {eulerPoly : Q → O[X]}
    (c : CmEulerClasses O T tower.toCmAbelianExtensionTower frob eulerPoly)
    {M : ℕ} (hT : ∀ t : T, M • t = 0)
    (hdeg : ∀ q : Q, M ∣ tower.deg q)
    (heval : ∀ q : Q, (M : O) ∣ (eulerPoly q).eval 1) (S : Finset Q) :
    cmKolyvaginProdDerivOp tower S S (c.classAt S) ∈ H1ConjInvariants G T (tower.subgroup S) := by
  suffices hstrong : ∀ (n : ℕ) (S : Finset Q), S.card = n →
      cmKolyvaginProdDerivOp tower S S (c.classAt S) ∈ H1ConjInvariants G T (tower.subgroup S) from
    hstrong S.card S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard
    rw [mem_H1ConjInvariants_iff]
    intro g; rw [explicitConj1_apply_eq_smul]
    have hfix_gen : ∀ q ∈ S,
        tower.gen q • cmKolyvaginProdDerivOp tower S S (c.classAt S) =
          cmKolyvaginProdDerivOp tower S S (c.classAt S) := by
      intro q hq
      let S' : Finset Q := S.erase q
      have hqS' : q ∉ S' := Finset.notMem_erase q S
      have hS_eq : insert q S' = S := Finset.insert_erase hq
      have hIH : cmKolyvaginProdDerivOp tower S' S' (c.classAt S') ∈
          H1ConjInvariants G T (tower.subgroup S') :=
        ih S'.card (hcard ▸ Finset.card_erase_lt_of_mem hq) S' rfl
      rw [← sub_eq_zero]
      have hswap : cmKolyvaginProdDerivOp tower S S (c.classAt S) =
          cmKolyvaginProdDerivOp tower S S'
            (cmKolyvaginDerivOp (tower.subgroup S) (tower.gen q) (tower.deg q)
              (c.classAt S)) := by
        have h1 := cmKolyvaginProdDerivOp_insert (T := T) tower S S' hqS' (c.classAt S)
        have hcomm : cmKolyvaginDerivOp (tower.subgroup S) (tower.gen q) (tower.deg q)
              (cmKolyvaginProdDerivOp tower S S' (c.classAt S)) =
            cmKolyvaginProdDerivOp tower S S'
              (cmKolyvaginDerivOp (tower.subgroup S) (tower.gen q) (tower.deg q)
                (c.classAt S)) := by
          clear h1 hIH
          induction S' using Finset.induction_on with
          | empty => simp [cmKolyvaginProdDerivOp_empty]
          | insert r D hr ihD =>
            rw [cmKolyvaginProdDerivOp_insert _ _ _ hr, cmKolyvaginProdDerivOp_insert _ _ _ hr]
            have hc : cmKolyvaginDerivOp (tower.subgroup S) (tower.gen q) (tower.deg q)
                (cmKolyvaginDerivOp (tower.subgroup S) (tower.gen r) (tower.deg r)
                  (cmKolyvaginProdDerivOp tower S D (c.classAt S))) =
                cmKolyvaginDerivOp (tower.subgroup S) (tower.gen r) (tower.deg r)
                  (cmKolyvaginDerivOp (tower.subgroup S) (tower.gen q) (tower.deg q)
                    (cmKolyvaginProdDerivOp tower S D (c.classAt S))) :=
              DFunLike.congr_fun (cmDerivEnd_commute (T := T) tower S q r) _
            exact hc.trans (congrArg _ ihD)
        simpa only [hS_eq] using h1.trans hcomm
      rw [hswap, cmKolyvaginProdDerivOp_smul_comm, ← map_sub,
        cmKolyvaginDeriv_telescoping_of_pow_mem _ (tower.gen_pow_mem S q)]
      obtain ⟨k, hk⟩ := hdeg q
      have hdeg0 : tower.deg q • c.classAt S = 0 := by
        rw [hk, mul_comm, mul_nsmul, nsmul_H1_eq_zero_of_forall hT]
      rw [hdeg0, zero_sub, map_neg, neg_eq_zero]
      have hnorm : ∀ (T' : Finset Q), q ∉ T' → insert q T' = S →
          cmKolyvaginProdDerivOp tower T' T' (c.classAt T') ∈
            H1ConjInvariants G T (tower.subgroup T') →
          cmKolyvaginProdDerivOp tower S T'
            (cmCyclicNormOp (tower.subgroup S) (tower.gen q) (tower.deg q) (c.classAt S)) = 0 := by
        rintro T' hqT rfl hIH'
        rw [← cmTowerRes_comp_cmTowerCor_cyclic tower T' hqT, c.norm_rel T' q hqT,
          ← cmTowerRes_cmKolyvaginProdDerivOp tower (Finset.subset_insert q T') T',
          cmEulerFactorOp_apply, cmEvalPolyConj_cmKolyvaginProdDerivOp]
        have hinv : (frob q)⁻¹ • cmKolyvaginProdDerivOp tower T' T' (c.classAt T') =
            cmKolyvaginProdDerivOp tower T' T' (c.classAt T') := by
          simpa only [explicitConj1_apply_eq_smul] using
            (mem_H1ConjInvariants_iff _ _ _).mp hIH' (frob q)⁻¹
        rw [cmEvalPolyConj_of_invariant _ _ _ hinv]
        obtain ⟨a, ha⟩ := heval q
        rw [ha, mul_comm (M : O) a, cmCoeffSmul_mul, cmCoeffSmul_natCast_eq_nsmul,
          nsmul_H1_eq_zero_of_forall hT, map_zero, map_zero]
      exact hnorm S' hqS' hS_eq hIH
    refine Subgroup.closure_induction (p := fun γ _ ↦
        γ • cmKolyvaginProdDerivOp tower S S (c.classAt S) =
          cmKolyvaginProdDerivOp tower S S (c.classAt S))
      (fun γ hγ ↦ ?_) (one_smul G _) (fun a b _ _ ha hb ↦ by rw [mul_smul, hb, ha])
      (fun a _ ha ↦ by rw [inv_smul_eq_iff]; exact ha.symm) (tower.generated_by_gens S g)
    rcases hγ with ⟨q, hq, rfl⟩ | hu
    · exact hfix_gen q hq
    · exact smul_eq_self_of_mem (tower.subgroup S) ⟨γ, hu⟩ _

/-- **Transgression Descent Equivalence** via the five-term inflation-restriction-transgression
sequence: when `G` is compact totally disconnected, `T` is discrete, `N ◁ G` is closed normal, and
`H⁰(N, T) = FixedPoints.addSubgroup N T` is subsingleton, restriction induces an isomorphism
`H¹(G, T) ≃+ H¹(N, T)^G`. -/
def cmDescentEquiv [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology T]
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G))
    [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N T)]
    (hfix : Subsingleton (FixedPoints.addSubgroup N T)) :
    H1 G T ≃+ H1ConjInvariants G T N := by
  have hsub1 : Subsingleton (H1 (G ⧸ N) (FixedPoints.addSubgroup N T)) := ⟨fun x y ↦ by
    induction x using QuotientAddGroup.induction_on with | _ _ =>
    induction y using QuotientAddGroup.induction_on with | _ _ =>
    exact congrArg (fun z : TauCeti.ContCohomology.Z1 (G ⧸ N) (FixedPoints.addSubgroup N T) ↦
      (z : H1 (G ⧸ N) (FixedPoints.addSubgroup N T)))
      (Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _))⟩
  have hsub2 : Subsingleton (TauCeti.ContCohomology.H2 (G ⧸ N) (FixedPoints.addSubgroup N T)) :=
    ⟨fun x y ↦ by
      induction x using QuotientAddGroup.induction_on with | _ _ =>
      induction y using QuotientAddGroup.induction_on with | _ _ =>
      exact congrArg (fun z : TauCeti.ContCohomology.Z2 (G ⧸ N) (FixedPoints.addSubgroup N T) ↦
        (z : TauCeti.ContCohomology.H2 (G ⧸ N) (FixedPoints.addSubgroup N T)))
        (Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _))⟩
  exact AddEquiv.ofBijective (explicitResConj1 G T N)
    ⟨by rw [← AddMonoidHom.ker_eq_bot_iff, ← explicitInfResConj_exact G T N]
        exact eq_bot_iff.mpr fun x ⟨y, hy⟩ ↦ by rw [← hy, Subsingleton.elim y 0, map_zero]; rfl,
     by rw [← AddMonoidHom.range_eq_top, fiveTerm_exact_H1N G T N hN]
        exact eq_top_iff.mpr fun _ _ ↦ Subsingleton.elim _ _⟩

/-- **Descended Kolyvagin Class** `κ_S ∈ H¹(G, T)`: the unique global cohomology class over the CM
base field `E` whose restriction to `U(S)` equals `D_S(c_S)`. -/
def cmKolyvaginClass [CompactSpace G] [TotallyDisconnectedSpace G] [DiscreteTopology T]
    {O Q : Type*} [CommRing O] [DecidableEq Q]
    [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]
    (tower : CmCyclicPrimeTower G Q) {frob : Q → G} {eulerPoly : Q → O[X]}
    (c : CmEulerClasses O T tower.toCmAbelianExtensionTower frob eulerPoly)
    {M : ℕ} (hT : ∀ t : T, M • t = 0)
    (hdeg : ∀ q : Q, M ∣ tower.deg q)
    (heval : ∀ q : Q, (M : O) ∣ (eulerPoly q).eval 1) (S : Finset Q)
    [ContinuousSMul (G ⧸ tower.subgroup S) (FixedPoints.addSubgroup (tower.subgroup S) T)]
    (hfix : Subsingleton (FixedPoints.addSubgroup (tower.subgroup S) T)) :
    H1 G T :=
  (cmDescentEquiv (tower.subgroup S)
    (Subgroup.isClosed_of_isOpen (tower.subgroup S) (tower.isOpen S)) hfix).symm
    ⟨cmKolyvaginProdDerivOp tower S S (c.classAt S),
      cmKolyvaginDeriv_mem_H1ConjInvariants tower c hT hdeg heval S⟩

/-- Restricting `cmKolyvaginClass` to `U(S)` recovers the Kolyvagin derivative `D_S(c_S)`. -/
theorem explicitRes1_cmKolyvaginClass [CompactSpace G] [TotallyDisconnectedSpace G]
    [DiscreteTopology T] {O Q : Type*} [CommRing O] [DecidableEq Q]
    [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]
    (tower : CmCyclicPrimeTower G Q) {frob : Q → G} {eulerPoly : Q → O[X]}
    (c : CmEulerClasses O T tower.toCmAbelianExtensionTower frob eulerPoly)
    {M : ℕ} (hT : ∀ t : T, M • t = 0)
    (hdeg : ∀ q : Q, M ∣ tower.deg q)
    (heval : ∀ q : Q, (M : O) ∣ (eulerPoly q).eval 1) (S : Finset Q)
    [ContinuousSMul (G ⧸ tower.subgroup S) (FixedPoints.addSubgroup (tower.subgroup S) T)]
    (hfix : Subsingleton (FixedPoints.addSubgroup (tower.subgroup S) T)) :
    explicitRes1 G T (tower.subgroup S)
        (cmKolyvaginClass tower c hT hdeg heval S hfix) =
      cmKolyvaginProdDerivOp tower S S (c.classAt S) := by
  have h1 : explicitResConj1 G T (tower.subgroup S)
      (cmKolyvaginClass tower c hT hdeg heval S hfix) =
      ⟨cmKolyvaginProdDerivOp tower S S (c.classAt S),
        cmKolyvaginDeriv_mem_H1ConjInvariants tower c hT hdeg heval S⟩ :=
    (cmDescentEquiv (tower.subgroup S)
      (Subgroup.isClosed_of_isOpen (tower.subgroup S) (tower.isOpen S)) hfix).apply_symm_apply _
  simpa only [coe_explicitResConj1] using congrArg Subtype.val h1

/-- At `S = ∅`, restricting `cmKolyvaginClass` to `U(∅) = ⊤` recovers the base Euler class `c_∅`. -/
theorem explicitRes1_cmKolyvaginClass_empty [CompactSpace G]
    [TotallyDisconnectedSpace G] [DiscreteTopology T] {O Q : Type*} [CommRing O] [DecidableEq Q]
    [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]
    (tower : CmCyclicPrimeTower G Q) {frob : Q → G} {eulerPoly : Q → O[X]}
    (c : CmEulerClasses O T tower.toCmAbelianExtensionTower frob eulerPoly)
    {M : ℕ} (hT : ∀ t : T, M • t = 0)
    (hdeg : ∀ q : Q, M ∣ tower.deg q)
    (heval : ∀ q : Q, (M : O) ∣ (eulerPoly q).eval 1)
    [ContinuousSMul (G ⧸ tower.subgroup ∅) (FixedPoints.addSubgroup (tower.subgroup ∅) T)]
    (hfix : Subsingleton (FixedPoints.addSubgroup (tower.subgroup ∅) T)) :
    explicitRes1 G T (tower.subgroup ∅)
        (cmKolyvaginClass tower c hT hdeg heval ∅ hfix) = c.classAt ∅ := by
  rw [explicitRes1_cmKolyvaginClass, cmKolyvaginProdDerivOp_empty]

end KolyvaginDerivativeDescent

/-! ### Section 2: Core-Rank-One Selmer Structures and Mazur--Rubin Transversality -/

section CoreRankTransversality

section TransverseModification

variable {R V : Type*} {Hloc : V → Type*} [CommRing R]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]

/-- **Transverse Selmer Modification `F(S)`**: replaces the local condition of `F` at every place
`v ∈ S` by the complementary transverse submodule `(tr v).transverseSub`. -/
def transverseSelmerModify (F : LinearSelmerStructure R Hloc) (S : Set V)
    (tr : ∀ v : V, LocalFiniteSingularSplit R (Hloc v)) : LinearSelmerStructure R Hloc :=
  F.replace S ⟨fun v ↦ (tr v).transverseSub⟩

@[simp]
lemma transverseSelmerModify_empty (F : LinearSelmerStructure R Hloc)
    (tr : ∀ v : V, LocalFiniteSingularSplit R (Hloc v)) :
    transverseSelmerModify F ∅ tr = F := F.replace_empty _
lemma transverseSelmerModify_localCond_of_mem (F : LinearSelmerStructure R Hloc) {S : Set V}
    (tr : ∀ v : V, LocalFiniteSingularSplit R (Hloc v)) {v : V} (hv : v ∈ S) :
    (transverseSelmerModify F S tr).localCond v = (tr v).transverseSub :=
  F.replace_localCond_of_mem hv
lemma transverseSelmerModify_localCond_of_notMem (F : LinearSelmerStructure R Hloc) {S : Set V}
    (tr : ∀ v : V, LocalFiniteSingularSplit R (Hloc v)) {v : V} (hv : v ∉ S) :
    (transverseSelmerModify F S tr).localCond v = F.localCond v :=
  F.replace_localCond_of_notMem hv
lemma transverseSelmerModify_le_relax (F : LinearSelmerStructure R Hloc) (S : Set V)
    (tr : ∀ v : V, LocalFiniteSingularSplit R (Hloc v)) :
    transverseSelmerModify F S tr ≤ F.relax S := fun v ↦ by
  by_cases hv : v ∈ S
  · rw [F.relax_localCond_of_mem hv]; exact le_top
  · rw [transverseSelmerModify_localCond_of_notMem F tr hv, F.relax_localCond_of_notMem hv]
lemma relax_transverseSelmerModify (F : LinearSelmerStructure R Hloc) (S : Set V)
    (tr : ∀ v : V, LocalFiniteSingularSplit R (Hloc v)) :
    (transverseSelmerModify F S tr).relax S = F.relax S := by
  ext v y; by_cases hv : v ∈ S <;> simp [hv, transverseSelmerModify_localCond_of_notMem]
lemma strictify_transverseSelmerModify (F : LinearSelmerStructure R Hloc) (S : Set V)
    (tr : ∀ v : V, LocalFiniteSingularSplit R (Hloc v)) :
    (transverseSelmerModify F S tr).strictify S = F.strictify S := by
  ext v y; by_cases hv : v ∈ S <;> simp +contextual [hv, transverseSelmerModify_localCond_of_notMem]

/-- **Transverse Selmer Intersection Identity**: `Sel(F) ⊓ Sel(F(S)) = Sel(F_S)` whenever
`(tr v).finiteSub = F.localCond v` for all `v ∈ S`. -/
theorem selmerModule_inf_transverseSelmerModify {Hglob : Type*} [AddCommGroup Hglob]
    [Module R Hglob] (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (F : LinearSelmerStructure R Hloc)
    (S : Set V) (tr : ∀ v : V, LocalFiniteSingularSplit R (Hloc v))
    (hfin : ∀ v ∈ S, (tr v).finiteSub = F.localCond v) :
    _root_.NumberTheory.selmerModule loc F ⊓
        _root_.NumberTheory.selmerModule loc (transverseSelmerModify F S tr) =
      _root_.NumberTheory.selmerModule loc (F.strictify S) :=
  selmerModule_inf_replace_eq_strictify loc fun v hv ↦ by
    rw [← hfin v hv]; exact (tr v).isCompl.disjoint

/-- **Transverse Selmer Containment in Relaxation**: `Sel(F(S)) ≤ Sel(F^S)`. -/
theorem selmerModule_transverseSelmerModify_le_relax {Hglob : Type*} [AddCommGroup Hglob]
    [Module R Hglob] (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (F : LinearSelmerStructure R Hloc)
    (S : Set V) (tr : ∀ v : V, LocalFiniteSingularSplit R (Hloc v)) :
    _root_.NumberTheory.selmerModule loc (transverseSelmerModify F S tr) ≤
      _root_.NumberTheory.selmerModule loc (F.relax S) :=
  selmerModule_mono loc (transverseSelmerModify_le_relax F S tr)

/-- **Self-Duality of Transverse Modification**: if `H¹_tr(v)^⊥ = H¹_tr^*(v)` under `B v` for all
`v ∈ S`, then `(F(S))^* = F^*(S)`. -/
theorem dualSelmerStructure_transverseSelmerModify {D : Type*} {HlocDual : V → Type*}
    [AddCommGroup D] [Module R D] [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D) (F : LinearSelmerStructure R Hloc) (S : Set V)
    (tr : ∀ v : V, LocalFiniteSingularSplit R (Hloc v))
    (trDual : ∀ v : V, LocalFiniteSingularSplit R (HlocDual v))
    (horth : ∀ v ∈ S, ((tr v).transverseSub).orthogonalBilin (B v) = (trDual v).transverseSub) :
    dualSelmerStructure B (transverseSelmerModify F S tr) =
      transverseSelmerModify (dualSelmerStructure B F) S trDual := by
  ext v y; by_cases hv : v ∈ S
  · rw [dualSelmerStructure_localCond, transverseSelmerModify_localCond_of_mem F tr hv,
      transverseSelmerModify_localCond_of_mem (dualSelmerStructure B F) trDual hv, horth v hv]
  · rw [dualSelmerStructure_localCond, transverseSelmerModify_localCond_of_notMem F tr hv,
      transverseSelmerModify_localCond_of_notMem (dualSelmerStructure B F) trDual hv,
      dualSelmerStructure_localCond]

end TransverseModification

section FieldCoreRank

variable (k : Type*) [Field k]
variable {V Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
  [AddCommGroup Hglob] [Module k Hglob] [AddCommGroup HglobDual] [Module k HglobDual]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module k (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module k (HlocDual v)]

/-- **Selmer Core Rank `χ(F)`** (Mazur--Rubin 2004, Def. 4.1.11):
`dim_k Sel(F) - dim_k Sel(F^*)`. -/
def selmerCoreRank (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k)
    (loc : ∀ v : V, Hglob →ₗ[k] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (F : LinearSelmerStructure k Hloc) : ℤ :=
  (Module.finrank k (_root_.NumberTheory.selmerModule loc F) : ℤ) -
    (Module.finrank k (_root_.NumberTheory.selmerModule locDual (dualSelmerStructure B F)) : ℤ)

/-- Predicate asserting that `F` has **core rank one** (`χ(F) = 1`). -/
def IsCoreRankOne (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k)
    (loc : ∀ v : V, Hglob →ₗ[k] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (F : LinearSelmerStructure k Hloc) : Prop :=
  selmerCoreRank k B loc locDual F = 1

variable {k}

/-- **Single-Place Strictification Rank-Nullity Identity**:
`dim_k Sel(F) = dim_k Sel(F_q) + dim_k im(loc_q : Sel(F) → F_q)`. -/
theorem finrank_selmer_eq_strictify_add_range [Module.Finite k Hglob]
    (loc : ∀ v : V, Hglob →ₗ[k] Hloc v) (F : LinearSelmerStructure k Hloc) (q : V) :
    let ev : _root_.NumberTheory.selmerModule loc F →ₗ[k] F.localCond q :=
      ((loc q).comp (_root_.NumberTheory.selmerModule loc F).subtype).codRestrict
        (F.localCond q) (fun x ↦ mem_selmerModule_iff.mp x.2 q)
    Module.finrank k (_root_.NumberTheory.selmerModule loc F) =
      Module.finrank k (_root_.NumberTheory.selmerModule loc (F.strictify {q})) +
        Module.finrank k (LinearMap.range ev) := by
  intro ev
  have hker : LinearMap.ker ev ≃ₗ[k] _root_.NumberTheory.selmerModule loc (F.strictify {q}) :=
    { toFun := fun x ↦ ⟨x.1.1, mem_selmerModule_strictify_iff.mpr ⟨x.1.2, fun v hv ↦ by
        rcases Set.mem_singleton_iff.mp hv with rfl
        exact congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, (mem_selmerModule_strictify_iff.mp y.2).1⟩,
        LinearMap.mem_ker.mpr (Subtype.ext ((mem_selmerModule_strictify_iff.mp y.2).2 q rfl))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  rw [hker.finrank_eq, add_comm] at hrn; exact hrn.symm

/-- **Single-Place Relaxation Rank-Nullity Identity**:
`dim_k Sel(F^q) = dim_k Sel(F) + dim_k im(loc_q^s : Sel(F^q) → Hloc q / F_q)`. -/
theorem finrank_selmer_relax_eq_add_range [Module.Finite k Hglob]
    (loc : ∀ v : V, Hglob →ₗ[k] Hloc v) (F : LinearSelmerStructure k Hloc) (q : V) :
    let obs : _root_.NumberTheory.selmerModule loc (F.relax {q}) →ₗ[k] (Hloc q ⧸ F.localCond q) :=
      (F.localCond q).mkQ.comp
        ((loc q).comp (_root_.NumberTheory.selmerModule loc (F.relax {q})).subtype)
    Module.finrank k (_root_.NumberTheory.selmerModule loc (F.relax {q})) =
      Module.finrank k (_root_.NumberTheory.selmerModule loc F) +
        Module.finrank k (LinearMap.range obs) := by
  intro obs
  have hker : LinearMap.ker obs ≃ₗ[k] _root_.NumberTheory.selmerModule loc F :=
    { toFun := fun x ↦ ⟨x.1.1, mem_selmerModule_iff.mpr fun v ↦ by
        by_cases hv : v = q
        · subst hv; exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp x.2)
        · exact (LinearSelmerStructure.mem_relax_localCond_iff.mp
            (mem_selmerModule_iff.mp x.1.2 v)) hv⟩
      invFun := fun y ↦ ⟨⟨y.1, selmerModule_mono loc (F.le_relax {q}) y.2⟩,
        LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr
          (mem_selmerModule_iff.mp y.2 q))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker obs
  rw [hker.finrank_eq, add_comm] at hrn; exact hrn.symm

/-- **Mazur--Rubin Core-Rank Invariance under Transverse Modification** (Mazur--Rubin 2004,
Thm. 4.1.13): if `F` and `F(q)` satisfy the rank-1 Greenberg--Wiles comparison at `q` and
`F(q)^* = F^*(q)`, then `χ(F(q)) = χ(F)`. -/
theorem selmerCoreRank_transverseModify_singleton
    (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k)
    (loc : ∀ v : V, Hglob →ₗ[k] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (F : LinearSelmerStructure k Hloc) (q : V)
    (tr : ∀ v : V, LocalFiniteSingularSplit k (Hloc v))
    (trDual : ∀ v : V, LocalFiniteSingularSplit k (HlocDual v))
    (hdual : ((tr q).transverseSub).orthogonalBilin (B q) = (trDual q).transverseSub)
    (hW_F : (Module.finrank k (_root_.NumberTheory.selmerModule loc (F.relax {q})) : ℤ) -
        (Module.finrank k (_root_.NumberTheory.selmerModule locDual
          ((dualSelmerStructure B F).strictify {q})) : ℤ) =
        selmerCoreRank k B loc locDual F + 1)
    (hW_Fq : (Module.finrank k (_root_.NumberTheory.selmerModule loc
          ((transverseSelmerModify F {q} tr).relax {q})) : ℤ) -
        (Module.finrank k (_root_.NumberTheory.selmerModule locDual
          ((dualSelmerStructure B (transverseSelmerModify F {q} tr)).strictify {q})) : ℤ) =
        selmerCoreRank k B loc locDual (transverseSelmerModify F {q} tr) + 1) :
    selmerCoreRank k B loc locDual (transverseSelmerModify F {q} tr) =
      selmerCoreRank k B loc locDual F := by
  have hdu : dualSelmerStructure B (transverseSelmerModify F {q} tr) =
      transverseSelmerModify (dualSelmerStructure B F) {q} trDual :=
    dualSelmerStructure_transverseSelmerModify B F {q} tr trDual fun v hv ↦ by
      rcases Set.mem_singleton_iff.mp hv with rfl; exact hdual
  rw [relax_transverseSelmerModify, hdu, strictify_transverseSelmerModify] at hW_Fq
  linarith

/-- **Mazur--Rubin Strict Rank Drop Lemma** (Mazur--Rubin 2004, Lemma 4.1.7):
under global reciprocity at a rank-1 Kolyvagin prime `q` (`dim_k F_q = dim_k F^*_q = 1`), if both
`loc_q(Sel(F)) ≠ 0` and `locDual_q(Sel(F^*)) ≠ 0`, then `Sel(F(q)) = Sel(F_q)` and
`Sel(F^*(q)) = Sel(F^*_q)`, both dimensions drop strictly by `1`, and `χ(F(q)) = χ(F)`. -/
theorem coreRankOne_strict_rank_drop_of_nonvanishing_loc
    [Module.Finite k Hglob] [Module.Finite k HglobDual]
    (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k)
    (loc : ∀ v : V, Hglob →ₗ[k] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    (F : LinearSelmerStructure k Hloc) (q : V)
    (tr : ∀ v : V, LocalFiniteSingularSplit k (Hloc v))
    (trDual : ∀ v : V, LocalFiniteSingularSplit k (HlocDual v))
    (hfin : (tr q).finiteSub = F.localCond q)
    (hfinDual : (trDual q).finiteSub = (dualSelmerStructure B F).localCond q)
    (horthTr : ((tr q).transverseSub).orthogonalBilin (B q) = (trDual q).transverseSub)
    (hleft : F.localCond q = ((dualSelmerStructure B F).localCond q).orthogonalBilin (B q).flip)
    (hdimF : Module.finrank k (F.localCond q) = 1)
    (hdimFstar : Module.finrank k ((dualSelmerStructure B F).localCond q) = 1)
    (hloc_ne : ∃ x ∈ _root_.NumberTheory.selmerModule loc F, loc q x ≠ 0)
    (hlocDual_ne : ∃ y ∈ _root_.NumberTheory.selmerModule locDual (dualSelmerStructure B F),
      locDual q y ≠ 0) :
    _root_.NumberTheory.selmerModule loc (transverseSelmerModify F {q} tr) =
        _root_.NumberTheory.selmerModule loc (F.strictify {q}) ∧
      _root_.NumberTheory.selmerModule locDual
          (dualSelmerStructure B (transverseSelmerModify F {q} tr)) =
        _root_.NumberTheory.selmerModule locDual ((dualSelmerStructure B F).strictify {q}) ∧
      Module.finrank k (_root_.NumberTheory.selmerModule loc
          (transverseSelmerModify F {q} tr)) + 1 =
        Module.finrank k (_root_.NumberTheory.selmerModule loc F) ∧
      Module.finrank k (_root_.NumberTheory.selmerModule locDual
          (dualSelmerStructure B (transverseSelmerModify F {q} tr))) + 1 =
        Module.finrank k (_root_.NumberTheory.selmerModule locDual (dualSelmerStructure B F)) ∧
      selmerCoreRank k B loc locDual (transverseSelmerModify F {q} tr) =
        selmerCoreRank k B loc locDual F := by
  let ev : _root_.NumberTheory.selmerModule loc F →ₗ[k] F.localCond q :=
    ((loc q).comp (_root_.NumberTheory.selmerModule loc F).subtype).codRestrict
      (F.localCond q) (fun x ↦ mem_selmerModule_iff.mp x.2 q)
  let evDual : _root_.NumberTheory.selmerModule locDual (dualSelmerStructure B F) →ₗ[k]
      (dualSelmerStructure B F).localCond q :=
    ((locDual q).comp (_root_.NumberTheory.selmerModule locDual
      (dualSelmerStructure B F)).subtype).codRestrict
      ((dualSelmerStructure B F).localCond q) (fun y ↦ mem_selmerModule_iff.mp y.2 q)
  have _ : FiniteDimensional k (F.localCond q) := Module.finite_of_finrank_pos (by omega)
  have _ : FiniteDimensional k ((dualSelmerStructure B F).localCond q) :=
    Module.finite_of_finrank_pos (by omega)
  have hev_top : LinearMap.range ev = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [hdimF]; obtain ⟨x, hx, hxne⟩ := hloc_ne
    have hpos : 0 < Module.finrank k (LinearMap.range ev) := Module.finrank_pos_iff.mpr
      ⟨⟨⟨ev ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩, 0, fun h0 ↦
        hxne (congrArg (fun z : LinearMap.range ev ↦ (z.1 : Hloc q)) h0)⟩⟩; omega
  have hevDual_top : LinearMap.range evDual = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [hdimFstar]; obtain ⟨y, hy, hyne⟩ := hlocDual_ne
    have hpos : 0 < Module.finrank k (LinearMap.range evDual) := Module.finrank_pos_iff.mpr
      ⟨⟨⟨evDual ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩⟩, 0, fun h0 ↦
        hyne (congrArg (fun z : LinearMap.range evDual ↦ (z.1 : HlocDual q)) h0)⟩⟩; omega
  have hrelax_eq : _root_.NumberTheory.selmerModule loc (F.relax {q}) =
      _root_.NumberTheory.selmerModule loc F := by
    refine le_antisymm (fun κ hκ ↦ mem_selmerModule_iff.mpr fun v ↦ ?_)
      (selmerModule_mono loc (F.le_relax {q}))
    by_cases hv : v = q
    · subst hv; rw [hleft]; intro y hy
      obtain ⟨⟨ψ, hψ⟩, hψy⟩ := (LinearMap.range_eq_top.mp hevDual_top) ⟨y, hy⟩
      have hy_eq : locDual v ψ = y := congrArg Subtype.val hψy
      rw [LinearMap.flip_apply, ← hy_eq]
      exact globalReciprocity_single_prime_annihilation hrec v hκ hψ
    · exact (LinearSelmerStructure.mem_relax_localCond_iff.mp (mem_selmerModule_iff.mp hκ v)) hv
  have htr_eq : _root_.NumberTheory.selmerModule loc (transverseSelmerModify F {q} tr) =
      _root_.NumberTheory.selmerModule loc (F.strictify {q}) := by
    rw [← inf_eq_right.mpr ((selmerModule_transverseSelmerModify_le_relax loc F {q} tr).trans
      hrelax_eq.le)]
    exact selmerModule_inf_transverseSelmerModify loc F {q} tr fun v hv ↦ by
      rcases Set.mem_singleton_iff.mp hv with rfl; exact hfin
  have hdual_eq := dualSelmerStructure_transverseSelmerModify B F {q} tr trDual fun v hv ↦ by
    rcases Set.mem_singleton_iff.mp hv with rfl; exact horthTr
  have hdual_relax_eq : _root_.NumberTheory.selmerModule locDual
      ((dualSelmerStructure B F).relax {q}) =
      _root_.NumberTheory.selmerModule locDual (dualSelmerStructure B F) := by
    refine le_antisymm (fun ψ hψ ↦ mem_selmerModule_iff.mpr fun v ↦ ?_)
      (selmerModule_mono locDual ((dualSelmerStructure B F).le_relax {q}))
    by_cases hv : v = q
    · subst hv; rw [dualSelmerStructure_localCond]; intro x hx
      obtain ⟨⟨κ, hκ⟩, hκx⟩ := (LinearMap.range_eq_top.mp hev_top) ⟨x, hx⟩
      have hx_eq : loc v κ = x := congrArg Subtype.val hκx
      rw [← hx_eq]
      exact localPairing_eq_zero_of_mem_dual_relax_singleton hrec v hκ hψ
    · exact (LinearSelmerStructure.mem_relax_localCond_iff.mp (mem_selmerModule_iff.mp hψ v)) hv
  have htrDual_eq : _root_.NumberTheory.selmerModule locDual
      (dualSelmerStructure B (transverseSelmerModify F {q} tr)) =
      _root_.NumberTheory.selmerModule locDual ((dualSelmerStructure B F).strictify {q}) := by
    rw [hdual_eq, ← inf_eq_right.mpr ((selmerModule_transverseSelmerModify_le_relax locDual
      (dualSelmerStructure B F) {q} trDual).trans hdual_relax_eq.le)]
    exact selmerModule_inf_transverseSelmerModify locDual (dualSelmerStructure B F) {q} trDual
      fun v hv ↦ by rcases Set.mem_singleton_iff.mp hv with rfl; exact hfinDual
  have hdrop1 : Module.finrank k (_root_.NumberTheory.selmerModule loc
      (transverseSelmerModify F {q} tr)) + 1 =
      Module.finrank k (_root_.NumberTheory.selmerModule loc F) := by
    have hr := finrank_selmer_eq_strictify_add_range loc F q
    have hrg : Module.finrank k (LinearMap.range ev) = 1 := by rw [hev_top, finrank_top, hdimF]
    rw [htr_eq]; linarith
  have hdrop2 : Module.finrank k (_root_.NumberTheory.selmerModule locDual
      (dualSelmerStructure B (transverseSelmerModify F {q} tr))) + 1 =
      Module.finrank k (_root_.NumberTheory.selmerModule locDual (dualSelmerStructure B F)) := by
    have hr := finrank_selmer_eq_strictify_add_range locDual (dualSelmerStructure B F) q
    have hrg : Module.finrank k (LinearMap.range evDual) = 1 := by
      rw [hevDual_top, finrank_top, hdimFstar]
    rw [htrDual_eq]; linarith
  exact ⟨htr_eq, htrDual_eq, hdrop1, hdrop2, by simp only [selmerCoreRank]; omega⟩

/-- **Core Vertex Dimension**: at a core vertex `Subsingleton Sel(F^*)` of a core-rank-one Selmer
structure, `dim_k Sel(F) = 1`. -/
theorem finrank_selmer_eq_one_at_core_vertex
    (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k)
    (loc : ∀ v : V, Hglob →ₗ[k] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (F : LinearSelmerStructure k Hloc) (hcore : IsCoreRankOne k B loc locDual F)
    (hdual0 : Subsingleton (_root_.NumberTheory.selmerModule locDual (dualSelmerStructure B F))) :
    Module.finrank k (_root_.NumberTheory.selmerModule loc F) = 1 := by
  have h0 : Module.finrank k (_root_.NumberTheory.selmerModule locDual (dualSelmerStructure B F)) =
      0 := Module.finrank_zero_of_subsingleton
  unfold IsCoreRankOne selmerCoreRank at hcore; omega

/-- For any core-rank-one Selmer structure `F`, `1 ≤ dim_k Sel(F)`. -/
theorem finrank_selmer_pos_of_isCoreRankOne
    (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k)
    (loc : ∀ v : V, Hglob →ₗ[k] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (F : LinearSelmerStructure k Hloc) (hcore : IsCoreRankOne k B loc locDual F) :
    1 ≤ Module.finrank k (_root_.NumberTheory.selmerModule loc F) := by
  unfold IsCoreRankOne selmerCoreRank at hcore; omega

end FieldCoreRank
end CoreRankTransversality

/-! ### Section 3: DVR Fitting-Ideal Identity & Transverse Kolyvagin System Dual Selmer Bounds -/

section FittingLengthBounds
section DvrFittingIdentity
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

private lemma length_self_dvr_eq_top : Module.length O O = ⊤ := by
  by_contra hne
  have hle : ∀ n : ℕ, (n : ℕ∞) ≤ Module.length O O := fun n ↦ by
    rw [← IsDiscreteValuationRing.length_quotient_pow_maximalIdeal O n]
    exact Module.length_le_of_surjective (maximalIdeal O ^ n).mkQ (Submodule.mkQ_surjective _)
  have hlt : (((Module.length O O).toNat + 1 : ℕ) : ℕ∞) ≤ ((Module.length O O).toNat : ℕ∞) := by
    rw [ENat.natCast_toNat hne]; exact hle _
  have hnat : (Module.length O O).toNat + 1 ≤ (Module.length O O).toNat := Nat.cast_le.mp hlt
  omega
private lemma isTorsion_of_length_ne_top {M : Type*} [AddCommGroup M] [Module O M]
    (hfin : Module.length O M ≠ ⊤) : Module.IsTorsion O M := by
  intro x; by_contra hnt; push Not at hnt
  let f : O →ₗ[O] M := LinearMap.toSpanSingleton O M x
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun r hr ↦ by
    by_contra hr0; exact hnt ⟨r, mem_nonZeroDivisors_of_ne_zero hr0⟩ hr
  have hle := Module.length_le_of_injective f hinj
  rw [length_self_dvr_eq_top, top_le_iff] at hle; exact hfin hle
private lemma fittingIdeal_and_length_directSum_fin :
    ∀ (d : ℕ) (Q : Fin d → Type*) [∀ i, AddCommGroup (Q i)] [∀ i, Module O (Q i)]
      [∀ i, Module.Finite O (Q i)],
      TauCeti.fittingIdeal O (⨁ i : Fin d, Q i) 0 =
          ∏ i : Fin d, TauCeti.fittingIdeal O (Q i) 0 ∧
        Module.length O (⨁ i : Fin d, Q i) = ∑ i : Fin d, Module.length O (Q i)
  | 0, Q, _, _, _ => by
    have _ : Subsingleton (⨁ i : Fin 0, Q i) := ⟨fun x y ↦ DirectSum.ext fun i ↦ Fin.elim0 i⟩
    refine ⟨?_, ?_⟩
    · rw [Finset.prod_eq_one (fun i _ ↦ Fin.elim0 i), Ideal.one_eq_top]
      exact TauCeti.fittingIdeal_eq_top_of_surjective (k := 0)
        (φ := (0 : (Fin 0 → O) →ₗ[O] ⨁ i : Fin 0, Q i))
        (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩) (by simp)
    · rw [Finset.sum_eq_zero (fun i _ ↦ Fin.elim0 i), Module.length_eq_zero_iff]; infer_instance
  | d + 1, Q, _, _, _ => by
    let splitFin : ((i : Fin (d + 1)) → Q i) ≃ₗ[O] Q 0 × ((j : Fin d) → Q j.succ) :=
      { toFun := fun f ↦ (f 0, fun j ↦ f j.succ), invFun := fun p ↦ Fin.cases p.1 p.2
        left_inv := fun f ↦ funext (Fin.cases rfl fun _ ↦ rfl), right_inv := fun ⟨_, _⟩ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let e : (⨁ i : Fin (d + 1), Q i) ≃ₗ[O] Q 0 × (⨁ j : Fin d, Q j.succ) :=
      (DirectSum.linearEquivFunOnFintype O _ Q).trans
        (splitFin.trans (LinearEquiv.prodCongr (LinearEquiv.refl O (Q 0))
          (DirectSum.linearEquivFunOnFintype O _ (fun j : Fin d ↦ Q j.succ)).symm))
    have hih := fittingIdeal_and_length_directSum_fin d (fun j : Fin d ↦ Q j.succ)
    exact ⟨by rw [TauCeti.fittingIdeal_congr e 0, TauCeti.fittingIdeal_prod_zero, hih.1,
        Fin.prod_univ_succ],
      by rw [e.length_eq, Module.length_prod, hih.2, Fin.sum_univ_succ]⟩

/-- **DVR Zeroth Fitting Ideal equals Maximal Ideal to the Length**:
for every finite-length module `M` over a discrete valuation ring `O`,
`TauCeti.fittingIdeal O M 0 = maximalIdeal O ^ (Module.length O M).toNat`. -/
theorem dvr_fittingIdeal_zero_eq_pow_length {M : Type*} [AddCommGroup M] [Module O M]
    [Module.Finite O M] (hfin : Module.length O M ≠ ⊤) :
    TauCeti.fittingIdeal O M 0 = maximalIdeal O ^ (Module.length O M).toNat := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have htor : Module.IsTorsion' M (Submonoid.powers ϖ) :=
    (Module.isTorsion_iff_isTorsion'_powers hϖ).mp (isTorsion_of_length_ne_top hfin)
  obtain ⟨d, k, ⟨e⟩⟩ := Module.torsion_by_prime_power_decomposition hϖ htor
  have hQ_fitt : ∀ i : Fin d,
      TauCeti.fittingIdeal O (O ⧸ O ∙ (ϖ ^ k i)) 0 = maximalIdeal O ^ k i := fun i ↦ by
    have hsp : (O ∙ (ϖ ^ k i) : Submodule O O) = Ideal.span ({ϖ ^ k i} : Set O) := rfl
    rw [hsp, TauCeti.fittingIdeal_quotient_zero, ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
  have hQ_len : ∀ i : Fin d, Module.length O (O ⧸ O ∙ (ϖ ^ k i)) = (k i : ℕ∞) := fun i ↦ by
    have hsp : (O ∙ (ϖ ^ k i) : Submodule O O) = Ideal.span ({ϖ ^ k i} : Set O) := rfl
    rw [hsp, ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
    exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal O (k i)
  have hds := fittingIdeal_and_length_directSum_fin (O := O) d (fun i ↦ O ⧸ O ∙ (ϖ ^ k i))
  have hlen : Module.length O M = ((∑ i : Fin d, k i : ℕ) : ℕ∞) := by
    rw [e.length_eq, hds.2]; simp_rw [hQ_len]; rw [Nat.cast_sum]
  rw [TauCeti.fittingIdeal_congr e 0, hds.1, hlen, ENat.toNat_natCast]
  simp_rw [hQ_fitt]; rw [Finset.prod_pow_eq_pow_sum]

/-- **DVR Length Bound to Fitting Ideal, Annihilator, and Minimal-Generator Rank**:
over a DVR `(O, ϖ)`, any finitely generated module `M` with `Module.length O M ≤ k` has finite
length, `(length O M).toNat ≤ k`, `maximalIdeal O ^ k ≤ Fitt₀^O(M) ≤ Ann_O(M)`, `ϖ^k ∈ Fitt₀^O(M)`,
`(ϖ^k) • M = 0`, and `dim_κ(κ ⊗ M) ≤ k`. -/
theorem dvr_mem_fittingIdeal_and_annihilator_of_length_le {M : Type*} [AddCommGroup M]
    [Module O M] [Module.Finite O M] {ϖ : O} (hϖ : Irreducible ϖ) {k : ℕ}
    (hlen : Module.length O M ≤ (k : ℕ∞)) :
    IsFiniteLength O M ∧ (Module.length O M).toNat ≤ k ∧
      maximalIdeal O ^ k ≤ TauCeti.fittingIdeal O M 0 ∧ ϖ ^ k ∈ TauCeti.fittingIdeal O M 0 ∧
      maximalIdeal O ^ k ≤ Module.annihilator O M ∧ (∀ x : M, (ϖ ^ k) • x = 0) ∧
      Module.finrank (ResidueField O) (ResidueField O ⊗[O] M) ≤ k := by
  have hne : Module.length O M ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hlen
  have htoNat : (Module.length O M).toNat ≤ k :=
    Nat.cast_le.mp ((ENat.natCast_toNat hne).symm ▸ hlen)
  have hfitt_le : maximalIdeal O ^ k ≤ TauCeti.fittingIdeal O M 0 := by
    rw [dvr_fittingIdeal_zero_eq_pow_length hne]; exact Ideal.pow_le_pow_right htoNat
  have hϖ_mem : ϖ ^ k ∈ TauCeti.fittingIdeal O M 0 := hfitt_le <| by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _
  have hrank : Module.finrank (ResidueField O) (ResidueField O ⊗[O] M) ≤ k := by
    have hloc := TauCeti.fittingIdeal_le_maximalIdeal_pow (R := O) (M := M) 0
    rw [Nat.sub_zero] at hloc
    have hmem := hloc hϖ_mem
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    have hval := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hmem
    rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      mul_one] at hval
    exact_mod_cast hval
  exact ⟨Module.length_ne_top_iff.mp hne, htoNat, hfitt_le, hϖ_mem,
    hfitt_le.trans TauCeti.fittingIdeal_zero_le_annihilator,
    Module.mem_annihilator.mp (TauCeti.fittingIdeal_zero_le_annihilator hϖ_mem), hrank⟩

end DvrFittingIdentity

section TransverseKolyvaginSystems

variable {O V D Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [AddCommGroup D] [Module O D] [AddCommGroup Hglob] [Module O Hglob]
  [AddCommGroup HglobDual] [Module O HglobDual]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module O (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module O (HlocDual v)]

/-- A **Transverse Kolyvagin System** modulo `ϖ^m` (Mazur--Rubin 2004, Def. 3.1.3 & Ch. 4;
Rubin 2000, Ch. V): classes `κ_S ∈ Sel(F^S)` equipped with local finite-singular comparisons
`H¹_f(q) ≃ₗ[O] O/(ϖ^m) ≃ₗ[O] H¹_s(q)`, dual local evaluations, global Poitou--Tate reciprocity,
and `φ_q^{fs}(loc_q(κ_S)) = loc_q^s(κ_{S ∪ {q}})`. -/
structure TransverseKolyvaginClasses (B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] D)
    (loc : ∀ v : V, Hglob →ₗ[O] Hloc v) (locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v)
    (F : LinearSelmerStructure O Hloc) (ϖ : O) (m : ℕ) where
  hϖ : Irreducible ϖ
  reciprocity : SatisfiesGlobalReciprocity B loc locDual
  /-- Local finite-singular comparison `H¹_f(q) ≃ₗ[O] O/(ϖ^m) ≃ₗ[O] H¹_s(q)` at each prime `q`. -/
  comp : ∀ q : V, FiniteSingularComparison O (Hloc q) (O ⧸ Ideal.span ({ϖ ^ m} : Set O))
  comp_finiteSub : ∀ q : V, (comp q).split.finiteSub = F.localCond q
  /-- Local evaluation of dual finite classes `F^*_q ≃ₗ[O] O/(ϖ^m)`. -/
  dualEval : ∀ q : V,
    ((dualSelmerStructure B F).localCond q) ≃ₗ[O] (O ⧸ Ideal.span ({ϖ ^ m} : Set O))
  pairing_zero_iff : ∀ (q : V) (x : Hloc q ⧸ F.localCond q)
      (y : (dualSelmerStructure B F).localCond q),
    localSingularFinitePairing B F q x y = 0 ↔
      (comp q).singularEval (Submodule.quotEquivOfEq _ _ (comp_finiteSub q).symm x) *
        dualEval q y = 0
  /-- The Kolyvagin class `κ_S ∈ Hglob` at finite prime set `S`. -/
  classAt : Finset V → Hglob
  mem_relax : ∀ S : Finset V, classAt S ∈ _root_.NumberTheory.selmerModule loc (F.relax (S : Set V))
  finite_singular_rel : ∀ [DecidableEq V] (S : Finset V) (q : V) (hq : q ∉ S),
    (comp q).singularEval
        (Submodule.Quotient.mk (loc q (classAt (insert q S))) : Hloc q ⧸ (comp q).split.finiteSub) =
      (comp q).finiteEval
        ⟨loc q (classAt S), by
          rw [comp_finiteSub q]
          exact (LinearSelmerStructure.mem_relax_localCond_iff.mp
            (mem_selmerModule_iff.mp (mem_relax S) q)) (by simpa using hq)⟩

namespace TransverseKolyvaginClasses

variable {B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] D}
  {loc : ∀ v : V, Hglob →ₗ[O] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v}
  {F : LinearSelmerStructure O Hloc} {ϖ : O} {m : ℕ}

/-- Local singular `ϖ`-height of `κ_{insert q S}` at prime `q`. -/
def heightAt [DecidableEq V] (κ : TransverseKolyvaginClasses B loc locDual F ϖ m)
    (S : Finset V) (q : V) : ℕ∞ :=
  Module.pHeight ϖ (Submodule.Quotient.mk (loc q (κ.classAt (insert q S))) : Hloc q ⧸ F.localCond q)

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- By the finite-singular comparison relation, `κ.heightAt S q` equals the `ϖ`-height of the
finite localization of `κ_S` at `q` for every `q ∉ S`. -/
theorem heightAt_eq_finite_pHeight [DecidableEq V]
    (κ : TransverseKolyvaginClasses B loc locDual F ϖ m) (S : Finset V) {q : V} (hq : q ∉ S) :
    κ.heightAt S q = Module.pHeight ϖ (⟨loc q (κ.classAt S), by
      rw [κ.comp_finiteSub q]
      exact (LinearSelmerStructure.mem_relax_localCond_iff.mp
        (mem_selmerModule_iff.mp (κ.mem_relax S) q)) (by simpa using hq)⟩ :
      (κ.comp q).split.finiteSub) := by
  let eQ : (Hloc q ⧸ F.localCond q) ≃ₗ[O] (Hloc q ⧸ (κ.comp q).split.finiteSub) :=
    Submodule.quotEquivOfEq _ _ (κ.comp_finiteSub q).symm
  rw [heightAt, ← (eQ.trans (κ.comp q).singularEval).pHeight_apply ϖ]
  change Module.pHeight ϖ ((κ.comp q).singularEval
    (Submodule.Quotient.mk (loc q (κ.classAt (insert q S))) : Hloc q ⧸ (κ.comp q).split.finiteSub))
    = _
  rw [κ.finite_singular_rel S q hq, (κ.comp q).finiteEval.pHeight_apply ϖ]

/-- **Chebotarev Prime Selection Predicate** for `κ` with divisibility index `divIndex`: whenever
`Sel(F^*_S)` is nontrivial, supplies `q ∉ S` detecting a nonzero dual class at `q` and a relaxed
class `κ' ∈ Sel(F^{insert q S})` whose singular `ϖ`-height drops `divIndex` to
`divIndex (insert q S)`. -/
def SatisfiesChebotarevSelection [DecidableEq V]
    (_κ : TransverseKolyvaginClasses B loc locDual F ϖ m) (divIndex : Finset V → ℕ) : Prop :=
  ∀ S : Finset V,
    Nontrivial (_root_.NumberTheory.selmerModule locDual
      ((dualSelmerStructure B F).strictify (S : Set V))) →
    ∃ (q : V), q ∉ S ∧
      (∃ ψ ∈ _root_.NumberTheory.selmerModule locDual
          ((dualSelmerStructure B F).strictify (S : Set V)), locDual q ψ ≠ 0) ∧
      (∃ κ' ∈ _root_.NumberTheory.selmerModule loc (F.relax (insert q (S : Set V))),
        Module.pHeight ϖ (Submodule.Quotient.mk (loc q κ') : Hloc q ⧸ F.localCond q) +
          (divIndex (insert q S) : ℕ∞) ≤ (divIndex S : ℕ∞))

end TransverseKolyvaginClasses

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma length_strictify_eq_add_localImage [DecidableEq V]
    (B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] D)
    (locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v)
    (F : LinearSelmerStructure O Hloc) (S : Finset V) (q : V) :
    Module.length O (_root_.NumberTheory.selmerModule locDual
        ((dualSelmerStructure B F).strictify (S : Set V))) =
      Module.length O (_root_.NumberTheory.selmerModule locDual
        ((dualSelmerStructure B F).strictify ((insert q S : Finset V) : Set V))) +
      Module.length O (strictifyDualLocalImage B locDual F (S : Set V) q) := by
  let ev : _root_.NumberTheory.selmerModule locDual
      ((dualSelmerStructure B F).strictify (S : Set V)) →ₗ[O]
      (dualSelmerStructure B F).localCond q :=
    ((locDual q).comp (_root_.NumberTheory.selmerModule locDual
      ((dualSelmerStructure B F).strictify (S : Set V))).subtype).codRestrict _
      (fun ψ ↦ mem_selmerModule_iff.mp (mem_selmerModule_strictify_iff.mp ψ.2).1 q)
  have hker : LinearMap.ker ev ≃ₗ[O] _root_.NumberTheory.selmerModule locDual
        ((dualSelmerStructure B F).strictify ((insert q S : Finset V) : Set V)) :=
    { toFun := fun x ↦ ⟨x.1.1, mem_selmerModule_strictify_iff.mpr
        ⟨(mem_selmerModule_strictify_iff.mp x.1.2).1, fun v hv ↦ by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hvS
          · exact congrArg Subtype.val (LinearMap.mem_ker.mp x.2)
          · exact (mem_selmerModule_strictify_iff.mp x.1.2).2 v (Finset.mem_coe.mpr hvS)⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, mem_selmerModule_strictify_iff.mpr
        ⟨(mem_selmerModule_strictify_iff.mp y.2).1, fun v hv ↦
          (mem_selmerModule_strictify_iff.mp y.2).2 v
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hv)))⟩⟩,
        LinearMap.mem_ker.mpr (Subtype.ext ((mem_selmerModule_strictify_iff.mp y.2).2 q
          (Finset.mem_coe.mpr (Finset.mem_insert_self q S))))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrange : LinearMap.range ev = strictifyDualLocalImage B locDual F (S : Set V) q := by
    ext y; rw [LinearMap.mem_range, mem_strictifyDualLocalImage_iff]
    exact ⟨fun ⟨⟨ψ, hψ⟩, hy⟩ ↦ ⟨ψ, hψ, congrArg Subtype.val hy⟩,
      fun ⟨ψ, hψ, hy⟩ ↦ ⟨⟨ψ, hψ⟩, Subtype.ext hy⟩⟩
  have hex := Module.length_eq_add_of_exact (LinearMap.ker ev).subtype ev.rangeRestrict
    Subtype.val_injective ev.surjective_rangeRestrict
    (by rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict])
  rw [hker.length_eq, hrange] at hex; exact hex

/-- **Single-Step Poitou--Tate Dual Selmer Length Drop** for a `TransverseKolyvaginClasses`. -/
theorem length_strictifyDualLocalImage_le_pHeight
    {B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] D}
    {loc : ∀ v : V, Hglob →ₗ[O] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v}
    {F : LinearSelmerStructure O Hloc} {ϖ : O} {m : ℕ}
    (κ : TransverseKolyvaginClasses B loc locDual F ϖ m) (S : Finset V) (q : V) {κ' : Hglob}
    (hκ' : κ' ∈ _root_.NumberTheory.selmerModule loc (F.relax (insert q (S : Set V)))) :
    Module.length O (strictifyDualLocalImage B locDual F (S : Set V) q) ≤
      Module.pHeight ϖ (Submodule.Quotient.mk (loc q κ') : Hloc q ⧸ F.localCond q) :=
  length_le_pHeight_of_strictify_reciprocity κ.hϖ κ.reciprocity S q
    ((Submodule.quotEquivOfEq _ _ (κ.comp_finiteSub q).symm).trans (κ.comp q).singularEval)
    (κ.dualEval q) (κ.pairing_zero_iff q) hκ'

/-- **Rubin--Mazur--Rubin Inductive Strictified Dual Selmer Length Bound** (Rubin 2000, Thm. 5.2.2;
Mazur--Rubin 2004, Thm. 4.5.6): every `S`-strictified dual Selmer group satisfies
`Module.length O (Sel(F^*_S)) ≤ divIndex S`. -/
theorem kolyvaginSystem_strictified_dualSelmer_length_le [DecidableEq V]
    {B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] D}
    {loc : ∀ v : V, Hglob →ₗ[O] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v}
    {F : LinearSelmerStructure O Hloc} {ϖ : O} {m : ℕ}
    (κ : TransverseKolyvaginClasses B loc locDual F ϖ m) {divIndex : Finset V → ℕ}
    (hcheb : κ.SatisfiesChebotarevSelection divIndex) (S : Finset V) :
    Module.length O (_root_.NumberTheory.selmerModule locDual
      ((dualSelmerStructure B F).strictify (S : Set V))) ≤ (divIndex S : ℕ∞) := by
  have hstrong : ∀ (k : ℕ) (S : Finset V), divIndex S = k →
      Module.length O (_root_.NumberTheory.selmerModule locDual
        ((dualSelmerStructure B F).strictify (S : Set V))) ≤ (k : ℕ∞) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hk
      by_cases hnt : Nontrivial (_root_.NumberTheory.selmerModule locDual
          ((dualSelmerStructure B F).strictify (S : Set V)))
      · obtain ⟨q, -, ⟨ψ, hψ, hψne⟩, ⟨κ', hκ', hheight⟩⟩ := hcheb S hnt
        have hdrop := length_strictifyDualLocalImage_le_pHeight κ S q hκ'
        have _ : Nontrivial (strictifyDualLocalImage B locDual F (S : Set V) q) :=
          ⟨⟨⟨⟨locDual q ψ, mem_selmerModule_iff.mp (mem_selmerModule_strictify_iff.mp hψ).1 q⟩,
            (mem_strictifyDualLocalImage_iff B locDual F (S : Set V) q).mpr ⟨ψ, hψ, rfl⟩⟩, 0,
            fun h0 ↦ hψne (congrArg (fun z : strictifyDualLocalImage B locDual F (S : Set V) q ↦
              (z.1 : HlocDual q)) h0)⟩⟩
        have him_pos :
            (1 : ℕ∞) ≤ Module.length O (strictifyDualLocalImage B locDual F (S : Set V) q) :=
          Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (by
            rw [ne_eq, Module.length_eq_zero_iff]; exact not_subsingleton _))
        have hlt : divIndex (insert q S) < k := by
          have hlt_e : ((1 + divIndex (insert q S) : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by
            simpa only [Nat.cast_add, Nat.cast_one] using
              (add_le_add_left (him_pos.trans hdrop) _).trans (hk ▸ hheight)
          have hnat : 1 + divIndex (insert q S) ≤ k := Nat.cast_le.mp hlt_e
          omega
        rw [length_strictify_eq_add_localImage B locDual F S q]
        calc Module.length O (_root_.NumberTheory.selmerModule locDual
                ((dualSelmerStructure B F).strictify ((insert q S : Finset V) : Set V))) +
              Module.length O (strictifyDualLocalImage B locDual F (S : Set V) q)
            ≤ (divIndex (insert q S) : ℕ∞) +
              Module.pHeight ϖ (Submodule.Quotient.mk (loc q κ') : Hloc q ⧸ F.localCond q) :=
              add_le_add (ih _ hlt _ rfl) hdrop
          _ = Module.pHeight ϖ (Submodule.Quotient.mk (loc q κ') : Hloc q ⧸ F.localCond q) +
              (divIndex (insert q S) : ℕ∞) := add_comm _ _
          _ ≤ (k : ℕ∞) := hk ▸ hheight
      · have _ : Subsingleton (_root_.NumberTheory.selmerModule locDual
            ((dualSelmerStructure B F).strictify (S : Set V))) :=
          not_nontrivial_iff_subsingleton.mp hnt
        rw [Module.length_eq_zero_iff.mpr inferInstance]; exact bot_le
  exact hstrong (divIndex S) S rfl

/-- **Main Kolyvagin System Dual Selmer Length, Fitting Ideal, Annihilator, and Rank Bound**
(Rubin 2000, Thm. 5.2.2; Mazur--Rubin 2004, Thm. 4.5.6). -/
theorem kolyvaginSystem_dualSelmer_length_and_fitting_bound [DecidableEq V]
    {B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] D}
    {loc : ∀ v : V, Hglob →ₗ[O] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v}
    {F : LinearSelmerStructure O Hloc} {ϖ : O} {m : ℕ}
    [Module.Finite O (_root_.NumberTheory.selmerModule locDual (dualSelmerStructure B F))]
    (κ : TransverseKolyvaginClasses B loc locDual F ϖ m) {divIndex : Finset V → ℕ}
    (hcheb : κ.SatisfiesChebotarevSelection divIndex) :
    let Sdual := _root_.NumberTheory.selmerModule locDual (dualSelmerStructure B F)
    let k := divIndex ∅
    Module.length O Sdual ≤ (k : ℕ∞) ∧ IsFiniteLength O Sdual ∧
      (Module.length O Sdual).toNat ≤ k ∧ maximalIdeal O ^ k ≤ TauCeti.fittingIdeal O Sdual 0 ∧
      ϖ ^ k ∈ TauCeti.fittingIdeal O Sdual 0 ∧ maximalIdeal O ^ k ≤ Module.annihilator O Sdual ∧
      (∀ ψ : Sdual, (ϖ ^ k) • ψ = 0) ∧
      Module.finrank (ResidueField O) (ResidueField O ⊗[O] Sdual) ≤ k := by
  intro Sdual k
  have h0 := kolyvaginSystem_strictified_dualSelmer_length_le κ hcheb ∅
  rw [Finset.coe_empty, LinearSelmerStructure.strictify_empty] at h0
  have hdvr := dvr_mem_fittingIdeal_and_annihilator_of_length_le κ.hϖ h0
  exact ⟨h0, hdvr.1, hdvr.2.1, hdvr.2.2.1, hdvr.2.2.2.1, hdvr.2.2.2.2.1, hdvr.2.2.2.2.2.1,
    hdvr.2.2.2.2.2.2⟩

/-- **Primitive Kolyvagin Class Vanishing**: if `divIndex ∅ = 0`, then
`Fitt₀^O(Sel(F^*)) = ⊤`, `Module.length O Sel(F^*) = 0`, and `Subsingleton Sel(F^*)`. -/
theorem kolyvaginSystem_dualSelmer_fitting_eq_top_of_primitive [DecidableEq V]
    {B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] D}
    {loc : ∀ v : V, Hglob →ₗ[O] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v}
    {F : LinearSelmerStructure O Hloc} {ϖ : O} {m : ℕ}
    [Module.Finite O (_root_.NumberTheory.selmerModule locDual (dualSelmerStructure B F))]
    (κ : TransverseKolyvaginClasses B loc locDual F ϖ m) {divIndex : Finset V → ℕ}
    (hcheb : κ.SatisfiesChebotarevSelection divIndex) (h0 : divIndex ∅ = 0) :
    let Sdual := _root_.NumberTheory.selmerModule locDual (dualSelmerStructure B F)
    TauCeti.fittingIdeal O Sdual 0 = ⊤ ∧ Module.length O Sdual = 0 ∧ Subsingleton Sdual := by
  intro Sdual
  have hmain := kolyvaginSystem_dualSelmer_length_and_fitting_bound κ hcheb
  have hlen0 : Module.length O Sdual = 0 :=
    le_antisymm (by simpa only [h0, Nat.cast_zero] using hmain.1) bot_le
  have hfitt : TauCeti.fittingIdeal O Sdual 0 = ⊤ := by
    have hle := hmain.2.2.2.1; rw [h0, pow_zero, Ideal.one_eq_top] at hle; exact top_le_iff.mp hle
  exact ⟨hfitt, hlen0, Module.length_eq_zero_iff.mp hlen0⟩

/-- **Unitary PEL `ℤ_[ℓ]` Kolyvagin System Dual Selmer Length & Fitting Synthesis**. -/
theorem padicInt_kolyvaginSystem_dualSelmer_length_fitting_synthesis {ℓ : ℕ} [Fact ℓ.Prime]
    {V' D' Hglob' HglobDual' : Type*} {Hloc' HlocDual' : V' → Type*} [DecidableEq V']
    [AddCommGroup D'] [Module ℤ_[ℓ] D'] [AddCommGroup Hglob'] [Module ℤ_[ℓ] Hglob']
    [AddCommGroup HglobDual'] [Module ℤ_[ℓ] HglobDual']
    [∀ v, AddCommGroup (Hloc' v)] [∀ v, Module ℤ_[ℓ] (Hloc' v)]
    [∀ v, AddCommGroup (HlocDual' v)] [∀ v, Module ℤ_[ℓ] (HlocDual' v)]
    {B : ∀ v : V', Hloc' v →ₗ[ℤ_[ℓ]] HlocDual' v →ₗ[ℤ_[ℓ]] D'}
    {loc : ∀ v : V', Hglob' →ₗ[ℤ_[ℓ]] Hloc' v}
    {locDual : ∀ v : V', HglobDual' →ₗ[ℤ_[ℓ]] HlocDual' v}
    {F : LinearSelmerStructure ℤ_[ℓ] Hloc'} {m : ℕ}
    [Module.Finite ℤ_[ℓ] (_root_.NumberTheory.selmerModule locDual (dualSelmerStructure B F))]
    (κ : TransverseKolyvaginClasses B loc locDual F (ℓ : ℤ_[ℓ]) m) {divIndex : Finset V' → ℕ}
    (hcheb : κ.SatisfiesChebotarevSelection divIndex) :
    let Sdual := _root_.NumberTheory.selmerModule locDual (dualSelmerStructure B F)
    let k := divIndex ∅
    Module.length ℤ_[ℓ] Sdual ≤ (k : ℕ∞) ∧ IsFiniteLength ℤ_[ℓ] Sdual ∧
      (Module.length ℤ_[ℓ] Sdual).toNat ≤ k ∧
      maximalIdeal ℤ_[ℓ] ^ k ≤ TauCeti.fittingIdeal ℤ_[ℓ] Sdual 0 ∧
      ((ℓ : ℤ_[ℓ]) ^ k) ∈ TauCeti.fittingIdeal ℤ_[ℓ] Sdual 0 ∧
      (∀ ψ : Sdual, ((ℓ : ℤ_[ℓ]) ^ k) • ψ = 0) ∧
      Module.finrank (ResidueField ℤ_[ℓ]) (ResidueField ℤ_[ℓ] ⊗[ℤ_[ℓ]] Sdual) ≤ k ∧
      (k = 0 → TauCeti.fittingIdeal ℤ_[ℓ] Sdual 0 = ⊤ ∧ Subsingleton Sdual) := by
  intro Sdual k
  have hmain := kolyvaginSystem_dualSelmer_length_and_fitting_bound κ hcheb
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2.2.1,
    hmain.2.2.2.2.2.2.2, fun hk0 ↦ ?_⟩
  have hprim := kolyvaginSystem_dualSelmer_fitting_eq_top_of_primitive κ hcheb hk0
  exact ⟨hprim.1, hprim.2.2⟩
end TransverseKolyvaginSystems
end FittingLengthBounds

/-! ### Section 4: Concrete Non-Vacuity Witnesses (`ℚ` Core-Rank-1 & `ℤ_[5]` Fitting Bound) -/

section NonDegenerateWitnesses

private def qWitnessB : ∀ _ : Unit, (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  fun _ ↦ LinearMap.mk₂ ℚ (fun x y ↦ x.1 * y.2 - x.2 * y.1)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
private def qWitnessFstSub : Submodule ℚ (ℚ × ℚ) := LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
private def qWitnessSndSub : Submodule ℚ (ℚ × ℚ) := LinearMap.range (LinearMap.inr ℚ ℚ ℚ)
private def qWitnessSplit : LocalFiniteSingularSplit ℚ (ℚ × ℚ) :=
  { finiteSub := qWitnessFstSub, transverseSub := qWitnessSndSub
    isCompl := ⟨Submodule.disjoint_def.mpr fun _ hz1 hz2 ↦ by
        rcases hz1 with ⟨a, rfl⟩; rcases hz2 with ⟨b, hb⟩
        have h1 : a = 0 := (Prod.ext_iff.mp hb).1.symm; rw [h1]; rfl,
      codisjoint_iff.mpr <| eq_top_iff.mpr fun z _ ↦ by
        rw [show z = (z.1, 0) + (0, z.2) by ext <;> simp]
        exact Submodule.add_mem_sup ⟨z.1, rfl⟩ ⟨z.2, rfl⟩⟩ }
private def qWitnessF : LinearSelmerStructure ℚ (fun _ : Unit ↦ ℚ × ℚ) := ⟨fun _ ↦ qWitnessFstSub⟩
private def qWitnessLoc : ∀ _ : Unit, (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  fun _ ↦ (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)
private def qWitnessLocDual : ∀ _ : Unit, ℚ →ₗ[ℚ] (ℚ × ℚ) := fun _ ↦ LinearMap.inl ℚ ℚ ℚ

/-- **Non-Vacuity Witness 1 (Core-Rank-One Transversality over `ℚ`)**: `dim_ℚ Sel(F) = 2`,
`dim_ℚ Sel(F^*) = 1`, `χ(F) = 1`, dropping strictly to `1` and `0` under transverse modification. -/
private example :
    IsCoreRankOne ℚ qWitnessB qWitnessLoc qWitnessLocDual qWitnessF ∧
      Module.finrank ℚ (_root_.NumberTheory.selmerModule qWitnessLoc
        (transverseSelmerModify qWitnessF {()} (fun _ ↦ qWitnessSplit))) = 1 ∧
      Module.finrank ℚ (_root_.NumberTheory.selmerModule qWitnessLocDual
        (dualSelmerStructure qWitnessB
          (transverseSelmerModify qWitnessF {()} (fun _ ↦ qWitnessSplit)))) = 0 := by
  have hrec : SatisfiesGlobalReciprocity qWitnessB qWitnessLoc qWitnessLocDual := fun x y ↦
    ⟨Set.toFinite _, by
      rw [finsum_eq_sum_of_fintype, Finset.univ_unique, Finset.sum_singleton]
      change x.1 * 0 - 0 * y = 0; ring⟩
  have hdual_fst : qWitnessFstSub.orthogonalBilin (qWitnessB ()) = qWitnessFstSub := by
    ext ⟨a, b⟩; simp only [Submodule.mem_orthogonalBilin, qWitnessFstSub, LinearMap.mem_range,
      LinearMap.inl_apply, forall_exists_index, forall_apply_eq_imp_iff]
    exact ⟨fun h ↦ ⟨a, Prod.ext rfl (by have h1 : (1 : ℚ) * b - 0 * a = 0 := h 1; linarith)⟩,
      fun ⟨_, hc⟩ t ↦ by
        have hb : b = 0 := (Prod.ext_iff.mp hc).2.symm; change t * b - 0 * a = 0; rw [hb]; ring⟩
  have hleft_fst : qWitnessFstSub = qWitnessFstSub.orthogonalBilin (qWitnessB ()).flip := by
    ext ⟨a, b⟩; simp only [Submodule.mem_orthogonalBilin, LinearMap.flip_apply, qWitnessFstSub,
      LinearMap.mem_range, LinearMap.inl_apply, forall_exists_index, forall_apply_eq_imp_iff]
    exact ⟨fun ⟨_, hc⟩ t ↦ by
        have hb : b = 0 := (Prod.ext_iff.mp hc).2.symm; change a * 0 - b * t = 0; rw [hb]; ring,
      fun h ↦ ⟨a, Prod.ext rfl (by have h1 : a * 0 - b * 1 = 0 := h 1; linarith)⟩⟩
  have horth_snd : qWitnessSndSub.orthogonalBilin (qWitnessB ()) = qWitnessSndSub := by
    ext ⟨a, b⟩; simp only [Submodule.mem_orthogonalBilin, qWitnessSndSub, LinearMap.mem_range,
      LinearMap.inr_apply, forall_exists_index, forall_apply_eq_imp_iff]
    exact ⟨fun h ↦ ⟨b, Prod.ext (by have h1 : (0 : ℚ) * b - 1 * a = 0 := h 1; linarith) rfl⟩,
      fun ⟨_, hc⟩ t ↦ by
        have ha : a = 0 := (Prod.ext_iff.mp hc).1.symm; change 0 * b - t * a = 0; rw [ha]; ring⟩
  have hdim_fst : Module.finrank ℚ qWitnessFstSub = 1 := by
    rw [qWitnessFstSub, LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]
  have hselF : _root_.NumberTheory.selmerModule qWitnessLoc qWitnessF = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ mem_selmerModule_iff.mpr fun _ ↦ ⟨x.1, rfl⟩
  have hselFstar : _root_.NumberTheory.selmerModule qWitnessLocDual
      (dualSelmerStructure qWitnessB qWitnessF) = ⊤ :=
    eq_top_iff.mpr fun y _ ↦ mem_selmerModule_iff.mpr fun _ ↦ by
      rw [dualSelmerStructure_localCond]
      change (y, 0) ∈ qWitnessFstSub.orthogonalBilin (qWitnessB ()); rw [hdual_fst]; exact ⟨y, rfl⟩
  have hdimSelF :
      Module.finrank ℚ (_root_.NumberTheory.selmerModule qWitnessLoc qWitnessF) = 2 := by
    rw [hselF, finrank_top, Module.finrank_prod, Module.finrank_self]
  have hdimSelFstar : Module.finrank ℚ (_root_.NumberTheory.selmerModule qWitnessLocDual
      (dualSelmerStructure qWitnessB qWitnessF)) = 1 := by
    rw [hselFstar, finrank_top, Module.finrank_self]
  have hcore : IsCoreRankOne ℚ qWitnessB qWitnessLoc qWitnessLocDual qWitnessF := by
    unfold IsCoreRankOne selmerCoreRank; rw [hdimSelF, hdimSelFstar]; norm_num
  have hdrop := coreRankOne_strict_rank_drop_of_nonvanishing_loc qWitnessB qWitnessLoc
    qWitnessLocDual hrec qWitnessF () (fun _ ↦ qWitnessSplit) (fun _ ↦ qWitnessSplit) rfl
    (by rw [dualSelmerStructure_localCond]; exact hdual_fst.symm) horth_snd
    (by
      rw [dualSelmerStructure_localCond]
      change qWitnessFstSub =
        (qWitnessFstSub.orthogonalBilin (qWitnessB ())).orthogonalBilin (qWitnessB ()).flip
      rw [hdual_fst]; exact hleft_fst)
    hdim_fst
    (by
      rw [dualSelmerStructure_localCond]
      change Module.finrank ℚ (qWitnessFstSub.orthogonalBilin (qWitnessB ())) = 1
      rw [hdual_fst]; exact hdim_fst)
    ⟨(1, 0), by rw [hselF]; trivial, by simp [qWitnessLoc]⟩
    ⟨1, by rw [hselFstar]; trivial, by simp [qWitnessLocDual]⟩
  exact ⟨hcore, by omega, by omega⟩

private local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev P5I2 : Ideal ℤ_[5] := Ideal.span ({(5 : ℤ_[5]) ^ 2} : Set ℤ_[5])
private abbrev P5I1 : Ideal ℤ_[5] := Ideal.span ({(5 : ℤ_[5]) ^ 1} : Set ℤ_[5])
private abbrev P5R2 : Type := ℤ_[5] ⧸ P5I2
private abbrev P5R1 : Type := ℤ_[5] ⧸ P5I1
private abbrev P5Hloc : Type := P5R2 × P5R2
private abbrev P5Sub5 : Submodule ℤ_[5] P5R2 := (5 : ℤ_[5]) ^ 1 • (⊤ : Submodule ℤ_[5] P5R2)

private lemma p5_mul_five_eq_zero {a : P5R2} (ha : a ∈ P5Sub5) :
    Ideal.Quotient.mk P5I2 (5 : ℤ_[5]) * a = 0 := by
  obtain ⟨y, hy⟩ := Submodule.mem_pPow_smul_top_iff.mp ha
  induction y using Submodule.Quotient.induction_on with
  | H r =>
    rw [← hy, pow_one]
    change Ideal.Quotient.mk P5I2 5 * ((5 : ℤ_[5]) • Ideal.Quotient.mk P5I2 r) = 0
    have hsm : (5 : ℤ_[5]) • Ideal.Quotient.mk P5I2 r = Ideal.Quotient.mk P5I2 (5 * r) := by
      change (5 : ℤ_[5]) • P5I2.mkQ r = P5I2.mkQ (5 * r); rw [← map_smul, smul_eq_mul]
    rw [hsm, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      show (5 : ℤ_[5]) * (5 * r) = (5 : ℤ_[5]) ^ 2 * r by ring]
    exact Ideal.mem_span_singleton.mpr ⟨r, rfl⟩

private def p5WitnessB : ∀ _ : Unit, P5Hloc →ₗ[ℤ_[5]] P5Hloc →ₗ[ℤ_[5]] P5R2 :=
  fun _ ↦ LinearMap.mk₂ ℤ_[5] (fun x y ↦ x.1 * y.2 + x.2 * y.1)
    (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; rw [smul_mul_assoc, smul_mul_assoc, ← smul_add])
    (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; rw [mul_smul_comm, mul_smul_comm, ← smul_add])
private def p5WitnessFst : Submodule ℤ_[5] P5Hloc := LinearMap.range (LinearMap.inl ℤ_[5] P5R2 P5R2)
private def p5WitnessSnd : Submodule ℤ_[5] P5Hloc := LinearMap.range (LinearMap.inr ℤ_[5] P5R2 P5R2)
private def p5WitnessComp : FiniteSingularComparison ℤ_[5] P5Hloc P5R2 where
  split :=
    { finiteSub := p5WitnessFst, transverseSub := p5WitnessSnd
      isCompl := ⟨Submodule.disjoint_def.mpr fun _ hz1 hz2 ↦ by
          rcases hz1 with ⟨a, rfl⟩; rcases hz2 with ⟨b, hb⟩
          have h1 : a = 0 := (Prod.ext_iff.mp hb).1.symm; rw [h1]; rfl,
        codisjoint_iff.mpr <| eq_top_iff.mpr fun z _ ↦ by
          rw [show z = (z.1, 0) + (0, z.2) by ext <;> simp]
          exact Submodule.add_mem_sup ⟨z.1, rfl⟩ ⟨z.2, rfl⟩⟩ }
  finiteEval := (LinearEquiv.ofInjective (LinearMap.inl ℤ_[5] P5R2 P5R2)
    LinearMap.inl_injective).symm
  singularEval :=
    { toFun := p5WitnessFst.liftQ (LinearMap.snd ℤ_[5] P5R2 P5R2)
        (fun _ hx ↦ by rcases hx with ⟨_, rfl⟩; rfl)
      invFun := fun b ↦ Submodule.Quotient.mk (0, b)
      left_inv := fun z ↦ by
        induction z using Submodule.Quotient.induction_on with
        | H p => exact (Submodule.Quotient.eq _).mpr ⟨-p.1, Prod.ext (by simp) (by simp)⟩
      right_inv := fun _ ↦ rfl, map_add' := map_add _, map_smul' := map_smul _ }
private def p5WitnessF : LinearSelmerStructure ℤ_[5] (fun _ : Unit ↦ P5Hloc) :=
  ⟨fun _ ↦ p5WitnessFst⟩
private def p5WitnessLoc : ∀ _ : Unit, (P5R2 × P5Sub5) →ₗ[ℤ_[5]] P5Hloc :=
  fun _ ↦ LinearMap.prod (LinearMap.fst ℤ_[5] P5R2 P5Sub5)
    (P5Sub5.subtype.comp (LinearMap.snd ℤ_[5] P5R2 P5Sub5))
private def p5ScaleMap : P5R1 →ₗ[ℤ_[5]] P5R2 :=
  P5I1.liftQ ((5 : ℤ_[5]) • P5I2.mkQ) fun r hr ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [LinearMap.mem_ker, LinearMap.smul_apply, Submodule.mkQ_apply,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton.mpr ⟨c, by ring⟩
private def p5WitnessLocDual : ∀ _ : Unit, P5R1 →ₗ[ℤ_[5]] P5Hloc :=
  fun _ ↦ (LinearMap.inl ℤ_[5] P5R2 P5R2).comp p5ScaleMap

private lemma p5_five_ne_zero_mod25 : Ideal.Quotient.mk P5I2 (5 : ℤ_[5]) ≠ 0 := by
  intro h0
  have hval := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  have hirr : Irreducible (5 : ℤ_[5]) := by
    simpa only [Nat.cast_ofNat] using (PadicInt.irreducible_p (p := 5))
  rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hirr] at hval
  norm_num at hval
private lemma p5Witness_dual_fst : p5WitnessFst.orthogonalBilin (p5WitnessB ()) = p5WitnessFst := by
  ext ⟨a, b⟩; simp only [Submodule.mem_orthogonalBilin, p5WitnessFst, LinearMap.mem_range,
    LinearMap.inl_apply, forall_exists_index, forall_apply_eq_imp_iff]
  exact ⟨fun h ↦ ⟨a, Prod.ext rfl (by
      have h1 : (1 : P5R2) * b + 0 * a = 0 := h 1; simpa using h1.symm)⟩,
    fun ⟨_, hc⟩ t ↦ by
      have hb : b = 0 := (Prod.ext_iff.mp hc).2.symm; change t * b + 0 * a = 0; rw [hb]; ring⟩
private lemma p5Witness_selmer_top :
    _root_.NumberTheory.selmerModule p5WitnessLocDual
      (dualSelmerStructure p5WitnessB p5WitnessF) = ⊤ :=
  eq_top_iff.mpr fun y _ ↦ mem_selmerModule_iff.mpr fun u ↦ by
    cases u; rw [dualSelmerStructure_localCond]
    change p5WitnessLocDual () y ∈ p5WitnessFst.orthogonalBilin (p5WitnessB ())
    rw [p5Witness_dual_fst]; exact ⟨p5ScaleMap y, rfl⟩
private lemma p5Witness_selmer_finite :
    Module.Finite ℤ_[5] (_root_.NumberTheory.selmerModule p5WitnessLocDual
      (dualSelmerStructure p5WitnessB p5WitnessF)) := by
  rw [p5Witness_selmer_top]; exact Module.Finite.equiv Submodule.topEquiv.symm

private def p5WitnessKappa :
    TransverseKolyvaginClasses p5WitnessB p5WitnessLoc p5WitnessLocDual p5WitnessF (5 : ℤ_[5]) 2 :=
  have hcondEq : (dualSelmerStructure p5WitnessB p5WitnessF).localCond () =
      p5WitnessComp.split.finiteSub :=
    (dualSelmerStructure_localCond p5WitnessB p5WitnessF ()).trans p5Witness_dual_fst
  let dualEq : ((dualSelmerStructure p5WitnessB p5WitnessF).localCond ()) ≃ₗ[ℤ_[5]] P5R2 :=
    (LinearEquiv.ofEq _ _ hcondEq).trans p5WitnessComp.finiteEval
  let five2 : P5R2 := Ideal.Quotient.mk P5I2 (5 : ℤ_[5])
  have hfive_mem : five2 ∈ P5Sub5 := Submodule.mem_pPow_smul_top_iff.mpr ⟨1, by
    change (5 : ℤ_[5]) ^ 1 • P5I2.mkQ 1 = P5I2.mkQ 5
    rw [pow_one, ← map_smul, smul_eq_mul, mul_one]⟩
  { hϖ := by simpa only [Nat.cast_ofNat] using (PadicInt.irreducible_p (p := 5))
    reciprocity := fun x y ↦ ⟨Set.toFinite _, by
      rw [finsum_eq_sum_of_fintype, Finset.univ_unique, Finset.sum_singleton]
      induction y using Submodule.Quotient.induction_on with
      | H r =>
        change x.1 * 0 + (x.2 : P5R2) * ((5 : ℤ_[5]) • Ideal.Quotient.mk P5I2 r) = 0
        rw [mul_zero, zero_add,
          show (5 : ℤ_[5]) • Ideal.Quotient.mk P5I2 r =
            Ideal.Quotient.mk P5I2 5 * Ideal.Quotient.mk P5I2 r from
            (map_mul (Ideal.Quotient.mk P5I2) 5 r).symm,
          ← mul_assoc, mul_comm (x.2 : P5R2), p5_mul_five_eq_zero x.2.2, zero_mul]⟩
    comp := fun _ ↦ p5WitnessComp, comp_finiteSub := fun _ ↦ rfl, dualEval := fun _ ↦ dualEq
    pairing_zero_iff := fun _ x y ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H p =>
        rw [localSingularFinitePairing_apply_mk]
        have hy : y.1 ∈ p5WitnessFst := by rw [← p5Witness_dual_fst]; exact y.2
        rcases hy with ⟨a, ha⟩
        have ha1 : a = y.1.1 := (Prod.ext_iff.mp ha).1
        have ha2 : y.1.2 = 0 := (Prod.ext_iff.mp ha).2.symm
        have hde : dualEq y = y.1.1 := by
          have h1 : dualEq y = a := by
            have hyf : y.1 ∈ p5WitnessComp.split.finiteSub := ⟨a, ha⟩
            have hstep : dualEq y = p5WitnessComp.finiteEval ⟨y.1, hyf⟩ := rfl
            rw [hstep, show (⟨y.1, hyf⟩ : p5WitnessComp.split.finiteSub) = LinearEquiv.ofInjective
              (LinearMap.inl ℤ_[5] P5R2 P5R2) LinearMap.inl_injective a from Subtype.ext ha.symm]
            exact LinearEquiv.symm_apply_apply _ a
          exact h1.trans ha1
        change p.1 * y.1.2 + p.2 * y.1.1 = 0 ↔ p.2 * dualEq y = 0
        rw [ha2, mul_zero, zero_add, hde]
    classAt := fun S ↦ if () ∈ S then (0, ⟨five2, hfive_mem⟩) else (five2, 0)
    mem_relax := fun S ↦ mem_selmerModule_iff.mpr fun u ↦ by
      cases u; by_cases hu : () ∈ S
      · simp [hu]
      · simp only [hu, ↓reduceIte, LinearSelmerStructure.mem_relax_localCond_iff, Finset.mem_coe,
          not_false_eq_true, forall_const]; exact ⟨five2, rfl⟩
    finite_singular_rel := fun S q hq ↦ by
      cases q; have h1 : () ∈ insert () S := Finset.mem_insert_self () S
      simp only [h1, ↓reduceIte, hq]
      change five2 = p5WitnessComp.finiteEval ⟨(five2, 0), ⟨five2, rfl⟩⟩
      exact (LinearEquiv.symm_apply_apply
        (LinearEquiv.ofInjective (LinearMap.inl ℤ_[5] P5R2 P5R2) LinearMap.inl_injective)
        five2).symm }

/-- **Non-Vacuity Witness 2 (Sharp `ℤ_[5]` Transverse Kolyvagin System Fitting & Length Bound)**:
concrete `TransverseKolyvaginClasses` over `ℤ_[5]` modulo `5^2` with `Sel(F^*) ≃ ℤ_[5] ⧸ (5)` and
`divIndex ∅ = 1`, verifying sharp length `1` and `maximalIdeal ℤ_[5] ^ 1 ≤ Fitt₀(Sel(F^*))`. -/
private example :
    let _ := p5Witness_selmer_finite
    ∃ (divIndex : Finset Unit → ℕ),
      p5WitnessKappa.SatisfiesChebotarevSelection divIndex ∧ divIndex ∅ = 1 ∧
      Module.length ℤ_[5] (_root_.NumberTheory.selmerModule p5WitnessLocDual
        (dualSelmerStructure p5WitnessB p5WitnessF)) = 1 ∧
      maximalIdeal ℤ_[5] ^ 1 ≤ TauCeti.fittingIdeal ℤ_[5]
        (_root_.NumberTheory.selmerModule p5WitnessLocDual
          (dualSelmerStructure p5WitnessB p5WitnessF)) 0 := by
  dsimp only
  have _ := p5Witness_selmer_finite
  let divIndex : Finset Unit → ℕ := fun S ↦ if () ∈ S then 0 else 1
  have hscale_inj : Function.Injective p5ScaleMap := (injective_iff_map_eq_zero _).mpr fun y hy ↦ by
    induction y using Submodule.Quotient.induction_on with
    | H r =>
      have hmem : (5 : ℤ_[5]) * r ∈ P5I2 := (Submodule.Quotient.mk_eq_zero P5I2).mp (by
        simpa only [p5ScaleMap, Submodule.liftQ_apply, LinearMap.smul_apply, Submodule.mkQ_apply,
          ← Submodule.Quotient.mk_smul, smul_eq_mul] using hy)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
      have hr : r = (5 : ℤ_[5]) * c := mul_left_cancel₀
        (by simpa only [Nat.cast_ofNat] using (PadicInt.prime_p (p := 5)).ne_zero)
        (by rw [hc]; ring)
      exact (Submodule.Quotient.mk_eq_zero P5I1).mpr
        (Ideal.mem_span_singleton.mpr ⟨c, by rw [pow_one, hr]⟩)
  have hcheb : p5WitnessKappa.SatisfiesChebotarevSelection divIndex := fun S hnt ↦ by
    by_cases hu : () ∈ S
    · exfalso; obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hne⟩ := hnt
      apply hne; apply Subtype.ext
      exact hscale_inj ((congrArg Prod.fst ((mem_selmerModule_strictify_iff.mp hx).2 () hu)).trans
        (congrArg Prod.fst ((mem_selmerModule_strictify_iff.mp hy).2 () hu)).symm)
    · have h51 : p5ScaleMap (1 : P5R1) = Ideal.Quotient.mk P5I2 (5 : ℤ_[5]) := by
        change (5 : ℤ_[5]) • P5I2.mkQ 1 = P5I2.mkQ 5
        rw [← map_smul, smul_eq_mul, mul_one]
      refine ⟨(), hu, ⟨1, mem_selmerModule_strictify_iff.mpr
          ⟨by rw [p5Witness_selmer_top]; trivial, fun v hv ↦ by cases v; exact absurd hv hu⟩,
        fun h0 ↦ p5_five_ne_zero_mod25 (h51 ▸ congrArg Prod.fst h0)⟩,
        p5WitnessKappa.classAt (insert () S),
        by simpa only [Finset.coe_insert] using p5WitnessKappa.mem_relax (insert () S), ?_⟩
      have hheight : Module.pHeight (5 : ℤ_[5])
          (Submodule.Quotient.mk (p5WitnessLoc () (p5WitnessKappa.classAt (insert () S))) :
            P5Hloc ⧸ p5WitnessF.localCond ()) ≤ (1 : ℕ∞) := by
        change Module.pHeight (5 : ℤ_[5])
          (Submodule.Quotient.mk (p5WitnessLoc () (p5WitnessKappa.classAt (insert () S))) :
            P5Hloc ⧸ p5WitnessComp.split.finiteSub) ≤ (1 : ℕ∞)
        rw [← p5WitnessComp.singularEval.pHeight_apply (5 : ℤ_[5])]
        have hval : p5WitnessComp.singularEval
            (Submodule.Quotient.mk (p5WitnessLoc () (p5WitnessKappa.classAt (insert () S))) :
              P5Hloc ⧸ p5WitnessComp.split.finiteSub) =
            Ideal.Quotient.mk P5I2 (5 : ℤ_[5]) := by
          have hmem : () ∈ insert () S := Finset.mem_insert_self () S
          simp only [p5WitnessKappa, hmem, ↓reduceIte]; rfl
        rw [hval]
        by_contra hgt; push Not at hgt
        have hle2 : ((2 : ℕ) : ℕ∞) ≤
            Module.pHeight (5 : ℤ_[5]) (Ideal.Quotient.mk P5I2 (5 : ℤ_[5])) :=
          Order.add_one_le_of_lt hgt
        obtain ⟨y, hy⟩ := Submodule.mem_pPow_smul_top_iff.mp (Module.le_pHeight_iff.mp hle2)
        induction y using Submodule.Quotient.induction_on with
        | H r =>
          have hsub : (5 : ℤ_[5]) ^ 2 * r - 5 ∈ P5I2 := (Submodule.Quotient.eq P5I2).mp (by
            rw [← smul_eq_mul, Submodule.Quotient.mk_smul]; exact hy)
          have h5_div : (5 : ℤ_[5]) ^ 2 ∣ (5 : ℤ_[5]) := by
            simpa using dvd_sub (dvd_mul_right ((5 : ℤ_[5]) ^ 2) r)
              (Ideal.mem_span_singleton.mp hsub)
          exact p5_five_ne_zero_mod25
            (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h5_div))
      simpa only [divIndex, Finset.mem_insert_self, ↓reduceIte, hu, Nat.cast_zero, add_zero,
        Nat.cast_one] using hheight
  have hsyn := padicInt_kolyvaginSystem_dualSelmer_length_fitting_synthesis (ℓ := 5)
    p5WitnessKappa hcheb
  have hlen1 : Module.length ℤ_[5] (_root_.NumberTheory.selmerModule p5WitnessLocDual
      (dualSelmerStructure p5WitnessB p5WitnessF)) = 1 := by
    rw [p5Witness_selmer_top, Submodule.topEquiv.length_eq]
    have h1 := IsDiscreteValuationRing.length_quotient_pow_maximalIdeal ℤ_[5] 1
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow] at h1
    simpa only [Nat.cast_one, Nat.cast_ofNat] using h1
  exact ⟨divIndex, hcheb, rfl, hlen1, hsyn.2.2.2.1⟩

end NonDegenerateWitnesses

end PaperLib.KolyvaginSystemRank
