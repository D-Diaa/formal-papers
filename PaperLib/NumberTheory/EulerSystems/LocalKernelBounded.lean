/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace PaperLib.NumberTheory.EulerSystems.LocalKernelBounded

/-!
# Cyclotomic Local Kernel Boundedness and Greenberg's Control Theory

This module develops Ralph Greenberg's cyclotomic control theory for the Selmer restriction map
`s_n : Sel(Q(μ_{p^n}), A_f(j)) → Sel(Q(μ_{p^∞}), A_f(j))^{Γ_n}` attached to a good-ordinary
cuspidal newform `f` of weight `k ≥ 2` at an odd prime `p ≥ 3` and critical twist `1 ≤ j ≤ k - 1`.

1. **Four-Term Exact Restriction Control**: Subgroup and quotient cardinality bounds for group
   and `R`-linear homomorphisms, collapsing bounds `≤ 1` to bijectivity.
2. **Snake-Lemma Local Restriction Diagrams**: Exact homological chase over concrete
   `AddCommGroup`s bounding `Nat.card ↥D.sMap.ker` and `Nat.card (I ⧸ D.sMap.range)` without
   requiring finiteness of `S` or `I`, plus the six-term Euler-characteristic identity.
3. **Finite `p`-Primary Cyclotomic Layer Realizations**: Pro-cyclic `Γ_n` coboundaries on
   `ZMod (p ^ m)` (`m ≥ 1`), Fermat-lifting bijectivity for non-anomalous Frobenius units, and
   truncated torsion towers `ZMod (p ^ min (n + 1) e)` stabilizing at `e ≤ n`.
-/

/-! ### Four-Term Exact Restriction Sequences and Subgroup-Quotient Control -/

/-- Finiteness and cardinality bound `Nat.card ↥sMap.ker ≤ Nat.card K` for an exact sequence
`K →+ S →+ I` with finite `K`. -/
theorem exact_left_ker_bound {K S I : Type*} [AddCommGroup K] [AddCommGroup S]
    [AddCommGroup I] [Finite K] (infMap : K →+ S) (sMap : S →+ I)
    (hex : sMap.ker ≤ infMap.range) :
    Finite ↥sMap.ker ∧ Nat.card ↥sMap.ker ≤ Nat.card K := by
  have hfinR : Finite ↥infMap.range :=
    Finite.of_surjective infMap.rangeRestrict infMap.rangeRestrict_surjective
  let inc : ↥sMap.ker → ↥infMap.range := fun x => ⟨x.1, hex x.2⟩
  have hinj : Function.Injective inc :=
    fun x y h => Subtype.ext (congrArg Subtype.val h : (inc x).1 = (inc y).1)
  refine ⟨@Finite.of_injective _ _ hfinR inc hinj, ?_⟩
  calc Nat.card ↥sMap.ker
      ≤ Nat.card ↥infMap.range := @Nat.card_le_card_of_injective _ _ hfinR inc hinj
    _ ≤ Nat.card K :=
        Nat.card_le_card_of_surjective infMap.rangeRestrict infMap.rangeRestrict_surjective

/-- Finiteness and cardinality bound `Nat.card (I ⧸ sMap.range) ≤ Nat.card Q` for an exact
sequence `S →+ I →+ Q` with finite `Q`. -/
theorem exact_right_coker_bound {S I Q : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup Q] [Finite Q] (sMap : S →+ I) (obsMap : I →+ Q)
    (hex : obsMap.ker ≤ sMap.range) :
    Finite (I ⧸ sMap.range) ∧ Nat.card (I ⧸ sMap.range) ≤ Nat.card Q := by
  let eK : (I ⧸ obsMap.ker) ≃+ ↥obsMap.range := QuotientAddGroup.quotientKerEquivRange obsMap
  have hinjK : Function.Injective (fun x : I ⧸ obsMap.ker => (eK x).1) :=
    Subtype.val_injective.comp eK.injective
  have hfinK : Finite (I ⧸ obsMap.ker) := Finite.of_injective _ hinjK
  let π : I ⧸ obsMap.ker →+ I ⧸ sMap.range :=
    QuotientAddGroup.lift obsMap.ker (QuotientAddGroup.mk' sMap.range) (fun x hx =>
      (QuotientAddGroup.eq_zero_iff x).mpr (hex hx))
  have hsurj : Function.Surjective π := fun q => by
    rcases QuotientAddGroup.mk'_surjective sMap.range q with ⟨y, rfl⟩
    exact ⟨QuotientAddGroup.mk' obsMap.ker y, rfl⟩
  refine ⟨@Finite.of_surjective _ _ hfinK π hsurj, ?_⟩
  calc Nat.card (I ⧸ sMap.range)
      ≤ Nat.card (I ⧸ obsMap.ker) := @Nat.card_le_card_of_surjective _ _ hfinK π hsurj
    _ ≤ Nat.card Q := Nat.card_le_card_of_injective _ hinjK

/-- Submultiplicative cardinality bound `Nat.card Q ≤ Nat.card Q₁ * Nat.card Q₂` for any exact
abelian extension `Q₁ →+ Q →+ Q₂` with finite outer terms `Q₁` and `Q₂`. -/
theorem card_le_mul_of_exact {Q₁ Q Q₂ : Type*} [AddCommGroup Q₁] [AddCommGroup Q]
    [AddCommGroup Q₂] [Finite Q₁] [Finite Q₂] (f : Q₁ →+ Q) (g : Q →+ Q₂)
    (hex : g.ker ≤ f.range) : Finite Q ∧ Nat.card Q ≤ Nat.card Q₁ * Nat.card Q₂ := by
  have hL := exact_left_ker_bound f g hex
  let eG : (Q ⧸ g.ker) ≃+ ↥g.range := QuotientAddGroup.quotientKerEquivRange g
  have hinjG : Function.Injective (fun x : Q ⧸ g.ker => (eG x).1) :=
    Subtype.val_injective.comp eG.injective
  have hfinQuot : Finite (Q ⧸ g.ker) := Finite.of_injective _ hinjG
  have hleIdx : g.ker.index ≤ Nat.card Q₂ :=
    AddSubgroup.index_eq_card g.ker ▸ Nat.card_le_card_of_injective _ hinjG
  have hposKer : 0 < Nat.card ↥g.ker := @Nat.card_pos ↥g.ker _ hL.1
  have hposIdx : 0 < g.ker.index :=
    AddSubgroup.index_eq_card g.ker ▸ @Nat.card_pos (Q ⧸ g.ker) _ hfinQuot
  have hmul : Nat.card ↥g.ker * g.ker.index = Nat.card Q := AddSubgroup.card_mul_index g.ker
  refine ⟨Nat.finite_of_card_ne_zero (hmul ▸ Nat.ne_of_gt (Nat.mul_pos hposKer hposIdx)), ?_⟩
  rw [← hmul]
  exact Nat.mul_le_mul hL.2 hleIdx

private theorem card_ker_eq_one_of_le_one {S I : Type*} [AddCommGroup S] [AddCommGroup I]
    (sMap : S →+ I) [Finite ↥sMap.ker] (h : Nat.card ↥sMap.ker ≤ 1) :
    Nat.card ↥sMap.ker = 1 :=
  Nat.le_antisymm h Nat.card_pos

private theorem card_coker_eq_one_of_le_one {S I : Type*} [AddCommGroup S] [AddCommGroup I]
    (sMap : S →+ I) [Finite (I ⧸ sMap.range)] (h : Nat.card (I ⧸ sMap.range) ≤ 1) :
    Nat.card (I ⧸ sMap.range) = 1 :=
  Nat.le_antisymm h Nat.card_pos

private theorem range_eq_top_of_coker_le_one {S I : Type*} [AddCommGroup S] [AddCommGroup I]
    (sMap : S →+ I) [Finite (I ⧸ sMap.range)] (h : Nat.card (I ⧸ sMap.range) ≤ 1) :
    sMap.range = ⊤ :=
  AddSubgroup.index_eq_one.mp (AddSubgroup.index_eq_card sMap.range ▸
    card_coker_eq_one_of_le_one sMap h)

/-- Kernel and cokernel cardinality bounds for `R`-linear restriction maps in exact module
sequences `K →ₗ[R] M →ₗ[R] N →ₗ[R] Q` with finite outer modules `K` and `Q`. -/
theorem card_linear_ker_coker_le {R K M N Q : Type*} [Ring R]
    [AddCommGroup K] [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q]
    [Module R K] [Module R M] [Module R N] [Module R Q] [Finite K] [Finite Q]
    (infL : K →ₗ[R] M) (sL : M →ₗ[R] N) (obsL : N →ₗ[R] Q)
    (hKer : LinearMap.ker sL ≤ LinearMap.range infL)
    (hCok : LinearMap.ker obsL ≤ LinearMap.range sL) :
    Nat.card ↥(LinearMap.ker sL) ≤ Nat.card K ∧
      Nat.card (N ⧸ LinearMap.range sL) ≤ Nat.card Q :=
  ⟨(exact_left_ker_bound infL.toAddMonoidHom sL.toAddMonoidHom hKer).2,
    (exact_right_coker_bound sL.toAddMonoidHom obsL.toAddMonoidHom hCok).2⟩

/-! ### Snake-Lemma Local Restriction Control Diagrams -/

/-- Two-row Selmer local restriction diagram connecting the layer-`n` Selmer group `S`, the
`Γ_n`-invariant tower Selmer group `I`, global Galois cohomology groups `M₁`, `M₂`, and local
singular cohomology products `L`, `H` via restriction homomorphisms `sMap`, `globRes`, `locRes`. -/
structure SelmerSnakeDiagram (S I M₁ M₂ L H : Type*)
    [AddCommGroup S] [AddCommGroup I] [AddCommGroup M₁]
    [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H] where
  /-- Cyclotomic Selmer restriction map `s_n : S →+ I`. -/
  sMap : S →+ I
  /-- Defining Selmer inclusion `0 → S → M₁` at cyclotomic layer `n`. -/
  sInc : S →+ M₁
  /-- Defining Selmer inclusion `0 → I → M₂` on `Γ_n`-invariants of the cyclotomic tower. -/
  iInc : I →+ M₂
  /-- Global inflation-restriction homomorphism `h_n : M₁ →+ M₂`. -/
  globRes : M₁ →+ M₂
  /-- Layer-`n` global-to-local singular cohomology map `λ_n : M₁ →+ L`. -/
  locN : M₁ →+ L
  /-- Tower-invariant global-to-local singular cohomology map `λ_∞^{Γ_n} : M₂ →+ H`. -/
  locInf : M₂ →+ H
  /-- Product local singular restriction homomorphism `γ_n = ⊕_v γ_{v,n} : L →+ H`. -/
  locRes : L →+ H

/-- Exactness of both defining Selmer rows `0 → S → M₁ → L` and `0 → I → M₂ → H`. -/
def IsRowExact {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I] [AddCommGroup M₁]
    [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) : Prop :=
  Function.Injective D.sInc ∧ D.sInc.range = D.locN.ker ∧
    Function.Injective D.iInc ∧ D.iInc.range = D.locInf.ker

/-- Commutativity of both the Selmer-to-global square and the global-to-local square. -/
def IsSquareComm {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I] [AddCommGroup M₁]
    [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) : Prop :=
  D.iInc.comp D.sMap = D.globRes.comp D.sInc ∧
    D.locInf.comp D.globRes = D.locRes.comp D.locN

/-- Canonical homomorphism embedding `↥D.sMap.ker` into `↥D.globRes.ker`. -/
def snakeKerLift {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I] [AddCommGroup M₁]
    [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) (hC : IsSquareComm D) :
    ↥D.sMap.ker →+ ↥D.globRes.ker where
  toFun x := ⟨D.sInc x.1, by
    have h1 : (D.globRes.comp D.sInc) x.1 = (D.iInc.comp D.sMap) x.1 := by rw [hC.1]
    simp only [AddMonoidHom.comp_apply] at h1
    rw [AddMonoidHom.mem_ker, h1, x.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero D.sInc)
  map_add' x y := Subtype.ext (map_add D.sInc x.1 y.1)

/-- Injectivity of `snakeKerLift D hC` whenever the top Selmer row is left-exact. -/
theorem injective_snakeKerLift {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) (hE : IsRowExact D) (hC : IsSquareComm D) :
    Function.Injective (snakeKerLift D hC) :=
  fun _ _ hxy => Subtype.ext (hE.1 (congrArg Subtype.val hxy))

/-- Canonical homomorphism sending `↥D.globRes.ker` into `↥D.locRes.ker`. -/
def snakeLocLink {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I] [AddCommGroup M₁]
    [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) (hC : IsSquareComm D) :
    ↥D.globRes.ker →+ ↥D.locRes.ker where
  toFun z := ⟨D.locN z.1, by
    have h2 : (D.locRes.comp D.locN) z.1 = (D.locInf.comp D.globRes) z.1 := by rw [hC.2]
    simp only [AddMonoidHom.comp_apply] at h2
    rw [AddMonoidHom.mem_ker, h2, z.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero D.locN)
  map_add' x y := Subtype.ext (map_add D.locN x.1 y.1)

/-- Exact left Snake-Lemma isomorphism `↥D.sMap.ker ≃+ ↥(snakeLocLink D hC).ker`. -/
noncomputable def snakeKerEquiv {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) (hE : IsRowExact D) (hC : IsSquareComm D) :
    ↥D.sMap.ker ≃+ ↥(snakeLocLink D hC).ker := by
  let f : ↥D.sMap.ker →+ ↥(snakeLocLink D hC).ker :=
    { toFun := fun x => ⟨snakeKerLift D hC x, Subtype.ext (by
        have hmem : D.sInc x.1 ∈ D.locN.ker := hE.2.1 ▸ ⟨x.1, rfl⟩
        exact hmem)⟩
      map_zero' := Subtype.ext (Subtype.ext (map_zero D.sInc))
      map_add' := fun x y => Subtype.ext (Subtype.ext (map_add D.sInc x.1 y.1)) }
  refine AddEquiv.ofBijective f ⟨fun _ _ hxy =>
    injective_snakeKerLift D hE hC (congrArg Subtype.val hxy), fun z => ?_⟩
  have hmem : z.1.1 ∈ D.sInc.range := by
    rw [hE.2.1]
    exact congrArg Subtype.val z.2
  rcases hmem with ⟨s, hs⟩
  have hs_ker : s ∈ D.sMap.ker := by
    rw [AddMonoidHom.mem_ker]
    apply hE.2.2.1
    have h1 : (D.iInc.comp D.sMap) s = (D.globRes.comp D.sInc) s := by rw [hC.1]
    simp only [AddMonoidHom.comp_apply] at h1
    rw [h1, hs, z.1.2, map_zero]
  exact ⟨⟨s, hs_ker⟩, Subtype.ext (Subtype.ext hs)⟩

/-- Underlying image of `snakeKerEquiv D hE hC x` in `↥D.globRes.ker` equals `snakeKerLift`. -/
@[scoped simp]
theorem snakeKerEquiv_coe {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) (hE : IsRowExact D) (hC : IsSquareComm D)
    (x : ↥D.sMap.ker) : (snakeKerEquiv D hE hC x).1 = snakeKerLift D hC x :=
  rfl

/-- Finiteness of `↥D.sMap.ker` from finiteness of `↥D.globRes.ker` alone. -/
theorem finite_snakeKer {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) [Finite ↥D.globRes.ker]
    (hE : IsRowExact D) (hC : IsSquareComm D) : Finite ↥D.sMap.ker :=
  Finite.of_injective (snakeKerLift D hC) (injective_snakeKerLift D hE hC)

/-- Positivity and exact divisibility `Nat.card ↥D.sMap.ker ∣ Nat.card ↥D.globRes.ker`. -/
theorem card_snakeKer_dvd {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) [Finite ↥D.globRes.ker]
    (hE : IsRowExact D) (hC : IsSquareComm D) :
    0 < Nat.card ↥D.sMap.ker ∧ Nat.card ↥D.sMap.ker ∣ Nat.card ↥D.globRes.ker := by
  have hfin : Finite ↥D.sMap.ker := finite_snakeKer D hE hC
  let Lnk := snakeLocLink D hC
  refine ⟨@Nat.card_pos ↥D.sMap.ker _ hfin, Lnk.ker.index, ?_⟩
  rw [Nat.card_congr (snakeKerEquiv D hE hC).toEquiv]
  exact (AddSubgroup.card_mul_index Lnk.ker).symm

/-- Kernel cardinality bound `Nat.card ↥D.sMap.ker ≤ Nat.card ↥D.globRes.ker`. -/
theorem card_snakeKer_le {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) [Finite ↥D.globRes.ker]
    (hE : IsRowExact D) (hC : IsSquareComm D) :
    Nat.card ↥D.sMap.ker ≤ Nat.card ↥D.globRes.ker :=
  Nat.card_le_card_of_injective (snakeKerLift D hC) (injective_snakeKerLift D hE hC)

private def snakeLiftSubgroup {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) : AddSubgroup I :=
  ((QuotientAddGroup.mk' D.globRes.range).comp D.iInc).ker

private theorem mem_globRange_of_lift {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) (m : ↥(snakeLiftSubgroup D)) :
    D.iInc m.1 ∈ D.globRes.range :=
  (QuotientAddGroup.eq_zero_iff (D.iInc m.1)).mp m.2

private noncomputable def snakeLiftChoice {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) (m : ↥(snakeLiftSubgroup D)) : M₁ :=
  Classical.choose (mem_globRange_of_lift D m)

private theorem globRes_snakeLiftChoice {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) (m : ↥(snakeLiftSubgroup D)) :
    D.globRes (snakeLiftChoice D m) = D.iInc m.1 :=
  Classical.choose_spec (mem_globRange_of_lift D m)

private theorem locN_snakeLiftChoice_mem {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H)
    (hE : IsRowExact D) (hC : IsSquareComm D) (m : ↥(snakeLiftSubgroup D)) :
    D.locN (snakeLiftChoice D m) ∈ D.locRes.ker := by
  have h2 : (D.locRes.comp D.locN) (snakeLiftChoice D m) =
      (D.locInf.comp D.globRes) (snakeLiftChoice D m) := by rw [hC.2]
  simp only [AddMonoidHom.comp_apply] at h2
  have hi : D.iInc m.1 ∈ D.locInf.ker := by
    rw [← hE.2.2.2]
    exact ⟨m.1, rfl⟩
  rw [AddMonoidHom.mem_ker, h2, globRes_snakeLiftChoice D m]
  exact hi

private noncomputable def snakeConnMap {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) (hE : IsRowExact D) (hC : IsSquareComm D) :
    ↥(snakeLiftSubgroup D) →+ (↥D.locRes.ker ⧸ (snakeLocLink D hC).range) where
  toFun m := QuotientAddGroup.mk' (snakeLocLink D hC).range
    ⟨D.locN (snakeLiftChoice D m), locN_snakeLiftChoice_mem D hE hC m⟩
  map_zero' := by
    have hu0 : snakeLiftChoice D 0 ∈ D.globRes.ker := by
      rw [AddMonoidHom.mem_ker, globRes_snakeLiftChoice D 0]
      exact map_zero D.iInc
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨⟨snakeLiftChoice D 0, hu0⟩, rfl⟩
  map_add' x y := by
    have hdiff : snakeLiftChoice D x + snakeLiftChoice D y - snakeLiftChoice D (x + y) ∈
        D.globRes.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, map_add]
      rw [globRes_snakeLiftChoice D x, globRes_snakeLiftChoice D y]
      rw [globRes_snakeLiftChoice D (x + y), AddSubgroup.coe_add, map_add, sub_self]
    rw [← map_add]
    apply QuotientAddGroup.eq.mpr
    refine ⟨⟨snakeLiftChoice D x + snakeLiftChoice D y - snakeLiftChoice D (x + y), hdiff⟩, ?_⟩
    ext
    simp only [snakeLocLink, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddSubgroup.coe_add,
      NegMemClass.coe_neg, map_sub, map_add]
    abel

private theorem ker_snakeConnMap {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) (hE : IsRowExact D) (hC : IsSquareComm D) :
    (snakeConnMap D hE hC).ker = D.sMap.range.addSubgroupOf (snakeLiftSubgroup D) := by
  ext m
  constructor
  · intro hm
    change m.1 ∈ D.sMap.range
    have hm0 : snakeConnMap D hE hC m = 0 := hm
    rcases (QuotientAddGroup.eq_zero_iff _).mp hm0 with ⟨z, hz⟩
    have hloc_eq : D.locN z.1 = D.locN (snakeLiftChoice D m) := congrArg Subtype.val hz
    have hker : snakeLiftChoice D m - z.1 ∈ D.locN.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hloc_eq, sub_self]
    rw [← hE.2.1] at hker
    rcases hker with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    apply hE.2.2.1
    have h1 : (D.iInc.comp D.sMap) s = (D.globRes.comp D.sInc) s := by rw [hC.1]
    simp only [AddMonoidHom.comp_apply] at h1
    rw [h1, hs, map_sub, globRes_snakeLiftChoice D m, z.2, sub_zero]
  · intro hm
    have hms : m.1 ∈ D.sMap.range := hm
    rcases hms with ⟨s, hs⟩
    have h1 : (D.globRes.comp D.sInc) s = (D.iInc.comp D.sMap) s := by rw [hC.1]
    simp only [AddMonoidHom.comp_apply] at h1
    have hdiff : snakeLiftChoice D m - D.sInc s ∈ D.globRes.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, globRes_snakeLiftChoice D m, h1, hs, sub_self]
    have hs_loc : D.locN (D.sInc s) = 0 := by
      have hmem_ker : D.sInc s ∈ D.locN.ker := by
        rw [← hE.2.1]
        exact ⟨s, rfl⟩
      exact hmem_ker
    rw [AddMonoidHom.mem_ker]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨⟨snakeLiftChoice D m - D.sInc s, hdiff⟩, ?_⟩
    ext
    simp only [snakeLocLink, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sub, hs_loc, sub_zero]

/-- Finiteness and unconditional Snake-Lemma bound on `I ⧸ D.sMap.range`, valid without assuming
finiteness of `S` or `I`. -/
theorem card_snakeCoker_le {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H)
    [Finite ↥D.locRes.ker] [Finite (M₂ ⧸ D.globRes.range)]
    (hE : IsRowExact D) (hC : IsSquareComm D) :
    Finite (I ⧸ D.sMap.range) ∧
      Nat.card (I ⧸ D.sMap.range) ≤
        Nat.card ↥D.locRes.ker * Nat.card (M₂ ⧸ D.globRes.range) := by
  let M := snakeLiftSubgroup D
  let qMap := (QuotientAddGroup.mk' D.globRes.range).comp D.iInc
  have hRM : D.sMap.range ≤ M := by
    rintro _ ⟨s, rfl⟩
    have h1 : (D.iInc.comp D.sMap) s = (D.globRes.comp D.sInc) s := by rw [hC.1]
    simp only [AddMonoidHom.comp_apply] at h1
    change (QuotientAddGroup.mk' D.globRes.range) (D.iInc (D.sMap s)) = 0
    rw [h1]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨D.sInc s, rfl⟩
  let eM : (I ⧸ M) ≃+ ↥qMap.range := QuotientAddGroup.quotientKerEquivRange qMap
  have hinjM : Function.Injective (fun x : I ⧸ M => (eM x).1) :=
    Subtype.val_injective.comp eM.injective
  have hfinM : Finite (I ⧸ M) := Finite.of_injective _ hinjM
  have hposM : 0 < M.index := by
    rw [AddSubgroup.index_eq_card]
    exact @Nat.card_pos (I ⧸ M) _ hfinM
  have hleM : M.index ≤ Nat.card (M₂ ⧸ D.globRes.range) := by
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_le_card_of_injective _ hinjM
  let conn := snakeConnMap D hE hC
  let Qloc := ↥D.locRes.ker ⧸ (snakeLocLink D hC).range
  have hfinQ : Finite Qloc :=
    Finite.of_surjective _ (QuotientAddGroup.mk'_surjective (snakeLocLink D hC).range)
  let eR : (↥M ⧸ conn.ker) ≃+ ↥conn.range := QuotientAddGroup.quotientKerEquivRange conn
  have hinjR : Function.Injective (fun x : ↥M ⧸ conn.ker => (eR x).1) :=
    Subtype.val_injective.comp eR.injective
  have hfinR : Finite (↥M ⧸ conn.ker) := Finite.of_injective _ hinjR
  have hrel_eq : D.sMap.range.relIndex M = Nat.card (↥M ⧸ conn.ker) := by
    change (D.sMap.range.addSubgroupOf M).index = Nat.card (↥M ⧸ conn.ker)
    rw [← ker_snakeConnMap D hE hC, AddSubgroup.index_eq_card]
  have hposR : 0 < D.sMap.range.relIndex M := by
    rw [hrel_eq]
    exact @Nat.card_pos (↥M ⧸ conn.ker) _ hfinR
  have hleR : D.sMap.range.relIndex M ≤ Nat.card ↥D.locRes.ker := by
    rw [hrel_eq]
    calc Nat.card (↥M ⧸ conn.ker)
        ≤ Nat.card Qloc := @Nat.card_le_card_of_injective _ _ hfinQ _ hinjR
      _ ≤ Nat.card ↥D.locRes.ker :=
          Nat.card_le_card_of_surjective _ (QuotientAddGroup.mk'_surjective _)
  have hind : D.sMap.range.relIndex M * M.index = Nat.card (I ⧸ D.sMap.range) := by
    rw [AddSubgroup.relIndex_mul_index hRM, AddSubgroup.index_eq_card]
  have hfinI : Finite (I ⧸ D.sMap.range) := by
    apply Nat.finite_of_card_ne_zero
    rw [← hind]
    exact Nat.ne_of_gt (Nat.mul_pos hposR hposM)
  refine ⟨hfinI, ?_⟩
  rw [← hind]
  exact Nat.mul_le_mul hleR hleM

/-- Sharp local cokernel bound `Nat.card (I ⧸ D.sMap.range) ≤ Nat.card ↥D.locRes.ker` when
`D.globRes` is surjective (as holds for `Γ_n ≃ ℤ_p` where `H^2(Γ_n, -) = 0`). -/
theorem card_snakeCoker_of_surj {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) [Finite ↥D.locRes.ker]
    (hE : IsRowExact D) (hC : IsSquareComm D) (hSurj : Function.Surjective D.globRes) :
    Finite (I ⧸ D.sMap.range) ∧
      Nat.card (I ⧸ D.sMap.range) ≤ Nat.card ↥D.locRes.ker := by
  have htop : D.globRes.range = ⊤ := AddMonoidHom.range_eq_top.mpr hSurj
  have hidx : D.globRes.range.index = 1 := AddSubgroup.index_eq_one.mpr htop
  rw [AddSubgroup.index_eq_card] at hidx
  have hfinG : Finite (M₂ ⧸ D.globRes.range) := by
    apply Nat.finite_of_card_ne_zero
    omega
  have hboth := @card_snakeCoker_le S I M₁ M₂ L H _ _ _ _ _ _ D _ hfinG hE hC
  refine ⟨hboth.1, ?_⟩
  have hle := hboth.2
  rw [hidx, mul_one] at hle
  exact hle

/-- Strict positivity and exact six-term Snake-Lemma multiplicative Euler-characteristic identity
when `D.globRes` is surjective and `D.locN` surjects onto `D.locRes.ker`. -/
theorem snake_euler_identity {S I M₁ M₂ L H : Type*} [AddCommGroup S] [AddCommGroup I]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup L] [AddCommGroup H]
    (D : SelmerSnakeDiagram S I M₁ M₂ L H) [Finite ↥D.globRes.ker] [Finite ↥D.locRes.ker]
    (hE : IsRowExact D) (hC : IsSquareComm D) (hSurj : Function.Surjective D.globRes)
    (hLocSurj : ∀ u : L, u ∈ D.locRes.ker → u ∈ D.locN.range) :
    0 < Nat.card ↥D.globRes.ker * Nat.card (I ⧸ D.sMap.range) ∧
      Nat.card ↥D.globRes.ker * Nat.card (I ⧸ D.sMap.range) =
        Nat.card ↥D.sMap.ker * Nat.card ↥D.locRes.ker := by
  have hfinC : Finite (I ⧸ D.sMap.range) := (card_snakeCoker_of_surj D hE hC hSurj).1
  have hpos : 0 < Nat.card ↥D.globRes.ker * Nat.card (I ⧸ D.sMap.range) :=
    Nat.mul_pos Nat.card_pos (@Nat.card_pos (I ⧸ D.sMap.range) _ hfinC)
  refine ⟨hpos, ?_⟩
  have hMtop : snakeLiftSubgroup D = ⊤ := by
    ext y
    simp only [AddSubgroup.mem_top, iff_true]
    change (QuotientAddGroup.mk' D.globRes.range) (D.iInc y) = 0
    rcases hSurj (D.iInc y) with ⟨u, hu⟩
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨u, hu⟩
  let conn := snakeConnMap D hE hC
  have hconn_surj : Function.Surjective conn := by
    intro q
    rcases QuotientAddGroup.mk'_surjective (snakeLocLink D hC).range q with ⟨v, rfl⟩
    rcases hLocSurj v.1 v.2 with ⟨u, hu⟩
    have hm2 : D.globRes u ∈ D.locInf.ker := by
      have h2 : (D.locInf.comp D.globRes) u = (D.locRes.comp D.locN) u := by rw [hC.2]
      simp only [AddMonoidHom.comp_apply] at h2
      rw [AddMonoidHom.mem_ker, h2, hu]
      exact v.2
    rw [← hE.2.2.2] at hm2
    rcases hm2 with ⟨y, hy⟩
    have hyM : y ∈ snakeLiftSubgroup D := by
      rw [hMtop]
      trivial
    let m : ↥(snakeLiftSubgroup D) := ⟨y, hyM⟩
    refine ⟨m, ?_⟩
    have hdiff : u - snakeLiftChoice D m ∈ D.globRes.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, globRes_snakeLiftChoice D m, hy, sub_self]
    apply QuotientAddGroup.eq.mpr
    refine ⟨⟨u - snakeLiftChoice D m, hdiff⟩, ?_⟩
    ext
    simp only [snakeLocLink, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddSubgroup.coe_add,
      NegMemClass.coe_neg, map_sub, hu]
    abel
  have hRM : D.sMap.range ≤ snakeLiftSubgroup D := by
    rw [hMtop]
    exact le_top
  have hidxM : (snakeLiftSubgroup D).index = 1 := AddSubgroup.index_eq_one.mpr hMtop
  have hcoker_eq : Nat.card (I ⧸ D.sMap.range) =
      Nat.card (↥D.locRes.ker ⧸ (snakeLocLink D hC).range) := by
    have hind := AddSubgroup.relIndex_mul_index hRM
    rw [hidxM, mul_one, AddSubgroup.index_eq_card] at hind
    rw [← hind]
    change (D.sMap.range.addSubgroupOf (snakeLiftSubgroup D)).index = _
    rw [← ker_snakeConnMap D hE hC, AddSubgroup.index_eq_card]
    let eC := QuotientAddGroup.quotientKerEquivRange conn
    have hrng : conn.range = ⊤ := AddMonoidHom.range_eq_top.mpr hconn_surj
    let eTop : ↥conn.range ≃+ (↥D.locRes.ker ⧸ (snakeLocLink D hC).range) :=
      { toFun := fun x => x.1
        invFun := fun y => ⟨y, by
          rw [hrng]
          trivial⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    exact Nat.card_congr (eC.trans eTop).toEquiv
  let Lnk := snakeLocLink D hC
  have h1 : Nat.card ↥Lnk.ker * Nat.card ↥Lnk.range = Nat.card ↥D.globRes.ker := by
    have h := AddSubgroup.card_mul_index Lnk.ker
    rw [AddSubgroup.index_eq_card] at h
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange Lnk).toEquiv]
    exact h
  have h2 : Nat.card ↥Lnk.range * Nat.card (↥D.locRes.ker ⧸ Lnk.range) =
      Nat.card ↥D.locRes.ker := by
    have h := AddSubgroup.card_mul_index Lnk.range
    rwa [AddSubgroup.index_eq_card] at h
  have hker_eq : Nat.card ↥D.sMap.ker = Nat.card ↥Lnk.ker :=
    Nat.card_congr (snakeKerEquiv D hE hC).toEquiv
  rw [hcoker_eq, ← h1, hker_eq, ← h2]
  ring

/-! ### Finite `p`-Primary Cyclotomic Layer Realizations (`ZMod (p ^ m)`) -/

/-- Pro-cyclic layer-`n` coboundary `x ↦ (γ ^ (p ^ n) - 1) * x` on `ZMod (p ^ m)` attached to
a Galois/Frobenius unit `γ ∈ (ZMod (p ^ m))ˣ`. -/
def gammaCoboundary (p m : ℕ) (γ : (ZMod (p ^ m))ˣ) (n : ℕ) :
    ZMod (p ^ m) →+ ZMod (p ^ m) where
  toFun x := (((γ ^ (p ^ n) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) - 1) * x
  map_zero' := mul_zero _
  map_add' x y := mul_add _ x y

/-- Pointwise evaluation of `gammaCoboundary`. -/
@[scoped simp]
theorem gammaCoboundary_apply (p m : ℕ) (γ : (ZMod (p ^ m))ˣ) (n : ℕ) (x : ZMod (p ^ m)) :
    gammaCoboundary p m γ n x =
      (((γ ^ (p ^ n) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) - 1) * x :=
  rfl

/-- Fixed-point characterization of `(gammaCoboundary p m γ n).ker` as `Γ_n`-invariants. -/
theorem mem_gammaCoboundary_ker {p m : ℕ} (γ : (ZMod (p ^ m))ˣ) (n : ℕ) (x : ZMod (p ^ m)) :
    x ∈ (gammaCoboundary p m γ n).ker ↔
      ((γ ^ (p ^ n) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * x = x := by
  rw [AddMonoidHom.mem_ker, gammaCoboundary_apply, sub_mul, one_mul, sub_eq_zero]

/-- Equality of `H^1` cokernel and `H^0` kernel orders for `gammaCoboundary` on `ZMod (p ^ m)`
when `0 < p` (unit Herbrand quotient on finite `p`-primary modules). -/
theorem card_coker_eq_ker_gamma {p m : ℕ} (hp : 0 < p) (γ : (ZMod (p ^ m))ˣ) (n : ℕ) :
    Nat.card (ZMod (p ^ m) ⧸ (gammaCoboundary p m γ n).range) =
      Nat.card ↥(gammaCoboundary p m γ n).ker := by
  have hnz : NeZero (p ^ m) := ⟨Nat.ne_of_gt (pow_pos hp m)⟩
  let f := gammaCoboundary p m γ n
  have hfin : Finite (ZMod (p ^ m)) := @Finite.of_fintype (ZMod (p ^ m)) (@ZMod.fintype (p ^ m) hnz)
  have hfinR : Finite ↥f.range := @Subtype.finite _ hfin _
  have hposR : 0 < Nat.card ↥f.range := @Nat.card_pos ↥f.range _ hfinR
  have h1 : Nat.card ↥f.ker * Nat.card ↥f.range = Nat.card (ZMod (p ^ m)) := by
    have h := AddSubgroup.card_mul_index f.ker
    rw [AddSubgroup.index_eq_card] at h
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
    exact h
  have h2 : Nat.card ↥f.range * Nat.card (ZMod (p ^ m) ⧸ f.range) =
      Nat.card (ZMod (p ^ m)) := by
    have h := AddSubgroup.card_mul_index f.range
    rwa [AddSubgroup.index_eq_card] at h
  have heq : Nat.card ↥f.range * Nat.card (ZMod (p ^ m) ⧸ f.range) =
      Nat.card ↥f.range * Nat.card ↥f.ker := by
    rw [h2, mul_comm, h1]
  exact Nat.eq_of_mul_eq_mul_left hposR heq

/-- Iterated Fermat identity `x ^ (p ^ n) = x` in the prime field `ZMod p`. -/
theorem pow_prime_pow_zmod {p : ℕ} [Fact p.Prime] (x : ZMod p) (n : ℕ) :
    x ^ (p ^ n) = x := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

/-- Unit criterion in `ZMod (p ^ m)` (`1 ≤ m`) via nonvanishing modulo `p`. -/
theorem isUnit_zmod_pow_iff {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (z : ZMod (p ^ m)) :
    IsUnit z ↔ ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hnz : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let k : ℕ := z.val
  have hz : (k : ZMod (p ^ m)) = z := @ZMod.natCast_zmod_val (p ^ m) hnz z
  let φ : ZMod (p ^ m) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  have hcast : φ z = (k : ZMod p) := by
    rw [← hz]
    exact map_natCast φ k
  change IsUnit z ↔ φ z ≠ 0
  rw [hcast, ← hz, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < m)]
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, Ne, ZMod.natCast_eq_zero_iff]

/-- Fermat-lifting non-anomalous persistence: if `γ - 1` is a unit in `ZMod (p ^ m)` (`1 ≤ m`),
then `γ ^ (p ^ n) - 1` remains a unit in `ZMod (p ^ m)` at every cyclotomic layer `n : ℕ`. -/
theorem isUnit_gammaPow_sub_one {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    {γ : (ZMod (p ^ m))ˣ} (hγ : IsUnit ((γ : ZMod (p ^ m)) - 1)) (n : ℕ) :
    IsUnit (((γ ^ (p ^ n) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) - 1) := by
  rw [isUnit_zmod_pow_iff hm] at hγ ⊢
  let φ : ZMod (p ^ m) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  change φ (((γ ^ (p ^ n) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) - 1) ≠ 0
  rw [map_sub, map_one, Units.val_pow_eq_pow_val, map_pow, pow_prime_pow_zmod (φ γ) n,
    ← map_one φ, ← map_sub]
  exact hγ

/-- Bijectivity of `gammaCoboundary p m γ n` across all layers `n : ℕ` for any non-anomalous
unit `γ` (`IsUnit (γ - 1)`). -/
theorem bijective_gamma_nonAnom {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    {γ : (ZMod (p ^ m))ˣ} (hγ : IsUnit ((γ : ZMod (p ^ m)) - 1)) (n : ℕ) :
    Function.Bijective (gammaCoboundary p m γ n) := by
  rcases isUnit_gammaPow_sub_one hm hγ n with ⟨u, hu⟩
  refine ⟨?_, ?_⟩
  · intro x y hxy
    simp only [gammaCoboundary_apply, ← hu] at hxy
    have hmul := congrArg (fun z : ZMod (p ^ m) => (↑u⁻¹ : ZMod (p ^ m)) * z) hxy
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using hmul
  · intro y
    refine ⟨(↑u⁻¹ : ZMod (p ^ m)) * y, ?_⟩
    simp only [gammaCoboundary_apply, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

/-- Vanishing of both `H^0(Γ_n, -)` and `H^1(Γ_n, -)` on `ZMod (p ^ m)` (`1 ≤ m`) across all
layers `n : ℕ` when `IsUnit (γ - 1)` holds. -/
theorem ker_gamma_bot_of_nonAnom {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    {γ : (ZMod (p ^ m))ˣ} (hγ : IsUnit ((γ : ZMod (p ^ m)) - 1)) (n : ℕ) :
    (gammaCoboundary p m γ n).ker = ⊥ ∧
      Nat.card (ZMod (p ^ m) ⧸ (gammaCoboundary p m γ n).range) = 1 := by
  have hp : p.Prime := Fact.out
  have hbij := bijective_gamma_nonAnom hm hγ n
  have hker : (gammaCoboundary p m γ n).ker = ⊥ := (AddMonoidHom.ker_eq_bot_iff _).mpr hbij.1
  refine ⟨hker, ?_⟩
  rw [card_coker_eq_ker_gamma hp.pos γ n]
  exact AddSubgroup.card_eq_one.mpr hker

/-- Truncated cyclotomic torsion order `p ^ min (n + 1) e` at layer `n` for exponent `e ≥ 1`. -/
def layerTorsionOrder (p e n : ℕ) : ℕ :=
  p ^ min (n + 1) e

/-- Strict nontriviality `1 < layerTorsionOrder p e n` whenever `2 ≤ p` and `1 ≤ e`. -/
theorem one_lt_layerTorsion {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) (n : ℕ) :
    1 < layerTorsionOrder p e n := by
  rw [layerTorsionOrder]
  have hmin : 0 < min (n + 1) e := by omega
  exact Nat.one_lt_pow (Nat.ne_of_gt hmin) (by omega : 1 < p)

/-- Exact cardinality `Nat.card (ZMod (layerTorsionOrder p e n)) = p ^ min (n + 1) e`. -/
@[scoped simp]
theorem card_zmod_layerTorsion (p e n : ℕ) :
    Nat.card (ZMod (layerTorsionOrder p e n)) = p ^ min (n + 1) e :=
  Nat.card_zmod _

/-- Uniform upper bound `Nat.card (ZMod (layerTorsionOrder p e n)) ≤ p ^ e` for all `n : ℕ`. -/
theorem card_layerTorsion_le {p : ℕ} (hp : 1 ≤ p) (e n : ℕ) :
    Nat.card (ZMod (layerTorsionOrder p e n)) ≤ p ^ e := by
  rw [card_zmod_layerTorsion]
  exact Nat.pow_le_pow_right hp (min_le_right (n + 1) e)

/-- Stabilization `Nat.card (ZMod (layerTorsionOrder p e n)) = p ^ e` once `e ≤ n`. -/
theorem card_layerTorsion_of_le (p e n : ℕ) (hen : e ≤ n) :
    Nat.card (ZMod (layerTorsionOrder p e n)) = p ^ e := by
  rw [card_zmod_layerTorsion]
  have hmin : min (n + 1) e = e := by omega
  rw [hmin]

/-- Canonical ring transition homomorphism from layer `n + 1` to layer `n`. -/
def layerTransitionHom (p e n : ℕ) :
    ZMod (layerTorsionOrder p e (n + 1)) →+* ZMod (layerTorsionOrder p e n) :=
  ZMod.castHom (Nat.pow_dvd_pow p (by omega : min (n + 1) e ≤ min (n + 2) e))
    (ZMod (layerTorsionOrder p e n))

/-- Surjectivity of `layerTransitionHom p e n` across all layers `n : ℕ`. -/
theorem surjective_layerTransition (p e n : ℕ) :
    Function.Surjective (layerTransitionHom p e n) :=
  ZMod.castHom_surjective _

end PaperLib.NumberTheory.EulerSystems.LocalKernelBounded
