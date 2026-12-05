/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Reductive.CartanDecomposition
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Basic
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Frobenius
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Instances.Matrix
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.RepresentationTheory.Subrepresentation

/-! # Moy-Prasad Depth-Zero Jacquet Injectivity and Parahoric Bernstein-Block Support
Depth-zero Jacquet injectivity and parahoric Bernstein-block support for smooth representations of
`p`-adic reductive groups, instantiated unconditionally to `GL_n(F)` (Moy--Prasad 1994, Bernstein
1984, Morris 1993). -/
public section
open Matrix ValuativeRel IsNonarchimedeanLocalField _root_.Representation
open scoped Topology Pointwise
namespace PaperLib.RepresentationTheory.Reductive.Jacquet
/-! ### Section 1: Iwahori Factorization and Product Averaging -/
section ProductAveraging
variable {k G V : Type*} [Field k] [CharZero k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommGroup V] [Module k V]
/-- If `K = A · B` with `A ≤ H` compact open and `B ≤ K` fixing `w`, `e_K(w) = e_A(w)`. -/
theorem smoothAverage_eq_of_subgroup_mul_eq (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (H : Subgroup G) (A : OpenSubgroup H)
    (hA : IsCompact (A : Set H)) (hAK : ∀ a ∈ A, (a : G) ∈ K) (B : Subgroup G)
    (hAB : ∀ k ∈ K, ∃ a ∈ A, ∃ b ∈ B, k = (a : G) * b) {w : V} (hw : ∀ b ∈ B, ρ b w = w) :
    smoothAverage ρ hρ K hK w = smoothAverage (ρ.comp H.subtype) (hρ.comp_subtype H) A hA w := by
  classical
  let ρH := ρ.comp H.subtype; have hρH := hρ.comp_subtype H; let z := smoothAverage ρ hρ K hK w
  have hzA : z ∈ invariants (ρH.comp A.toSubgroup.subtype) :=
    fun a ↦ smoothAverage_mem_invariants ρ hρ K hK w ⟨(a.1 : G), hAK a.1 a.2⟩
  obtain ⟨U₀, hU₀⟩ := isSmooth_iff.mp hρ w
  let U₀K := U₀.comap K.toSubgroup.subtype continuous_subtype_val
  let N := U₀K.toSubgroup.normalCore; have : N.Normal := Subgroup.normalCore_normal U₀K.toSubgroup
  have : N.FiniteIndex := finiteIndex_of_isOpen_subgroup hK N
    (isOpen_normalCore_of_isOpen_subgroup hK U₀K.toSubgroup U₀K.isOpen)
  let _ : Fintype (K.toSubgroup ⧸ N) := Fintype.ofFinite _
  have hwN : w ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype) :=
    fun n ↦ hU₀ n.1.1 (Subgroup.normalCore_le U₀K.toSubgroup n.2)
  have hz_sub : z - w ∈ Coinvariants.ker (ρH.comp A.toSubgroup.subtype) := by
    rw [show z - w = (Fintype.card (K.toSubgroup ⧸ N) : k)⁻¹ • ∑ q : K.toSubgroup ⧸ N,
        (((quotientToInvariants (ρ.comp K.toSubgroup.subtype) N q ⟨w, hwN⟩ :
          invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype)) : V) - w) by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
        smul_sub, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
      exact congrArg (· - w) (smoothAverage_eq_of_fintype_quotient ρ hρ K hK N hwN)]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ ↦ ?_)
    induction q using QuotientGroup.induction_on with | H x => ?_
    obtain ⟨a, ha, b, hb, hx⟩ := hAB x.1 x.2; change ρ x.1 w - w ∈ Coinvariants.ker _
    rw [hx, map_mul, mul_apply_eq_comp, hw b hb]
    exact Coinvariants.sub_mem_ker (ρ := ρH.comp A.toSubgroup.subtype) ⟨a, ha⟩ w
  have h0 : smoothAverage ρH hρH A hA (z - w) = 0 :=
    LinearMap.mem_ker.mp ((ker_smoothAverage ρH hρH A hA).symm ▸ hz_sub)
  rwa [map_sub, smoothAverage_eq_self_of_mem ρH hρH A hA hzA, sub_eq_zero] at h0
end ProductAveraging
section IwahoriDecomposition
variable {k G M V : Type*} [Group G] [TopologicalSpace G] [Group M]
/-- Compact open Iwahori decomposition `K = K^+ · K^M · K^-` relative to `(P, π)`. -/
structure ParahoricIwahoriDecomposition (P : Subgroup G) (π : P →* M) where
  /-- Ambient compact open subgroup `K ≤ G`. -/ K : OpenSubgroup G
  isCompact_K : IsCompact (K : Set G)
  /-- Compact open factor `K^+ ≤ N`. -/ KPos : OpenSubgroup (unipotentRad P π)
  isCompact_KPos : IsCompact (KPos : Set (unipotentRad P π))
  KPos_le : ∀ n ∈ KPos, (n : G) ∈ K
  /-- Levi factor `K^M ≤ P`. -/ KM : Subgroup P
  KM_le : ∀ m ∈ KM, (m : G) ∈ K
  /-- Opposite unipotent factor `K^- ≤ K`. -/ KNeg : Subgroup G
  KNeg_le : KNeg ≤ K.toSubgroup
  factor_eq : ∀ k ∈ K, ∃ n ∈ KPos, ∃ m ∈ KM, ∃ y ∈ KNeg, k = (n : G) * (m : G) * y

/-- The projected compact Levi subgroup `K_M = π(K^M) ≤ M`. -/
@[expose] def ParahoricIwahoriDecomposition.leviSubgroup {P : Subgroup G} {π : P →* M}
    (D : ParahoricIwahoriDecomposition P π) : Subgroup M := D.KM.map π

/-- Membership characterization for `ParahoricIwahoriDecomposition.leviSubgroup`. -/
@[grind =] theorem ParahoricIwahoriDecomposition.mem_leviSubgroup_iff {P : Subgroup G} {π : P →* M}
    (D : ParahoricIwahoriDecomposition P π) {m : M} :
    m ∈ D.leviSubgroup ↔ ∃ p ∈ D.KM, π p = m := Subgroup.mem_map

/-- A contracting central Levi element `a ∈ P` for `ParahoricIwahoriDecomposition`. -/
structure ContractingLeviElement {P : Subgroup G} {π : P →* M}
    (D : ParahoricIwahoriDecomposition P π) where
  /-- Strictly contracting element `a ∈ P`. -/ elem : P
  central_KM : ∀ m ∈ D.KM, elem * m = m * elem
  contract_KNeg : ∀ y ∈ D.KNeg, (elem : G)⁻¹ * y * (elem : G) ∈ D.KNeg
  contract_KPos : ∀ n : unipotentRad P π, n ∈ D.KPos →
    (⟨(elem : G) * (n : G) * (elem : G)⁻¹, conj_mem_unipotentRad elem n.2⟩ : _) ∈ D.KPos
  exhaust_unip : ∀ n : unipotentRad P π, ∃ r : ℕ,
    (⟨((elem ^ r : P) : G) * (n : G) * (((elem ^ r : P) : G))⁻¹,
      conj_mem_unipotentRad (elem ^ r) n.2⟩ : _) ∈ D.KPos
section ContractingHelpers
variable {P : Subgroup G} {π : P →* M}
private def unipConjHom (p : P) : unipotentRad P π →* unipotentRad P π :=
  ⟨⟨fun n ↦ ⟨(p : G) * (n : G) * (p : G)⁻¹, conj_mem_unipotentRad p n.2⟩,
    Subtype.ext (by simp)⟩, fun _ _ ↦ Subtype.ext (by simp [mul_assoc])⟩

omit [TopologicalSpace G] in
private lemma unipConjHom_inv (p : P) (n : unipotentRad P π) :
    unipConjHom p (unipConjHom p⁻¹ n) = n :=
  Subtype.ext <| by change (p : G) * ((p : G)⁻¹ * (n : G) * (p : G)⁻¹⁻¹) * (p : G)⁻¹ = _; group
variable [IsTopologicalGroup G]
private lemma continuous_unipConjHom (p : P) : Continuous (unipConjHom (π := π) p) :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

private lemma isCompact_comap_unipConjHom (p : P) (A : OpenSubgroup (unipotentRad P π))
    (hA : IsCompact (A : Set (unipotentRad P π))) :
    IsCompact ((A.comap (unipConjHom p) (continuous_unipConjHom p)) : Set (unipotentRad P π)) :=
  (show ((A.comap (unipConjHom p) (continuous_unipConjHom p)) : Set (unipotentRad P π)) =
      unipConjHom p⁻¹ '' (A : Set (unipotentRad P π)) by
    ext n; refine ⟨fun hn ↦ ⟨unipConjHom p n, hn, by
        simpa [inv_inv] using unipConjHom_inv (π := π) p⁻¹ n⟩,
      fun ⟨m, hm, hmn⟩ ↦ by subst hmn; change unipConjHom p (unipConjHom p⁻¹ m) ∈ A
                            rwa [unipConjHom_inv]⟩) ▸ hA.image (continuous_unipConjHom p⁻¹)
section
variable {D : ParahoricIwahoriDecomposition P π} (C : ContractingLeviElement D)
/-- The `r`-th expanded compact open unipotent subgroup `a⁻ʳ K^+ aʳ` inside `unipotentRad P π`. -/
noncomputable def ContractingLeviElement.expandedUnip (r : ℕ) : OpenSubgroup (unipotentRad P π) :=
  D.KPos.comap (unipConjHom (C.elem ^ r)) (continuous_unipConjHom (C.elem ^ r))

/-- Membership characterization for `ContractingLeviElement.expandedUnip`. -/
@[simp, grind =] theorem ContractingLeviElement.mem_expandedUnip_iff (r : ℕ)
    (n : unipotentRad P π) : n ∈ C.expandedUnip r ↔
      (⟨((C.elem ^ r : P) : G) * (n : G) * (((C.elem ^ r : P) : G))⁻¹,
        conj_mem_unipotentRad (C.elem ^ r) n.2⟩ : unipotentRad P π) ∈ D.KPos := Iff.rfl

/-- Every expanded unipotent subgroup `C.expandedUnip r` is compact. -/
theorem ContractingLeviElement.isCompact_expandedUnip (r : ℕ) :
    IsCompact (C.expandedUnip r : Set (unipotentRad P π)) :=
  isCompact_comap_unipConjHom (C.elem ^ r) D.KPos D.isCompact_KPos

/-- The expanded unipotent subgroups `C.expandedUnip r` are monotone increasing in `r`. -/
theorem ContractingLeviElement.expandedUnip_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    C.expandedUnip r₁ ≤ C.expandedUnip r₂ := by
  induction h with | refl => exact le_rfl | @step m _ ih =>
    refine ih.trans fun n hn ↦ ?_; change unipConjHom (C.elem ^ (m + 1)) n ∈ D.KPos
    rw [show unipConjHom (π := π) (C.elem ^ (m + 1)) n = unipConjHom C.elem
      (unipConjHom (C.elem ^ m) n) from Subtype.ext (by simp [unipConjHom, pow_succ', mul_assoc])]
    exact C.contract_KPos _ hn

/-- The expanded unipotent subgroups `C.expandedUnip r` cover all of `unipotentRad P π`. -/
theorem ContractingLeviElement.iUnion_expandedUnip :
    (⋃ r : ℕ, (C.expandedUnip r : Set (unipotentRad P π))) = Set.univ := by
  ext n; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact C.exhaust_unip n
end
/-- Averaging over `K` on a vector fixed by `K^M` and `K^-` reduces to averaging over `K^+`. -/
theorem smoothAverage_iwahori_of_fixed_KM_KNeg [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    (D : ParahoricIwahoriDecomposition P π) {ρ : Representation k G V} (hρ : ρ.IsSmooth) {w : V}
    (hM : ∀ m ∈ D.KM, ρ (m : G) w = w) (hNeg : ∀ y ∈ D.KNeg, ρ y w = w) :
    smoothAverage ρ hρ D.K D.isCompact_K w = smoothAverage (ρ.comp (unipotentRad P π).subtype)
      (hρ.comp_subtype _) D.KPos D.isCompact_KPos w :=
  smoothAverage_eq_of_subgroup_mul_eq ρ hρ D.K D.isCompact_K (unipotentRad P π) D.KPos
    D.isCompact_KPos D.KPos_le (D.KM.map P.subtype ⊔ D.KNeg) (fun x hx ↦
      let ⟨n, hn, m, hm, y, hy, h⟩ := D.factor_eq x hx
      ⟨n, hn, (m : G) * y, Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨m, hm, rfl⟩)
        (Subgroup.mem_sup_right hy), h.trans (mul_assoc _ _ _)⟩)
    (sup_le (by rintro _ ⟨m, hm, rfl⟩; exact hM m hm) hNeg : _ ≤ ρ.stabilizerSubgroup w)
end ContractingHelpers
end IwahoriDecomposition
/-! ### Section 2: Moy-Prasad Depth-Zero Jacquet Injectivity -/
section MoyPrasadInjectivity
variable {k G M V V₁ V₂ : Type*} [Field k] [Group G] [TopologicalSpace G] [Group M]
  [AddCommGroup V] [Module k V] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  {P : Subgroup G} {π : P →* M}
section
variable (D : ParahoricIwahoriDecomposition P π) (hπ : Function.Surjective π) (δ : M →* kˣ)
  (hδ : ∀ m ∈ D.KM, δ (π m) = 1)
/-- The canonical projection `V^K → (r_{P,δ}(V))^{K_M}`. -/
@[expose] noncomputable def parahoricJacquetMap (ρ : Representation k G V) :
    invariants (ρ.comp D.K.toSubgroup.subtype) →ₗ[k]
      invariants ((jacquet P π hπ δ ρ).comp D.leviSubgroup.subtype) :=
  ⟨⟨fun v ↦ ⟨Coinvariants.mk _ v.1, by
      rintro ⟨_, ⟨m, hm, rfl⟩⟩; change jacquet P π hπ δ ρ (π m) (Coinvariants.mk _ v.1) = _
      have hfix : ρ (m : G) v.1 = v.1 := v.2 ⟨(m : G), D.KM_le m hm⟩
      rw [jacquet_apply_mk, hδ m hm, inv_one, one_smul, hfix]⟩,
    fun _ _ ↦ Subtype.ext (map_add _ _ _)⟩, fun _ _ ↦ Subtype.ext (map_smul _ _ _)⟩

/-- Evaluation of `parahoricJacquetMap` on a `K`-invariant vector. -/
@[simp, grind =] theorem coe_parahoricJacquetMap_apply (ρ : Representation k G V)
    (v : invariants (ρ.comp D.K.toSubgroup.subtype)) :
    (parahoricJacquetMap D hπ δ hδ ρ v : Coinvariants (ρ.comp (unipotentRad P π).subtype)) =
      Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) v.1 := rfl

/-- Naturality of `parahoricJacquetMap` with respect to `G`-intertwining maps. -/
theorem parahoricJacquetMap_natural {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (f : IntertwiningMap ρ₁ ρ₂) : (parahoricJacquetMap D hπ δ hδ ρ₂).comp
      (f.res D.K.toSubgroup.subtype).invariantsMap = (((f.jacquetMap P π hπ δ).res
        D.leviSubgroup.subtype).invariantsMap).comp (parahoricJacquetMap D hπ δ hδ ρ₁) := by
  ext v; simp [IntertwiningMap.coe_invariantsMap_apply]
end
variable [CharZero k] [IsTopologicalGroup G]
section
variable (D : ParahoricIwahoriDecomposition P π) (C : ContractingLeviElement D)
/-- The contracting Hecke operator `U_a = e_K ∘ ρ(a)` acting on `V^K`. -/
@[expose] noncomputable def contractingHeckeOp {ρ : Representation k G V} (hρ : ρ.IsSmooth) :
    invariants (ρ.comp D.K.toSubgroup.subtype) →ₗ[k] invariants (ρ.comp D.K.toSubgroup.subtype) :=
  ⟨⟨fun v ↦ ⟨smoothAverage ρ hρ D.K D.isCompact_K (ρ (C.elem : G) v.1),
      smoothAverage_mem_invariants ρ hρ D.K D.isCompact_K _⟩,
    fun _ _ ↦ Subtype.ext (by simp [map_add])⟩, fun _ _ ↦ Subtype.ext (by simp [map_smul])⟩

/-- `contractingHeckeOp` reduces to unipotent averaging over `K^+`. -/
theorem contractingHeckeOp_apply_eq_smoothAverage_KPos {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    (v : invariants (ρ.comp D.K.toSubgroup.subtype)) :
    (contractingHeckeOp D C hρ v : V) = smoothAverage (ρ.comp (unipotentRad P π).subtype)
      (hρ.comp_subtype _) D.KPos D.isCompact_KPos (ρ (C.elem : G) v.1) := by
  refine smoothAverage_iwahori_of_fixed_KM_KNeg D hρ (fun m hm ↦ ?_) (fun y hy ↦ ?_)
  · rw [← mul_apply_eq_comp, ← map_mul, ← Subgroup.coe_mul, ← C.central_KM m hm, Subgroup.coe_mul,
      map_mul, mul_apply_eq_comp]; exact congrArg _ (v.2 ⟨(m : G), D.KM_le m hm⟩)
  · rw [← mul_apply_eq_comp, ← map_mul,
      show y * (C.elem : G) = (C.elem : G) * ((C.elem : G)⁻¹ * y * (C.elem : G)) by group,
      map_mul, mul_apply_eq_comp]; exact congrArg _ (v.2 ⟨_, D.KNeg_le (C.contract_KNeg y hy)⟩)

/-- Compatibility of `parahoricJacquetMap` with `contractingHeckeOp`. -/
theorem parahoricJacquetMap_contractingHeckeOp (hπ : Function.Surjective π) (δ : M →* kˣ)
    (hδ : ∀ m ∈ D.KM, δ (π m) = 1) {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    (v : invariants (ρ.comp D.K.toSubgroup.subtype)) :
    (parahoricJacquetMap D hπ δ hδ ρ (contractingHeckeOp D C hρ v) :
      Coinvariants (ρ.comp (unipotentRad P π).subtype)) =
      (δ (π C.elem) : kˣ) • jacquet P π hπ δ ρ (π C.elem) (parahoricJacquetMap D hπ δ hδ ρ v) := by
  rw [coe_parahoricJacquetMap_apply, contractingHeckeOp_apply_eq_smoothAverage_KPos,
    (Coinvariants.mk_eq_iff _).mpr ((Submodule.span_le.mpr fun _ ⟨⟨x, w⟩, h⟩ ↦
      h ▸ sub_mem_jacquetSubmodule ρ x.1.2 w :
        Coinvariants.ker ((ρ.comp (unipotentRad P π).subtype).comp D.KPos.toSubgroup.subtype) ≤
          jacquetSubmodule P π ρ) (smoothAverage_sub_self_mem_coinvariantsKer _
      (hρ.comp_subtype _) D.KPos D.isCompact_KPos _)),
    coe_parahoricJacquetMap_apply, jacquet_apply_mk, smul_inv_smul]
end
omit [CharZero k] [TopologicalSpace G] [IsTopologicalGroup G] in
private lemma coinvariantsKer_le_comap_conj (ρ : Representation k G V) (p : P)
    (A B : Subgroup (unipotentRad P π)) (hAB : ∀ x ∈ A, unipConjHom p x ∈ B) :
    Coinvariants.ker ((ρ.comp (unipotentRad P π).subtype).comp A.subtype) ≤
    (Coinvariants.ker ((ρ.comp (unipotentRad P π).subtype).comp B.subtype)).comap (ρ (p : G)) := by
  rw [Coinvariants.ker, Submodule.span_le]; rintro _ ⟨⟨x, w⟩, rfl⟩
  change ρ (p : G) (ρ (x.1 : G) w - w) ∈ Coinvariants.ker _
  rw [map_sub, ← mul_apply_eq_comp, ← map_mul, show (p : G) * (x.1 : G) =
    ((unipConjHom p x.1 : unipotentRad P π) : G) * (p : G) by dsimp [unipConjHom]; group,
    map_mul, mul_apply_eq_comp]
  exact Coinvariants.sub_mem_ker (ρ := (ρ.comp (unipotentRad P π).subtype).comp B.subtype)
    ⟨unipConjHom p x.1, hAB x.1 x.2⟩ (ρ (p : G) w)

private lemma ρ_apply_smoothAverage_comap {ρ : Representation k G V} (hρ : ρ.IsSmooth) (p : P)
    (A : OpenSubgroup (unipotentRad P π)) (hA : IsCompact (A : Set (unipotentRad P π))) (v : V) :
    ρ (p : G) (smoothAverage (ρ.comp (unipotentRad P π).subtype) (hρ.comp_subtype _)
        (A.comap (unipConjHom p) (continuous_unipConjHom p))
        (isCompact_comap_unipConjHom p A hA) v) =
      smoothAverage (ρ.comp (unipotentRad P π).subtype) (hρ.comp_subtype _) A hA (ρ (p : G) v) := by
  let N := unipotentRad P π; let ρN := ρ.comp N.subtype; have hρN := hρ.comp_subtype N
  let A' := A.comap (unipConjHom p) (continuous_unipConjHom p)
  let hA' := isCompact_comap_unipConjHom p A hA; let z := ρ (p : G) (smoothAverage ρN hρN A' hA' v)
  have hzA : z ∈ invariants (ρN.comp A.toSubgroup.subtype) := fun a ↦ by
    have ha' : unipConjHom p⁻¹ a.1 ∈ A' := by
      change unipConjHom p (unipConjHom p⁻¹ a.1) ∈ A; rw [unipConjHom_inv]; exact a.2
    change ρ (a.1 : G) (ρ (p : G) _) = ρ (p : G) _
    rw [← mul_apply_eq_comp, ← map_mul, show (a.1 : G) * (p : G) =
      (p : G) * ((unipConjHom p⁻¹ a.1 : N) : G) by dsimp [unipConjHom]; group,
      map_mul, mul_apply_eq_comp]
    exact congrArg (ρ (p : G)) (smoothAverage_mem_invariants ρN hρN A' hA' v ⟨_, ha'⟩)
  have h0 : smoothAverage ρN hρN A hA (z - ρ (p : G) v) = 0 :=
    LinearMap.mem_ker.mp <| (ker_smoothAverage ρN hρN A hA).symm ▸
      (show z - ρ (p : G) v = ρ (p : G) (smoothAverage ρN hρN A' hA' v - v) from
        (map_sub _ _ _).symm).symm ▸ coinvariantsKer_le_comap_conj ρ p A'.toSubgroup A.toSubgroup
        (fun _ hx ↦ hx) (smoothAverage_sub_self_mem_coinvariantsKer ρN hρN A' hA' v)
  rwa [map_sub, smoothAverage_eq_self_of_mem ρN hρN A hA hzA, sub_eq_zero] at h0
section
variable (D : ParahoricIwahoriDecomposition P π) (C : ContractingLeviElement D)
/-- Iterated action of `contractingHeckeOp`: `U_a^r(v) = ρ(a^r)(smoothAverage_{a⁻ʳ K⁺ aʳ}(v))`. -/
theorem contractingHeckeOp_pow_apply {ρ : Representation k G V} (hρ : ρ.IsSmooth) (r : ℕ)
    (v : invariants (ρ.comp D.K.toSubgroup.subtype)) :
    (((contractingHeckeOp D C hρ ^ r) v : invariants (ρ.comp D.K.toSubgroup.subtype)) : V) =
      ρ (((C.elem ^ r : P) : G)) (smoothAverage (ρ.comp (unipotentRad P π).subtype)
        (hρ.comp_subtype _) (C.expandedUnip r) (C.isCompact_expandedUnip r) v.1) := by
  induction r with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, Subgroup.coe_one, map_one]
    refine (smoothAverage_eq_self_of_mem _ _ _ _ fun x ↦ ?_).symm; let y : unipotentRad P π := x.1
    exact v.2 ⟨(y : G), D.KPos_le y (by simpa [pow_zero] using (C.mem_expandedUnip_iff 0 y).mp x.2)⟩
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, contractingHeckeOp_apply_eq_smoothAverage_KPos, ih]
    let N := unipotentRad P π; let ρN := ρ.comp N.subtype; have hρN := hρ.comp_subtype N
    change smoothAverage ρN hρN D.KPos D.isCompact_KPos (ρ (C.elem : G) (ρ ((C.elem ^ r : P) : G)
        (smoothAverage ρN hρN (D.KPos.comap (unipConjHom (C.elem ^ r)) _) _ v.1))) =
      ρ (((C.elem ^ (r + 1) : P) : G)) (smoothAverage ρN hρN
        (D.KPos.comap (unipConjHom (C.elem ^ (r + 1))) _) _ v.1)
    rw [ρ_apply_smoothAverage_comap (π := π) hρ (C.elem ^ r) D.KPos D.isCompact_KPos v.1,
      ρ_apply_smoothAverage_comap (π := π) hρ (C.elem ^ (r + 1)) D.KPos D.isCompact_KPos v.1]
    have h0 := LinearMap.mem_ker.mp <| (ker_smoothAverage ρN hρN D.KPos D.isCompact_KPos).symm ▸
      coinvariantsKer_le_comap_conj ρ C.elem D.KPos.toSubgroup D.KPos.toSubgroup C.contract_KPos
        (smoothAverage_sub_self_mem_coinvariantsKer ρN hρN D.KPos D.isCompact_KPos
          (ρ ((C.elem ^ r : P) : G) v.1))
    rw [map_sub, map_sub, sub_eq_zero] at h0; refine h0.trans (congrArg _ ?_)
    rw [← mul_apply_eq_comp, ← map_mul, ← Subgroup.coe_mul, ← pow_succ']
variable (hπ : Function.Surjective π) (δ : M →* kˣ) (hδ : ∀ m ∈ D.KM, δ (π m) = 1)
  {ρ : Representation k G V} (hρ : ρ.IsSmooth)
/-- **Casselman--Moy--Prasad Kernel Characterization**: `pr_K(v) = 0 ↔ ∃ r, U_a^r(v) = 0`. -/
theorem parahoricJacquetMap_eq_zero_iff_exists_pow_eq_zero
    (v : invariants (ρ.comp D.K.toSubgroup.subtype)) :
    parahoricJacquetMap D hπ δ hδ ρ v = 0 ↔ ∃ r : ℕ, (contractingHeckeOp D C hρ ^ r) v = 0 := by
  rw [show parahoricJacquetMap D hπ δ hδ ρ v = 0 ↔ v.1 ∈ jacquetSubmodule P π ρ from
      ⟨fun h ↦ (Coinvariants.mk_eq_zero _).mp (congrArg Subtype.val h),
       fun h ↦ Subtype.ext ((Coinvariants.mk_eq_zero _).mpr h)⟩,
    mem_jacquetSubmodule_iff_exists_smoothAverage_eq_zero C.expandedUnip (fun i j ↦ ⟨max i j,
      C.expandedUnip_mono (le_max_left i j), C.expandedUnip_mono (le_max_right i j)⟩)
      C.isCompact_expandedUnip C.iUnion_expandedUnip hρ v.1]
  refine exists_congr fun r ↦ ⟨fun h0 ↦ Subtype.ext (by
      rw [contractingHeckeOp_pow_apply D C hρ r v, h0, map_zero]; rfl), fun hpow ↦
    (Function.LeftInverse.injective (f := ρ (((C.elem ^ r : P) : G)))
      (g := ρ (((C.elem ^ r : P) : G))⁻¹) fun x ↦ by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self])
      (by rw [← contractingHeckeOp_pow_apply D C hρ r v, hpow, map_zero]; rfl)⟩

/-- **Moy--Prasad Depth-Zero Jacquet Injectivity**: injective `U_a` gives injective `pr_K`. -/
theorem moyPrasad_depthZero_jacquet_injective
    (hU : Function.Injective (contractingHeckeOp D C hρ)) :
    Function.Injective (parahoricJacquetMap D hπ δ hδ ρ) := by
  have hpow : ∀ n : ℕ, Function.Injective (contractingHeckeOp D C hρ ^ n) := Nat.rec
    Function.injective_id fun _ ih ↦ by rw [pow_succ']; exact hU.comp ih
  rw [injective_iff_map_eq_zero]; intro v hv
  obtain ⟨r, hr⟩ := (parahoricJacquetMap_eq_zero_iff_exists_pow_eq_zero D C hπ δ hδ hρ v).mp hv
  exact hpow r (hr.trans (map_zero _).symm)
end
end MoyPrasadInjectivity
/-! ### Section 3: Parahoric Bernstein-Block Support, Exactness, and Compatibility -/
section ParahoricBernsteinBlocks
variable {k G M V V₁ V₂ : Type*} [CommRing k] [Group G] [Group M]
  [AddCommGroup V] [Module k V] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
/-- The `G`-subrepresentation generated by the `K`-fixed vectors `V^K`. -/
@[expose] def parahoricGeneratedSubmodule (K : Subgroup G) (ρ : Representation k G V) :
    Submodule k V :=
  Submodule.span k {w : V | ∃ g : G, ∃ v ∈ invariants (ρ.comp K.subtype), w = ρ g v}

/-- `parahoricGeneratedSubmodule K ρ` is stable under the `G`-action. -/
theorem act_mem_parahoricGeneratedSubmodule (K : Subgroup G) (ρ : Representation k G V) (g : G)
    {v : V} (hv : v ∈ parahoricGeneratedSubmodule K ρ) : ρ g v ∈ parahoricGeneratedSubmodule K ρ :=
  (show parahoricGeneratedSubmodule K ρ ≤ (parahoricGeneratedSubmodule K ρ).comap (ρ g) by
    rw [parahoricGeneratedSubmodule, Submodule.span_le]; rintro _ ⟨h, w, hw, rfl⟩
    exact Submodule.subset_span ⟨g * h, w, hw, by rw [map_mul, mul_apply_eq_comp]⟩) hv

/-- Predicate asserting that `ρ` is generated by its `K`-invariants. -/
@[expose] def IsParahoricGenerated (K : Subgroup G) (ρ : Representation k G V) : Prop :=
  parahoricGeneratedSubmodule K ρ = ⊤

/-- Characterization of `IsParahoricGenerated` as `parahoricGeneratedSubmodule K ρ = ⊤`. -/
@[simp] theorem isParahoricGenerated_iff (K : Subgroup G) (ρ : Representation k G V) :
    IsParahoricGenerated K ρ ↔ parahoricGeneratedSubmodule K ρ = ⊤ := Iff.rfl

/-- A `G`-intertwining map out of a `K`-generated rep vanishes iff it vanishes on `V^K`. -/
theorem eq_zero_of_invariantsMap_eq_zero_of_isParahoricGenerated {K : Subgroup G}
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} (hgen : IsParahoricGenerated K ρ₁)
    (f : IntertwiningMap ρ₁ ρ₂) (hf : (f.res K.subtype).invariantsMap = 0) : f = 0 := by
  refine IntertwiningMap.ext (LinearMap.ext fun v ↦ Submodule.span_induction
    (p := fun x _ ↦ f x = 0) ?_ (map_zero f) (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [map_smul, hx, smul_zero]) (hgen ▸ Submodule.mem_top : v ∈ _))
  rintro _ ⟨g, w, hw, rfl⟩; rw [IntertwiningMap.isIntertwining _ _ f, show f w = 0 by
    simpa [IntertwiningMap.coe_invariantsMap_apply] using congrArg (fun m ↦ (m ⟨w, hw⟩ : V₂)) hf,
    map_zero]

/-- **Normal-Iwasawa Preservation of Depth-Zero Generation**. -/
theorem isParahoricGenerated_jacquet_of_normal_iwasawa {P K₀ K₁ : Subgroup G} {π : P →* M}
    (hπ : Function.Surjective π) (δ : M →* kˣ) (hIwasawa : ∀ g : G, ∃ p ∈ P, ∃ x ∈ K₀, g = p * x)
    (hK₁_norm : ∀ x ∈ K₀, ∀ u ∈ K₁, x * u * x⁻¹ ∈ K₁) (hδ : ∀ p : P, (p : G) ∈ K₁ → δ (π p) = 1)
    {ρ : Representation k G V} (hgen : IsParahoricGenerated K₁ ρ) :
    IsParahoricGenerated ((K₁.subgroupOf P).map π) (jacquet P π hπ δ ρ) := by
  rw [IsParahoricGenerated, Submodule.eq_top_iff']; intro q
  induction q using Coinvariants.induction_on with | h v =>
  refine Submodule.span_induction
    (p := fun x _ ↦ Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) x ∈
      parahoricGeneratedSubmodule ((K₁.subgroupOf P).map π) (jacquet P π hπ δ ρ))
    ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) (hgen ▸ Submodule.mem_top)
  rintro _ ⟨g, w, hw, rfl⟩; obtain ⟨p, hpP, x, hxK₀, rfl⟩ := hIwasawa g
  have hxw_inv : Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ x w) ∈
      invariants ((jacquet P π hπ δ ρ).comp ((K₁.subgroupOf P).map π).subtype) := by
    rintro ⟨_, ⟨u, huK₁, rfl⟩⟩; change jacquet P π hπ δ ρ (π u) (Coinvariants.mk _ (ρ x w)) = _
    rw [jacquet_apply_mk, hδ u huK₁, inv_one, one_smul, ← mul_apply_eq_comp, ← map_mul,
      show (u : G) * x = x * (x⁻¹ * (u : G) * x) by group, map_mul, mul_apply_eq_comp]
    have hmem : x⁻¹ * (u : G) * x ∈ K₁ := by simpa using hK₁_norm x⁻¹ (K₀.inv_mem hxK₀) (u : G) huK₁
    exact congrArg (fun z ↦ Coinvariants.mk _ (ρ x z)) (hw ⟨_, hmem⟩)
  rw [show Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ (p * x) w) =
      (δ (π ⟨p, hpP⟩) : kˣ) • jacquet P π hπ δ ρ (π ⟨p, hpP⟩) (Coinvariants.mk _ (ρ x w)) by
    rw [map_mul, mul_apply_eq_comp, jacquet_apply_mk, smul_inv_smul], Units.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨π ⟨p, hpP⟩, _, hxw_inv, rfl⟩)
end ParahoricBernsteinBlocks
section ParahoricIrreducibleAndBlocks
variable {k G M V V₁ V₂ V₃ : Type*} [Field k] [Group G] [Group M] [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
/-- An irreducible representation over a field is `K`-generated iff `V^K` is nontrivial. -/
theorem isParahoricGenerated_iff_nontrivial_invariants {K : Subgroup G} {ρ : Representation k G V}
    [hIrr : ρ.IsIrreducible] :
    IsParahoricGenerated K ρ ↔ Nontrivial (invariants (ρ.comp K.subtype)) := by
  refine ⟨fun hgen ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have hbot : parahoricGeneratedSubmodule K ρ = ⊥ := by
      rw [eq_bot_iff, parahoricGeneratedSubmodule, Submodule.span_le]; rintro _ ⟨g, v, hv, rfl⟩
      rw [show v = 0 from congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨v, hv⟩ 0), map_zero]
      exact zero_mem _
    exact (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
      (Subrepresentation.ext (hbot.symm.trans hgen))
  · obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : invariants (ρ.comp K.subtype))
    let S : Subrepresentation ρ :=
      ⟨parahoricGeneratedSubmodule K ρ, fun g _ hx ↦ act_mem_parahoricGeneratedSubmodule K ρ g hx⟩
    exact congrArg Subrepresentation.toSubmodule ((IsSimpleOrder.eq_bot_or_eq_top S).resolve_left
      fun hbot ↦ hne (Subtype.ext <| by
        have hvS : v ∈ S.toSubmodule := Submodule.subset_span ⟨1, v, hv, by simp⟩
        rwa [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hvS))
variable [TopologicalSpace G]
/-- **Compatibility of `parahoricJacquetMap` with Nested Parabolic Jacquet Restriction**. -/
theorem parahoricJacquet_nested_compat {L : Type*} [Group L] {Q P : Subgroup G} {π : P →* L}
    {ψQ : Q →* M} (D_P : ParahoricIwahoriDecomposition P π)
    (D_Q : ParahoricIwahoriDecomposition Q ψQ) (hπ : Function.Surjective π)
    (hψQ : Function.Surjective ψQ) (δ_P : L →* kˣ) (δ_Q : M →* kˣ)
    (hδP : ∀ p ∈ D_P.KM, δ_P (π p) = 1) (hδQ : ∀ q ∈ D_Q.KM, δ_Q (ψQ q) = 1)
    (hN : unipotentRad P π ≤ unipotentRad Q ψQ) (hK : ∀ x ∈ D_Q.K, x ∈ D_P.K)
    (hKM : ∀ q ∈ D_Q.KM, ∃ p ∈ D_P.KM, (p : G) = (q : G)) (ρ : Representation k G V) :
    ∃ qMap : invariants ((jacquet P π hπ δ_P ρ).comp D_P.leviSubgroup.subtype) →ₗ[k]
        invariants ((jacquet Q ψQ hψQ δ_Q ρ).comp D_Q.leviSubgroup.subtype),
      (∀ x, (qMap x : Coinvariants (ρ.comp (unipotentRad Q ψQ).subtype)) =
        Coinvariants.lift (ρ.comp (unipotentRad P π).subtype)
          (Coinvariants.mk (ρ.comp (unipotentRad Q ψQ).subtype)) (fun n ↦ LinearMap.ext fun w ↦
            (Coinvariants.mk_eq_iff _).mpr (sub_mem_jacquetSubmodule ρ (hN n.2) w)) x.1) ∧
      ∀ v : invariants (ρ.comp D_P.K.toSubgroup.subtype),
        qMap (parahoricJacquetMap D_P hπ δ_P hδP ρ v) =
          parahoricJacquetMap D_Q hψQ δ_Q hδQ ρ ⟨v.1, fun x ↦ v.2 ⟨x.1, hK x.1 x.2⟩⟩ := by
  let quot := Coinvariants.lift (ρ.comp (unipotentRad P π).subtype)
    (Coinvariants.mk (ρ.comp (unipotentRad Q ψQ).subtype)) (fun n ↦ LinearMap.ext fun w ↦
      (Coinvariants.mk_eq_iff _).mpr (sub_mem_jacquetSubmodule ρ (hN n.2) w))
  refine ⟨⟨⟨fun x ↦ ⟨quot x.1, ?_⟩, fun _ _ ↦ Subtype.ext (map_add _ _ _)⟩,
    fun _ _ ↦ Subtype.ext (map_smul _ _ _)⟩, fun _ ↦ rfl,
    fun v ↦ Subtype.ext (Coinvariants.lift_mk _ _ _ v.1)⟩
  rintro ⟨_, ⟨q, hq, rfl⟩⟩; obtain ⟨p, hp, hpq⟩ := hKM q hq; rcases x with ⟨x1, hx1⟩
  have hpx : jacquet P π hπ δ_P ρ (π p) x1 = x1 := hx1 ⟨π p, ⟨p, hp, rfl⟩⟩
  revert hpx; induction x1 using Coinvariants.induction_on with | h w =>
    intro hpx; change jacquet Q ψQ hψQ δ_Q ρ (ψQ q) (quot (Coinvariants.mk _ w)) = _
    rw [Coinvariants.lift_mk, jacquet_apply_mk, hδQ q hq, inv_one, one_smul]
    rw [jacquet_apply_mk, hδP p hp, inv_one, one_smul] at hpx
    simpa only [quot, Coinvariants.lift_mk, hpq] using congrArg quot hpx
variable [CharZero k] [IsTopologicalGroup G]
section
variable (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {ρ : Representation k G V}
  (hρ : ρ.IsSmooth)
/-- The largest `G`-subrepresentation of a smooth representation `ρ` having zero `K`-invariants. -/
@[expose] noncomputable def parahoricAnnihilatedSubmodule : Submodule k V where
  carrier := {v : V | ∀ g : G, smoothAverage ρ hρ K hK (ρ g v) = 0}
  zero_mem' _ := by rw [map_zero, map_zero]
  add_mem' hx hy g := by rw [map_add, map_add, hx g, hy g, add_zero]
  smul_mem' _ _ hx g := by rw [map_smul, map_smul, hx g, smul_zero]

/-- `parahoricAnnihilatedSubmodule K hK hρ` is stable under the `G`-action. -/
theorem act_mem_parahoricAnnihilatedSubmodule (g : G) {v : V}
    (hv : v ∈ parahoricAnnihilatedSubmodule K hK hρ) :
    ρ g v ∈ parahoricAnnihilatedSubmodule K hK hρ := fun h ↦ by
  rw [show ρ h (ρ g v) = ρ (h * g) v by rw [map_mul, mul_apply_eq_comp]]; exact hv (h * g)

/-- Every `K`-invariant vector in `parahoricAnnihilatedSubmodule K hK hρ` vanishes. -/
theorem eq_zero_of_mem_invariants_and_parahoricAnnihilated {v : V}
    (hinv : v ∈ invariants (ρ.comp K.toSubgroup.subtype))
    (hann : v ∈ parahoricAnnihilatedSubmodule K hK hρ) : v = 0 := by
  simpa [smoothAverage_eq_self_of_mem ρ hρ K hK hinv] using hann 1

/-- **Bernstein-Block Disjointness**: block-closure implies `V_gen(K) ⊓ V_ann(K) = ⊥`. -/
theorem disjoint_parahoricGenerated_parahoricAnnihilated
    (hsub : ∀ W : Submodule k V, (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) →
      W ≤ parahoricGeneratedSubmodule K.toSubgroup ρ → W ≤ Submodule.span k {w : V | ∃ g : G,
        ∃ u ∈ W, u ∈ invariants (ρ.comp K.toSubgroup.subtype) ∧ w = ρ g u}) :
    parahoricGeneratedSubmodule K.toSubgroup ρ ⊓ parahoricAnnihilatedSubmodule K hK hρ = ⊥ := by
  let W := parahoricGeneratedSubmodule K.toSubgroup ρ ⊓ parahoricAnnihilatedSubmodule K hK hρ
  rw [eq_bot_iff]; refine (hsub W (fun g _ ⟨h1, h2⟩ ↦
    ⟨act_mem_parahoricGeneratedSubmodule K.toSubgroup ρ g h1,
      act_mem_parahoricAnnihilatedSubmodule K hK hρ g h2⟩) inf_le_left).trans ?_
  rw [Submodule.span_le]; rintro _ ⟨g, u, huW, huInv, rfl⟩
  rw [eq_zero_of_mem_invariants_and_parahoricAnnihilated K hK hρ huInv huW.2, map_zero]
  exact zero_mem _
end
/-- **Depth-Zero Faithfulness of Jacquet Restriction**: `f.jacquetMap = 0 ↔ f = 0`. -/
theorem jacquetMap_eq_zero_iff_of_isParahoricGenerated {P : Subgroup G} {π : P →* M}
    (D : ParahoricIwahoriDecomposition P π) (C : ContractingLeviElement D)
    (hπ : Function.Surjective π) (δ : M →* kˣ) (hδ : ∀ m ∈ D.KM, δ (π m) = 1)
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (hgen : IsParahoricGenerated D.K.toSubgroup ρ₁) (hρ₂ : ρ₂.IsSmooth)
    (hU₂ : Function.Injective (contractingHeckeOp D C hρ₂)) (f : IntertwiningMap ρ₁ ρ₂) :
    f.jacquetMap P π hπ δ = 0 ↔ f = 0 := by
  refine ⟨fun hfJ ↦ eq_zero_of_invariantsMap_eq_zero_of_isParahoricGenerated hgen f
    (LinearMap.ext fun v ↦ moyPrasad_depthZero_jacquet_injective D C hπ δ hδ hρ₂ hU₂ <| by
      have hnat := congrArg (· v) (parahoricJacquetMap_natural D hπ δ hδ f)
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hnat
      rw [hnat, LinearMap.zero_apply, map_zero]; exact Subtype.ext <| by
        rw [IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res, hfJ]; rfl),
    fun h ↦ by subst h; exact IntertwiningMap.ext (Coinvariants.hom_ext (LinearMap.ext fun v ↦ by
      simp [IntertwiningMap.jacquetMap_mk]))⟩

/-- **Exactness of Jacquet Restriction on Depth-Zero Blocks**. -/
theorem parahoricBlock_exact_jacquet {P : Subgroup G} {π : P →* M}
    (D : ParahoricIwahoriDecomposition P π) (C : ContractingLeviElement D)
    (hπ : Function.Surjective π) (δ : M →* kˣ) {ρ₁ : Representation k G V₁}
    {ρ₂ : Representation k G V₂} {ρ₃ : Representation k G V₃} (hρ₂ : ρ₂.IsSmooth)
    (hρ₃ : ρ₃.IsSmooth) (f : IntertwiningMap ρ₁ ρ₂) (g : IntertwiningMap ρ₂ ρ₃)
    (hfg : Function.Exact f g) : Function.Exact (f.jacquetMap P π hπ δ) (g.jacquetMap P π hπ δ) :=
  IntertwiningMap.jacquetMap_exact hπ δ C.expandedUnip (fun i j ↦ ⟨max i j,
    C.expandedUnip_mono (le_max_left i j), C.expandedUnip_mono (le_max_right i j)⟩)
    C.isCompact_expandedUnip C.iUnion_expandedUnip hρ₂ hρ₃ f g hfg
end ParahoricIrreducibleAndBlocks
/-! ### Section 4: Standard Parabolics, Parahorics, and Depth-Zero Theory for `GL_n(F)` -/
section GLStandardParabolic
variable {R : Type*} [CommRing R] {n r : ℕ}
private def diagBlockMat (b : Fin n → Fin r) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if b i = b j then M i j else 0

private lemma diagBlockMat_mul (b : Fin n → Fin r) {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.BlockTriangular b) (hB : B.BlockTriangular b) :
    diagBlockMat b (A * B) = diagBlockMat b A * diagBlockMat b B := by
  ext i j; simp only [diagBlockMat, Matrix.of_apply, Matrix.mul_apply]; split_ifs with hij
  · refine Finset.sum_congr rfl fun l _ ↦ ?_; by_cases hil : b i = b l
    · simp [hil, hil.symm.trans hij]
    · simp only [hil, ↓reduceIte, zero_mul]
      rcases lt_or_gt_of_ne hil with hlt | hgt
      · rw [hB (hij ▸ hlt), mul_zero]
      · rw [hA hgt, zero_mul]
  · symm; refine Finset.sum_eq_zero fun l _ ↦ ?_
    split_ifs with h1 h2 <;> [exact (hij (h1.trans h2)).elim; simp; simp; simp]

private lemma diagBlockMat_one (b : Fin n → Fin r) :
    diagBlockMat b (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j; simp only [diagBlockMat, Matrix.of_apply, Matrix.one_apply]; split_ifs <;> simp_all
section
variable (R)
/-- The standard block upper-triangular parabolic subgroup `P_b ≤ GL_n(R)`. -/
@[expose] def glStandardParabolic (b : Fin n → Fin r) : Subgroup (GL (Fin n) R) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) R).BlockTriangular b}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' hg hh := by simpa only [Set.mem_ofPred_eq, Units.val_mul] using hg.mul hh
  inv_mem' hg := by simpa only [Set.mem_ofPred_eq, Matrix.coe_units_inv] using
    Matrix.blockTriangular_inv_of_blockTriangular hg

/-- The standard block-diagonal Levi subgroup `M_b ≤ GL_n(R)`. -/
@[expose] def glStandardLevi (b : Fin n → Fin r) : Subgroup (GL (Fin n) R) where
  carrier := {g | ∀ i j, b i ≠ b j → (g : Matrix (Fin n) (Fin n) R) i j = 0}
  one_mem' i j hij := by simp [show i ≠ j from fun h ↦ hij (h ▸ rfl)]
  mul_mem' hg hh i j hij := by
    rw [Units.val_mul, Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases h1 : b i = b l <;> [rw [hh l j (h1 ▸ hij), mul_zero]; rw [hg i l h1, zero_mul]]
  inv_mem' hg i j hij := by
    rw [Matrix.coe_units_inv]; rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Matrix.blockTriangular_inv_of_blockTriangular (show (_ : Matrix _ _ R).BlockTriangular
        (OrderDual.toDual ∘ b) from fun _ _ h ↦ hg _ _ (ne_of_lt h)) hlt
    · exact Matrix.blockTriangular_inv_of_blockTriangular
        (show (_ : Matrix _ _ R).BlockTriangular b from fun _ _ h ↦ hg _ _ (ne_of_gt h)) hgt

/-- Surjective block-diagonal Levi projection `π_b : P_b →* M_b`. -/
@[expose] def glStandardLeviProj (b : Fin n → Fin r) :
    glStandardParabolic R b →* glStandardLevi R b where
  toFun g := ⟨⟨Matrix.of fun i j ↦ if b i = b j then (g.1 : Matrix (Fin n) (Fin n) R) i j else 0,
    Matrix.of fun i j ↦ if b i = b j then (↑g.1⁻¹ : Matrix (Fin n) (Fin n) R) i j else 0,
    by change diagBlockMat b _ * diagBlockMat b _ = 1; rw [← diagBlockMat_mul b g.2
         ((glStandardParabolic R b).inv_mem g.2), ← Units.val_mul, mul_inv_cancel, Units.val_one,
         diagBlockMat_one],
    by change diagBlockMat b _ * diagBlockMat b _ = 1; rw [← diagBlockMat_mul b
         ((glStandardParabolic R b).inv_mem g.2) g.2, ← Units.val_mul, inv_mul_cancel,
         Units.val_one, diagBlockMat_one]⟩, fun _ _ hij ↦ by simp [hij]⟩
  map_one' := by exact Subtype.ext (Units.ext (diagBlockMat_one b))
  map_mul' g h := by exact Subtype.ext (Units.ext (diagBlockMat_mul b g.2 h.2))

/-- Entrywise evaluation of `glStandardLeviProj R b`. -/
theorem coe_glStandardLeviProj_apply (b : Fin n → Fin r) (g : glStandardParabolic R b)
    (i j : Fin n) : ((glStandardLeviProj R b g).1 : Matrix (Fin n) (Fin n) R) i j =
      if b i = b j then (g.1 : Matrix (Fin n) (Fin n) R) i j else 0 := rfl

/-- The Levi projection `glStandardLeviProj R b` is surjective. -/
theorem glStandardLeviProj_surjective (b : Fin n → Fin r) :
    Function.Surjective (glStandardLeviProj R b) := fun m ↦
  ⟨⟨m.1, fun i j hlt ↦ m.2 i j (ne_of_gt hlt)⟩, Subtype.ext (Units.ext (Matrix.ext fun i j ↦ by
    change (if b i = b j then (m.1 : Matrix _ _ R) i j else 0) = _
    split_ifs with h <;> [rfl; exact (m.2 i j h).symm]))⟩
end
/-- Membership in `unipotentRad (glStandardParabolic R b) (glStandardLeviProj R b)`. -/
theorem mem_unipotentRad_glStandardParabolic_iff {b : Fin n → Fin r} {g : GL (Fin n) R} :
    g ∈ unipotentRad (glStandardParabolic R b) (glStandardLeviProj R b) ↔
      (g : Matrix (Fin n) (Fin n) R).BlockTriangular b ∧ ∀ i j, b i = b j →
        (g : Matrix (Fin n) (Fin n) R) i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
  rw [mem_unipotentRad_iff]; refine ⟨fun ⟨hg, hker⟩ ↦ ⟨hg, fun i j hij ↦ by
    simpa [glStandardLeviProj, hij] using congrFun (congrFun
      (congrArg (fun x : glStandardLevi R b ↦ (x.1 : Matrix _ _ R)) hker) i) j⟩,
    fun ⟨hg, hdiag⟩ ↦ ⟨hg, Subtype.ext (Units.ext (Matrix.ext fun i j ↦ by
      change (if b i = b j then (g : Matrix _ _ R) i j else 0) = _; split_ifs with h
      exacts [hdiag i j h, (Matrix.one_apply_ne (fun hij ↦ h (congrArg b hij))).symm]))⟩⟩
end GLStandardParabolic
section GLParahoricAndUDL
open Matrix.GeneralLinearGroup
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n r r₀ : ℕ}
variable (F) in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private noncomputable def glResidueMap (n : ℕ) :
    integralSubgroup (Fin n) 𝒪[F] →* GL (Fin n) (𝒪[F] ⧸ 𝓂[F]) :=
  (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk 𝓂[F])).comp
    (equivIntegralSubgroup (Fin n) 𝒪[F]).symm.toMonoidHom

private lemma eq_of_ref {b : Fin n → Fin r} {b₀ : Fin n → Fin r₀}
    (href : ∀ i j, b i < b j → b₀ i < b₀ j) {i j : Fin n} (h : b₀ i = b₀ j) : b i = b j := by
  rcases lt_trichotomy (b i) (b j) with h1 | h1 | h1
  exacts [(ne_of_lt (href i j h1) h).elim, h1, (ne_of_gt (href j i h1) h).elim]

private lemma exists_pow_uniformizer_mul_mem_integer {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (x : F) : ∃ m : ℕ, ((π : F) ^ m) * x ∈ 𝒪[F] := by
  obtain ⟨ϖ, hϖ, hϖeq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  rcases le_total (valuation F x) 1 with hle | hge
  · exact ⟨0, by simpa using (Valuation.mem_integer_iff _ _).mpr hle⟩
  · have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hge; exact not_lt_of_ge hge zero_lt_one
    have hxinv : x⁻¹ ∈ 𝒪[F] := (Valuation.mem_integer_iff _ _).mpr
      (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hge)
    obtain ⟨m, u', hu'⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (show (⟨x⁻¹, hxinv⟩ : 𝒪[F]) ≠ 0 from fun h ↦ inv_ne_zero hx0 (congrArg Subtype.val h)) hϖ
    have hval : (x⁻¹ : F) = ((u' : 𝒪[F]) : F) * (π : F) ^ m := by
      simpa [hϖeq] using congrArg Subtype.val hu'
    have hmul : ((u' : 𝒪[F]) : F) * ((π : F) ^ m * x) = 1 := by
      rw [← mul_assoc, ← hval, inv_mul_cancel₀ hx0]
    exact ⟨m, (show (π : F) ^ m * x = (((u'⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) by
      have h := congrArg ((((u'⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) * ·) hmul
      rwa [← mul_assoc, ← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Subring.coe_one, one_mul, mul_one] at h).symm ▸ ((u'⁻¹ : 𝒪[F]ˣ) : 𝒪[F]).2⟩

variable (F) in
private lemma isOpen_maximalIdeal_image : IsOpen (((↑) : 𝒪[F] → F) '' (𝓂[F] : Set 𝒪[F])) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F)
  obtain ⟨ϖ, hϖ, hϖeq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  rw [show ((↑) : 𝒪[F] → F) '' (𝓂[F] : Set 𝒪[F]) = (fun x : F ↦ (π : F) * x) '' (𝒪[F] : Set F) by
    rw [hϖ.maximalIdeal_eq]; ext x; simp only [Set.mem_image, SetLike.mem_coe,
      Ideal.mem_span_singleton]
    exact ⟨fun ⟨_, ⟨z, rfl⟩, hx⟩ ↦ ⟨(z : F), z.2, by rw [← hx, Subring.coe_mul, hϖeq]⟩,
      fun ⟨z, hz, hx⟩ ↦ ⟨ϖ * ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, by rw [← hx, Subring.coe_mul, hϖeq]⟩⟩]
  exact (Homeomorph.mulLeft₀ (π : F) π.ne_zero).isOpenMap _
    (Valuation.isOpen_integer (v := valuation F))

private lemma glResidueMap_entry_eq_iff (g : integralSubgroup (Fin n) 𝒪[F]) (i j : Fin n)
    (c : 𝒪[F]) : ((glResidueMap F n g : Matrix (Fin n) (Fin n) (𝒪[F] ⧸ 𝓂[F])) i j =
      Ideal.Quotient.mk 𝓂[F] c) ↔ (g.1 : Matrix (Fin n) (Fin n) F) i j - (c : F) ∈
        ((↑) : 𝒪[F] → F) '' (𝓂[F] : Set 𝒪[F]) := by
  let k0 := (equivIntegralSubgroup (Fin n) 𝒪[F]).symm g
  have hk0 := equivIntegralSubgroup_symm_apply_val (n := Fin n) (O := 𝒪[F]) g i j
  change Ideal.Quotient.mk 𝓂[F] ((k0 : Matrix _ _ 𝒪[F]) i j) = _ ↔ _; rw [Ideal.Quotient.eq]
  exact ⟨fun hm ↦ ⟨_, hm, by rw [AddSubgroupClass.coe_sub, hk0]⟩, fun ⟨y, hy, hyval⟩ ↦
    (Subtype.ext (by rw [AddSubgroupClass.coe_sub, hk0, hyval]) :
      (k0 : Matrix _ _ 𝒪[F]) i j - c = y) ▸ hy⟩

private lemma glResidueMap_entry_eq_one_iff (g : integralSubgroup (Fin n) 𝒪[F]) (i j : Fin n) :
    ((glResidueMap F n g : Matrix (Fin n) (Fin n) (𝒪[F] ⧸ 𝓂[F])) i j =
      (1 : Matrix (Fin n) (Fin n) (𝒪[F] ⧸ 𝓂[F])) i j) ↔ (g.1 : Matrix (Fin n) (Fin n) F) i j -
        (1 : Matrix (Fin n) (Fin n) F) i j ∈ ((↑) : 𝒪[F] → F) '' (𝓂[F] : Set 𝒪[F]) := by
  by_cases hij : i = j <;> [simpa [Matrix.one_apply, hij] using glResidueMap_entry_eq_iff g i j 1;
    simpa [Matrix.one_apply, hij] using glResidueMap_entry_eq_iff g i j 0]

private lemma isOpen_comap_glResidueMap (H : Subgroup (GL (Fin n) (𝒪[F] ⧸ 𝓂[F]))) :
    IsOpen (((H.comap (glResidueMap F n)).map (integralSubgroup (Fin n) 𝒪[F]).subtype :
      Subgroup (GL (Fin n) F)) : Set (GL (Fin n) F)) := by
  refine Subgroup.isOpen_mono (Subgroup.map_mono fun g hg ↦ by
    change glResidueMap F n g ∈ H; rw [MonoidHom.mem_ker.mp hg]; exact one_mem _) ?_
  rw [show (((glResidueMap F n).ker.map (integralSubgroup (Fin n) 𝒪[F]).subtype :
        Subgroup (GL (Fin n) F)) : Set (GL (Fin n) F)) =
      (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) ∩ ⋂ i : Fin n, ⋂ j : Fin n,
        {g : GL (Fin n) F | (g : Matrix _ _ F) i j - (1 : Matrix _ _ F) i j ∈
          ((↑) : 𝒪[F] → F) '' (𝓂[F] : Set 𝒪[F])} by
    ext g; simp only [SetLike.mem_coe, Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨g', hg'⟩, hker, hEq⟩ ↦ ⟨hEq ▸ hg', fun i j ↦ hEq ▸
        (glResidueMap_entry_eq_one_iff ⟨g', hg'⟩ i j).mp (congrFun (congrFun (congrArg
          (fun u : GL (Fin n) (𝒪[F] ⧸ 𝓂[F]) ↦ (u : Matrix _ _ (𝒪[F] ⧸ 𝓂[F]))) hker) i) j)⟩,
      fun ⟨hg, hdiff⟩ ↦ ⟨⟨g, hg⟩, Units.ext (Matrix.ext fun i j ↦
        (glResidueMap_entry_eq_one_iff ⟨g, hg⟩ i j).mpr (hdiff i j)), rfl⟩⟩]
  exact (isOpen_integralSubgroup n).inter (isOpen_iInter_of_finite fun i ↦
    isOpen_iInter_of_finite fun j ↦ (isOpen_maximalIdeal_image F).preimage
      ((Units.continuous_val.matrix_elem i j).sub continuous_const))
section
variable (F)
/-- Standard parahoric subgroup `𝒫_b ≤ GL_n(𝒪[F])`. -/
@[expose] noncomputable def glStandardParahoric (b : Fin n → Fin r) : OpenSubgroup (GL (Fin n) F) :=
  ⟨((glStandardParabolic (𝒪[F] ⧸ 𝓂[F]) b).comap ((Matrix.GeneralLinearGroup.map
      (Ideal.Quotient.mk 𝓂[F])).comp (equivIntegralSubgroup (Fin n) 𝒪[F]).symm.toMonoidHom)).map
    (integralSubgroup (Fin n) 𝒪[F]).subtype,
    by exact isOpen_comap_glResidueMap (glStandardParabolic (𝒪[F] ⧸ 𝓂[F]) b)⟩

/-- Pro-`p` unipotent radical `𝒫_{b,+} ◁ 𝒫_b` of `glStandardParahoric F b`. -/
@[expose] noncomputable def glStandardParahoricProP (b : Fin n → Fin r) :
    OpenSubgroup (GL (Fin n) F) := ⟨((unipotentRad (glStandardParabolic (𝒪[F] ⧸ 𝓂[F]) b)
      (glStandardLeviProj (𝒪[F] ⧸ 𝓂[F]) b)).comap ((Matrix.GeneralLinearGroup.map
      (Ideal.Quotient.mk 𝓂[F])).comp (equivIntegralSubgroup (Fin n) 𝒪[F]).symm.toMonoidHom)).map
    (integralSubgroup (Fin n) 𝒪[F]).subtype,
    by exact isOpen_comap_glResidueMap (unipotentRad (glStandardParabolic (𝒪[F] ⧸ 𝓂[F]) b)
      (glStandardLeviProj (𝒪[F] ⧸ 𝓂[F]) b))⟩

/-- Standard pro-`p` Iwahori subgroup `I_+` of `GL_n(F)`. -/
@[expose] noncomputable def glProPIwahori (n : ℕ) : OpenSubgroup (GL (Fin n) F) :=
  glStandardParahoricProP F (id : Fin n → Fin n)

/-- Definitional characterization of `glProPIwahori F n`. -/
theorem glProPIwahori_def (n : ℕ) : glProPIwahori F n = glStandardParahoricProP F id := rfl

/-- Depth-zero level-1 principal congruence subgroup `K_1 = 1 + 𝓂[F] M_n(𝒪[F])` of `GL_n(F)`. -/
@[expose] noncomputable def glLevelOneCongruence (n : ℕ) : OpenSubgroup (GL (Fin n) F) :=
  glStandardParahoricProP F (fun _ : Fin n ↦ (0 : Fin 1))

/-- Definitional characterization of `glLevelOneCongruence F n`. -/
theorem glLevelOneCongruence_def (n : ℕ) :
    glLevelOneCongruence F n = glStandardParahoricProP F (fun _ : Fin n ↦ (0 : Fin 1)) := rfl
end
/-- Entrywise membership characterization for `glStandardParahoric F b`. -/
theorem mem_glStandardParahoric_iff {b : Fin n → Fin r} {g : GL (Fin n) F} :
    g ∈ glStandardParahoric F b ↔ g ∈ integralSubgroup (Fin n) 𝒪[F] ∧ ∀ i j, b j < b i →
      (g : Matrix (Fin n) (Fin n) F) i j ∈ ((↑) : 𝒪[F] → F) '' (𝓂[F] : Set 𝒪[F]) :=
  ⟨fun ⟨⟨g', hg'⟩, hred, hEq⟩ ↦ hEq ▸ ⟨hg', fun i j hlt ↦ by
    simpa using (glResidueMap_entry_eq_iff ⟨g', hg'⟩ i j 0).mp (hred hlt)⟩,
    fun ⟨hg, hlo⟩ ↦ ⟨⟨g, hg⟩, fun i j hlt ↦
      (glResidueMap_entry_eq_iff ⟨g, hg⟩ i j 0).mpr (by simpa using hlo i j hlt), rfl⟩⟩

/-- `glStandardParahoric F b` is contained in `GL_n(𝒪[F])`. -/
theorem glStandardParahoric_le_integralSubgroup (b : Fin n → Fin r) :
    (glStandardParahoric F b).toSubgroup ≤ integralSubgroup (Fin n) 𝒪[F] :=
  fun _ h ↦ (mem_glStandardParahoric_iff.mp h).1

/-- Every standard parahoric subgroup `glStandardParahoric F b` is compact. -/
theorem isCompact_glStandardParahoric (b : Fin n → Fin r) :
    IsCompact (glStandardParahoric F b : Set (GL (Fin n) F)) :=
  (isCompact_integralSubgroup n).of_isClosed_subset
    (glStandardParahoric F b).isClosed (glStandardParahoric_le_integralSubgroup b)

/-- Entrywise membership characterization for `glStandardParahoricProP F b`. -/
theorem mem_glStandardParahoricProP_iff {b : Fin n → Fin r} {g : GL (Fin n) F} :
    g ∈ glStandardParahoricProP F b ↔ g ∈ integralSubgroup (Fin n) 𝒪[F] ∧ (∀ i j, b j < b i →
      (g : Matrix (Fin n) (Fin n) F) i j ∈ ((↑) : 𝒪[F] → F) '' (𝓂[F] : Set 𝒪[F])) ∧
      (∀ i j, b i = b j → (g : Matrix (Fin n) (Fin n) F) i j -
        (1 : Matrix (Fin n) (Fin n) F) i j ∈ ((↑) : 𝒪[F] → F) '' (𝓂[F] : Set 𝒪[F])) :=
  ⟨fun ⟨⟨g', hg'⟩, hred, hEq⟩ ↦ hEq ▸
    let ⟨htri, hdiag⟩ := mem_unipotentRad_glStandardParabolic_iff.mp hred
    ⟨hg', fun i j hlt ↦ by simpa using (glResidueMap_entry_eq_iff ⟨g', hg'⟩ i j 0).mp (htri hlt),
      fun i j heq ↦ (glResidueMap_entry_eq_one_iff ⟨g', hg'⟩ i j).mp (hdiag i j heq)⟩,
    fun ⟨hg, hlo, hdiag⟩ ↦ ⟨⟨g, hg⟩, mem_unipotentRad_glStandardParabolic_iff.mpr
      ⟨fun i j hlt ↦ (glResidueMap_entry_eq_iff ⟨g, hg⟩ i j 0).mpr (by simpa using hlo i j hlt),
        fun i j heq ↦ (glResidueMap_entry_eq_one_iff ⟨g, hg⟩ i j).mpr (hdiag i j heq)⟩, rfl⟩⟩

/-- `glStandardParahoricProP F b` is contained in `GL_n(𝒪[F])`. -/
theorem glStandardParahoricProP_le_integralSubgroup (b : Fin n → Fin r) :
    (glStandardParahoricProP F b).toSubgroup ≤ integralSubgroup (Fin n) 𝒪[F] :=
  fun _ h ↦ (mem_glStandardParahoricProP_iff.mp h).1

/-- Every pro-`p` radical `glStandardParahoricProP F b` lies inside `glStandardParahoric F b`. -/
theorem glStandardParahoricProP_le_glStandardParahoric (b : Fin n → Fin r) :
    (glStandardParahoricProP F b).toSubgroup ≤ (glStandardParahoric F b).toSubgroup :=
  fun _ h ↦ mem_glStandardParahoric_iff.mpr
    ⟨(mem_glStandardParahoricProP_iff.mp h).1, (mem_glStandardParahoricProP_iff.mp h).2.1⟩

/-- Every standard parahoric pro-`p` radical `glStandardParahoricProP F b` is compact. -/
theorem isCompact_glStandardParahoricProP (b : Fin n → Fin r) :
    IsCompact (glStandardParahoricProP F b : Set (GL (Fin n) F)) :=
  (isCompact_integralSubgroup n).of_isClosed_subset
    (glStandardParahoricProP F b).isClosed (glStandardParahoricProP_le_integralSubgroup b)

/-- `glLevelOneCongruence F n` is normal in `GL_n(𝒪[F])`. -/
theorem glLevelOneCongruence_normal (n : ℕ) {k g : GL (Fin n) F}
    (hk : k ∈ integralSubgroup (Fin n) 𝒪[F]) (hg : g ∈ glLevelOneCongruence F n) :
    k * g * k⁻¹ ∈ glLevelOneCongruence F n := by
  obtain ⟨⟨g', hg'⟩, hred, rfl⟩ := hg; let K₀ := integralSubgroup (Fin n) 𝒪[F]
  have h1 : glResidueMap F n ⟨g', hg'⟩ = 1 :=
    Units.ext (Matrix.ext fun i j ↦ (mem_unipotentRad_glStandardParabolic_iff.mp hred).2 i j rfl)
  refine ⟨⟨k * g' * k⁻¹, K₀.mul_mem (K₀.mul_mem hk hg') (K₀.inv_mem hk)⟩, ?_, rfl⟩
  have hconj : (⟨k * g' * k⁻¹, K₀.mul_mem (K₀.mul_mem hk hg') (K₀.inv_mem hk)⟩ : K₀) =
      ⟨k, hk⟩ * ⟨g', hg'⟩ * ⟨k, hk⟩⁻¹ := Subtype.ext rfl
  change glResidueMap F n _ ∈ unipotentRad _ _
  rw [hconj, map_mul, map_mul, map_inv, h1, mul_one, mul_inv_cancel]; exact one_mem _

private lemma mem_glStandardParahoricProP_of_unip_int {b : Fin n → Fin r} {b₀ : Fin n → Fin r₀}
    (href : ∀ i j, b i < b j → b₀ i < b₀ j) {u : GL (Fin n) F}
    (hu : u ∈ unipotentRad (glStandardParabolic F b) (glStandardLeviProj F b))
    (hint : u ∈ integralSubgroup (Fin n) 𝒪[F]) : u ∈ glStandardParahoricProP F b₀ := by
  have ⟨hutri, hudiag⟩ := mem_unipotentRad_glStandardParabolic_iff.mp hu
  refine mem_glStandardParahoricProP_iff.mpr ⟨hint, fun i j hlt ↦ ⟨0, Ideal.zero_mem _, by
    rcases lt_trichotomy (b j) (b i) with h1 | h1 | h1; · exact (hutri h1).symm
    · exact ((hudiag i j h1.symm).trans
        (Matrix.one_apply_ne (fun h ↦ ne_of_gt hlt (congrArg b₀ h)))).symm
    · exact (lt_asymm hlt (href i j h1)).elim⟩,
    fun i j heq ↦ ⟨0, Ideal.zero_mem _, by rw [hudiag i j (eq_of_ref href heq), sub_self]; rfl⟩⟩

private lemma exists_localRing_block_udl {R : Type*} [CommRing R] [IsLocalRing R]
    {r : ℕ} : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → Fin r) (g : GL ι R),
    (∀ i j, b j < b i → (g : Matrix ι ι R) i j ∈ IsLocalRing.maximalIdeal R) →
    ∃ n m y : GL ι R, g = n * m * y ∧ (∀ i j, (b j < b i → (n : Matrix ι ι R) i j = 0) ∧
      (b i = b j → (n : Matrix ι ι R) i j = (1 : Matrix ι ι R) i j) ∧
      (b i ≠ b j → (m : Matrix ι ι R) i j = 0) ∧
      (b i = b j → (m : Matrix ι ι R) i j - (g : Matrix ι ι R) i j ∈ IsLocalRing.maximalIdeal R) ∧
      (b i < b j → (y : Matrix ι ι R) i j = 0) ∧
      (b i = b j → (y : Matrix ι ι R) i j = (1 : Matrix ι ι R) i j) ∧
      (b j < b i → (y : Matrix ι ι R) i j ∈ IsLocalRing.maximalIdeal R)) := by
  induction r with
  | zero => intro ι _ _ b _ _; have : IsEmpty ι := ⟨fun i ↦ Fin.elim0 (b i)⟩
            exact ⟨1, 1, 1, Subsingleton.elim _ _, fun i ↦ isEmptyElim i⟩
  | succ r ih =>
    intro ι _ _ b g hlo; let α := {i : ι // (b i).val < r}; let β := {i : ι // b i = Fin.last r}
    let e : α ⊕ β ≃ ι := ⟨Sum.elim Subtype.val Subtype.val, fun i ↦ if h : (b i).val < r then
        Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, Fin.ext (by have := (b i).isLt; simp; omega)⟩,
      by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> simp [h], fun i ↦ by by_cases h : (b i).val < r <;> simp [h]⟩
    let M := Matrix.reindex e.symm e.symm (g : Matrix ι ι R)
    let A := M.toBlocks₁₁; let B := M.toBlocks₁₂; let C := M.toBlocks₂₁; let D := M.toBlocks₂₂
    let q := Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
    have hnotm : ∀ x : R, IsUnit (q x) → IsUnit x := fun x hu ↦ IsLocalRing.notMem_maximalIdeal.mp
      fun hm ↦ not_isUnit_zero (Ideal.Quotient.eq_zero_iff_mem.mpr hm ▸ hu)
    have hC : ∀ i j, C i j ∈ IsLocalRing.maximalIdeal R :=
      fun i j ↦ hlo i.1 j.1 (by simp [Fin.lt_def, i.2, j.2])
    have hMqdet : q M.det = (A.map q).det * (D.map q).det := by
      rw [RingHom.map_det]; change (M.map q).det = _
      rw [← Matrix.fromBlocks_toBlocks M, Matrix.fromBlocks_map,
        show C.map q = 0 by ext i j; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hC i j),
        Matrix.det_fromBlocks_zero₂₁]
    have hqu : IsUnit (q M.det) := ((Matrix.det_reindex_self e.symm (g : Matrix ι ι R)).symm ▸
      (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).map q
    have hDu : IsUnit D.det := hnotm _ <| by
      rw [RingHom.map_det]; exact (IsUnit.mul_iff.mp (hMqdet ▸ hqu)).2
    have hDi := Matrix.mul_nonsing_inv D hDu; have hiD := Matrix.nonsing_inv_mul D hDu
    let A' : Matrix α α R := A - B * D⁻¹ * C
    have hBDC : ∀ i j, (B * D⁻¹ * C) i j ∈ IsLocalRing.maximalIdeal R := fun i j ↦ by
      rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_left _ _ (hC l j)
    have hAu : IsUnit A'.det := hnotm _ <| by
      rw [RingHom.map_det, show q.mapMatrix A' = A.map q by
        ext i j; simp only [RingHom.mapMatrix_apply, A', Matrix.map_apply, Matrix.sub_apply,
          map_sub]; rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hBDC i j), sub_zero]]
      exact (IsUnit.mul_iff.mp (hMqdet ▸ hqu)).1
    obtain ⟨n₁, m₁, y₁, hg'eq, hih⟩ := ih (fun i : α ↦ ⟨(b i.1).val, i.2⟩)
      (Matrix.nonsingInvUnit A' hAu) (fun i j hlt ↦ Ideal.sub_mem _ (hlo i.1 j.1 hlt) (hBDC i j))
    let Nbl : GL (α ⊕ β) R := ⟨Matrix.fromBlocks (n₁ : Matrix α α R) (B * D⁻¹) 0 1,
      Matrix.fromBlocks (↑n₁⁻¹ : Matrix α α R) (-((↑n₁⁻¹ : Matrix α α R) * (B * D⁻¹))) 0 1,
      by simp [Matrix.fromBlocks_multiply, ← Matrix.mul_assoc],
      by simp [Matrix.fromBlocks_multiply, ← Matrix.mul_assoc]⟩
    let Mbl : GL (α ⊕ β) R := ⟨Matrix.fromBlocks (m₁ : Matrix α α R) 0 0 D,
      Matrix.fromBlocks (↑m₁⁻¹ : Matrix α α R) 0 0 D⁻¹,
      by simp [Matrix.fromBlocks_multiply, hDi], by simp [Matrix.fromBlocks_multiply, hiD]⟩
    let Ybl : GL (α ⊕ β) R := ⟨Matrix.fromBlocks (y₁ : Matrix α α R) 0 (D⁻¹ * C) 1,
      Matrix.fromBlocks (↑y₁⁻¹ : Matrix α α R) 0 (-(D⁻¹ * C * (↑y₁⁻¹ : Matrix α α R))) 1,
      by simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc],
      by simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]⟩
    have hprod : M = (Nbl : Matrix _ _ R) * (Mbl : Matrix _ _ R) * (Ybl : Matrix _ _ R) := by
      have hg'm : (n₁ : Matrix α α R) * m₁ * y₁ = A' := by
        simpa [Units.val_mul, Matrix.nonsingInvUnit] using congrArg Units.val hg'eq.symm
      rw [← Matrix.fromBlocks_toBlocks M]; simp only [Nbl, Mbl, Ybl, Matrix.fromBlocks_multiply,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
      congr 1
      · rw [hg'm, Matrix.mul_assoc B, hiD, Matrix.mul_one, ← Matrix.mul_assoc]
        dsimp only [A']; rw [sub_add_cancel]
      · rw [Matrix.mul_assoc, hiD, Matrix.mul_one]
      · rw [← Matrix.mul_assoc, hDi, Matrix.one_mul]
    let toGL : GL (α ⊕ β) R ≃* GL ι R := Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv
    have hlt_ab : ∀ (u : α) (v : β), ¬ b (e (Sum.inr v)) < b (e (Sum.inl u)) :=
      fun u v ↦ not_lt.mpr (le_of_lt (by simp [e, Fin.lt_def, u.2, v.2]))
    have hne_ab : ∀ (u : α) (v : β), b (e (Sum.inl u)) ≠ b (e (Sum.inr v)) := fun u v h ↦
      ne_of_lt u.2 (by simpa [e, Fin.val_last] using congrArg Fin.val (h.trans v.2))
    refine ⟨toGL Nbl, toGL Mbl, toGL Ybl,
      Units.ext (by simpa [toGL, M, Units.val_mul] using congrArg (Matrix.reindex e e) hprod),
      fun i j ↦ ?_⟩; obtain ⟨u, rfl⟩ := e.surjective i; obtain ⟨v, rfl⟩ := e.surjective j
    have hcoe : ∀ (X : GL (α ⊕ β) R),
        (toGL X : Matrix ι ι R) (e u) (e v) = (X : Matrix _ _ R) u v := fun X ↦ by simp [toGL]
    simp only [hcoe]; rcases u with u | u <;> rcases v with v | v
    · have ⟨hn0, hn1, hm0, hmc, hy0, hy1, hym⟩ := hih u v
      have heq_f : b (e (Sum.inl u)) = b (e (Sum.inl v)) → (⟨(b u.1).val, u.2⟩ : Fin r) =
          ⟨(b v.1).val, v.2⟩ := fun h ↦ Fin.ext (congrArg (Fin.val (n := r + 1)) h)
      refine ⟨hn0, fun h ↦ by simpa [Nbl, e, Matrix.one_apply, Subtype.val_inj] using hn1 (heq_f h),
        fun h ↦ hm0 (fun h' ↦ h (Fin.ext (congrArg (Fin.val (n := r)) h'))), fun h ↦ ?_, hy0,
        fun h ↦ by simpa [Ybl, e, Matrix.one_apply, Subtype.val_inj] using hy1 (heq_f h), hym⟩
      have h3 : (m₁ : Matrix α α R) u v - (g : Matrix ι ι R) u.1 v.1 =
          ((m₁ : Matrix α α R) u v - A' u v) - (B * D⁻¹ * C) u v := by
        change _ = _ - ((g : Matrix _ _ R) u.1 v.1 - (B * D⁻¹ * C) u v) - _; ring
      exact (show (Mbl : Matrix (α ⊕ β) (α ⊕ β) R) (Sum.inl u) (Sum.inl v) -
          (g : Matrix ι ι R) (e (Sum.inl u)) (e (Sum.inl v)) = _ from h3).symm ▸
        Ideal.sub_mem _ (hmc (heq_f h)) (hBDC u v)
    · exact ⟨(hlt_ab u v · |>.elim), (hne_ab u v · |>.elim), fun _ ↦ rfl, (hne_ab u v · |>.elim),
        fun _ ↦ rfl, (hne_ab u v · |>.elim), (hlt_ab u v · |>.elim)⟩
    · exact ⟨fun _ ↦ rfl, (hne_ab v u ·.symm |>.elim), fun _ ↦ rfl, (hne_ab v u ·.symm |>.elim),
        (hlt_ab v u · |>.elim), (hne_ab v u ·.symm |>.elim), fun _ ↦ by
          change (D⁻¹ * C) u v ∈ IsLocalRing.maximalIdeal R
          rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_left _ _ (hC l v)⟩
    · have hff : b (e (Sum.inr u)) = b (e (Sum.inr v)) := by simp [e, u.2, v.2]
      exact ⟨fun h ↦ (lt_irrefl _ (hff ▸ h)).elim,
        fun _ ↦ by simp [Nbl, e, Matrix.one_apply, Subtype.val_inj], (· hff |>.elim),
        fun _ ↦ by change D u v - (g : Matrix ι ι R) u.1 v.1 ∈ _
                   rw [show D u v = (g : Matrix ι ι R) u.1 v.1 from rfl, sub_self]
                   exact Ideal.zero_mem _, fun h ↦ (lt_irrefl _ (hff ▸ h)).elim,
        fun _ ↦ by simp [Ybl, e, Matrix.one_apply, Subtype.val_inj],
        fun h ↦ (lt_irrefl _ (hff ▸ h)).elim⟩

private lemma fin_rev_lt {x y : Fin r} : x.rev < y.rev ↔ y < x := by
  simp only [Fin.lt_def, Fin.val_rev]; omega

private lemma fin_rev_eq {x y : Fin r} : x.rev = y.rev ↔ x = y := by
  simp only [Fin.ext_iff, Fin.val_rev]; omega
section
variable (b : Fin n → Fin r) (b₀ : Fin n → Fin r₀) (href : ∀ i j, b i < b j → b₀ i < b₀ j)
/-- Exact Iwahori decomposition for `𝒫_{b₀,+}` refining `P_b` of `GL_n(F)`. -/
@[expose] noncomputable def glStandardParahoricProPIwahoriDecomposition :
    ParahoricIwahoriDecomposition (glStandardParabolic F b) (glStandardLeviProj F b) where
  K := glStandardParahoricProP F b₀; isCompact_K := isCompact_glStandardParahoricProP b₀
  KPos := (glStandardParahoricProP F b₀).comap
    (unipotentRad (glStandardParabolic F b) (glStandardLeviProj F b)).subtype continuous_subtype_val
  isCompact_KPos := by
    let N := unipotentRad (glStandardParabolic F b) (glStandardLeviProj F b)
    have hce (i j : Fin n) (c : F) := isClosed_eq
      (Units.continuous_val.matrix_elem (n := Fin n) (R := F) i j) (continuous_const (y := c))
    have hcl : IsClosed (N : Set (GL (Fin n) F)) := (show (N : Set (GL (Fin n) F)) =
      ⋂ i, ⋂ j, (⋂ (_ : b j < b i), {g : GL (Fin n) F | (g : Matrix _ _ F) i j = 0}) ∩
        (⋂ (_ : b i = b j), {g : GL (Fin n) F | (g : Matrix _ _ F) i j = (1 : Matrix _ _ F) i j}) by
      ext g; simp only [N, SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        mem_unipotentRad_glStandardParabolic_iff, Matrix.BlockTriangular, forall_and]) ▸
      isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        (isClosed_iInter fun _ ↦ hce i j 0).inter (isClosed_iInter fun _ ↦ hce i j _)
    refine Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr <|
      (show Subtype.val '' (((glStandardParahoricProP F b₀).comap N.subtype
          continuous_subtype_val : OpenSubgroup N) : Set N) =
          (N : Set (GL (Fin n) F)) ∩ (glStandardParahoricProP F b₀ : Set (GL (Fin n) F)) by
        ext g; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨x.2, hx⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨g, h1⟩, h2, rfl⟩⟩) ▸
      (isCompact_glStandardParahoricProP b₀).inter_left hcl
  KPos_le _ hx := hx; KM_le _ hm := hm.2; KNeg_le _ hy := hy.1
  KM := (glStandardLevi F b ⊓ (glStandardParahoricProP F b₀).toSubgroup).subgroupOf
    (glStandardParabolic F b); KNeg := (glStandardParahoricProP F b₀).toSubgroup ⊓
      unipotentRad (glStandardParabolic F (Fin.rev ∘ b)) (glStandardLeviProj F (Fin.rev ∘ b))
  factor_eq := by
    rintro k ⟨⟨k', hk'⟩, hkred, rfl⟩
    let k₀ : GL (Fin n) 𝒪[F] := (equivIntegralSubgroup (Fin n) 𝒪[F]).symm ⟨k', hk'⟩
    have ⟨hk₀_tri, hk₀_diag⟩ := mem_unipotentRad_glStandardParabolic_iff.mp (hkred :
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk 𝓂[F]) k₀ ∈ unipotentRad _ _)
    obtain ⟨n₀, m₀, y₀, hk₀eq, hudl⟩ := exists_localRing_block_udl b k₀
      (fun i j hlt ↦ Ideal.Quotient.eq_zero_iff_mem.mp (hk₀_tri (href j i hlt)))
    let lift := (integralSubgroup (Fin n) 𝒪[F]).subtype.comp
      (equivIntegralSubgroup (Fin n) 𝒪[F]).toMonoidHom
    have hval : ∀ (X : GL (Fin n) 𝒪[F]) i j, (lift X : Matrix _ _ F) i j =
        ((X : Matrix _ _ 𝒪[F]) i j : F) :=
      fun X i j ↦ equivIntegralSubgroup_apply_val (n := Fin n) (O := 𝒪[F]) X i j
    have h1F : ∀ (i j : Fin n), (((1 : Matrix _ _ 𝒪[F]) i j : 𝒪[F]) : F) = (1 : Matrix _ _ F) i j :=
      fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hn_unip : lift n₀ ∈ unipotentRad (glStandardParabolic F b) (glStandardLeviProj F b) :=
      mem_unipotentRad_glStandardParabolic_iff.mpr
        ⟨fun i j hlt ↦ by rw [hval, (hudl i j).1 hlt]; rfl,
         fun i j heq ↦ by rw [hval, (hudl i j).2.1 heq, h1F]⟩
    have hm_levi : lift m₀ ∈ glStandardLevi F b :=
      fun i j hne ↦ by rw [hval, (hudl i j).2.2.1 hne]; rfl
    have hm_K : lift m₀ ∈ glStandardParahoricProP F b₀ :=
      mem_glStandardParahoricProP_iff.mpr ⟨(equivIntegralSubgroup _ _ m₀).2, fun i j hlt ↦ by
        by_cases hbe : b i = b j
        · exact ⟨_, Ideal.add_mem _ ((hudl i j).2.2.2.1 hbe) (Ideal.Quotient.eq_zero_iff_mem.mp
            (hk₀_tri hlt)), by rw [hval, Subring.coe_add, AddSubgroupClass.coe_sub]
                               exact sub_add_cancel _ _⟩
        · exact ⟨0, Ideal.zero_mem _, by rw [hval, (hudl i j).2.2.1 hbe]⟩, fun i j heq ↦ by
        have h2 : (k₀ : Matrix _ _ 𝒪[F]) i j - (1 : Matrix _ _ 𝒪[F]) i j ∈ 𝓂[F] :=
          Ideal.Quotient.eq.mp ((hk₀_diag i j heq).trans
            (by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]))
        exact ⟨_, Ideal.add_mem _ ((hudl i j).2.2.2.1 (eq_of_ref href heq)) h2, by
          rw [hval, ← h1F, Subring.coe_add, AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub]
          exact sub_add_sub_cancel _ _ _⟩⟩; have hy_K : lift y₀ ∈ glStandardParahoricProP F b₀ :=
      mem_glStandardParahoricProP_iff.mpr ⟨(equivIntegralSubgroup _ _ y₀).2, fun i j hlt ↦ by
        rcases lt_trichotomy (b j) (b i) with h1 | h1 | h1
        · exact ⟨_, (hudl i j).2.2.2.2.2.2 h1, (hval y₀ i j).symm⟩
        · exact ⟨0, Ideal.zero_mem _, by rw [hval, (hudl i j).2.2.2.2.2.1 h1.symm, h1F,
            Matrix.one_apply_ne (fun h ↦ ne_of_gt hlt (congrArg b₀ h))]; rfl⟩
        · exact (lt_asymm hlt (href i j h1)).elim, fun i j heq ↦ ⟨0, Ideal.zero_mem _, by
          rw [hval, (hudl i j).2.2.2.2.2.1 (eq_of_ref href heq), h1F, sub_self]; rfl⟩⟩
    have hy_neg : lift y₀ ∈ unipotentRad (glStandardParabolic F (Fin.rev ∘ b))
        (glStandardLeviProj F (Fin.rev ∘ b)) := mem_unipotentRad_glStandardParabolic_iff.mpr
      ⟨fun i j hlt ↦ by rw [hval, (hudl i j).2.2.2.2.1 (fin_rev_lt.mp hlt)]; rfl,
       fun i j heq ↦ by rw [hval, (hudl i j).2.2.2.2.2.1 (fin_rev_eq.mp heq), h1F]⟩
    exact ⟨⟨lift n₀, hn_unip⟩, mem_glStandardParahoricProP_of_unip_int href hn_unip
        (equivIntegralSubgroup _ _ n₀).2, ⟨lift m₀, fun i j hlt ↦ hm_levi i j (ne_of_gt hlt)⟩,
      ⟨hm_levi, hm_K⟩, lift y₀, ⟨hy_K, hy_neg⟩, by
        change k' = lift n₀ * lift m₀ * lift y₀
        rw [show k' = lift k₀ by simp [lift, k₀], hk₀eq, map_mul, map_mul]⟩

/-- Ambient subgroup projection of `glStandardParahoricProPIwahoriDecomposition`. -/
theorem glStandardParahoricProPIwahoriDecomposition_K :
    (glStandardParahoricProPIwahoriDecomposition (F := F) b b₀ href).K =
      glStandardParahoricProP F b₀ := rfl

/-- Positive unipotent factor of `glStandardParahoricProPIwahoriDecomposition`. -/
theorem glStandardParahoricProPIwahoriDecomposition_KPos :
    (glStandardParahoricProPIwahoriDecomposition (F := F) b b₀ href).KPos =
      (glStandardParahoricProP F b₀).comap (unipotentRad (glStandardParabolic F b)
        (glStandardLeviProj F b)).subtype continuous_subtype_val := rfl

/-- Levi factor of `glStandardParahoricProPIwahoriDecomposition`. -/
theorem glStandardParahoricProPIwahoriDecomposition_KM :
    (glStandardParahoricProPIwahoriDecomposition (F := F) b b₀ href).KM = (glStandardLevi F b ⊓
      (glStandardParahoricProP F b₀).toSubgroup).subgroupOf (glStandardParabolic F b) := rfl

/-- Opposite unipotent factor of `glStandardParahoricProPIwahoriDecomposition`. -/
theorem glStandardParahoricProPIwahoriDecomposition_KNeg :
    (glStandardParahoricProPIwahoriDecomposition (F := F) b b₀ href).KNeg =
      (glStandardParahoricProP F b₀).toSubgroup ⊓ unipotentRad (glStandardParabolic F (Fin.rev ∘ b))
        (glStandardLeviProj F (Fin.rev ∘ b)) := rfl
end
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma diagGL_conj_entry (b : Fin n → Fin r) (π : Fˣ) (m : ℤ) (X : GL (Fin n) F) (i j) :
    ((((TauCeti.diagGL fun l ↦ π ^ (-(b l : ℤ))) ^ m * X *
        ((TauCeti.diagGL fun l ↦ π ^ (-(b l : ℤ))) ^ m)⁻¹ : GL (Fin n) F) :
      Matrix (Fin n) (Fin n) F) i j) =
      ((π ^ (m * ((b j : ℤ) - (b i : ℤ))) : Fˣ) : F) * (X : Matrix _ _ F) i j := by
  let d : Fin n → Fˣ := fun l ↦ π ^ (-(b l : ℤ))
  have hz : TauCeti.diagGL d ^ m = TauCeti.diagGL (d ^ m) := (map_zpow TauCeti.diagGL d m).symm
  rw [show (TauCeti.diagGL d ^ m)⁻¹ = TauCeti.diagGL (d ^ m)⁻¹ by rw [hz, ← map_inv], hz,
    Units.val_mul, Units.val_mul, TauCeti.diagGL_coe, TauCeti.diagGL_coe, Matrix.mul_diagonal,
    Matrix.diagonal_mul, mul_assoc, mul_comm ((X : Matrix _ _ F) i j), ← mul_assoc]
  congr 1; rw [← Units.val_mul]; congr 1
  change (π ^ (-(b i : ℤ))) ^ m * ((π ^ (-(b j : ℤ))) ^ m)⁻¹ = _
  rw [← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_neg, ← _root_.zpow_add]; congr 1; ring

private lemma diagGL_pow_conj_unip_mem_integral (b : Fin n → Fin r) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (m : ℕ) {u : GL (Fin n) F}
    (hu : u ∈ unipotentRad (glStandardParabolic F b) (glStandardLeviProj F b))
    (hk₁ : ∀ p : Fin n × Fin n, ∃ l ≤ m, (π : F) ^ l * (u : Matrix _ _ F) p.1 p.2 ∈ 𝒪[F])
    (hk₂ : ∀ p : Fin n × Fin n, ∃ l ≤ m, (π : F) ^ l * (↑u⁻¹ : Matrix _ _ F) p.1 p.2 ∈ 𝒪[F]) :
    TauCeti.diagGL (fun i ↦ π ^ (-(b i : ℤ))) ^ m * u *
      (TauCeti.diagGL (fun i ↦ π ^ (-(b i : ℤ))) ^ m)⁻¹ ∈ integralSubgroup (Fin n) 𝒪[F] := by
  let a := TauCeti.diagGL fun i ↦ π ^ (-(b i : ℤ)); have h1 : ∀ {X : GL (Fin n) F},
      X ∈ unipotentRad (glStandardParabolic F b) (glStandardLeviProj F b) →
      (∀ p : Fin n × Fin n, ∃ l ≤ m, (π : F) ^ l * (X : Matrix _ _ F) p.1 p.2 ∈ 𝒪[F]) →
      ∀ i j, ((a ^ m * X * (a ^ m)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] :=
    fun {X} hXu hk i j ↦ by
    obtain ⟨ϖ, _, hϖeq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
    have hc := diagGL_conj_entry b π (m : ℤ) X i j; rw [zpow_natCast] at hc; rw [hc]
    have ⟨hXtri, hXdiag⟩ := mem_unipotentRad_glStandardParabolic_iff.mp hXu
    rcases lt_trichotomy (b i) (b j) with hlt | heq | hgt
    · obtain ⟨l, hlm, hmem⟩ := hk (i, j); have hge : l ≤ m * ((b j).val - (b i).val) :=
        hlm.trans (Nat.le_mul_of_pos_right m (Nat.sub_pos_of_lt hlt))
      rw [show (m : ℤ) * ((b j : ℤ) - (b i : ℤ)) = ((m * ((b j).val - (b i).val) : ℕ) : ℤ) by
          push_cast [Nat.cast_sub (le_of_lt (hlt : (b i).val < (b j).val))]; rfl,
        zpow_natCast, Units.val_pow_eq_pow_val, ← Nat.sub_add_cancel hge, pow_add, mul_assoc]
      exact mul_mem (pow_mem (hϖeq ▸ ϖ.2) _) hmem
    · rw [heq, sub_self, mul_zero, zpow_zero, Units.val_one, one_mul, hXdiag i j heq]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · rw [hXtri hgt, mul_zero]; exact zero_mem _
  refine mem_integralSubgroup_iff.mpr ⟨h1 hu hk₁, fun i j ↦ ?_⟩
  rw [show (a ^ m * u * (a ^ m)⁻¹)⁻¹ = a ^ m * u⁻¹ * (a ^ m)⁻¹ by group]
  exact h1 (inv_mem hu) hk₂ i j

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma diagGL_mem_glStandardParabolic (b : Fin n → Fin r) (π : Fˣ) :
    TauCeti.diagGL (fun i ↦ π ^ (-(b i : ℤ))) ∈ glStandardParabolic F b := fun i j hlt ↦ by
  rw [TauCeti.diagGL_coe]; exact Matrix.diagonal_apply_ne _ (fun h ↦ ne_of_gt hlt (congrArg b h))

private lemma diagGL_conj_unip_one_mem_integral (b : Fin n → Fin r) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {u : GL (Fin n) F}
    (hu : u ∈ unipotentRad (glStandardParabolic F b) (glStandardLeviProj F b))
    (hint : u ∈ integralSubgroup (Fin n) 𝒪[F]) : TauCeti.diagGL (fun i ↦ π ^ (-(b i : ℤ))) * u *
      (TauCeti.diagGL (fun i ↦ π ^ (-(b i : ℤ))))⁻¹ ∈ integralSubgroup (Fin n) 𝒪[F] := by
  have h1 : ∀ {X : GL (Fin n) F}, X ∈ integralSubgroup (Fin n) 𝒪[F] → ∀ p : Fin n × Fin n,
      ∃ l ≤ 1, (π : F) ^ l * (X : Matrix _ _ F) p.1 p.2 ∈ 𝒪[F] := fun hX p ↦
    ⟨0, Nat.zero_le 1, by simpa using (mem_integralSubgroup_iff.mp hX).1 p.1 p.2⟩
  simpa only [pow_one] using
    diagGL_pow_conj_unip_mem_integral b hπ 1 hu (h1 hint) (h1 (inv_mem hint))
section
variable (b : Fin n → Fin r) (b₀ : Fin n → Fin r₀) (href : ∀ i j, b i < b j → b₀ i < b₀ j)
  {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
/-- Contracting central Levi element `a_b = diag(π^{-b(i)})` for `glStandardParahoricProP`. -/
@[expose] noncomputable def glStandardParahoricProPContractingElement :
    ContractingLeviElement (glStandardParahoricProPIwahoriDecomposition (F := F) b b₀ href) where
  elem := ⟨TauCeti.diagGL fun i ↦ π ^ (-(b i : ℤ)), by exact diagGL_mem_glStandardParabolic b π⟩
  central_KM m hm := Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ by
    simp only [Subgroup.coe_mul, Units.val_mul, TauCeti.diagGL_coe, Matrix.diagonal_mul,
      Matrix.mul_diagonal]; by_cases h : b i = b j
    · simp only [h]; ring
    · rw [show (m.1 : Matrix _ _ F) i j = 0 from hm.1 i j h, mul_zero, zero_mul]
  contract_KNeg y hy := by
    rcases hy with ⟨hyK, hyN⟩; let a : GL (Fin n) F := TauCeti.diagGL fun i ↦ π ^ (-(b i : ℤ))
    let a' : GL (Fin n) F := TauCeti.diagGL fun i ↦ π ^ (-((Fin.rev ∘ b) i : ℤ))
    have hconj_eq : a⁻¹ * y * a = a' * y * a'⁻¹ := Units.ext <| Matrix.ext fun i j ↦ by
      have h1 := diagGL_conj_entry b π (-1) y i j; rw [_root_.zpow_neg_one, inv_inv] at h1
      have h2 := diagGL_conj_entry (Fin.rev ∘ b) π 1 y i j; rw [zpow_one] at h2
      rw [h1, h2]; congr 3; have hi := (b i).isLt; have hj := (b j).isLt
      simp only [Function.comp_apply, Fin.val_rev]; omega
    have hyint := glStandardParahoricProP_le_integralSubgroup b₀ hyK
    have hyN' := hconj_eq ▸ conj_mem_unipotentRad ⟨a', diagGL_mem_glStandardParabolic _ π⟩ hyN
    have hmem_int := hconj_eq ▸ diagGL_conj_unip_one_mem_integral (Fin.rev ∘ b) hπ hyN hyint
    obtain ⟨ϖ, hϖ, hϖeq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
    have ⟨_, hy1'⟩ := mem_unipotentRad_glStandardParabolic_iff.mp hyN'
    refine ⟨mem_glStandardParahoricProP_iff.mpr ⟨hmem_int, fun i j hlt ↦ ?_, fun i j heq ↦
      ⟨0, Ideal.zero_mem _, by rw [hy1' i j (fin_rev_eq.mpr (eq_of_ref href heq)), sub_self]
                               rfl⟩⟩, hyN'⟩; rcases lt_trichotomy (b j) (b i) with h1 | h1 | h1
    · have hc := diagGL_conj_entry b π (-1) y i j; rw [_root_.zpow_neg_one, inv_inv] at hc; rw [hc]
      rw [show (-1 : ℤ) * ((b j : ℤ) - (b i : ℤ)) = (((b i).val - (b j).val : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (le_of_lt (h1 : (b j).val < (b i).val))]; ring, zpow_natCast,
        Units.val_pow_eq_pow_val, show (b i).val - (b j).val = ((b i).val - (b j).val - 1) + 1 by
        omega, pow_succ]
      exact ⟨ϖ ^ ((b i).val - (b j).val - 1) * ϖ * ⟨_, (mem_integralSubgroup_iff.mp hyint).1 i j⟩,
        Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
          (hϖ.maximalIdeal_eq ▸ Ideal.subset_span rfl)), by push_cast; rw [hϖeq]⟩
    · exact ⟨0, Ideal.zero_mem _, by rw [hy1' i j (fin_rev_eq.mpr h1.symm),
        Matrix.one_apply_ne (fun h ↦ ne_of_gt hlt (congrArg b₀ h))]; rfl⟩
    · exact (lt_asymm hlt (href i j h1)).elim
  contract_KPos u hu := by exact mem_glStandardParahoricProP_of_unip_int href (conj_mem_unipotentRad
    ⟨_, diagGL_mem_glStandardParabolic b π⟩ u.2) (diagGL_conj_unip_one_mem_integral b hπ u.2
      (glStandardParahoricProP_le_integralSubgroup b₀ hu))
  exhaust_unip u := by
    choose k₁ hk₁ using fun p : Fin n × Fin n ↦
      exists_pow_uniformizer_mul_mem_integer hπ ((u.1 : Matrix _ _ F) p.1 p.2)
    choose k₂ hk₂ using fun p : Fin n × Fin n ↦
      exists_pow_uniformizer_mul_mem_integer hπ ((↑u.1⁻¹ : Matrix _ _ F) p.1 p.2)
    let m := max (Finset.univ.sup k₁) (Finset.univ.sup k₂)
    let aP : glStandardParabolic F b := ⟨_, diagGL_mem_glStandardParabolic b π⟩
    refine ⟨m, ?_⟩; change ((aP ^ m : glStandardParabolic F b) : GL (Fin n) F) * u.1 *
      (((aP ^ m : glStandardParabolic F b) : GL (Fin n) F))⁻¹ ∈ glStandardParahoricProP F b₀
    rw [Subgroup.coe_pow]; exact mem_glStandardParahoricProP_of_unip_int href
      (by simpa only [Subgroup.coe_pow] using conj_mem_unipotentRad (aP ^ m) u.2)
      (diagGL_pow_conj_unip_mem_integral b hπ m u.2
        (fun p ↦ ⟨k₁ p, (Finset.le_sup (Finset.mem_univ p)).trans (le_max_left _ _), hk₁ p⟩)
        (fun p ↦ ⟨k₂ p, (Finset.le_sup (Finset.mem_univ p)).trans (le_max_right _ _), hk₂ p⟩))

/-- Underlying element of `glStandardParahoricProPContractingElement`. -/
theorem glStandardParahoricProPContractingElement_elem :
    ((glStandardParahoricProPContractingElement (F := F) b b₀ href hπ).elem : GL (Fin n) F) =
      TauCeti.diagGL (fun i ↦ π ^ (-(b i : ℤ))) := rfl
end
/-- **Unconditional Depth-Zero Preservation for `GL_n(F)`**. -/
theorem gl_depthZero_jacquet_preserves_depthZero {k : Type*} [CommRing k] (b : Fin n → Fin r)
    (hb : Monotone b) (δ : glStandardLevi F b →* kˣ) (hδ : ∀ p : glStandardParabolic F b,
      (p : GL (Fin n) F) ∈ glLevelOneCongruence F n → δ (glStandardLeviProj F b p) = 1)
    {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (GL (Fin n) F) V}
    (hgen : IsParahoricGenerated (glLevelOneCongruence F n).toSubgroup ρ) :
    IsParahoricGenerated (((glLevelOneCongruence F n).toSubgroup.subgroupOf
        (glStandardParabolic F b)).map (glStandardLeviProj F b))
      (jacquet (glStandardParabolic F b) (glStandardLeviProj F b)
        (glStandardLeviProj_surjective F b) δ ρ) := by
  refine isParahoricGenerated_jacquet_of_normal_iwasawa (glStandardLeviProj_surjective F b) δ
    (fun g ↦ ?_) (fun x hx u hu ↦ glLevelOneCongruence_normal n hx hu) hδ hgen
  obtain ⟨u, huB, x, hxK, rfl⟩ := exists_iwasawa_upper F n g
  exact ⟨u, fun i j hlt ↦ (TauCeti.UpperTriangularGroup.mem_iff.mp huB)
    (lt_of_not_ge fun hle ↦ not_le_of_gt hlt (hb hle)), x, hxK, rfl⟩
section GLMainTheorems
variable {k V V₁ V₂ V₃ : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
/-- **Unconditional Exactness of Standard Parabolic Jacquet Restriction for `GL_n(F)`**. -/
theorem gl_standardParabolic_jacquet_exact (b : Fin n → Fin r) (δ : glStandardLevi F b →* kˣ)
    {ρ₁ : Representation k (GL (Fin n) F) V₁} {ρ₂ : Representation k (GL (Fin n) F) V₂}
    {ρ₃ : Representation k (GL (Fin n) F) V₃} (hρ₂ : ρ₂.IsSmooth) (hρ₃ : ρ₃.IsSmooth)
    (f : IntertwiningMap ρ₁ ρ₂) (g : IntertwiningMap ρ₂ ρ₃) (hfg : Function.Exact f g) :
    Function.Exact (f.jacquetMap (glStandardParabolic F b) (glStandardLeviProj F b)
        (glStandardLeviProj_surjective F b) δ) (g.jacquetMap (glStandardParabolic F b)
        (glStandardLeviProj F b) (glStandardLeviProj_surjective F b) δ) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F); exact parahoricBlock_exact_jacquet
    (glStandardParahoricProPIwahoriDecomposition (F := F) b b fun _ _ h ↦ h)
    (glStandardParahoricProPContractingElement (F := F) b b (fun _ _ h ↦ h) hπ)
    (glStandardLeviProj_surjective F b) δ hρ₂ hρ₃ f g hfg
section
variable (b : Fin n → Fin r) (b₀ : Fin n → Fin r₀) (href : ∀ i j, b i < b j → b₀ i < b₀ j)
  {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) (δ : glStandardLevi F b →* kˣ)
  (hδ : ∀ m ∈ (glStandardParahoricProPIwahoriDecomposition (F := F) b b₀ href).KM,
    δ (glStandardLeviProj F b m) = 1) {ρ : Representation k (GL (Fin n) F) V} (hρ : ρ.IsSmooth)
/-- **Parahoric Pro-`p` Jacquet Injectivity for `GL_n(F)`**. -/
theorem gl_parahoricProP_jacquet_injective (hU : Function.Injective (contractingHeckeOp
      (glStandardParahoricProPIwahoriDecomposition (F := F) b b₀ href)
      (glStandardParahoricProPContractingElement (F := F) b b₀ href hπ) hρ)) :
    Function.Injective (parahoricJacquetMap
      (glStandardParahoricProPIwahoriDecomposition (F := F) b b₀ href)
      (glStandardLeviProj_surjective F b) δ hδ ρ) :=
  moyPrasad_depthZero_jacquet_injective _ _ _ δ hδ hρ hU

include hδ in
/-- **Frobenius Principal-Series Embedding for Parahoric-Supported Irreducible Representations**. -/
theorem gl_parahoricProP_frobenius_embedding [hIrr : ρ.IsIrreducible]
    (hnt : Nontrivial (invariants (ρ.comp (glStandardParahoricProP F b₀).toSubgroup.subtype)))
    (hU : Function.Injective (contractingHeckeOp
      (glStandardParahoricProPIwahoriDecomposition (F := F) b b₀ href)
      (glStandardParahoricProPContractingElement (F := F) b b₀ href hπ) hρ)) :
    ∃ Φ : IntertwiningMap ρ (smoothParabolicInd (glStandardParabolic F b) (glStandardLeviProj F b) δ
      (jacquet (glStandardParabolic F b) (glStandardLeviProj F b)
        (glStandardLeviProj_surjective F b) δ ρ)), Function.Injective Φ := by
  let P := glStandardParabolic F b; let πb := glStandardLeviProj F b
  let hπb := glStandardLeviProj_surjective F b
  let Φ := (smoothParabolicFrobeniusEquiv P πb hπb δ hρ (jacquet P πb hπb δ ρ)).symm (.id _)
  obtain ⟨v, hv⟩ := exists_ne
    (0 : invariants (ρ.comp (glStandardParahoricProP F b₀).toSubgroup.subtype))
  have hΦne : Φ ≠ 0 := fun h0 ↦ hv <| gl_parahoricProP_jacquet_injective (F := F) b b₀ href hπ δ
    hδ hρ hU ((Subtype.ext <| by
      have hid : IntertwiningMap.id (jacquet P πb hπb δ ρ) = 0 := by
        rw [← (smoothParabolicFrobeniusEquiv P πb hπb δ hρ _).apply_symm_apply (.id _)]
        change (smoothParabolicFrobeniusEquiv P πb hπb δ hρ _) Φ = 0; rw [h0, map_zero]
      exact congrArg (· (Coinvariants.mk _ v.1)) hid).trans (map_zero _).symm)
  let K : Subrepresentation ρ := ⟨LinearMap.ker Φ.toLinearMap, fun g x hx ↦ by
    rw [LinearMap.mem_ker]; change Φ (ρ g x) = 0; have hx' : Φ x = 0 := LinearMap.mem_ker.mp hx
    rw [IntertwiningMap.isIntertwining _ _ Φ, hx', map_zero]⟩
  exact ⟨Φ, (LinearMap.ker_eq_bot (f := Φ.toLinearMap)).mp (congrArg Subrepresentation.toSubmodule
    <| (IsSimpleOrder.eq_bot_or_eq_top K).resolve_right fun htop ↦ hΦne (IntertwiningMap.ext
      (LinearMap.ext fun x ↦ LinearMap.mem_ker.mp (show x ∈ K.toSubmodule from htop ▸ trivial))))⟩
end
end GLMainTheorems
end GLParahoricAndUDL
/-! ### Section 5: Ground Evaluations and Drop-One Sharpness Counterexamples -/
section GroundEvaluationsAndSharpness
/-- Zero-binder evaluation on `GL_2(ℚ_[2])`: `parahoricJacquetMap` is bijective on `ℚ^{I_+}`. -/
theorem gl2_padicTwo_proPIwahori_trivial_jacquet_bijective :
    let D := glStandardParahoricProPIwahoriDecomposition (F := ℚ_[2]) (id : Fin 2 → Fin 2) id
      (fun _ _ h ↦ h)
    Nonempty (ContractingLeviElement D) ∧ D.K = glProPIwahori ℚ_[2] 2 ∧ Nat.card 𝓀[ℚ_[2]] = 2 ∧
      Function.Bijective (parahoricJacquetMap D (glStandardLeviProj_surjective ℚ_[2] id) 1
        (fun _ _ ↦ rfl) (Representation.trivial ℚ (GL (Fin 2) ℚ_[2]) ℚ)) ∧
      Module.finrank ℚ (invariants ((Representation.trivial ℚ (GL (Fin 2) ℚ_[2]) ℚ).comp
        D.K.toSubgroup.subtype)) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro D; obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := ℚ_[2])
  let C := glStandardParahoricProPContractingElement (F := ℚ_[2]) (id : Fin 2 → Fin 2) id
    (fun _ _ h ↦ h) hπ; let ρ := Representation.trivial ℚ (GL (Fin 2) ℚ_[2]) ℚ
  have hρ : ρ.IsSmooth := isSmooth_iff.mpr fun _ ↦ ⟨⊤, fun _ _ ↦ rfl⟩
  refine ⟨⟨C⟩, rfl, Padic.natCard_residueField 2,
    ⟨moyPrasad_depthZero_jacquet_injective D C _ 1 (fun _ _ ↦ rfl) hρ (by
      rw [show contractingHeckeOp D C hρ = LinearMap.id from LinearMap.ext fun v ↦ Subtype.ext <|
        smoothAverage_eq_self_of_mem ρ hρ D.K D.isCompact_K v.2]; exact Function.injective_id),
      fun ⟨q, _⟩ ↦ by induction q using Coinvariants.induction_on with
        | h x => exact ⟨⟨x, fun _ ↦ rfl⟩, rfl⟩⟩,
    by rw [LinearEquiv.finrank_eq (LinearEquiv.ofTop _ (Submodule.eq_top_iff'.mpr fun _ _ ↦ rfl)),
      Module.finrank_self]⟩

private def DyadicAffine : Type := ℤ × ℚ_[2]

private noncomputable instance : Group DyadicAffine where
  mul g h := (g.1 + h.1, g.2 + (2 : ℚ_[2]) ^ g.1 * h.2)
  one := (0, 0); inv g := (-g.1, -((2 : ℚ_[2]) ^ (-g.1) * g.2))
  mul_assoc a b c := Prod.ext (add_assoc _ _ _) <| by
    change (a.2 + (2 : ℚ_[2]) ^ a.1 * b.2) + (2 : ℚ_[2]) ^ (a.1 + b.1) * c.2 =
      a.2 + (2 : ℚ_[2]) ^ a.1 * (b.2 + (2 : ℚ_[2]) ^ b.1 * c.2)
    rw [mul_add, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), add_assoc]
  one_mul a := Prod.ext (zero_add _) (by change 0 + (2 : ℚ_[2]) ^ (0 : ℤ) * a.2 = _; simp)
  mul_one a := Prod.ext (add_zero _) (by change a.2 + (2 : ℚ_[2]) ^ a.1 * 0 = a.2; simp)
  inv_mul_cancel a := Prod.ext (neg_add_cancel _) <| by
    change -((2 : ℚ_[2]) ^ (-a.1) * a.2) + (2 : ℚ_[2]) ^ (-a.1) * a.2 = 0; exact neg_add_cancel _

private noncomputable instance : TopologicalSpace DyadicAffine :=
  inferInstanceAs (TopologicalSpace (ℤ × ℚ_[2]))

private noncomputable instance : IsTopologicalGroup DyadicAffine where
  continuous_mul := ((continuous_of_discreteTopology (f := fun p : ℤ × ℤ ↦ p.1 + p.2)).comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
    ((continuous_snd.comp continuous_fst).add
      (((continuous_of_discreteTopology (f := fun k : ℤ ↦ (2 : ℚ_[2]) ^ k)).comp
        (continuous_fst.comp continuous_fst)).mul (continuous_snd.comp continuous_snd)))
  continuous_inv := ((continuous_of_discreteTopology (f := fun k : ℤ ↦ -k)).comp
    continuous_fst).prodMk ((((continuous_of_discreteTopology
      (f := fun k : ℤ ↦ (2 : ℚ_[2]) ^ (-k))).comp continuous_fst).mul continuous_snd).neg)

/-- **Drop-One Sharpness (Dropping `Injective U_a`)**: on `ℤ ⋉ ℚ_[2]` acting on `c-Ind_K^G 1`,
both `U_a` and `parahoricJacquetMap` fail to be injective. -/
theorem exists_noninjective_parahoricJacquetMap_of_noninjective_contractingHeckeOp :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (M : Type)
      (_ : Group M) (P : Subgroup G) (π : P →* M) (hπ : Function.Surjective π)
      (D : ParahoricIwahoriDecomposition P π) (C : ContractingLeviElement D) (V : Type)
      (_ : AddCommGroup V) (_ : Module ℚ V) (ρ : Representation ℚ G V) (hρ : ρ.IsSmooth),
      ¬ Function.Injective (contractingHeckeOp D C hρ) ∧
      ¬ Function.Injective (parahoricJacquetMap D hπ 1 (fun _ _ ↦ rfl) ρ) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have h2ne : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  have h2int : (2 : ℚ_[2]) ∈ 𝒪[ℚ_[2]] := by simp
  let mkD (e : ℤ) (s : ℚ_[2]) : DyadicAffine := (e, s)
  let π : (⊤ : Subgroup DyadicAffine) →* Multiplicative ℤ :=
    ⟨⟨fun g ↦ Multiplicative.ofAdd g.1.1, rfl⟩, fun _ _ ↦ rfl⟩
  have hπ : Function.Surjective π := fun z ↦ ⟨⟨mkD (Multiplicative.toAdd z) 0, trivial⟩, rfl⟩
  let K : OpenSubgroup DyadicAffine :=
    { carrier := ({0} : Set ℤ) ×ˢ (𝒪[ℚ_[2]] : Set ℚ_[2]), one_mem' := ⟨rfl, zero_mem _⟩
      mul_mem' := by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, hx⟩ ⟨rfl, hy⟩; exact ⟨add_zero 0, by
        change _ + (2 : ℚ_[2]) ^ (0 : ℤ) * _ ∈ _; rw [zpow_zero, one_mul]; exact add_mem hx hy⟩
      inv_mem' := by rintro ⟨_, s⟩ ⟨rfl, hx⟩; exact ⟨neg_zero, by
        change -((2 : ℚ_[2]) ^ (-(0 : ℤ)) * s) ∈ 𝒪[ℚ_[2]]; simpa using neg_mem hx⟩
      isOpen' := (isOpen_discrete {0}).prod (Valuation.isOpen_integer (v := valuation ℚ_[2])) }
  have hK_comp : IsCompact (K : Set DyadicAffine) := isCompact_singleton.prod ((Set.ext fun _ ↦
    Valuation.mem_integer_iff _ _ : (𝒪[ℚ_[2]] : Set ℚ_[2]) = {x | valuation ℚ_[2] x ≤ 1}) ▸
      IsNonarchimedeanLocalField.isCompact_closedBall ℚ_[2] 1)
  let N := unipotentRad (⊤ : Subgroup DyadicAffine) π
  have hN_iff : ∀ g : DyadicAffine, g ∈ N ↔ g.1 = 0 := fun g ↦
    ⟨fun h ↦ by simpa [π, N, mem_unipotentRad_iff] using h,
     fun h ↦ mem_unipotentRad_iff.mpr ⟨trivial, by simpa [π] using h⟩⟩
  let D : ParahoricIwahoriDecomposition (⊤ : Subgroup DyadicAffine) π :=
    { K := K, isCompact_K := hK_comp, KPos := K.comap N.subtype continuous_subtype_val
      isCompact_KPos := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr <|
        (show Subtype.val '' ((K.comap N.subtype continuous_subtype_val : OpenSubgroup N) : Set N) =
            (K : Set DyadicAffine) by ext g; exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx,
              fun hg ↦ ⟨⟨g, (hN_iff g).mpr hg.1⟩, hg, rfl⟩⟩) ▸ hK_comp
      KPos_le _ hx := hx, KM := ⊥, KM_le _ hm := by rw [Subgroup.mem_bot.mp hm]; exact K.one_mem
      KNeg := ⊥, KNeg_le := bot_le, factor_eq k hk := ⟨⟨k, (hN_iff k).mpr hk.1⟩, hk, 1,
        Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩ }
  have hpow_elem : ∀ r : ℕ, ((⟨mkD 1 0, trivial⟩ : (⊤ : Subgroup DyadicAffine)) ^ r).1 =
      mkD (r : ℤ) 0 := Nat.rec rfl fun r ih ↦ by
    rw [pow_succ, Subgroup.coe_mul, ih]
    exact Prod.ext (by change (r : ℤ) + 1 = _; push_cast; rfl) (by change 0 + _ * 0 = 0; simp)
  have hconj : ∀ (r : ℤ) (n : N), mkD r 0 * n.1 * (mkD r 0)⁻¹ = mkD 0 ((2 : ℚ_[2]) ^ r * n.1.2) :=
    fun r n ↦ Prod.ext (by change r + n.1.1 + (-r) = 0; rw [(hN_iff n.1).mp n.2]; omega)
      (by change (0 + (2 : ℚ_[2]) ^ r * n.1.2) + _ * (-((2 : ℚ_[2]) ^ (-r) * 0)) = _; simp [mkD])
  let C : ContractingLeviElement D :=
    { elem := ⟨mkD 1 0, trivial⟩, central_KM m hm := by simp [Subgroup.mem_bot.mp hm]
      contract_KNeg y hy := by simp [Subgroup.mem_bot.mp hy]
      contract_KPos n hn := by change mkD 1 0 * n.1 * (mkD 1 0)⁻¹ ∈ K; rw [hconj 1 n]
                               refine ⟨rfl, ?_⟩; dsimp [mkD]; rw [zpow_one]
                               exact mul_mem h2int hn.2
      exhaust_unip n := by obtain ⟨r, hr⟩ := exists_pow_uniformizer_mul_mem_integer
                             (TauCeti.Padic.isUniformizer_natCast_self 2) n.1.2
                           refine ⟨r, ?_⟩; change (((⟨mkD 1 0, trivial⟩ :
                             (⊤ : Subgroup DyadicAffine)) ^ r).1 * n.1 * (((⟨mkD 1 0, trivial⟩ :
                             (⊤ : Subgroup DyadicAffine)) ^ r).1)⁻¹) ∈ K
                           rw [hpow_elem r, hconj (r : ℤ) n]; refine ⟨rfl, ?_⟩
                           dsimp [mkD]; rw [zpow_natCast]; simpa using hr }
  let Q := DyadicAffine ⧸ K.toSubgroup; let q₀ : Q := QuotientGroup.mk (1 : DyadicAffine)
  let ρ : Representation ℚ DyadicAffine (Q →₀ ℚ) :=
    ⟨⟨fun g ↦ Finsupp.lmapDomain ℚ ℚ (g • ·), LinearMap.ext fun _ ↦ by simp [Finsupp.lmapDomain]⟩,
      fun g h ↦ LinearMap.ext fun v ↦ by
        simpa [Finsupp.lmapDomain, ← Finsupp.mapDomain_comp] using
          congrArg (Finsupp.mapDomain · v) (funext fun q : Q ↦ mul_smul g h q)⟩
  have hρ : ρ.IsSmooth := isSmooth_iff.mpr fun v ↦ by
    induction v using Finsupp.induction with
    | zero => exact ⟨⊤, fun _ _ ↦ map_zero _⟩
    | single_add q c f _ _ ih =>
      obtain ⟨U₁, hU₁⟩ := ih; induction q using QuotientGroup.induction_on with | H x =>
      refine ⟨K.comap (MulAut.conj x⁻¹) (IsTopologicalGroup.continuous_conj x⁻¹) ⊓ U₁,
        fun g ⟨hg1, hg2⟩ ↦ by
          rw [map_add, hU₁ g hg2]; congr 1
          change Finsupp.mapDomain (g • ·) (Finsupp.single (x : Q) c) = Finsupp.single (x : Q) c
          rw [Finsupp.mapDomain_single]; congr 1; change ((g * x : DyadicAffine) : Q) = (x : Q)
          rw [QuotientGroup.eq]; simpa [mul_assoc] using K.inv_mem hg1⟩
  let n₀ : DyadicAffine := mkD 0 (2 : ℚ_[2])⁻¹; let w₁ : Q →₀ ℚ := Finsupp.single q₀ 1
  have hn₀_notK : n₀ ∉ K := fun ⟨_, h2inv⟩ ↦ by
    obtain ⟨ϖ, hϖ, hϖeq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := ℚ_[2])
      (Units.mk0 (2 : ℚ_[2]) h2ne)).mp (TauCeti.Padic.isUniformizer_natCast_self 2)
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨⟨(2 : ℚ_[2])⁻¹, h2inv⟩, Subtype.ext <| by
      change (ϖ : ℚ_[2]) * (2 : ℚ_[2])⁻¹ = 1; rw [hϖeq]; exact mul_inv_cancel₀ h2ne⟩)
  have hw₁K : w₁ ∈ invariants (ρ.comp K.toSubgroup.subtype) := fun x ↦ by
    change Finsupp.mapDomain (x.1 • ·) (Finsupp.single q₀ 1) = Finsupp.single q₀ 1
    rw [Finsupp.mapDomain_single]; congr 1; change ((x.1 * 1 : DyadicAffine) : Q) = q₀
    rw [mul_one]; exact (QuotientGroup.eq.mpr (by simp)).symm
  let v₀ : Q →₀ ℚ := ρ n₀ w₁ - w₁
  have hv₀K : v₀ ∈ invariants (ρ.comp K.toSubgroup.subtype) := fun x ↦ by
    have hcomm : x.1 * n₀ = n₀ * x.1 := Prod.ext (add_comm _ _) <| by
      change x.1.2 + (2 : ℚ_[2]) ^ x.1.1 * (2 : ℚ_[2])⁻¹ =
        (2 : ℚ_[2])⁻¹ + (2 : ℚ_[2]) ^ (0 : ℤ) * x.1.2; rw [x.2.1]; simp [add_comm]
    have hxfix : ρ x.1 w₁ = w₁ := hw₁K x; change ρ x.1 (ρ n₀ w₁ - w₁) = ρ n₀ w₁ - w₁
    rw [map_sub, ← mul_apply_eq_comp, ← map_mul, hcomm, map_mul, mul_apply_eq_comp, hxfix]
  have hv₀_ne : (⟨v₀, hv₀K⟩ : invariants (ρ.comp K.toSubgroup.subtype)) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun f : Q →₀ ℚ ↦ f q₀) (congrArg Subtype.val h0)
    have hn0q : (ρ n₀ w₁) q₀ = 0 := by
      change (Finsupp.mapDomain (n₀ • ·) (Finsupp.single q₀ 1)) q₀ = 0
      rw [Finsupp.mapDomain_single, Finsupp.single_apply, ite_eq_right_iff]; intro hq
      change ((n₀ * 1 : DyadicAffine) : Q) = q₀ at hq; rw [mul_one, QuotientGroup.eq] at hq
      exact (hn₀_notK (by simpa using hq)).elim
    simp [v₀, hn0q, w₁] at h1
  have hnot_inj : ¬ Function.Injective (parahoricJacquetMap D hπ 1 (fun _ _ ↦ rfl) ρ) :=
    fun hinj ↦ hv₀_ne (hinj ((Subtype.ext ((Coinvariants.mk_eq_zero _).mpr
      (sub_mem_jacquetSubmodule ρ ((hN_iff n₀).mpr rfl) w₁))).trans (map_zero _).symm))
  exact ⟨DyadicAffine, inferInstance, inferInstance, inferInstance, Multiplicative ℤ, inferInstance,
    ⊤, π, hπ, D, C, Q →₀ ℚ, inferInstance, inferInstance, ρ, hρ,
    fun hU ↦ hnot_inj (moyPrasad_depthZero_jacquet_injective D C hπ 1 (fun _ _ ↦ rfl) hρ hU),
    hnot_inj⟩

/-- **Drop-One Sharpness (Block-Closure)**: on `B_2(ℚ)`, `V` is `K`-generated yet
`V_gen ⊓ V_ann ≠ ⊥`. -/
theorem exists_parahoricGenerated_inf_annihilated_ne_bot :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (V : Type) (_ : AddCommGroup V)
      (_ : Module ℚ V) (ρ : Representation ℚ G V) (hρ : ρ.IsSmooth),
      IsParahoricGenerated K.toSubgroup ρ ∧
      parahoricGeneratedSubmodule K.toSubgroup ρ ⊓ parahoricAnnihilatedSubmodule K hK hρ ≠ ⊥ := by
  let B := glStandardParabolic ℚ (id : Fin 2 → Fin 2); let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩; have : ContinuousMul B := ⟨continuous_of_discreteTopology⟩
  have : ContinuousInv B := ⟨continuous_of_discreteTopology⟩; have : IsTopologicalGroup B := {}
  have hsM : (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) * !![-1, 0; 0, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  let s_mat : GL (Fin 2) ℚ := ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], hsM, hsM⟩
  let u_mat : GL (Fin 2) ℚ := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  let s : B := ⟨s_mat, fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp [s_mat] at h ⊢⟩
  let u : B := ⟨u_mat, fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp [u_mat] at h ⊢⟩
  have hs2 : s * s = 1 := Subtype.ext (Units.ext hsM); let K : OpenSubgroup B :=
    { carrier := {1, s}, one_mem' := Or.inl rfl, isOpen' := isOpen_discrete _
      mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [hs2]
      inv_mem' := by rintro _ (rfl | rfl)
                     exacts [Or.inl inv_one, Or.inr (inv_eq_of_mul_eq_one_right hs2)] }
  have hK_comp : IsCompact (K : Set B) := isCompact_singleton.union isCompact_singleton
  let ρ : Representation ℚ B (Fin 2 → ℚ) := ⟨⟨fun g ↦ Matrix.toLin' (g.1 : Matrix _ _ ℚ),
    by simp [Matrix.toLin'_one]; rfl⟩, fun _ _ ↦ Matrix.toLin'_mul _ _⟩
  have hρ : ρ.IsSmooth := isSmooth_iff.mpr fun _ ↦ ⟨⟨⊥, isOpen_discrete _⟩, fun _ hx ↦ by
    rw [Subgroup.mem_bot.mp hx, map_one, one_apply_eq_self]⟩
  let e₀ : Fin 2 → ℚ := ![1, 0]; let e₁ : Fin 2 → ℚ := ![0, 1]
  have he₁K : e₁ ∈ invariants (ρ.comp K.toSubgroup.subtype) := by
    rintro ⟨_, rfl | rfl⟩; · change ρ 1 e₁ = e₁; simp
    · ext i; fin_cases i <;> simp [ρ, s, s_mat, e₁, Matrix.mulVec, dotProduct]
  have he₀_gen : e₀ ∈ parahoricGeneratedSubmodule K.toSubgroup ρ := by
    rw [show e₀ = ρ u e₁ - ρ 1 e₁ by ext i; fin_cases i <;> simp [ρ, u, u_mat, e₀, e₁]]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨u, e₁, he₁K, rfl⟩)
      (Submodule.subset_span ⟨1, e₁, he₁K, rfl⟩)
  have hgen : IsParahoricGenerated K.toSubgroup ρ := by
    rw [isParahoricGenerated_iff, Submodule.eq_top_iff']; intro v
    rw [show v = v 0 • e₀ + v 1 • e₁ by ext i; fin_cases i <;> simp [e₀, e₁]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ he₀_gen)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, e₁, he₁K, by simp⟩))
  have he₀_ann : e₀ ∈ parahoricAnnihilatedSubmodule K hK_comp hρ := fun g ↦ by
    have hge₀ : ρ g e₀ = (g.1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 • e₀ := by
      have h10 : (g.1 : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := g.2 (by decide : (0 : Fin 2) < 1)
      ext i; fin_cases i <;> simp [ρ, e₀, Matrix.mulVec, dotProduct, h10]
    have havg0 : smoothAverage ρ hρ K hK_comp e₀ = 0 := by
      have hneg := smoothAverage_ρ_apply ρ hρ K hK_comp (Or.inr rfl) e₀; rw [show ρ s e₀ = -e₀ by
        ext i; fin_cases i <;> simp [ρ, s, s_mat, e₀, Matrix.mulVec, dotProduct], map_neg] at hneg
      exact (smul_eq_zero.mp (show (2 : ℚ) • smoothAverage ρ hρ K hK_comp e₀ = 0 by
        rw [two_smul]; nth_rw 1 [← hneg]; exact neg_add_cancel _)).resolve_left two_ne_zero
    rw [hge₀, map_smul, havg0, smul_zero]
  exact ⟨B, inferInstance, inferInstance, inferInstance, K, hK_comp, Fin 2 → ℚ,
    inferInstance, inferInstance, ρ, hρ, hgen, fun hbot ↦ by
      have h0 : e₀ = 0 := (Submodule.mem_bot ℚ).mp (hbot ▸ ⟨he₀_gen, he₀_ann⟩)
      simpa [e₀] using congrFun h0 0⟩
end GroundEvaluationsAndSharpness
end PaperLib.RepresentationTheory.Reductive.Jacquet
