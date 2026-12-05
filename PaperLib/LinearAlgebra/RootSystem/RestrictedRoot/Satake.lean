module

public import PaperLib.LinearAlgebra.RootSystem.ParabolicWeyl
public import PaperLib.LinearAlgebra.RootSystem.RestrictedRoot.Basic
public import PaperLib.LinearAlgebra.RootSystem.Subsystem
public import TauCeti.LinearAlgebra.RootSystem.Opposition
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Hom
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Split Involutions, Satake Diagram Automorphisms, and Restricted Root Trichotomy

This module formalizes split involutions `b.IsSplitInvolution σ`, compact and split simple roots
`(Δ₀, Δ₁)`, the Satake diagram automorphism `b.satakeDiagramAut σ = (-id_P) * w_{0, Δ₀} * σ`,
Satake involutions `b.IsSatakeInvolution σ`, exceptional simple roots
`b.IsExceptionalSimpleRoot σ`, and the domain-level structural properties of normal and split
involutions:
* Fixed roots equal the standard Levi subsystem `P.leviSet (b.compactSimpleSet σ)` and every
  positive non-fixed root maps under `σ` to a negative root.
* `b.satakeDiagramAut σ ∈ b.basedAut`, `(b.satakeDiagramAut σ)^2 = 1`, `σ̄` commutes with `σ`,
  stabilizes `Δ₀` and `Δ₁`, acts as `-w_{0, Δ₀}` on `Δ₀`, and expands `-α_{σ(i)} = α_{σ̄(i)} +
  ∑_{k ∈ Δ₀} c_k α_k` with `c_k ∈ ℕ`.
* `P.restrictedRoot σ (σ̄ i) = P.restrictedRoot σ i`, fiber characterization on `Δ₁`, and
  `R`-linear independence of `Δ̄ = b.restrictedSimpleSet σ`.
* Compact orthogonality `⟨ᾱᵢ, α_k^∨⟩ = 0` (`k ∈ Δ₀`) and positive simple pairings
  `0 < 2 - ⟨αᵢ, α_{σ(i)}^∨⟩_ℤ` and `0 < 2 - ⟨α_{σ̄(i)}, α_{σ(σ̄(i))}^∨⟩_ℤ`.
* Three-case normal involution trichotomy (`trichotomy_of_isNormalInvolution`), squared-length
  formulas (`rootForm_restrictedRoot_self_of_*`), multipliability criterion
  `two_smul_restrictedRoot_mem_iff`, and equal-restriction classification
  `Base.restrictedRoot_eq_iff_of_ne`.
-/

public section

open Function Module Set Submodule
open scoped IsDomain

noncomputable section

namespace RootPairing

namespace Base

section SplitAndSatake

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

/-- Compact simple roots `Δ₀ ⊆ b.support` fixed by `σ`. -/
def compactSimpleSubtype (σ : P.Aut) : Set b.support := {i | σ.indexEquiv i.1 = i.1}

@[simp] lemma mem_compactSimpleSubtype {σ : P.Aut} {i : b.support} :
    i ∈ b.compactSimpleSubtype σ ↔ σ.indexEquiv i.1 = i.1 := (Iff.rfl)

/-- Compact simple roots `Δ₀ = {i ∈ b.support | σ(i) = i}`. -/
def compactSimpleSet (σ : P.Aut) : Set ι := {i ∈ (b.support : Set ι) | σ.indexEquiv i = i}

lemma compactSimpleSet_def (σ : P.Aut) :
    b.compactSimpleSet σ = {i ∈ (b.support : Set ι) | σ.indexEquiv i = i} := (rfl)

@[simp] lemma mem_compactSimpleSet {σ : P.Aut} {i : ι} :
    i ∈ b.compactSimpleSet σ ↔ i ∈ b.support ∧ σ.indexEquiv i = i := (Iff.rfl)

/-- Split simple roots `Δ₁ = {i ∈ b.support | σ(i) ≠ i}`. -/
def splitSimpleSet (σ : P.Aut) : Set ι := {i ∈ (b.support : Set ι) | σ.indexEquiv i ≠ i}

lemma splitSimpleSet_def (σ : P.Aut) :
    b.splitSimpleSet σ = {i ∈ (b.support : Set ι) | σ.indexEquiv i ≠ i} := (rfl)

@[simp] lemma mem_splitSimpleSet {σ : P.Aut} {i : ι} :
    i ∈ b.splitSimpleSet σ ↔ i ∈ b.support ∧ σ.indexEquiv i ≠ i := (Iff.rfl)

/-- Restricted simple roots `Δ̄ = {ᾱᵢ | i ∈ Δ₁}`. -/
def restrictedSimpleSet (σ : P.Aut) : Set M := P.restrictedRoot σ '' b.splitSimpleSet σ

lemma restrictedSimpleSet_def (σ : P.Aut) :
    b.restrictedSimpleSet σ = P.restrictedRoot σ '' b.splitSimpleSet σ := (rfl)

@[simp] lemma mem_restrictedSimpleSet {σ : P.Aut} {x : M} :
    x ∈ b.restrictedSimpleSet σ ↔ ∃ i ∈ b.splitSimpleSet σ, P.restrictedRoot σ i = x := (Iff.rfl)

lemma restrictedSimpleSet_subset_restrictedRootSet (σ : P.Aut) :
    b.restrictedSimpleSet σ ⊆ P.restrictedRootSet σ := by
  rintro x ⟨i, hi, rfl⟩
  rw [restrictedRootSet_def]
  exact ⟨i, P.mem_nonFixedRoots.mpr hi.2, rfl⟩

/-- `σ` is **split** relative to `b` when `σ² = 1` and every `i ∈ b.support` satisfies
`σ(i) = i ∨ ¬ b.IsPos (σ i)`. -/
def IsSplitInvolution [CharZero R] (σ : P.Aut) : Prop :=
  P.IsRootInvolution σ ∧ ∀ i ∈ b.support, σ.indexEquiv i = i ∨ ¬ b.IsPos (σ.indexEquiv i)

lemma isSplitInvolution_def [CharZero R] (σ : P.Aut) :
    b.IsSplitInvolution σ ↔
      P.IsRootInvolution σ ∧ ∀ i ∈ b.support, σ.indexEquiv i = i ∨ ¬ b.IsPos (σ.indexEquiv i) :=
  (Iff.rfl)

/-- The **Satake diagram automorphism** `σ̄ := (-id_P) * w_{0, Δ₀} * σ ∈ P.Aut`. -/
def satakeDiagramAut [CharZero R] [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
    (σ : P.Aut) : P.Aut :=
  P.negAut * (b.leviLongestElement (b.compactSimpleSubtype σ) : P.Aut) * σ

lemma satakeDiagramAut_def [CharZero R] [Finite ι] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] (σ : P.Aut) :
    b.satakeDiagramAut σ =
      P.negAut * (b.leviLongestElement (b.compactSimpleSubtype σ) : P.Aut) * σ := (rfl)

/-- A root involution `σ` is a **Satake involution** relative to `b` if it is split, normal, and
satisfies the rank-one Satake admissibility condition on `Δ₁`. -/
def IsSatakeInvolution [CharZero R] [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
    (σ : P.Aut) : Prop :=
  b.IsSplitInvolution σ ∧ P.IsNormalInvolution σ ∧
    ∀ i ∈ b.splitSimpleSet σ, (b.satakeDiagramAut σ).indexEquiv i = i →
      ∀ γ : ι, P.restrictedRoot σ i = P.root γ →
        ∃ k ∈ b.compactSimpleSet σ, P.root γ - P.root k ∈ range P.root

lemma isSatakeInvolution_def [CharZero R] [Finite ι] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] (σ : P.Aut) :
    b.IsSatakeInvolution σ ↔ b.IsSplitInvolution σ ∧ P.IsNormalInvolution σ ∧
      ∀ i ∈ b.splitSimpleSet σ, (b.satakeDiagramAut σ).indexEquiv i = i →
        ∀ γ : ι, P.restrictedRoot σ i = P.root γ →
          ∃ k ∈ b.compactSimpleSet σ, P.root γ - P.root k ∈ range P.root := (Iff.rfl)

/-- A split simple root `i ∈ Δ₁` is **exceptional** if `σ̄(i) ≠ i` and `⟨αᵢ, α_{σ(i)}^∨⟩_ℤ ≠ 0`. -/
def IsExceptionalSimpleRoot [CharZero R] [Finite ι] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] (σ : P.Aut) (i : ι) : Prop :=
  i ∈ b.splitSimpleSet σ ∧ (b.satakeDiagramAut σ).indexEquiv i ≠ i ∧
    P.pairingIn ℤ i (σ.indexEquiv i) ≠ 0

lemma isExceptionalSimpleRoot_def [CharZero R] [Finite ι] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] (σ : P.Aut) (i : ι) :
    b.IsExceptionalSimpleRoot σ i ↔ i ∈ b.splitSimpleSet σ ∧
      (b.satakeDiagramAut σ).indexEquiv i ≠ i ∧ P.pairingIn ℤ i (σ.indexEquiv i) ≠ 0 := (Iff.rfl)

/-- `(b, σ)` is **exceptional** when an exceptional simple root exists. -/
def IsExceptionalInvolution [CharZero R] [Finite ι] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] (σ : P.Aut) : Prop :=
  ∃ i : ι, b.IsExceptionalSimpleRoot σ i

lemma isExceptionalInvolution_def [CharZero R] [Finite ι] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] (σ : P.Aut) :
    b.IsExceptionalInvolution σ ↔ ∃ i : ι, b.IsExceptionalSimpleRoot σ i := (Iff.rfl)

section SplitProperties

omit b in
private lemma image_compactSimpleSubtype (b : P.Base) (σ : P.Aut) :
    Subtype.val '' b.compactSimpleSubtype σ = b.compactSimpleSet σ := by
  ext i
  exact ⟨fun ⟨k, hk, heq⟩ ↦ heq ▸ ⟨k.2, hk⟩, fun ⟨hi, hfix⟩ ↦ ⟨⟨i, hi⟩, hfix, rfl⟩⟩

omit b in
private lemma weightEquiv_eq_self_of_mem_span_compact {b : P.Base} {σ : P.Aut} {x : M}
    (hx : x ∈ span ℤ (P.root '' b.compactSimpleSet σ)) : σ.weightEquiv x = x := by
  refine Submodule.span_induction (fun y hy ↦ ?_) (map_zero _)
    (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv])
    (fun n u _ hu ↦ by rw [map_zsmul, hu]) hx
  obtain ⟨k, hk, rfl⟩ := hy
  rw [Equiv.weightEquiv_apply, Hom.root_weightMap_apply P P k σ.toHom, hk.2]

variable [CharZero R] [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] {b} {σ : P.Aut}

omit [Finite ι] [IsDomain R] [P.IsReduced] in
private lemma posRootForm_apply_indexEquiv [Fintype ι] (g : P.Aut) (x y : ι) :
    (P.posRootForm ℤ).toInvariantForm.form (P.root (g.indexEquiv x)) (P.root (g.indexEquiv y)) =
      (P.posRootForm ℤ).toInvariantForm.form (P.root x) (P.root y) := by
  change P.RootForm (P.root (g.indexEquiv x)) (P.root (g.indexEquiv y)) =
    P.RootForm (P.root x) (P.root y)
  rw [← Hom.root_weightMap_apply P P x g.toHom, ← Hom.root_weightMap_apply P P y g.toHom]
  exact g.toHom.rootForm_weightMap (P.root x) (P.root y)

omit [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
/-- **Fixed-root characterization (`thm:restricted-root-system-structure` (1a))**: under a split
involution `σ`, a root is fixed by `σ` iff it belongs to the standard Levi subsystem of `Δ₀`, and
every positive non-fixed root is sent by `σ` to a negative root. -/
theorem fixedRoots_eq_leviSet_and_not_isPos_of_isSplitInvolution (hsplit : b.IsSplitInvolution σ) :
    P.fixedRoots σ = P.leviSet (b.compactSimpleSet σ) ∧
      ∀ j : ι, b.IsPos j → j ∈ P.nonFixedRoots σ → ¬ b.IsPos (σ.indexEquiv j) := by
  have pos_imp : ∀ j : ι, b.IsPos j → b.IsPos (σ.indexEquiv j) →
      j ∈ P.fixedRoots σ ∧ j ∈ P.leviSet (b.compactSimpleSet σ) := fun j hj hσj ↦ by
    classical
    obtain ⟨c, -, hcj⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b
      ((TauCeti.mem_posRoots P b j).mpr hj)
    obtain ⟨d, -, hdj⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b
      ((TauCeti.mem_posRoots P b _).mpr hσj)
    let := P.indexNeg
    have hex_neg : ∀ k : b.support, ∃ e : ι → ℕ,
        (if σ.indexEquiv k.1 = k.1 then (0 : M) else -P.root (σ.indexEquiv k.1)) =
          ∑ m ∈ b.support, e m • P.root m := fun k ↦ by
      by_cases hk : σ.indexEquiv k.1 = k.1
      · exact ⟨0, by simp [hk]⟩
      · have hneg := (hsplit.2 k.1 k.2).resolve_left hk
        obtain ⟨e, -, he⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b
          ((TauCeti.mem_posRoots P b (-(σ.indexEquiv k.1))).mpr ((IsPos.neg_iff_not b _).mpr hneg))
        rw [P.root_neg_index] at he
        exact ⟨e, by simp only [hk, ↓reduceIte]; exact he⟩
    choose e he using hex_neg
    have hbal : ∑ m ∈ b.support, (d m + ∑ k : b.support, c k.1 * e k m) • P.root m =
        ∑ m ∈ b.support, (if σ.indexEquiv m = m then c m else 0) • P.root m := by
      have h1 : P.root (σ.indexEquiv j) =
          ∑ k ∈ b.support, c k • P.root (σ.indexEquiv k) := by
        rw [← Hom.root_weightMap_apply P P j σ.toHom]
        change σ.weightEquiv (P.root j) = _
        rw [hcj, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [map_nsmul, Equiv.weightEquiv_apply, Hom.root_weightMap_apply P P k σ.toHom]
      have h2 : ∑ k : b.support, c k.1 • (∑ m ∈ b.support, e k m • P.root m) =
          ∑ k ∈ b.support,
            (if σ.indexEquiv k = k then 0 else -(c k • P.root (σ.indexEquiv k))) := by
        rw [← Finset.sum_coe_sort b.support]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← he k]; split_ifs with hkk
        · rw [smul_zero]
        · rw [smul_neg]
      calc ∑ m ∈ b.support, (d m + ∑ k : b.support, c k.1 * e k m) • P.root m
          = P.root (σ.indexEquiv j) +
              ∑ k : b.support, c k.1 • (∑ m ∈ b.support, e k m • P.root m) := by
            rw [hdj, Finset.sum_congr rfl fun m _ ↦ add_nsmul _ _ _, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_smul, Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun x _ ↦ by rw [← mul_nsmul, mul_comm, mul_nsmul]
        _ = _ := by
            rw [h2, h1, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs with hkk
            · rw [hkk, add_zero]
            · rw [zero_smul, add_neg_cancel]
    have hd_zero : ∀ m : b.support, σ.indexEquiv m.1 ≠ m.1 → d m.1 = 0 := fun m hm ↦ by
      have hlin : ∑ t : b.support,
          (((d t.1 + ∑ k : b.support, c k.1 * e k t.1 : ℕ) : R) -
            ((if σ.indexEquiv t.1 = t.1 then c t.1 else 0 : ℕ) : R)) • P.root t.1 = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, Nat.cast_smul_eq_nsmul]
        rw [Finset.sum_coe_sort b.support
            (fun t ↦ (d t + ∑ k : b.support, c k.1 * e k t) • P.root t),
          Finset.sum_coe_sort b.support
            (fun t ↦ (if σ.indexEquiv t = t then c t else 0) • P.root t),
          hbal, sub_self]
      have hm0 := (Fintype.linearIndependent_iff.mp b.linearIndepOn_root) _ hlin m
      simp only [hm, ↓reduceIte, Nat.cast_zero, sub_zero, Nat.cast_eq_zero, add_eq_zero] at hm0
      exact hm0.1
    have hmem_span : P.root (σ.indexEquiv j) ∈ span ℤ (P.root '' b.compactSimpleSet σ) := by
      rw [hdj, ← Finset.sum_coe_sort b.support]
      refine sum_mem fun m _ ↦ ?_
      by_cases hm : σ.indexEquiv m.1 = m.1
      · rw [← natCast_zsmul]
        exact zsmul_mem (subset_span
          (mem_image_of_mem P.root ((b.mem_compactSimpleSet).mpr ⟨m.2, hm⟩))) _
      · rw [hd_zero m hm, zero_smul]; exact zero_mem _
    have hfix_root : P.root j = P.root (σ.indexEquiv j) := by
      have h := weightEquiv_eq_self_of_mem_span_compact hmem_span
      rwa [Equiv.weightEquiv_apply, Hom.root_weightMap_apply P P _ σ.toHom,
        hsplit.1.indexEquiv_apply_self] at h
    have hfix : σ.indexEquiv j = j := P.root.injective hfix_root.symm
    exact ⟨P.mem_fixedRoots.mpr hfix, P.mem_leviSet_iff.mpr (hfix_root ▸ hmem_span)⟩
  refine ⟨Set.ext fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ P.mem_fixedRoots.mpr (P.root.injective <| by
      have h := weightEquiv_eq_self_of_mem_span_compact (P.mem_leviSet_iff.mp hj)
      rw [Equiv.weightEquiv_apply, Hom.root_weightMap_apply P P j σ.toHom] at h
      exact h)⟩,
    fun j hj hnf hσj ↦ (P.mem_nonFixedRoots.mp hnf) (P.mem_fixedRoots.mp (pos_imp j hj hσj).1)⟩
  rcases IsPos.or_neg b j with hjpos | hjneg
  · exact (pos_imp j hjpos ((P.mem_fixedRoots.mp hj).symm ▸ hjpos)).2
  · let := P.indexNeg
    have hcomm : σ.indexEquiv (-j) = -j := by
      have hp : σ.indexEquiv (P.negAut.indexEquiv j) = P.negAut.indexEquiv (σ.indexEquiv j) := by
        change (σ * P.negAut).indexEquiv j = (P.negAut * σ).indexEquiv j
        rw [(P.commute_negAut σ).eq]
      rw [P.negAut_indexEquiv_apply, P.mem_fixedRoots.mp hj, P.negAut_indexEquiv_apply] at hp
      exact hp
    have hmem := (pos_imp (-j) hjneg (hcomm.symm ▸ hjneg)).2
    simpa using (P.isSymmetricSet_iff.mp (P.isSymmetricSet_leviSet (b.compactSimpleSet σ))) hmem

lemma commute_parabolic_compact
    {w : P.weylGroup} (hw : w ∈ (TauCeti.weylCoxeterSystem P b).parabolic
      (b.compactSimpleSubtype σ)) : Commute (w : P.Aut) σ := by
  obtain ⟨ω, hω, rfl⟩ := (TauCeti.weylCoxeterSystem P b).exists_wordProd_eq_of_mem_parabolic hw
  clear hw
  induction ω with
  | nil => exact Commute.one_left σ
  | cons a ω ih =>
      rw [CoxeterSystem.wordProd_cons, Subgroup.coe_mul]
      refine Commute.mul_left ?_ (ih fun s hs ↦ hω s (List.mem_cons_of_mem a hs))
      rw [TauCeti.weylCoxeterSystem_simple]
      refine Equiv.weightHom_injective P <| LinearEquiv.ext fun x ↦ ?_
      change P.reflection a.1 (σ.weightEquiv x) = σ.weightEquiv (P.reflection a.1 x)
      rw [σ.weightEquiv_reflection, show σ.indexEquiv a.1 = a.1 from hω a List.mem_cons_self]

lemma parabolic_compact_smul_eq_of_mem_antiFixed {w : P.weylGroup}
    (hw : w ∈ (TauCeti.weylCoxeterSystem P b).parabolic (b.compactSimpleSubtype σ))
    {x : M} (hx : x ∈ P.antiFixedWeightSubmodule σ) : w • x = x := by
  have h0 (k : b.support) (hk : k ∈ b.compactSimpleSubtype σ) : P.coroot' k.1 x = 0 := by
    have hpair := σ.toLinearMap_weightEquiv x (P.coroot k.1)
    have h2 : σ.coweightEquiv (P.coroot k.1) = P.coroot k.1 := by
      have := Hom.coroot_coweightMap_apply P P k.1 σ.toHom
      have hk' : σ.indexEquiv.symm k.1 = k.1 := σ.indexEquiv.symm_apply_eq.mpr hk.symm
      rwa [hk'] at this
    rw [P.mem_antiFixedWeightSubmodule.mp hx, h2, map_neg, LinearMap.neg_apply] at hpair
    exact (mul_eq_zero.mp (show (2 : R) * P.coroot' k.1 x = 0 by
      change (2 : R) * P.toLinearMap x (P.coroot k.1) = 0; linear_combination -hpair)).resolve_left
      two_ne_zero
  obtain ⟨ω, hω, rfl⟩ := (TauCeti.weylCoxeterSystem P b).exists_wordProd_eq_of_mem_parabolic hw
  clear hw
  induction ω with
  | nil => simp
  | cons a ω ih =>
      rw [CoxeterSystem.wordProd_cons, mul_smul, ih fun s hs ↦ hω s (List.mem_cons_of_mem a hs),
        TauCeti.weylCoxeterSystem_simple]
      change P.reflection a.1 x = x
      rw [reflection_apply, h0 a (hω a List.mem_cons_self), zero_smul, sub_zero]

/-- **Properties of the Satake diagram automorphism (`thm:restricted-root-system-structure` (1b))**:
`σ̄ ∈ b.basedAut`, `σ̄² = 1`, and `σ̄` commutes with `σ`. -/
theorem satakeDiagramAut_mem_basedAut (hsplit : b.IsSplitInvolution σ) :
    b.satakeDiagramAut σ ∈ b.basedAut ∧ b.satakeDiagramAut σ ^ 2 = 1 ∧
      Commute (b.satakeDiagramAut σ) σ := by
  obtain ⟨hfix_levi, hneg_split⟩ :=
    b.fixedRoots_eq_leviSet_and_not_isPos_of_isSplitInvolution hsplit
  set J := b.compactSimpleSubtype σ
  set wL := b.leviLongestElement J
  have hc_wL : Commute (wL : P.Aut) σ :=
    b.commute_parabolic_compact (b.leviLongestElement_mem_parabolic J)
  have hc_neg_wL : Commute P.negAut (wL : P.Aut) := P.commute_negAut _
  have hc_neg_σ : Commute P.negAut σ := P.commute_negAut σ
  have hwL_sq : (wL : P.Aut) ^ 2 = 1 := by
    rw [← Subgroup.coe_pow, b.leviLongestElement_sq, Subgroup.coe_one]
  have hsq : b.satakeDiagramAut σ ^ 2 = 1 := by
    rw [satakeDiagramAut_def, Commute.mul_pow (hc_neg_σ.mul_left hc_wL) 2,
      Commute.mul_pow hc_neg_wL 2, P.negAut_sq, hwL_sq, P.isRootInvolution_iff.mp hsplit.1,
      mul_one, mul_one]
  have hcomm : Commute (b.satakeDiagramAut σ) σ :=
    (hc_neg_σ.mul_left hc_wL).mul_left (Commute.refl σ)
  have hmaps : MapsTo (b.satakeDiagramAut σ).indexEquiv
      (TauCeti.posRoots P b) (TauCeti.posRoots P b) := fun j hj ↦ by
    rw [← b.leviPosRoots_union_unipotentRadicalRoots J] at hj
    let := P.indexNeg
    have hneg_def : ∀ y : ι, P.negAut.indexEquiv y = -y := fun y ↦ P.negAut_indexEquiv_apply y
    have happly (x : ι) : (b.satakeDiagramAut σ).indexEquiv x =
        -(P.weylGroupToPerm wL (σ.indexEquiv x)) := by
      rw [satakeDiagramAut_def]
      change P.negAut.indexEquiv (P.weylGroupToPerm wL (σ.indexEquiv x)) = _
      exact hneg_def _
    rcases hj with hjL | hjU
    · have hj_fix : σ.indexEquiv j = j := by
        have hmem := (b.mem_leviPosRoots.mp hjL).2
        rw [image_compactSimpleSubtype b σ, ← hfix_levi] at hmem
        exact P.mem_fixedRoots.mp hmem
      have hj_inv : j ∈ TauCeti.inversions P b wL := by rwa [b.inversions_leviLongestElement]
      rw [happly, hj_fix, TauCeti.mem_posRoots]
      exact (IsPos.neg_iff_not b _).mpr ((TauCeti.mem_inversions P b wL j).mp hj_inv).2
    · have hj_pos := (b.mem_unipotentRadicalRoots.mp hjU).1
      have hj_nf : j ∈ P.nonFixedRoots σ := by
        have hnot := (b.mem_unipotentRadicalRoots.mp hjU).2
        rw [image_compactSimpleSubtype b σ, ← hfix_levi] at hnot
        exact P.mem_nonFixedRoots.mpr fun h ↦ hnot (P.mem_fixedRoots.mpr h)
      have hneg := hneg_split j hj_pos hj_nf
      have hneg_pos : b.IsPos (-(σ.indexEquiv j)) := (IsPos.neg_iff_not b _).mpr hneg
      have hneg_U : -(σ.indexEquiv j) ∈ b.unipotentRadicalRoots J := by
        refine b.mem_unipotentRadicalRoots.mpr ⟨hneg_pos, ?_⟩
        rw [image_compactSimpleSubtype b σ, ← hfix_levi, P.mem_fixedRoots]
        intro hfix
        have hcomm_neg : σ.indexEquiv (-(σ.indexEquiv j)) = -j := by
          have hp : σ.indexEquiv (P.negAut.indexEquiv (σ.indexEquiv j)) =
              P.negAut.indexEquiv (σ.indexEquiv (σ.indexEquiv j)) := by
            change (σ * P.negAut).indexEquiv (σ.indexEquiv j) =
              (P.negAut * σ).indexEquiv (σ.indexEquiv j)
            rw [hc_neg_σ.eq]
          rw [hneg_def, hneg_def, hsplit.1.indexEquiv_apply_self] at hp
          exact hp
        exact (P.mem_nonFixedRoots.mp hj_nf) (neg_inj.mp (hfix.symm.trans hcomm_neg))
      have hwL_U := b.leviLongestElement_mapsTo_unipotentRadicalRoots J hneg_U
      have hwL_comm : -(P.weylGroupToPerm wL (σ.indexEquiv j)) =
          P.weylGroupToPerm wL (-(σ.indexEquiv j)) := by
        have hp : P.negAut.indexEquiv (P.weylGroupToPerm wL (σ.indexEquiv j)) =
            P.weylGroupToPerm wL (P.negAut.indexEquiv (σ.indexEquiv j)) := by
          change (P.negAut * (wL : P.Aut)).indexEquiv (σ.indexEquiv j) =
            ((wL : P.Aut) * P.negAut).indexEquiv (σ.indexEquiv j)
          rw [hc_neg_wL.eq]
        rw [hneg_def, hneg_def] at hp
        exact hp
      rw [happly, hwL_comm]
      exact b.unipotentRadicalRoots_subset_posRoots J hwL_U
  refine ⟨b.mem_basedAut_iff_image_posRoots.mpr (Subset.antisymm (image_subset_iff.mpr hmaps)
    fun j hj ↦ ⟨(b.satakeDiagramAut σ).indexEquiv j, hmaps hj, ?_⟩), hsq, hcomm⟩
  change ((b.satakeDiagramAut σ) ^ 2).indexEquiv j = j; rw [hsq]; rfl

theorem satakeDiagramAut_mapsTo_and_expansion (hsplit : b.IsSplitInvolution σ) :
    MapsTo (b.satakeDiagramAut σ).indexEquiv (b.compactSimpleSet σ) (b.compactSimpleSet σ) ∧
    MapsTo (b.satakeDiagramAut σ).indexEquiv (b.splitSimpleSet σ) (b.splitSimpleSet σ) ∧
    (∀ i ∈ b.splitSimpleSet σ, ∃ c : ι → ℕ, (∀ k, c k ≠ 0 → k ∈ b.compactSimpleSet σ) ∧
      -P.root (σ.indexEquiv i) = P.root ((b.satakeDiagramAut σ).indexEquiv i) +
        ∑ k ∈ b.support, c k • P.root k) := by
  classical
  obtain ⟨hbased, _, hcomm⟩ := b.satakeDiagramAut_mem_basedAut hsplit
  have hsupp (k : ι) (hk : k ∈ b.support) : (b.satakeDiagramAut σ).indexEquiv k ∈ b.support := by
    rw [← Finset.mem_coe, ← b.mem_basedAut_iff.mp hbased]
    exact ⟨k, hk, rfl⟩
  have hfix_iff (k : ι) : σ.indexEquiv ((b.satakeDiagramAut σ).indexEquiv k) =
      (b.satakeDiagramAut σ).indexEquiv k ↔ σ.indexEquiv k = k := by
    have hc : σ.indexEquiv ((b.satakeDiagramAut σ).indexEquiv k) =
        (b.satakeDiagramAut σ).indexEquiv (σ.indexEquiv k) := by
      change (σ * b.satakeDiagramAut σ).indexEquiv k = (b.satakeDiagramAut σ * σ).indexEquiv k
      rw [hcomm.eq]
    rw [hc, (b.satakeDiagramAut σ).indexEquiv.apply_eq_iff_eq]
  refine ⟨fun k hk ↦ ⟨hsupp k hk.1, (hfix_iff k).mpr hk.2⟩,
    fun k hk ↦ ⟨hsupp k hk.1, mt (hfix_iff k).mp hk.2⟩, fun i hi ↦ ?_⟩
  obtain ⟨_, hneg_split⟩ := b.fixedRoots_eq_leviSet_and_not_isPos_of_isSplitInvolution hsplit
  let := P.indexNeg
  have hpos : b.IsPos (-(σ.indexEquiv i)) :=
    (IsPos.neg_iff_not b _).mpr (hneg_split i (b.isPos_of_mem_support hi.1)
      (P.mem_nonFixedRoots.mpr hi.2))
  obtain ⟨c, -, hc⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b
    ((TauCeti.mem_posRoots P b _).mpr hpos)
  set J := b.compactSimpleSubtype σ
  set wL := b.leviLongestElement J
  have hi' : (b.satakeDiagramAut σ).indexEquiv i ∈ b.splitSimpleSet σ :=
    ⟨hsupp i hi.1, mt (hfix_iff i).mp hi.2⟩
  have hwL_eq : -P.root (σ.indexEquiv i) =
      wL • P.root ((b.satakeDiagramAut σ).indexEquiv i) := by
    have hidx : P.weylGroupToPerm wL ((b.satakeDiagramAut σ).indexEquiv i) = -(σ.indexEquiv i) := by
      rw [satakeDiagramAut_def]
      have h1 : (wL : P.Aut) * (P.negAut * (wL : P.Aut) * σ) = P.negAut * σ := by
        rw [← mul_assoc, ← mul_assoc, ← (P.commute_negAut (wL : P.Aut)).eq,
          mul_assoc P.negAut (wL : P.Aut) (wL : P.Aut),
          ← sq, ← Subgroup.coe_pow, b.leviLongestElement_sq, Subgroup.coe_one, mul_one]
      have hp : ((wL : P.Aut) * (P.negAut * (wL : P.Aut) * σ)).indexEquiv i =
          (P.negAut * σ).indexEquiv i := by rw [h1]
      change ((wL : P.Aut) * (P.negAut * (wL : P.Aut) * σ)).indexEquiv i = _
      rw [hp]; exact P.negAut_indexEquiv_apply (σ.indexEquiv i)
    rw [P.weylGroup_apply_root, hidx, P.root_neg_index]
  have hpar : ∀ u : P.weylGroup, u ∈ (TauCeti.weylCoxeterSystem P b).parabolic J →
      ∀ x : M, ∃ l : b.support → R, (∀ s, l s ≠ 0 → s.1 ∈ b.compactSimpleSet σ) ∧
        u • x - x = ∑ s : b.support, l s • P.root s.1 := fun u hu ↦ by
    obtain ⟨ω, hω, rfl⟩ := (TauCeti.weylCoxeterSystem P b).exists_wordProd_eq_of_mem_parabolic hu
    clear hu
    induction ω with
    | nil => exact fun x ↦ ⟨0, fun _ h ↦ absurd rfl h, by simp⟩
    | cons s ω ih =>
        intro x
        obtain ⟨l₂, hl₂, heq₂⟩ := ih (fun t ht ↦ hω t (List.mem_cons_of_mem s ht)) x
        set y := (TauCeti.weylCoxeterSystem P b).wordProd ω • x
        have hsJ : s ∈ J := hω s List.mem_cons_self
        let l₁ : b.support → R := fun t ↦ if t = s then -P.coroot' s.1 y else 0
        have heq₁ : (TauCeti.weylCoxeterSystem P b).simple s • y - y =
            ∑ t : b.support, l₁ t • P.root t.1 := by
          rw [TauCeti.weylCoxeterSystem_simple]
          change P.reflection s.1 y - y = _
          rw [reflection_apply, sub_sub_cancel_left, Finset.sum_eq_single s
            (fun t _ hne ↦ by simp [l₁, hne]) (by simp)]
          simp [l₁, neg_smul]
        refine ⟨l₁ + l₂, fun t ht ↦ ?_, ?_⟩
        · by_contra hnot
          have h01 : l₁ t = 0 := by
            by_cases hts : t = s
            · subst hts; exact absurd (b.mem_compactSimpleSet.mpr ⟨t.2, hsJ⟩) hnot
            · simp [l₁, hts]
          have h02 : l₂ t = 0 := Not.imp_symm (hl₂ t) hnot
          exact ht (by simp [h01, h02])
        · rw [CoxeterSystem.wordProd_cons, mul_smul]
          simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib, ← heq₁, ← heq₂]; abel
  obtain ⟨l, hl_supp, hl_eq⟩ := hpar wL (b.leviLongestElement_mem_parabolic J)
    (P.root ((b.satakeDiagramAut σ).indexEquiv i))
  rw [← hwL_eq] at hl_eq
  rw [P.root_neg_index] at hc
  have hsplit_coords : ∀ t ∈ b.splitSimpleSet σ,
      c t = if t = (b.satakeDiagramAut σ).indexEquiv i then 1 else 0 := fun t ht ↦ by
    let j0 : b.support := ⟨(b.satakeDiagramAut σ).indexEquiv i, hi'.1⟩
    have hlin : ∑ s : b.support,
        ((c s.1 : R) - (if s = j0 then 1 else 0) - l s) • P.root s.1 = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      have h1 : ∑ s : b.support, (c s.1 : R) • P.root s.1 = -P.root (σ.indexEquiv i) := by
        rw [Finset.sum_coe_sort b.support (fun k ↦ (c k : R) • P.root k)]
        simp_rw [Nat.cast_smul_eq_nsmul]
        exact hc.symm
      have h2 : ∑ s : b.support, (if s = j0 then (1 : R) else 0) • P.root s.1 = P.root j0.1 := by
        rw [Finset.sum_eq_single j0 (fun s _ hne ↦ by simp [hne]) (by simp)]; simp
      rw [h1, h2, ← hl_eq]; abel
    have hval := (Fintype.linearIndependent_iff.mp b.linearIndepOn_root) _ hlin ⟨t, ht.1⟩
    have hlt : l ⟨t, ht.1⟩ = 0 := by
      by_contra hne; exact ht.2 (hl_supp ⟨t, ht.1⟩ hne).2
    rw [hlt, sub_zero, sub_eq_zero] at hval
    split_ifs with heq
    · subst heq; exact Nat.cast_injective (R := R) (by simpa [j0] using hval)
    · exact Nat.cast_injective (R := R) (by
        have hne_sub : (⟨t, ht.1⟩ : b.support) ≠ j0 := fun e ↦ heq (congrArg Subtype.val e)
        simpa [hne_sub] using hval)
  refine ⟨fun k ↦ if k ∈ b.compactSimpleSet σ then c k else 0,
    fun k hk ↦ by by_contra hnot; simp [hnot] at hk, hc.trans ?_⟩
  have hdecomp : ∑ k ∈ b.support, c k • P.root k =
      ∑ k ∈ b.support, (if k ∉ b.compactSimpleSet σ then c k • P.root k else 0) +
        ∑ k ∈ b.support, (if k ∈ b.compactSimpleSet σ then c k else 0) • P.root k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  rw [hdecomp]
  congr 1
  rw [Finset.sum_eq_single ((b.satakeDiagramAut σ).indexEquiv i)
    (fun k hk hne ↦ ?_) (fun hnot ↦ absurd hi'.1 hnot)]
  · have hnc : (b.satakeDiagramAut σ).indexEquiv i ∉ b.compactSimpleSet σ := fun h ↦ hi'.2 h.2
    simp only [hnc, not_false_eq_true, ↓reduceIte, hsplit_coords _ hi', one_smul]
  · by_cases hkc : k ∈ b.compactSimpleSet σ
    · simp [hkc]
    · simp only [hkc, not_false_eq_true, ↓reduceIte,
        hsplit_coords k ⟨hk, fun hfix ↦ hkc ⟨hk, hfix⟩⟩, hne, zero_smul]

/-- `σ̄` acts on `Δ₀` as `-w_{0, Δ₀}` (`thm:restricted-root-system-structure` (1b)). -/
theorem satakeDiagramAut_apply_compact {k : ι} (hk : k ∈ b.compactSimpleSet σ) :
    (b.satakeDiagramAut σ).indexEquiv k =
      P.negAut.indexEquiv (P.weylGroupToPerm (b.leviLongestElement (b.compactSimpleSubtype σ)) k) :=
  by
  rw [satakeDiagramAut_def]
  change P.negAut.indexEquiv
    (P.weylGroupToPerm (b.leviLongestElement (b.compactSimpleSubtype σ)) (σ.indexEquiv k)) = _
  rw [hk.2]

/-- `σ̄` fixes every restricted simple root: `P.restrictedRoot σ (σ̄ i) = P.restrictedRoot σ i`. -/
@[simp] theorem restrictedRoot_satakeDiagramAut (hsplit : b.IsSplitInvolution σ) (i : ι) :
    P.restrictedRoot σ ((b.satakeDiagramAut σ).indexEquiv i) = P.restrictedRoot σ i := by
  obtain ⟨-, -, hcomm⟩ := b.satakeDiagramAut_mem_basedAut hsplit
  have h1 : P.restrictedRoot σ ((b.satakeDiagramAut σ).indexEquiv i) =
      (b.satakeDiagramAut σ).weightEquiv (P.restrictedRoot σ i) := by
    have hc : σ.indexEquiv ((b.satakeDiagramAut σ).indexEquiv i) =
        (b.satakeDiagramAut σ).indexEquiv (σ.indexEquiv i) := by
      change (σ * b.satakeDiagramAut σ).indexEquiv i = (b.satakeDiagramAut σ * σ).indexEquiv i
      rw [hcomm.eq]
    rw [restrictedRoot_def, restrictedRoot_def, map_sub, hc, Equiv.weightEquiv_apply,
      Hom.root_weightMap_apply P P i (b.satakeDiagramAut σ).toHom, Equiv.weightEquiv_apply,
      Hom.root_weightMap_apply P P (σ.indexEquiv i) (b.satakeDiagramAut σ).toHom]
  rw [h1, satakeDiagramAut_def]
  change P.negAut.weightEquiv ((b.leviLongestElement (b.compactSimpleSubtype σ)) •
    (σ.weightEquiv (P.restrictedRoot σ i))) = _
  have hanti := P.restrictedRoot_mem_antiFixedWeightSubmodule hsplit.1 i
  rw [P.mem_antiFixedWeightSubmodule.mp hanti, smul_neg, map_neg,
    b.parabolic_compact_smul_eq_of_mem_antiFixed
      (b.leviLongestElement_mem_parabolic (b.compactSimpleSubtype σ)) hanti,
    negAut_weightEquiv_apply, neg_neg]

/-- Fiber characterization on `Δ₁` and `R`-linear independence of `Δ̄`
(`thm:restricted-root-system-structure` (1b)). -/
theorem restrictedRoot_eq_iff_and_linearIndepOn (hsplit : b.IsSplitInvolution σ) :
    (∀ i ∈ b.splitSimpleSet σ, ∀ j ∈ b.splitSimpleSet σ,
      P.restrictedRoot σ i = P.restrictedRoot σ j ↔
        j = i ∨ j = (b.satakeDiagramAut σ).indexEquiv i) ∧
    LinearIndepOn R id (b.restrictedSimpleSet σ) := by
  classical
  obtain ⟨-, hmaps_split, hexp⟩ := b.satakeDiagramAut_mapsTo_and_expansion hsplit
  choose c hc_supp hc using fun i : b.splitSimpleSet σ ↦ hexp i.1 i.2
  have hexp_full (i : b.splitSimpleSet σ) : P.restrictedRoot σ i.1 =
      ∑ s : b.support, ((if s.1 = i.1 then 1 else 0) +
        (if s.1 = (b.satakeDiagramAut σ).indexEquiv i.1 then 1 else 0) +
        (c i s.1 : R)) • P.root s.1 := by
    rw [restrictedRoot_def, sub_eq_add_neg, hc i]
    simp_rw [add_smul, Finset.sum_add_distrib, ← add_assoc]
    have h1 : ∑ s : b.support, (if s.1 = i.1 then (1 : R) else 0) • P.root s.1 = P.root i.1 := by
      rw [Finset.sum_eq_single ⟨i.1, i.2.1⟩
        (fun s _ hne ↦ by simp [mt Subtype.ext hne]) (by simp)]; simp
    have h2 : ∑ s : b.support, (if s.1 = (b.satakeDiagramAut σ).indexEquiv i.1 then (1 : R)
        else 0) • P.root s.1 = P.root ((b.satakeDiagramAut σ).indexEquiv i.1) := by
      rw [Finset.sum_eq_single ⟨_, (hmaps_split i.2).1⟩
        (fun s _ hne ↦ by simp [mt Subtype.ext hne]) (by simp)]; simp
    have h3 : ∑ s : b.support, (c i s.1 : R) • P.root s.1 =
        ∑ k ∈ b.support, c i k • P.root k := by
      rw [← Finset.sum_coe_sort b.support (fun k ↦ c i k • P.root k)]
      exact Finset.sum_congr rfl fun s _ ↦ Nat.cast_smul_eq_nsmul R (c i s.1) (P.root s.1)
    rw [h1, h2, h3]
  have hli_base := Fintype.linearIndependent_iff.mp b.linearIndepOn_root
  refine ⟨fun i hi j hj ↦ ⟨fun heq ↦ ?_, fun hor ↦ ?_⟩, ?_⟩
  · have hlin : ∑ s : b.support, (((if s.1 = i then (1 : R) else 0) +
        (if s.1 = (b.satakeDiagramAut σ).indexEquiv i then 1 else 0) + (c ⟨i, hi⟩ s.1 : R)) -
        ((if s.1 = j then 1 else 0) +
        (if s.1 = (b.satakeDiagramAut σ).indexEquiv j then 1 else 0) +
        (c ⟨j, hj⟩ s.1 : R))) • P.root s.1 = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hexp_full ⟨i, hi⟩, ← hexp_full ⟨j, hj⟩,
        heq, sub_self]
    have hval := hli_base _ hlin ⟨j, hj.1⟩
    have hjc : j ∉ b.compactSimpleSet σ := fun h ↦ hj.2 h.2
    have hci0 : c ⟨i, hi⟩ j = 0 := Not.imp_symm (hc_supp ⟨i, hi⟩ j) hjc
    have hcj0 : c ⟨j, hj⟩ j = 0 := Not.imp_symm (hc_supp ⟨j, hj⟩ j) hjc
    dsimp only at hval
    rw [hci0, hcj0, Nat.cast_zero, add_zero, add_zero] at hval
    simp only [↓reduceIte] at hval
    by_contra! hnot
    simp only [hnot.1, hnot.2, ↓reduceIte, zero_add] at hval
    split_ifs at hval <;> norm_num at hval
  · rcases hor with rfl | rfl
    · rfl
    · exact (b.restrictedRoot_satakeDiagramAut hsplit i).symm
  · have hfin : (b.splitSimpleSet σ).Finite :=
      Set.Finite.subset b.support.finite_toSet (fun _ hk ↦ hk.1)
    let : Fintype (b.restrictedSimpleSet σ) := (hfin.image (P.restrictedRoot σ)).fintype
    change LinearIndependent R (Subtype.val : b.restrictedSimpleSet σ → M)
    refine Fintype.linearIndependent_iff.mpr fun g hg ⟨v, hv⟩ ↦ ?_
    obtain ⟨i, hi, rfl⟩ := hv
    choose rep hrep_mem hrep_eq using fun u : b.restrictedSimpleSet σ ↦ u.2
    have hsum0 : ∑ s : b.support, (∑ u : b.restrictedSimpleSet σ, g u *
        ((if s.1 = rep u then (1 : R) else 0) +
        (if s.1 = (b.satakeDiagramAut σ).indexEquiv (rep u) then 1 else 0) +
        (c ⟨rep u, hrep_mem u⟩ s.1 : R))) • P.root s.1 = 0 := by
      calc _ = ∑ u : b.restrictedSimpleSet σ, g u • P.restrictedRoot σ (rep u) := by
            simp_rw [Finset.sum_smul, mul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [hexp_full ⟨rep u, hrep_mem u⟩, Finset.smul_sum]
        _ = 0 := by simpa [hrep_eq] using hg
    set u₀ : b.restrictedSimpleSet σ := ⟨P.restrictedRoot σ i, ⟨i, hi, rfl⟩⟩
    have hval := hli_base _ hsum0 ⟨rep u₀, (hrep_mem u₀).1⟩
    have hrc : rep u₀ ∉ b.compactSimpleSet σ := fun h ↦ (hrep_mem u₀).2 h.2
    have hsingle : ∑ u : b.restrictedSimpleSet σ, g u *
        ((if rep u₀ = rep u then (1 : R) else 0) +
        (if rep u₀ = (b.satakeDiagramAut σ).indexEquiv (rep u) then 1 else 0) +
        (c ⟨rep u, hrep_mem u⟩ (rep u₀) : R)) =
          g u₀ * (1 + if rep u₀ = (b.satakeDiagramAut σ).indexEquiv (rep u₀) then 1 else 0) := by
      have hc0 (u : b.restrictedSimpleSet σ) : c ⟨rep u, hrep_mem u⟩ (rep u₀) = 0 :=
        Not.imp_symm (hc_supp ⟨rep u, hrep_mem u⟩ (rep u₀)) hrc
      simp_rw [hc0, Nat.cast_zero, add_zero]
      refine (Finset.sum_eq_single u₀ (fun u _ hne ↦ ?_) (by simp)).trans (by simp)
      have h1 : rep u₀ ≠ rep u := fun e ↦ hne (Subtype.ext <| by rw [← hrep_eq, ← hrep_eq, e])
      have h2 : rep u₀ ≠ (b.satakeDiagramAut σ).indexEquiv (rep u) := fun e ↦ hne (Subtype.ext <| by
        rw [← hrep_eq, ← hrep_eq, e, b.restrictedRoot_satakeDiagramAut hsplit])
      simp [h1, h2]
    dsimp only at hval
    rw [hsingle] at hval
    rcases mul_eq_zero.mp hval with h0 | h0
    · exact h0
    · exfalso; split_ifs at h0 <;> norm_num at h0

/-- **Compact orthogonality and positive simple pairings (`thm:restricted-root-system-structure`
(1c))**: for `i ∈ Δ₁`, `⟨ᾱᵢ, α_k^∨⟩ = 0` (`k ∈ Δ₀`), `⟨ᾱᵢ, αᵢ^∨⟩_ℤ > 0`, and
`⟨ᾱᵢ, α_{σ̄(i)}^∨⟩_ℤ > 0`. -/
theorem pairing_restrictedRoot_compact_and_split (hsplit : b.IsSplitInvolution σ)
    {i : ι} (hi : i ∈ b.splitSimpleSet σ) :
    (∀ k ∈ b.compactSimpleSet σ, P.toLinearMap (P.restrictedRoot σ i) (P.coroot k) = 0) ∧
      0 < 2 - P.pairingIn ℤ i (σ.indexEquiv i) ∧
      0 < 2 - P.pairingIn ℤ ((b.satakeDiagramAut σ).indexEquiv i)
        (σ.indexEquiv ((b.satakeDiagramAut σ).indexEquiv i)) := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have hle1 : ∀ j : ι, j ∈ P.nonFixedRoots σ → P.pairingIn ℤ j (σ.indexEquiv j) ≤ 1 :=
    fun j hj ↦ by
      have : Fintype ι := Fintype.ofFinite ι
      have hlen := (posRootForm_apply_indexEquiv σ j j).symm
      by_cases hneg : P.root j = -P.root (σ.indexEquiv j)
      · have hp : P.pairing j (σ.indexEquiv j) = -2 := by
          rw [← P.root_coroot_eq_pairing, hneg, map_neg, LinearMap.neg_apply,
            root_coroot_eq_pairing, pairing_same]
        have hZ : P.pairingIn ℤ j (σ.indexEquiv j) = -2 :=
          Int.cast_injective (α := R)
            (by simpa [← Int.coe_castRingHom, ← algebraMap_int_eq, P.algebraMap_pairingIn] using hp)
        omega
      · have hmem := P.pairingIn_pairingIn_mem_set_of_length_eq_of_ne hlen
          (P.mem_nonFixedRoots.mp hj).symm hneg
        rcases hmem with h | h | h <;> (have := Prod.mk.inj h; omega)
  obtain ⟨-, hmaps_split, -⟩ := b.satakeDiagramAut_mapsTo_and_expansion hsplit
  refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
  · have h := b.parabolic_compact_smul_eq_of_mem_antiFixed
      ((TauCeti.weylCoxeterSystem P b).simple_mem_parabolic (show (⟨k, hk.1⟩ : b.support) ∈
        b.compactSimpleSubtype σ from hk.2))
      (P.restrictedRoot_mem_antiFixedWeightSubmodule hsplit.1 i)
    rw [TauCeti.weylCoxeterSystem_simple] at h
    change P.reflection k (P.restrictedRoot σ i) = P.restrictedRoot σ i at h
    rw [reflection_apply, sub_eq_self, smul_eq_zero] at h
    exact h.resolve_right (P.ne_zero k)
  · have := hle1 i (P.mem_nonFixedRoots.mpr hi.2); omega
  · have := hle1 _ (P.mem_nonFixedRoots.mpr (hmaps_split hi).2); omega

end SplitProperties

end SplitAndSatake

end Base

/-! ### 4. Three-Case Length Formulas and Multipliable Restricted Roots (2a, 4a, 4c) -/

section DomainTrichotomy

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [Finite ι]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsReduced]

omit [IsDomain R] [Finite ι] [P.IsReduced] in
private lemma posRootForm_apply_indexEquiv' [Fintype ι] (g : P.Aut) (x y : ι) :
    (P.posRootForm ℤ).toInvariantForm.form (P.root (g.indexEquiv x)) (P.root (g.indexEquiv y)) =
      (P.posRootForm ℤ).toInvariantForm.form (P.root x) (P.root y) := by
  change P.RootForm (P.root (g.indexEquiv x)) (P.root (g.indexEquiv y)) =
    P.RootForm (P.root x) (P.root y)
  rw [← Hom.root_weightMap_apply P P x g.toHom, ← Hom.root_weightMap_apply P P y g.toHom]
  exact g.toHom.rootForm_weightMap (P.root x) (P.root y)

omit [P.IsReduced] in
/-- **Three-case classification (`thm:restricted-root-system-structure` (2a))**: for any normal
root involution `σ` and `i ∈ I \ I^σ`, either `α_{σ(i)} = -αᵢ` (`⟨i, σ(i)⟩_ℤ = -2`),
`⟨i, σ(i)⟩_ℤ = 0`, or `⟨i, σ(i)⟩_ℤ = 1`. -/
theorem trichotomy_of_isNormalInvolution {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    {i : ι} (hi : i ∈ P.nonFixedRoots σ) :
    (P.root (σ.indexEquiv i) = -P.root i ∧ P.pairingIn ℤ i (σ.indexEquiv i) = -2) ∨
      (P.root (σ.indexEquiv i) ≠ -P.root i ∧ P.pairingIn ℤ i (σ.indexEquiv i) = 0) ∨
      (P.root (σ.indexEquiv i) ≠ -P.root i ∧ P.pairingIn ℤ i (σ.indexEquiv i) = 1) := by
  obtain ⟨_, hno⟩ := (P.isNormalInvolution_def σ).mp hnorm
  have : Fintype ι := Fintype.ofFinite ι
  by_cases hneg : P.root (σ.indexEquiv i) = -P.root i
  · left
    have hp : P.pairing i (σ.indexEquiv i) = -2 := by
      rw [← P.root_coroot_eq_pairing,
        show P.root i = -P.root (σ.indexEquiv i) by rw [hneg, neg_neg],
        map_neg, LinearMap.neg_apply, root_coroot_eq_pairing, pairing_same]
    exact ⟨hneg, Int.cast_injective (α := R)
      (by simpa [← Int.coe_castRingHom, ← algebraMap_int_eq, P.algebraMap_pairingIn] using hp)⟩
  · have hlen := (P.posRootForm_apply_indexEquiv' σ i i).symm
    have hne' : P.root i ≠ -P.root (σ.indexEquiv i) := fun e ↦ hneg (by rw [e, neg_neg])
    have hmem := P.pairingIn_pairingIn_mem_set_of_length_eq_of_ne hlen
      (P.mem_nonFixedRoots.mp hi).symm hne'
    rcases hmem with h0 | h1 | hm1
    · exact Or.inr (Or.inl ⟨hneg, (Prod.mk.inj h0).1⟩)
    · exact Or.inr (Or.inr ⟨hneg, (Prod.mk.inj h1).1⟩)
    · exfalso; have hlt : P.pairingIn ℤ i (σ.indexEquiv i) < 0 := by
        have := (Prod.mk.inj hm1).1; omega
      exact hno i (P.root_add_root_mem_of_pairingIn_neg hlt hne')

omit [CharZero R] [IsDomain R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
/-- **Squared-length formula (`thm:restricted-root-system-structure` (2a), case 1)**: if
`α_{σ(i)} = -αᵢ`, then `β(ᾱᵢ, ᾱᵢ) = 4 β(αᵢ, αᵢ)` for any root-positive form `β`. -/
theorem rootForm_restrictedRoot_self_of_neg {S : Type*} [CommRing S] [LinearOrder S]
    [Algebra S R] [P.IsValuedIn S]
    (B : P.RootPositiveForm S) {σ : P.Aut} {i : ι}
    (hneg : P.root (σ.indexEquiv i) = -P.root i) :
    B.form (P.restrictedRoot σ i) (P.restrictedRoot σ i) = 4 * B.form (P.root i) (P.root i) := by
  have h1 : P.restrictedRoot σ i = P.root i + P.root i := by
    rw [restrictedRoot_def, hneg, sub_neg_eq_add]
  rw [h1, LinearMap.map_add, map_add, LinearMap.add_apply]; ring

omit [CharZero R] [IsDomain R] [Finite ι] [P.IsReduced] in
/-- **Squared-length formula (`thm:restricted-root-system-structure` (2a), case 2)**: if
`⟨αᵢ, α_{σ(i)}^∨⟩_ℤ = 0`, then `β(ᾱᵢ, ᾱᵢ) = 2 β(αᵢ, αᵢ)` for any `σ`-invariant form `β`. -/
theorem rootForm_restrictedRoot_self_of_pairingIn_zero {S : Type*} [CommRing S] [LinearOrder S]
    [Algebra S R] [FaithfulSMul S R] [P.IsValuedIn S]
    (B : P.RootPositiveForm S) {σ : P.Aut}
    (hB : ∀ x y, B.form (σ.weightEquiv x) (σ.weightEquiv y) = B.form x y)
    {i : ι} (h0 : P.pairingIn ℤ i (σ.indexEquiv i) = 0) :
    B.form (P.restrictedRoot σ i) (P.restrictedRoot σ i) = 2 * B.form (P.root i) (P.root i) := by
  have hlen : B.form (P.root (σ.indexEquiv i)) (P.root (σ.indexEquiv i)) =
      B.form (P.root i) (P.root i) := by
    have h := hB (P.root i) (P.root i)
    rwa [Equiv.weightEquiv_apply, Hom.root_weightMap_apply P P i σ.toHom] at h
  have hp := B.two_mul_apply_root_root i (σ.indexEquiv i)
  have hp0 : P.pairing i (σ.indexEquiv i) = 0 := by rw [← P.algebraMap_pairingIn ℤ, h0]; simp
  rw [hp0, zero_mul] at hp
  have hsymm : B.form (P.root (σ.indexEquiv i)) (P.root i) =
      B.form (P.root i) (P.root (σ.indexEquiv i)) := B.symm.eq _ _
  rw [restrictedRoot_def, LinearMap.map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
  linear_combination -hsymm - hp + hlen

omit [CharZero R] [IsDomain R] [Finite ι] [P.IsReduced] in
/-- **Squared-length formula (`thm:restricted-root-system-structure` (2a), case 3)**: if
`⟨αᵢ, α_{σ(i)}^∨⟩_ℤ = 1`, then `β(ᾱᵢ, ᾱᵢ) = β(αᵢ, αᵢ)` for any `σ`-invariant form `β`. -/
theorem rootForm_restrictedRoot_self_of_pairingIn_one {S : Type*} [CommRing S] [LinearOrder S]
    [Algebra S R] [FaithfulSMul S R] [P.IsValuedIn S]
    (B : P.RootPositiveForm S) {σ : P.Aut}
    (hB : ∀ x y, B.form (σ.weightEquiv x) (σ.weightEquiv y) = B.form x y)
    {i : ι} (h1 : P.pairingIn ℤ i (σ.indexEquiv i) = 1) :
    B.form (P.restrictedRoot σ i) (P.restrictedRoot σ i) = B.form (P.root i) (P.root i) := by
  have hlen : B.form (P.root (σ.indexEquiv i)) (P.root (σ.indexEquiv i)) =
      B.form (P.root i) (P.root i) := by
    have h := hB (P.root i) (P.root i)
    rwa [Equiv.weightEquiv_apply, Hom.root_weightMap_apply P P i σ.toHom] at h
  have hp := B.two_mul_apply_root_root i (σ.indexEquiv i)
  have hp1 : P.pairing i (σ.indexEquiv i) = 1 := by rw [← P.algebraMap_pairingIn ℤ, h1]; simp
  rw [hp1, one_mul, hlen] at hp
  have hsymm : B.form (P.root (σ.indexEquiv i)) (P.root i) =
      B.form (P.root i) (P.root (σ.indexEquiv i)) := B.symm.eq _ _
  rw [restrictedRoot_def, LinearMap.map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
  linear_combination -hsymm - hp + hlen

/-- **Multipliable restricted root characterization (`thm:restricted-root-system-structure` (4a))**:
under a normal root involution `σ`, for `i ∈ I \ I^σ`,
`(2 : R) • ᾱᵢ ∈ Φ̄ ↔ ⟨αᵢ, α_{σ(i)}^∨⟩_ℤ = 1`. -/
theorem two_smul_restrictedRoot_mem_iff {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    {i : ι} (hi : i ∈ P.nonFixedRoots σ) :
    (2 : R) • P.restrictedRoot σ i ∈ P.restrictedRootSet σ ↔
      P.pairingIn ℤ i (σ.indexEquiv i) = 1 := by
  obtain ⟨hinv, hno⟩ := (P.isNormalInvolution_def σ).mp hnorm
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive R N := .of_isPerfPair P.flip.toLinearMap
  have : HasUniqueDiv M := .of_isTorsionFree R M
  have : HasUniqueDiv N := .of_isTorsionFree R N
  rw [restrictedRootSet_def]
  refine ⟨fun ⟨γ, hγ_nf, hγ⟩ ↦ ?_, fun h1 ↦ ?_⟩
  · have hp_eq (u v : ι) : P.pairingIn ℤ (σ.indexEquiv u) (σ.indexEquiv v) = P.pairingIn ℤ u v :=
      Hom.pairingIn_indexEquiv σ.toHom ℤ u v
    have hp_swap (u v : ι) : P.pairingIn ℤ (σ.indexEquiv u) v = P.pairingIn ℤ u (σ.indexEquiv v) :=
      by rw [← hp_eq (σ.indexEquiv u) v, hinv.indexEquiv_apply_self]
    have pair_eval (k : ι) : P.pairingIn ℤ γ k - P.pairingIn ℤ γ (σ.indexEquiv k) =
        2 * (P.pairingIn ℤ i k - P.pairingIn ℤ (σ.indexEquiv i) k) := by
      have hR := congrArg (fun x ↦ P.toLinearMap x (P.coroot k)) hγ
      simp only [restrictedRoot_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, root_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ, algebraMap_int_eq,
        Int.coe_castRingHom] at hR
      have hZ := Int.cast_injective (α := R) (by push_cast; linear_combination hR :
        ((P.pairingIn ℤ γ k - P.pairingIn ℤ (σ.indexEquiv γ) k : ℤ) : R) =
          ((2 * (P.pairingIn ℤ i k - P.pairingIn ℤ (σ.indexEquiv i) k) : ℤ) : R))
      rwa [hp_swap γ k] at hZ
    rcases P.trichotomy_of_isNormalInvolution hnorm hi with ⟨hneg, hm2⟩ | ⟨_, h0⟩ | ⟨_, h1⟩
    · exfalso
      have hgi := pair_eval i
      have hσ : P.pairingIn ℤ γ (σ.indexEquiv i) = -P.pairingIn ℤ γ i := Int.cast_injective
        (α := R) <| by
          have hc : P.coroot (σ.indexEquiv i) = -P.coroot i := by
            simpa using P.coroot_eq_smul_coroot_iff.mpr (show P.root i = (-1 : R) •
              P.root (σ.indexEquiv i) by rw [hneg, neg_one_smul, neg_neg])
          simp only [Int.cast_neg, ← Int.coe_castRingHom, ← algebraMap_int_eq,
            P.algebraMap_pairingIn, ← P.root_coroot_eq_pairing, hc, map_neg]
      rw [hσ, show P.pairingIn ℤ (σ.indexEquiv i) i = -2 by rw [hp_swap]; exact hm2] at hgi
      have h4 : P.pairingIn ℤ γ i = 4 := by rw [pairingIn_same] at hgi; omega
      have hmem := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed γ i
      rw [h4] at hmem; simp at hmem
    · exfalso
      have h4 : P.pairingIn ℤ γ i - P.pairingIn ℤ γ (σ.indexEquiv i) = 4 := by
        have := pair_eval i; rw [hp_swap i i, h0] at this; simp at this; omega
      have hmem1 := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed γ i
      have hmem2 := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed γ (σ.indexEquiv i)
      have ha_le : P.pairingIn ℤ γ i ≤ 3 := by
        rcases hmem1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          (have := Prod.mk.inj h; omega)
      have hb_ge : -3 ≤ P.pairingIn ℤ γ (σ.indexEquiv i) := by
        rcases hmem2 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          (have := Prod.mk.inj h; omega)
      have : Fintype ι := Fintype.ofFinite ι
      let B₀ := P.posRootForm ℤ
      have hlen_i : B₀.rootLength (σ.indexEquiv i) = B₀.rootLength i := by
        apply FaithfulSMul.algebraMap_injective ℤ R
        rw [B₀.algebraMap_rootLength, B₀.algebraMap_rootLength]
        exact P.posRootForm_apply_indexEquiv' σ i i
      have ha2 : P.pairingIn ℤ γ i = 2 ∧ P.pairingIn ℤ γ (σ.indexEquiv i) = -2 ∧
          P.pairingIn ℤ i γ = 1 ∧ P.pairingIn ℤ (σ.indexEquiv i) γ = -1 := by
        have hnot_eq : γ ≠ i ∧ P.root γ ≠ -P.root i ∧
            γ ≠ σ.indexEquiv i ∧ P.root γ ≠ -P.root (σ.indexEquiv i) := by
          refine ⟨fun e ↦ by subst e; rw [pairingIn_same, h0] at h4; omega,
            fun e ↦ ?_, fun e ↦ by subst e; rw [pairingIn_same, hp_swap, h0] at h4; omega,
            fun e ↦ ?_⟩
          · have hpR : P.pairing γ i = -2 := by
              rw [← P.root_coroot_eq_pairing, e, map_neg, LinearMap.neg_apply,
                root_coroot_eq_pairing, pairing_same]
            have hp : P.pairingIn ℤ γ i = -2 := Int.cast_injective (α := R) <| by
              simpa [← Int.coe_castRingHom, ← algebraMap_int_eq, P.algebraMap_pairingIn] using hpR
            omega
          · have hpR' : P.pairing γ (σ.indexEquiv i) = -2 := by
              rw [← P.root_coroot_eq_pairing, e, map_neg, LinearMap.neg_apply,
                root_coroot_eq_pairing, pairing_same]
            have hp : P.pairingIn ℤ γ (σ.indexEquiv i) = -2 := Int.cast_injective (α := R) <| by
              simpa [← Int.coe_castRingHom, ← algebraMap_int_eq, P.algebraMap_pairingIn] using hpR'
            have hpR : P.pairing γ i = 0 := by
              rw [← P.root_coroot_eq_pairing, e, map_neg, LinearMap.neg_apply,
                root_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ, hp_swap, h0, map_zero,
                neg_zero]
            have hp0 : P.pairingIn ℤ γ i = 0 := Int.cast_injective (α := R) <| by
              simpa [← Int.coe_castRingHom, ← algebraMap_int_eq, P.algebraMap_pairingIn] using hpR
            omega
        have hm1' := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' γ i
          (P.root.injective.ne hnot_eq.1) hnot_eq.2.1
        have hm2' := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' γ (σ.indexEquiv i)
          (P.root.injective.ne hnot_eq.2.2.1) hnot_eq.2.2.2
        have hsw1 := B₀.pairingIn_mul_eq_pairingIn_mul_swap γ i
        have hsw2 := B₀.pairingIn_mul_eq_pairingIn_mul_swap γ (σ.indexEquiv i)
        rw [hlen_i] at hsw2
        have hpos_i := B₀.rootLength_pos i
        rcases (by omega : (P.pairingIn ℤ γ i = 3 ∧ P.pairingIn ℤ γ (σ.indexEquiv i) = -1) ∨
            (P.pairingIn ℤ γ i = 2 ∧ P.pairingIn ℤ γ (σ.indexEquiv i) = -2) ∨
            (P.pairingIn ℤ γ i = 1 ∧ P.pairingIn ℤ γ (σ.indexEquiv i) = -3)) with
          ⟨h3, hm1''⟩ | ⟨h2, hm2''⟩ | ⟨h1', hm3''⟩
        · exfalso
          have hiγ : P.pairingIn ℤ i γ = 1 := by rw [h3] at hm1'; simpa using hm1'
          rw [h3, hiγ] at hsw1
          have hσiγ : P.pairingIn ℤ (σ.indexEquiv i) γ ∈ ({-1, -2, -3} : Set ℤ) := by
            rw [hm1''] at hm2'; simpa using hm2'
          rw [hm1''] at hsw2
          rcases hσiγ with h' | h' | h' <;> (rw [h'] at hsw2; omega)
        · have hiγ : P.pairingIn ℤ i γ = 1 := by rw [h2] at hm1'; simpa using hm1'
          have hσiγ : P.pairingIn ℤ (σ.indexEquiv i) γ = -1 := by
            rw [hm2''] at hm2'; simpa using hm2'
          exact ⟨h2, hm2'', hiγ, hσiγ⟩
        · exfalso
          have hσiγ : P.pairingIn ℤ (σ.indexEquiv i) γ = -1 := by
            rw [hm3''] at hm2'; simpa using hm2'
          rw [hm3'', hσiγ] at hsw2
          have hiγ : P.pairingIn ℤ i γ ∈ ({1, 2, 3} : Set ℤ) := by
            rw [h1'] at hm1'; simpa using hm1'
          rw [h1'] at hsw1
          rcases hiγ with h' | h' | h' <;> (rw [h'] at hsw1; omega)
      have hgγ := pair_eval γ
      rw [pairingIn_same, ha2.2.2.1, ha2.2.2.2] at hgγ
      have hg_neg2 : P.pairingIn ℤ (σ.indexEquiv γ) γ = -2 := by rw [hp_swap]; omega
      have hroot_neg : P.root (σ.indexEquiv γ) = -P.root γ := by
        by_contra hne_neg
        have hlen_g := P.posRootForm_apply_indexEquiv' σ γ γ
        have hmem_g := P.pairingIn_pairingIn_mem_set_of_length_eq_of_ne hlen_g
          (P.mem_nonFixedRoots.mp hγ_nf) hne_neg
        rw [hg_neg2] at hmem_g; simp at hmem_g
      have h2eq : (2 : R) • P.root γ = (2 : R) • (P.root i - P.root (σ.indexEquiv i)) := by
        rw [restrictedRoot_def, hroot_neg, sub_neg_eq_add, ← two_smul R, restrictedRoot_def] at hγ
        exact hγ
      have hroot_eq : P.root γ = P.root i - P.root (σ.indexEquiv i) :=
        smul_right_injective M (two_ne_zero' R) h2eq
      have hrefl : P.root (P.reflectionPerm (σ.indexEquiv i) γ) =
          P.root i + P.root (σ.indexEquiv i) := by
        rw [root_reflectionPerm, hroot_eq, map_sub, reflection_apply_self, reflection_apply,
          root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ, h0, map_zero, zero_smul, sub_zero,
          sub_neg_eq_add]
      exact hno i ⟨P.reflectionPerm (σ.indexEquiv i) γ, hrefl⟩
    · exact h1
  · let γ := P.reflectionPerm (σ.indexEquiv i) i
    have hroot : P.root γ = P.restrictedRoot σ i := by
      rw [root_reflectionPerm, reflection_apply, root_coroot'_eq_pairing,
        ← P.algebraMap_pairingIn ℤ, h1, map_one, one_smul, restrictedRoot_def]
    have hσγ : P.root (σ.indexEquiv γ) = -P.root γ := by
      rw [← Hom.root_weightMap_apply P P γ σ.toHom]
      change σ.weightEquiv (P.root γ) = -P.root γ
      rw [hroot]
      exact P.mem_antiFixedWeightSubmodule.mp
        (P.restrictedRoot_mem_antiFixedWeightSubmodule hinv i)
    have hγ_nf : γ ∈ P.nonFixedRoots σ := P.mem_nonFixedRoots.mpr fun hfix ↦
      P.two_smul_root_ne_zero γ (by rw [two_smul R, ← sub_neg_eq_add, ← hσγ, hfix, sub_self])
    exact ⟨γ, hγ_nf, by rw [restrictedRoot_def, hσγ, sub_neg_eq_add, ← two_smul R, hroot]⟩

/-- **Distinct split simple roots with equal restriction (`thm:restricted-root-system-structure`
(4c))**: for `i ≠ j` in `Δ₁`, `ᾱᵢ = ᾱⱼ` iff either `(i, j)` are exceptional with `j = σ̄(i)` or
`α_{σ(i)} = -αⱼ` with `⟨αⱼ, αᵢ^∨⟩_ℤ = 0`. -/
theorem Base.restrictedRoot_eq_iff_of_ne {P : RootPairing ι R M N} [P.IsCrystallographic]
    [P.IsReduced] (b : P.Base) {σ : P.Aut} (hsplit : b.IsSplitInvolution σ)
    {i j : ι} (hi : i ∈ b.splitSimpleSet σ) (hj : j ∈ b.splitSimpleSet σ) (hij : i ≠ j) :
    P.restrictedRoot σ i = P.restrictedRoot σ j ↔
      (b.IsExceptionalSimpleRoot σ i ∧ b.IsExceptionalSimpleRoot σ j ∧
        j = (b.satakeDiagramAut σ).indexEquiv i) ∨
      (P.root (σ.indexEquiv i) = -P.root j ∧ P.pairingIn ℤ j i = 0) := by
  classical
  obtain ⟨hinv, _⟩ := (b.isSplitInvolution_def σ).mp hsplit
  obtain ⟨hi_supp, hi_nf⟩ := b.mem_splitSimpleSet.mp hi
  obtain ⟨hj_supp, _⟩ := b.mem_splitSimpleSet.mp hj
  obtain ⟨hiff, -⟩ := b.restrictedRoot_eq_iff_and_linearIndepOn hsplit
  obtain ⟨-, hsq, hcomm⟩ := b.satakeDiagramAut_mem_basedAut hsplit
  obtain ⟨-, -, hexp⟩ := b.satakeDiagramAut_mapsTo_and_expansion hsplit
  refine ⟨fun heq ↦ ?_, fun hor ↦ ?_⟩
  · have hj_eq : j = (b.satakeDiagramAut σ).indexEquiv i :=
      (hiff i hi j hj).mp heq |>.resolve_left hij.symm
    have hi_eq : i = (b.satakeDiagramAut σ).indexEquiv j := by
      rw [hj_eq]; change i = ((b.satakeDiagramAut σ) ^ 2).indexEquiv i; rw [hsq]; rfl
    by_cases hp0 : P.pairingIn ℤ i (σ.indexEquiv i) = 0
    · right
      obtain ⟨c, hc_supp, hc⟩ := hexp i hi
      have hpair_sum : 0 = P.pairingIn ℤ j i +
          ∑ k ∈ b.support, (c k : ℤ) * P.pairingIn ℤ k i := by
        have hR : -P.pairing (σ.indexEquiv i) i =
            P.pairing j i + ∑ k ∈ b.support, (c k : R) * P.pairing k i := by
          have h0 := congrArg (fun x ↦ P.toLinearMap x (P.coroot i)) hc
          rw [map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply, map_sum,
            LinearMap.sum_apply, ← hj_eq, root_coroot_eq_pairing, root_coroot_eq_pairing] at h0
          refine h0.trans (congrArg (P.pairing j i + ·) (Finset.sum_congr rfl fun k _ ↦ ?_))
          rw [map_nsmul, LinearMap.smul_apply, root_coroot_eq_pairing, nsmul_eq_mul]
        have hp_swap : P.pairingIn ℤ (σ.indexEquiv i) i = 0 := by
          have := Hom.pairingIn_indexEquiv σ.toHom ℤ (σ.indexEquiv i) i
          rw [hinv.indexEquiv_apply_self, hp0] at this
          exact this.symm
        have hZ := Int.cast_injective (α := R) (by
          simp only [← P.algebraMap_pairingIn ℤ, algebraMap_int_eq, Int.coe_castRingHom] at hR
          push_cast; linear_combination hR :
          ((-P.pairingIn ℤ (σ.indexEquiv i) i : ℤ) : R) =
            ((P.pairingIn ℤ j i + ∑ k ∈ b.support, (c k : ℤ) * P.pairingIn ℤ k i : ℤ) : R))
        rwa [hp_swap, neg_zero] at hZ
      have hji_le : P.pairingIn ℤ j i ≤ 0 := b.pairingIn_le_zero_of_ne hij.symm hj_supp hi_supp
      have hterm_le : ∀ k ∈ b.support, (c k : ℤ) * P.pairingIn ℤ k i ≤ 0 := fun k hk ↦ by
        by_cases hck : c k = 0
        · simp [hck]
        · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (b.pairingIn_le_zero_of_ne
              (fun e ↦ hi_nf (e ▸ (b.mem_compactSimpleSet.mp (hc_supp k hck)).2)) hk hi_supp)
      have hsum_le := Finset.sum_nonpos hterm_le
      have hji0 : P.pairingIn ℤ j i = 0 := by omega
      have hsum0 : ∑ k ∈ b.support, (c k : ℤ) * P.pairingIn ℤ k i = 0 := by omega
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonpos hterm_le).mp hsum0
      set z : M := ∑ k ∈ b.support, c k • P.root k
      have hz_eq : z = -P.root (σ.indexEquiv i) - P.root j := by
        calc z = -P.root j + (P.root j + z) := by abel
          _ = -P.root j + (-P.root (σ.indexEquiv i)) := by rw [← hj_eq] at hc; rw [← hc]
          _ = -P.root (σ.indexEquiv i) - P.root j := by abel
      have : Fintype ι := Fintype.ofFinite ι
      let B₀ := P.posRootForm ℤ
      have hz_i : B₀.form z (P.root i) = 0 := by
        dsimp only [z]; rw [map_sum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        by_cases hck : c k = 0
        · simp [hck]
        · have hk0 : P.pairingIn ℤ k i = 0 :=
            (mul_eq_zero.mp (hterm0 k hk)).resolve_left (by positivity)
          have h2 : 2 * B₀.form (P.root k) (P.root i) = 0 := by
            rw [B₀.two_mul_apply_root_root, ← P.algebraMap_pairingIn ℤ, hk0, map_zero, zero_mul]
          have h0B : B₀.form (P.root k) (P.root i) = 0 :=
            (mul_eq_zero.mp h2).resolve_left two_ne_zero
          simp [h0B]
      have hz_fix : σ.weightEquiv z = z := by
        dsimp only [z]; rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hck : c k = 0
        · simp [hck]
        · rw [map_nsmul, Equiv.weightEquiv_apply, Hom.root_weightMap_apply P P k σ.toHom,
            (b.mem_compactSimpleSet.mp (hc_supp k hck)).2]
      have hz_σi : B₀.form z (P.root (σ.indexEquiv i)) = 0 := by
        have hinv_f : B₀.form z (P.root (σ.indexEquiv i)) = B₀.form z (P.root i) := by
          conv_lhs => rw [← hz_fix, show P.root (σ.indexEquiv i) = σ.weightEquiv (P.root i) by
            simp [Hom.root_weightMap_apply P P i σ.toHom]]
          exact σ.toHom.rootForm_weightMap z (P.root i)
        rw [hinv_f, hz_i]
      have hz_bar : (b.satakeDiagramAut σ).weightEquiv z = z := by
        have hc_ij : (b.satakeDiagramAut σ).indexEquiv (σ.indexEquiv i) = σ.indexEquiv j := by
          rw [hj_eq]; change (b.satakeDiagramAut σ * σ).indexEquiv i =
            (σ * b.satakeDiagramAut σ).indexEquiv i; rw [hcomm.eq]
        calc (b.satakeDiagramAut σ).weightEquiv z
            = -P.root (σ.indexEquiv j) - P.root i := by
                rw [hz_eq, map_sub, map_neg, Equiv.weightEquiv_apply,
                  Hom.root_weightMap_apply P P _ (b.satakeDiagramAut σ).toHom,
                  Equiv.weightEquiv_apply,
                  Hom.root_weightMap_apply P P _ (b.satakeDiagramAut σ).toHom,
                  hc_ij, ← hi_eq]
          _ = σ.weightEquiv z := by
                rw [hz_eq, map_sub, map_neg, Equiv.weightEquiv_apply,
                  Hom.root_weightMap_apply P P _ σ.toHom, Equiv.weightEquiv_apply,
                  Hom.root_weightMap_apply P P _ σ.toHom, hinv.indexEquiv_apply_self]; abel
          _ = z := hz_fix
      have hz_j : B₀.form z (P.root j) = 0 := by
        have hinv_f : B₀.form z (P.root j) = B₀.form z (P.root i) := by
          conv_lhs => rw [← hz_bar, hj_eq, show P.root ((b.satakeDiagramAut σ).indexEquiv i) =
            (b.satakeDiagramAut σ).weightEquiv (P.root i) by
              simp [Hom.root_weightMap_apply P P i (b.satakeDiagramAut σ).toHom]]
          exact (b.satakeDiagramAut σ).toHom.rootForm_weightMap z (P.root i)
        rw [hinv_f, hz_i]
      have hz_self : B₀.form z z = 0 := by
        nth_rw 2 [hz_eq]
        rw [sub_eq_add_neg, map_add, map_neg, map_neg, hz_σi, hz_j, neg_zero, add_zero]
      let z_mem : P.rootSpan ℤ := ∑ k ∈ b.support, c k • P.rootSpanMem ℤ k
      have hz_val : (z_mem : M) = z := by simp [z_mem, z]
      have hpos0 : B₀.posForm z_mem z_mem = 0 := FaithfulSMul.algebraMap_injective ℤ R <| by
        rw [B₀.algebraMap_posForm, hz_val, hz_self, map_zero]
      have hz0 : z = 0 := by
        rw [← hz_val, P.posRootForm_posForm_anisotropic ℤ z_mem hpos0]; rfl
      refine ⟨?_, hji0⟩
      calc P.root (σ.indexEquiv i) = P.root (σ.indexEquiv i) + z := by rw [hz0, add_zero]
        _ = -P.root j := by rw [hz_eq]; abel
    · left
      have hpj : P.pairingIn ℤ j (σ.indexEquiv j) = P.pairingIn ℤ i (σ.indexEquiv i) := by
        have h1 := Hom.pairingIn_indexEquiv (b.satakeDiagramAut σ).toHom ℤ i (σ.indexEquiv i)
        have hc : (b.satakeDiagramAut σ).indexEquiv (σ.indexEquiv i) = σ.indexEquiv j := by
          rw [hj_eq]; change (b.satakeDiagramAut σ * σ).indexEquiv i =
            (σ * b.satakeDiagramAut σ).indexEquiv i; rw [hcomm.eq]
        rwa [← hj_eq, hc] at h1
      exact ⟨(b.isExceptionalSimpleRoot_def σ i).mpr ⟨hi, hj_eq ▸ hij.symm, hp0⟩,
        (b.isExceptionalSimpleRoot_def σ j).mpr ⟨hj, hi_eq ▸ hij, hpj ▸ hp0⟩, hj_eq⟩
  · rcases hor with ⟨_, _, rfl⟩ | ⟨hneg, _⟩
    · exact (b.restrictedRoot_satakeDiagramAut hsplit i).symm
    · have hneg' : P.root (σ.indexEquiv j) = -P.root i := by
        have h := congrArg σ.weightEquiv hneg
        rw [map_neg, Equiv.weightEquiv_apply, Hom.root_weightMap_apply P P _ σ.toHom,
          hinv.indexEquiv_apply_self, Equiv.weightEquiv_apply,
          Hom.root_weightMap_apply P P _ σ.toHom] at h
        exact neg_eq_iff_eq_neg.mp h.symm
      rw [restrictedRoot_def, restrictedRoot_def, hneg, hneg', sub_neg_eq_add, sub_neg_eq_add,
        add_comm]

end DomainTrichotomy

end RootPairing
