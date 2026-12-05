module

public import PaperLib.AlgebraicTopology.Equivariant.MackeyFunctor

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Mackey Pairings and the Day-Convolution Box Product

Under standard Lean axioms, this module develops Mackey pairings between Dress–Green Mackey functors
`AlgebraicTopology.MackeyFunctor` and the Day-convolution box product `boxProduct`, together with
its elementary generators, universal linear lift, and double-coset Mackey restriction formula.

## Main definitions
- `MackeyPairing`
- `boxProduct`, `boxTmul`, `boxProductLift`

## Main results
- `boxProduct_ext_linear`, `boxProductLift_boxTmul`
- `boxTmul_conj`, `boxTmul_tr_left`, `boxTmul_tr_right`
- `boxProduct_tr_boxTmul`, `boxProduct_conj_boxTmul`, `boxProduct_conj_boxTmul_self`,
  `boxProduct_res_boxTmul`, `boxProduct_res_boxTmul_self`

## References
- A. W. M. Dress, *Contributions to the theory of induced representations*, LNM 342 (1973),
  183–240.
- H. Lindner, *A remark on Mackey-functors*, Manuscripta Math. 18 (1976), 273–278.
- T. tom Dieck, *Transformation Groups and Representation Theory*, LNM 766, Springer (1979).
-/

public section

open scoped Pointwise TensorProduct
open _root_.AlgebraicTopology (MackeyFunctor)

universe v u w w₁ w₂ w₃

namespace PaperLib.AlgebraicTopology.GenuineBurnsideTomDieck

/-! ### 1. Day-Convolution Box Product and Mackey Pairings -/

section BoxProductSection
open LinearMap (comp_apply comp_assoc id_apply id_comp comp_id mk₂_apply compl₁₂_apply flip_apply)
open _root_.AlgebraicTopology.MackeyFunctor (mackeySummand mackeySummand_apply)

section SubgroupAndMackeyAux
variable {G : Type u} [Group G]
private abbrev cSub (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom

private lemma cSub_one (H : Subgroup G) : cSub (1 : G) H = H := by ext; simp [cSub]

private lemma cSub_self {H : Subgroup G} {h : G} (hh : h ∈ H) : cSub h H = H :=
  Subgroup.conj_smul_eq_self_of_mem hh

private lemma cSub_inf (A B : Subgroup G) (g : G) : cSub g (A ⊓ B) = cSub g A ⊓ cSub g B :=
  Subgroup.map_inf A B _ (MulAut.conj g).injective

private lemma cSub_comp (A : Subgroup G) (g₁ g₂ : G) : cSub g₂ (cSub g₁ A) = cSub (g₂ * g₁) A := by
  rw [cSub, cSub, Subgroup.map_map]; congr 1; ext; simp

private lemma cSub_mul_eq {H K L : Subgroup G} {g₁ g₂ : G} (h₁ : cSub g₁ H = K)
    (h₂ : cSub g₂ K = L) : cSub (g₂ * g₁) H = L := by rw [← h₂, ← h₁, cSub_comp]

private lemma cSub_inv_eq {H K : Subgroup G} {g : G} (h : cSub g H = K) : cSub g⁻¹ K = H := by
  rw [← h, cSub_comp, inv_mul_cancel, cSub_one]

private abbrev mc (H K : Subgroup G) (s : G) :=
  _root_.AlgebraicTopology.map_conj_inf_map_conj_inv_eq H K s

private lemma cSub_mackey_cod {H K : Subgroup G} {s₁ k h : G} (hk : k ∈ K) (hh : h ∈ H) :
    cSub k (K ⊓ cSub s₁ H) = K ⊓ cSub (k * s₁ * h) H := by
  rw [cSub_inf, cSub_self hk, cSub_comp]; congr 1; conv_rhs => rw [← cSub_comp, cSub_self hh]

section MackeyAux
variable {R : Type v} [Semiring R] [Finite G] (M : MackeyFunctor.{v, u, w} R G)

private lemma conj_congr {H K : Subgroup G} {g₁ g₂ : G} (hg : g₁ = g₂) (h₁ : cSub g₁ H = K)
    (h₂ : cSub g₂ H = K) : M.conj g₁ h₁ = M.conj g₂ h₂ := by
  subst hg; rfl

private lemma conj_res_eq_of_mul_right {A D E C : Subgroup G} {g₁ g₂ a : G} (ha : a ∈ A)
    (hg : g₁ = g₂ * a) (hDA : D ≤ A) (hEA : E ≤ A) (h₁ : cSub g₁ D = C) (h₂ : cSub g₂ E = C)
    (p : M.obj A) : M.conj g₁ h₁ (M.res hDA p) = M.conj g₂ h₂ (M.res hEA p) := by
  subst hg; have hDE : cSub a D = E := by
    rw [← cSub_inv_eq h₂, ← h₁, cSub_comp]; exact congrArg (cSub · D) (by group)
  have hr := DFunLike.congr_fun (M.conj_res a hDA hDE (cSub_self ha) hEA) p
  rw [comp_apply, comp_apply, DFunLike.congr_fun (M.conj_mem ha (cSub_self ha)) p, id_apply] at hr
  rw [← hr, ← comp_apply (M.conj g₂ h₂), M.conj_mul a g₂ hDE h₂ h₁]

private lemma conj_conj_res_eq {A D E B C : Subgroup G} {g₁ g₂ g₃ a : G} (ha : a ∈ A)
    (hg : g₂ * g₁ = g₃ * a) (hDA : D ≤ A) (hEA : E ≤ A) (h₁ : cSub g₁ D = B)
    (h₂ : cSub g₂ B = C) (h₃ : cSub g₃ E = C) (p : M.obj A) :
    M.conj g₂ h₂ (M.conj g₁ h₁ (M.res hDA p)) = M.conj g₃ h₃ (M.res hEA p) := by
  rw [← comp_apply (M.conj g₂ h₂), M.conj_mul g₁ g₂ h₁ h₂ (cSub_mul_eq h₁ h₂)]
  exact conj_res_eq_of_mul_right M ha hg hDA hEA (cSub_mul_eq h₁ h₂) h₃ p
end MackeyAux
end SubgroupAndMackeyAux

section DoubleCosetAux
variable {G : Type u} [Group G]
private abbrev dcSub (K H L : Subgroup G) :=
  DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)

private abbrev dcMk (K H L : Subgroup G) (x : L) : dcSub K H L :=
  DoubleCoset.mk (K.subgroupOf L) (H.subgroupOf L) x

private def incl {H K : Subgroup G} (h : H ≤ K) (x : H) : K := ⟨x.1, h x.2⟩

private noncomputable abbrev dcRep {K H L : Subgroup G} (D : dcSub K H L) : L :=
  @Quotient.out _ (DoubleCoset.setoid (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)) D

private lemma dcRep_eq {K H L : Subgroup G} (D : dcSub K H L) : dcMk K H L (dcRep D) = D :=
  @Quotient.out_eq _ (DoubleCoset.setoid (K.subgroupOf L : Set L) (H.subgroupOf L : Set L)) D

private lemma dc_coe_rel {K H L : Subgroup G} {x y : L} (h : dcMk K H L x = dcMk K H L y) :
    ∃ k : L, (k : G) ∈ K ∧ ∃ a : L, (a : G) ∈ H ∧ (y : G) = k * (x : G) * a := by
  obtain ⟨k, hk, a, ha, hr⟩ := DoubleCoset.eq.mp h
  exact ⟨k, hk, a, ha, by simpa [Subgroup.coe_mul, mul_assoc] using congrArg Subtype.val hr⟩

private lemma dc_mk_eq {K H L : Subgroup G} {x y : L} (k a : L) (hk : (k : G) ∈ K)
    (ha : (a : G) ∈ H) (h : (y : G) = k * (x : G) * a) : dcMk K H L x = dcMk K H L y :=
  DoubleCoset.eq.mpr ⟨k, hk, a, ha, Subtype.ext (by simpa [Subgroup.coe_mul, mul_assoc] using h)⟩

private lemma dcRep_eq_rel {K A H : Subgroup G} (D : dcSub K A H) {x : H}
    (hx : dcMk K A H x = D) : ∃ k ∈ K, ∃ a ∈ A, (x : G) = k * (dcRep D : G) * a := by
  obtain ⟨k, hk, a, ha, h⟩ := dc_coe_rel ((dcRep_eq D).trans hx.symm); exact ⟨k.1, hk, a.1, ha, h⟩

private def dcConj {H K L H' K' L' : Subgroup G} (g : G) (hH : cSub g H = H')
    (hK : cSub g K = K') (hL : cSub g L = L') : dcSub K H L ≃ dcSub K' H' L' :=
  let m {A B C A' B' C' : Subgroup G} (e : G) (hA : cSub e A = A') (hB : cSub e B = B')
      (hC : cSub e C = C') (D : dcSub B A C) : dcSub B' A' C' :=
    Quotient.liftOn D (fun d : C ↦ dcMk B' A' C' ⟨e * d.1 * e⁻¹,
      hC ▸ Subgroup.mem_map.mpr ⟨d.1, d.2, rfl⟩⟩) fun _ _ hab ↦ by
      obtain ⟨k, hk, h, hh, heq⟩ := dc_coe_rel (Quotient.sound hab)
      exact dc_mk_eq ⟨e * k.1 * e⁻¹, hC ▸ Subgroup.mem_map.mpr ⟨k.1, k.2, rfl⟩⟩
        ⟨e * h.1 * e⁻¹, hC ▸ Subgroup.mem_map.mpr ⟨h.1, h.2, rfl⟩⟩
        (hB ▸ Subgroup.mem_map.mpr ⟨k.1, hk, rfl⟩) (hA ▸ Subgroup.mem_map.mpr ⟨h.1, hh, rfl⟩)
        (by change e * (_ : G) * e⁻¹ = _; rw [heq]; group)
  ⟨m g hH hK hL, m g⁻¹ (cSub_inv_eq hH) (cSub_inv_eq hK) (cSub_inv_eq hL),
    fun D ↦ Quotient.inductionOn D fun _ ↦ congrArg (dcMk _ _ _) (Subtype.ext (by group)),
    fun D ↦ Quotient.inductionOn D fun _ ↦ congrArg (dcMk _ _ _) (Subtype.ext (by group))⟩

private def dcMulR {K A A' L : Subgroup G} {g : G} (hg : g ∈ L) (hA : cSub g A = A') :
    dcSub K A L ≃ dcSub K A' L :=
  let m {B B' : Subgroup G} {e : G} (he : e ∈ L) (hB : cSub e B = B') (D : dcSub K B L) :=
    Quotient.liftOn D (fun d : L ↦ dcMk K B' L (d * ⟨e⁻¹, L.inv_mem he⟩)) fun _ _ hab ↦ by
      obtain ⟨k, hk, x, hx, heq⟩ := dc_coe_rel (Quotient.sound hab)
      exact dc_mk_eq k ⟨e * x.1 * e⁻¹, L.mul_mem (L.mul_mem he x.2) (L.inv_mem he)⟩ hk
        (hB ▸ Subgroup.mem_map.mpr ⟨x.1, hx, rfl⟩)
        (by simp only [Subgroup.coe_mul]; rw [heq]; group)
  ⟨m hg hA, m (L.inv_mem hg) (cSub_inv_eq hA),
    fun D ↦ Quotient.inductionOn D fun _ ↦ congrArg (dcMk _ _ _) (Subtype.ext (by simp)),
    fun D ↦ Quotient.inductionOn D fun _ ↦ congrArg (dcMk _ _ _) (Subtype.ext (by simp))⟩

private noncomputable def dcFibR {K M N L : Subgroup G} (hML : M ≤ L) (hNM : N ≤ M) :
    (Σ D : dcSub K M L, dcSub (M ⊓ cSub (dcRep D : G)⁻¹ K) N M) ≃ dcSub K N L := by
  refine Equiv.ofBijective (fun ⟨D, E⟩ ↦ dcMk K N L (dcRep D * incl hML (dcRep E)))
    ⟨fun ⟨D₁, E₁⟩ ⟨D₂, E₂⟩ hEq ↦ ?_, fun X ↦ ?_⟩
  · obtain ⟨k, hk, n, hn, hv⟩ := dc_coe_rel hEq
    change (dcRep D₂ : G) * (dcRep E₂ : G) = k.1 * ((dcRep D₁ : G) * (dcRep E₁ : G)) * n.1 at hv
    have hD : D₁ = D₂ := by
      rw [← dcRep_eq D₁, ← dcRep_eq D₂]
      have hm := M.mul_mem (M.mul_mem (dcRep E₁).2 (hNM hn)) (M.inv_mem (dcRep E₂).2)
      refine dc_mk_eq k ⟨_, hML hm⟩ hk hm ?_
      nth_rw 1 [← mul_inv_cancel_right (dcRep D₂ : G) (dcRep E₂ : G)]; rw [hv]; simp; group
    subst hD
    have hdk : (dcRep D₁ : G)⁻¹ * k * (dcRep D₁ : G) ∈ M := by
      rw [show (dcRep D₁ : G)⁻¹ * k * (dcRep D₁ : G) = (dcRep E₂ : G) * (n : G)⁻¹ * (dcRep E₁ : G)⁻¹
        by rw [← inv_mul_cancel_left (dcRep D₁ : G) (dcRep E₂ : G), hv]; group]
      exact M.mul_mem (M.mul_mem (dcRep E₂).2 (M.inv_mem (hNM hn))) (M.inv_mem (dcRep E₁).2)
    refine Sigma.ext rfl (heq_of_eq <| by
      rw [← dcRep_eq E₁, ← dcRep_eq E₂]
      exact dc_mk_eq ⟨_, hdk⟩ ⟨n, hNM hn⟩ ⟨hdk, k, hk, by simp⟩ hn
        (by rw [← inv_mul_cancel_left (dcRep D₁ : G) (dcRep E₂ : G), hv]; simp; group))
  · induction X using Quotient.inductionOn' with | _ l =>
    set D : dcSub K M L := dcMk K M L l; obtain ⟨k, hk, m, hm, hvD⟩ := dc_coe_rel (dcRep_eq D)
    set E : dcSub (M ⊓ cSub (dcRep D : G)⁻¹ K) N M := dcMk _ N M ⟨m, hm⟩
    obtain ⟨a, ⟨haM, k₁, hk₁, hka⟩, n, hn, hvE⟩ := dc_coe_rel (dcRep_eq E)
    have hk₁_eq : (dcRep D : G) * a * (dcRep D : G)⁻¹ = k₁ := by
      have : (dcRep D : G)⁻¹ * k₁ * (dcRep D : G) = a := by simpa [MulAut.conj_apply] using hka
      rw [← this]; group
    have hkk₁ : (k : G) * k₁ ∈ L := L.mul_mem k.2 (hk₁_eq ▸ L.mul_mem (L.mul_mem (dcRep D).2
      (hML haM)) (L.inv_mem (dcRep D).2))
    refine ⟨⟨D, E⟩, dc_mk_eq ⟨_, hkk₁⟩ ⟨n, hML (hNM hn)⟩ (K.mul_mem hk hk₁) hn ?_⟩
    simp only [Subgroup.coe_mul, incl]; rw [hvD, show (m : G) = _ from hvE, ← hk₁_eq]; group

private noncomputable def dcFibL {J K A H : Subgroup G} (hJK : J ≤ K) (hKH : K ≤ H) :
    (Σ E : dcSub K A H, dcSub J (K ⊓ cSub (dcRep E : G) A) K) ≃ dcSub J A H := by
  refine Equiv.ofBijective (fun ⟨E, F⟩ ↦ dcMk J A H (incl hKH (dcRep F) * dcRep E))
    ⟨fun ⟨E₁, F₁⟩ ⟨E₂, F₂⟩ hEq ↦ ?_, fun X ↦ ?_⟩
  · obtain ⟨j, hj, a, ha, hv⟩ := dc_coe_rel hEq
    change (dcRep F₂ : G) * (dcRep E₂ : G) = j.1 * ((dcRep F₁ : G) * (dcRep E₁ : G)) * a.1 at hv
    have hE : E₁ = E₂ := by
      rw [← dcRep_eq E₁, ← dcRep_eq E₂]
      have hk := K.mul_mem (K.mul_mem (K.inv_mem (dcRep F₂).2) (hJK hj)) (dcRep F₁).2
      refine dc_mk_eq ⟨_, hKH hk⟩ a hk ha ?_
      nth_rw 1 [← inv_mul_cancel_left (dcRep F₂ : G) (dcRep E₂ : G)]; rw [hv]; simp; group
    subst hE
    have hda : (dcRep E₁ : G) * a * (dcRep E₁ : G)⁻¹ ∈ K := by
      rw [show (dcRep E₁ : G) * a * (dcRep E₁ : G)⁻¹ = (dcRep F₁ : G)⁻¹ * (j : G)⁻¹ * (dcRep F₂ : G)
        by rw [← mul_inv_cancel_right (dcRep F₂ : G) (dcRep E₁ : G), hv]; group]
      exact K.mul_mem (K.mul_mem (K.inv_mem (dcRep F₁).2) (K.inv_mem (hJK hj))) (dcRep F₂).2
    refine Sigma.ext rfl (heq_of_eq <| by
      rw [← dcRep_eq F₁, ← dcRep_eq F₂]
      exact dc_mk_eq ⟨j, hJK hj⟩ ⟨_, hda⟩ hj ⟨hda, a.1, ha, by simp⟩
        (by rw [← mul_inv_cancel_right (dcRep F₂ : G) (dcRep E₁ : G), hv]; simp; group))
  · induction X using Quotient.inductionOn' with | _ x =>
    set E : dcSub K A H := dcMk K A H x; obtain ⟨k, hk, a, ha, hvE⟩ := dc_coe_rel (dcRep_eq E)
    set F : dcSub J (K ⊓ cSub (dcRep E : G) A) K := dcMk J _ K ⟨k, hk⟩
    obtain ⟨j, hj, b, ⟨hbK, a₁, ha₁, hba⟩, hvF⟩ := dc_coe_rel (dcRep_eq F)
    have hbe : (dcRep E : G)⁻¹ * b * (dcRep E : G) = a₁ := by
      have : (dcRep E : G) * a₁ * (dcRep E : G)⁻¹ = b := by simpa [MulAut.conj_apply] using hba
      rw [← this]; group
    have haa : a₁ * a ∈ H := H.mul_mem (hbe ▸ H.mul_mem (H.mul_mem (H.inv_mem (dcRep E).2)
      (hKH hbK)) (dcRep E).2) a.2
    refine ⟨⟨E, F⟩, dc_mk_eq ⟨j, hKH (hJK hj)⟩ ⟨_, haa⟩ hj (A.mul_mem ha₁ ha) ?_⟩
    simp only [Subgroup.coe_mul, incl]; rw [hvE, show (k : G) = _ from hvF, ← hbe]; group
section DCSum
variable [Finite G]
private noncomputable def dcSum {α : Type*} [AddCommMonoid α] (K H L : Subgroup G)
    (f : dcSub K H L → α) : α :=
  let _ := Fintype.ofFinite (dcSub K H L); ∑ D : dcSub K H L, f D

private lemma dcSum_eq_sum {α : Type*} [AddCommMonoid α] (K H L : Subgroup G)
    [inst : Fintype (dcSub K H L)] (f : dcSub K H L → α) : (∑ D : dcSub K H L, f D) =
      dcSum K H L f := congrArg (fun h ↦ @Finset.sum _ _ _ (@Finset.univ _ h) f)
  (Subsingleton.elim inst _)

private lemma dcSum_congr {α : Type*} [AddCommMonoid α] {K H L : Subgroup G} {f g : dcSub K H L → α}
    (h : ∀ D, f D = g D) : dcSum K H L f = dcSum K H L g := by
  simp only [dcSum]; exact Finset.sum_congr rfl fun D _ ↦ h D

private lemma map_dcSum {α β F : Type*} [AddCommMonoid α] [AddCommMonoid β] [FunLike F α β]
    [AddMonoidHomClass F α β] (φ : F) (K H L : Subgroup G) (f : dcSub K H L → α) :
    φ (dcSum K H L f) = dcSum K H L (fun D ↦ φ (f D)) := by simp only [dcSum, map_sum]

private lemma dcSum_equiv {α : Type*} [AddCommMonoid α] {K H L K' H' L' : Subgroup G}
    (e : dcSub K H L ≃ dcSub K' H' L') (f : dcSub K H L → α) (g : dcSub K' H' L' → α)
    (h : ∀ D, f D = g (e D)) : dcSum K H L f = dcSum K' H' L' g := by
  unfold dcSum; let _ := Fintype.ofFinite (dcSub K H L); let _ := Fintype.ofFinite (dcSub K' H' L')
  exact Fintype.sum_equiv e _ _ h

private lemma dcSum_sigma_equiv {α : Type*} [AddCommMonoid α] {K H L A B C : Subgroup G}
    {K' H' : dcSub K H L → Subgroup G} {L' : Subgroup G}
    (e : (Σ D : dcSub K H L, dcSub (K' D) (H' D) L') ≃ dcSub A B C)
    (f : ∀ D, dcSub (K' D) (H' D) L' → α) (g : dcSub A B C → α) (h : ∀ p, f p.1 p.2 = g (e p)) :
    dcSum K H L (fun D ↦ dcSum (K' D) (H' D) L' (f D)) = dcSum A B C g := by
  unfold dcSum; let _ := Fintype.ofFinite (dcSub K H L)
  let _ := fun D ↦ Fintype.ofFinite (dcSub (K' D) (H' D) L')
  let _ := Fintype.ofFinite (dcSub A B C)
  exact (Fintype.sum_sigma' (f := f)).symm.trans (Fintype.sum_equiv e _ _ h)
end DCSum
end DoubleCosetAux

/-- Mackey pairing `M × N → P` of Dress–Green Mackey functors over `R` and `G`. -/
@[ext] structure MackeyPairing {R : Type v} [CommSemiring R] {G : Type u} [Group G] [Finite G]
    (M : MackeyFunctor.{v, u, w₁} R G) (N : MackeyFunctor.{v, u, w₂} R G)
    (P : MackeyFunctor.{v, u, w₃} R G) where
  /-- Component bilinear pairing `M(H) →ₗ[R] N(H) →ₗ[R] P(H)` at subgroup `H ≤ G`. -/
  app : ∀ H : Subgroup G, M.obj H →ₗ[R] N.obj H →ₗ[R] P.obj H
  /-- Compatibility of the pairing with restriction maps. -/
  naturality_res {K H : Subgroup G} (h : K ≤ H) (m : M.obj H) (n : N.obj H) :
    P.res h (app H m n) = app K (M.res h m) (N.res h n)
  /-- Compatibility of the pairing with conjugation maps. -/
  naturality_conj {H K : Subgroup G} (g : G) (h : H.map (MulAut.conj g).toMonoidHom = K)
      (m : M.obj H) (n : N.obj H) : P.conj g h (app H m n) = app K (M.conj g h m) (N.conj g h n)
  /-- Left Frobenius projection formula `tr(φ(m, res(n))) = φ(tr(m), n)`. -/
  tr_left {K H : Subgroup G} (h : K ≤ H) (m : M.obj K) (n : N.obj H) :
    P.tr h (app K m (N.res h n)) = app H (M.tr h m) n
  /-- Right Frobenius projection formula `tr(φ(res(m), n)) = φ(m, tr(n))`. -/
  tr_right {K H : Subgroup G} (h : K ≤ H) (m : M.obj H) (n : N.obj K) :
    P.tr h (app K (M.res h m) n) = app H m (N.tr h n)

section BoxProduct
variable {R : Type v} [CommRing R] {G : Type u} [Group G] [Finite G]
private abbrev BoxPre (M : MackeyFunctor.{v, u, w₁} R G) (N : MackeyFunctor.{v, u, w₂} R G)
    (H : Subgroup G) :=
  DirectSum {K : Subgroup G // K ≤ H} fun K ↦ M.obj K.1 ⊗[R] N.obj K.1

private scoped instance instAddCommGroupBoxPre (M : MackeyFunctor.{v, u, w₁} R G)
    (N : MackeyFunctor.{v, u, w₂} R G) (H : Subgroup G) : AddCommGroup (BoxPre M N H) :=
  Module.addCommMonoidToAddCommGroup R

section BoxLift
private noncomputable def boxTmulPre {M : MackeyFunctor.{v, u, w₁} R G}
    {N : MackeyFunctor.{v, u, w₂} R G} (H : Subgroup G) {K : Subgroup G} (hKH : K ≤ H) :
    M.obj K →ₗ[R] N.obj K →ₗ[R] BoxPre M N H :=
  let _ := Classical.decEq {K : Subgroup G // K ≤ H}
  LinearMap.mk₂ R (fun m n ↦ DirectSum.lof R _ _ ⟨K, hKH⟩ (m ⊗ₜ[R] n))
    (fun _ _ _ ↦ by rw [TensorProduct.add_tmul, map_add])
    (fun _ _ _ ↦ by rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul])
    (fun _ _ _ ↦ by rw [TensorProduct.tmul_add, map_add])
    (fun _ _ _ ↦ by rw [TensorProduct.tmul_smul, map_smul])

private inductive BoxGen (M : MackeyFunctor.{v, u, w₁} R G) (N : MackeyFunctor.{v, u, w₂} R G)
    (H : Subgroup G) : BoxPre M N H → Prop
  | conj {K K' : Subgroup G} (hKH : K ≤ H) (hK'H : K' ≤ H) {g : G} (hg : g ∈ H)
      (hK : K.map (MulAut.conj g).toMonoidHom = K') (m : M.obj K) (n : N.obj K) :
      BoxGen M N H (boxTmulPre H hK'H (M.conj g hK m) (N.conj g hK n) - boxTmulPre H hKH m n)
  | trL {J K : Subgroup G} (hJK : J ≤ K) (hKH : K ≤ H) (m : M.obj J) (n : N.obj K) :
      BoxGen M N H (boxTmulPre H hKH (M.tr hJK m) n - boxTmulPre H (hJK.trans hKH) m (N.res hJK n))
  | trR {J K : Subgroup G} (hJK : J ≤ K) (hKH : K ≤ H) (m : M.obj K) (n : N.obj J) :
      BoxGen M N H (boxTmulPre H hKH m (N.tr hJK n) - boxTmulPre H (hJK.trans hKH) (M.res hJK m) n)

private noncomputable def boxRel (M : MackeyFunctor.{v, u, w₁} R G)
    (N : MackeyFunctor.{v, u, w₂} R G) (H : Subgroup G) : Submodule R (BoxPre M N H) :=
  Submodule.span R {x | BoxGen M N H x}

private noncomputable abbrev BoxObj (M : MackeyFunctor.{v, u, w₁} R G)
    (N : MackeyFunctor.{v, u, w₂} R G) (H : Subgroup G) : Type (max u w₁ w₂) :=
  BoxPre M N H ⧸ boxRel M N H
variable {M : MackeyFunctor.{v, u, w₁} R G} {N : MackeyFunctor.{v, u, w₂} R G}
private noncomputable def bt (H : Subgroup G) {K : Subgroup G} (hKH : K ≤ H) :
    M.obj K →ₗ[R] N.obj K →ₗ[R] BoxObj M N H := (boxTmulPre H hKH).compr₂ (boxRel M N H).mkQ

private lemma bt_conj {H K K' : Subgroup G} (h₁ : K ≤ H) (h₂ : K' ≤ H) {g : G} (hg : g ∈ H)
    (hK : K.map (MulAut.conj g).toMonoidHom = K') (m : M.obj K) (n : N.obj K) :
    bt H h₂ (M.conj g hK m) (N.conj g hK n) = bt H h₁ m n :=
  (Submodule.Quotient.eq (boxRel M N H)).mpr (Submodule.subset_span (BoxGen.conj h₁ h₂ hg hK m n))

private lemma bt_trL {J K H : Subgroup G} (h₁ : J ≤ K) (h₂ : K ≤ H) (m : M.obj J) (n : N.obj K) :
    bt H h₂ (M.tr h₁ m) n = bt H (h₁.trans h₂) m (N.res h₁ n) :=
  (Submodule.Quotient.eq (boxRel M N H)).mpr (Submodule.subset_span (BoxGen.trL h₁ h₂ m n))

private lemma bt_trR {J K H : Subgroup G} (h₁ : J ≤ K) (h₂ : K ≤ H) (m : M.obj K) (n : N.obj J) :
    bt H h₂ m (N.tr h₁ n) = bt H (h₁.trans h₂) (M.res h₁ m) n :=
  (Submodule.Quotient.eq (boxRel M N H)).mpr (Submodule.subset_span (BoxGen.trR h₁ h₂ m n))

private structure BoxLiftData (M : MackeyFunctor.{v, u, w₁} R G)
    (N : MackeyFunctor.{v, u, w₂} R G) (H : Subgroup G) (Q : Type*) [AddCommMonoid Q]
    [Module R Q] where
  f : ∀ {K : Subgroup G}, K ≤ H → M.obj K →ₗ[R] N.obj K →ₗ[R] Q
  hc : ∀ {K K' : Subgroup G} (h₁ : K ≤ H) (h₂ : K' ≤ H) {g : G}, g ∈ H →
    ∀ (hK : cSub g K = K') (m : M.obj K) (n : N.obj K),
      f h₂ (M.conj g hK m) (N.conj g hK n) = f h₁ m n
  hL : ∀ {J K : Subgroup G} (h₁ : J ≤ K) (h₂ : K ≤ H) (m : M.obj J) (n : N.obj K),
    f h₂ (M.tr h₁ m) n = f (h₁.trans h₂) m (N.res h₁ n)
  hR : ∀ {J K : Subgroup G} (h₁ : J ≤ K) (h₂ : K ≤ H) (m : M.obj K) (n : N.obj J),
    f h₂ m (N.tr h₁ n) = f (h₁.trans h₂) (M.res h₁ m) n

private lemma bl_ker {H : Subgroup G} {Q : Type*} [AddCommMonoid Q] [Module R Q]
    (d : BoxLiftData M N H Q) :
    let _ := Module.addCommMonoidToAddCommGroup R (M := Q)
    let _ := Classical.decEq {K : Subgroup G // K ≤ H}
    boxRel M N H ≤ (DirectSum.toModule R _ Q fun K ↦ TensorProduct.lift (d.f K.2)).ker := by
  let _ := Module.addCommMonoidToAddCommGroup R (M := Q)
  let _ := Classical.decEq {K : Subgroup G // K ≤ H}
  refine Submodule.span_le.mpr fun _ hx ↦ ?_
  rcases hx with ⟨h₁, h₂, hg, hK, m, n⟩ | ⟨h₁, h₂, m, n⟩ | ⟨h₁, h₂, m, n⟩ <;>
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]; dsimp only [boxTmulPre, mk₂_apply]
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, sub_eq_zero]
    first | exact d.hc h₁ h₂ hg hK m n | exact d.hL h₁ h₂ m n | exact d.hR h₁ h₂ m n

private noncomputable def bl {H : Subgroup G} {Q : Type*} [AddCommMonoid Q] [Module R Q]
    (d : BoxLiftData M N H Q) : BoxObj M N H →ₗ[R] Q :=
  let _ := Module.addCommMonoidToAddCommGroup R (M := Q)
  let _ := Classical.decEq {K : Subgroup G // K ≤ H}
  (boxRel M N H).liftQ (DirectSum.toModule R _ Q fun K ↦ TensorProduct.lift (d.f K.2)) (bl_ker d)

private lemma bl_raw {H : Subgroup G} {Q : Type*} [AddCommMonoid Q] [Module R Q]
    (d : BoxLiftData M N H Q) {K : Subgroup G} (hKH : K ≤ H) (m : M.obj K) (n : N.obj K) :
    bl d (bt H hKH m n) = d.f hKH m n := by
  let _ := Module.addCommMonoidToAddCommGroup R (M := Q)
  let _ := Classical.decEq {K : Subgroup G // K ≤ H}
  unfold bl; change (boxRel M N H).liftQ _ _ ((boxRel M N H).mkQ _) = _
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]; dsimp only [boxTmulPre, mk₂_apply]
  rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]

private lemma bext {H : Subgroup G} {Q : Type*} [AddCommMonoid Q] [Module R Q]
    {f g : BoxObj M N H →ₗ[R] Q} (h : ∀ {K : Subgroup G} (hKH : K ≤ H) (m : M.obj K) (n : N.obj K),
      f (bt H hKH m n) = g (bt H hKH m n)) : f = g := by
  let _ := Classical.decEq {K : Subgroup G // K ≤ H}
  ext x; induction x using Submodule.Quotient.induction_on with | H z =>
  induction z using DirectSum.induction_on with
  | zero => simp
  | of K t => induction t using TensorProduct.inductionOn with
    | tmul m n => exact h K.2 m n
    | add _ _ h₁ h₂ => simp only [map_add, Submodule.Quotient.mk_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | add _ _ h₁ h₂ => simp only [Submodule.Quotient.mk_add, map_add, h₁, h₂]

private lemma bt_eq {H K K' : Subgroup G} (hEq : K = K') (h₁ : K ≤ H) (h₂ : K' ≤ H)
    {m : M.obj K} {n : N.obj K} {m' : M.obj K'} {n' : N.obj K'}
    (hm : M.conj 1 ((cSub_one K).trans hEq) m = m')
    (hn : N.conj 1 ((cSub_one K).trans hEq) n = n') :
    bt (M := M) (N := N) H h₁ m n = bt (M := M) (N := N) H h₂ m' n' := by
  subst hm hn; exact (bt_conj h₁ h₂ H.one_mem _ m n).symm
end BoxLift

section BoxOps
private lemma lm₂ {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    [Module R A] [Module R B] [Module R C] {f g : A →ₗ[R] B →ₗ[R] C} (h : f = g) (a : A) (b : B) :
    f a b = g a b := DFunLike.congr_fun (DFunLike.congr_fun h a) b

private lemma conj_eq (P : MackeyFunctor.{v, u, w} R G) {H K J : Subgroup G}
    {g₁ g₂ g₃ : G} (hg : g₂ * g₁ = g₃) (h₁ : cSub g₁ H = K) (h₂ : cSub g₂ K = J)
    (h₃ : cSub g₃ H = J) (p : P.obj H) : P.conj g₂ h₂ (P.conj g₁ h₁ p) = P.conj g₃ h₃ p := by
  rw [← comp_apply (P.conj g₂ h₂), P.conj_mul g₁ g₂ h₁ h₂ (hg ▸ cSub_mul_eq h₁ h₂)]; subst hg; rfl

private def mkMack (P : MackeyFunctor.{v, u, w} R G) (A K : Subgroup G) (s : G) :
    P.obj A →ₗ[R] P.obj (K ⊓ cSub s A) := (P.conj s (mc A K s)).comp (P.res inf_le_left)

private lemma c1_cr_cr (P : MackeyFunctor.{v, u, w} R G)
    {A D D' E B B' C C' : Subgroup G} {s t g₃ a : G} (ha : a ∈ A) (hg : t * s = g₃ * a)
    (hDA : D ≤ A) (hD'D : D' ≤ D) (hEA : E ≤ A) (h₁ : cSub s D = B) (hD' : cSub s D' = B')
    (hB'B : B' ≤ B) (h₂ : cSub t B' = C') (hC : cSub 1 C' = C) (h₃ : cSub g₃ E = C) (p : P.obj A) :
    P.conj 1 hC (P.conj t h₂ (P.res hB'B (P.conj s h₁ (P.res hDA p)))) =
      P.conj g₃ h₃ (P.res hEA p) := by
  have h₃' := h₃.trans ((cSub_one C').symm.trans hC).symm
  rw [← comp_apply (P.res hB'B), ← P.conj_res s hD'D hD' h₁ hB'B, comp_apply,
    ← comp_apply (P.res hD'D), P.res_comp,
    conj_conj_res_eq P ha hg (hD'D.trans hDA) hEA hD' h₂ h₃' p]
  exact conj_conj_res_eq P A.one_mem (by group) hEA hEA h₃' hC h₃ p

omit [Finite G] in
private lemma trL_aux {K J A : Subgroup G} {s t : G} (ht : t ∈ A) (hJA : J ≤ A) :
    cSub s (A ⊓ cSub s⁻¹ K ⊓ cSub t J) = K ⊓ cSub (s * t) J ∧
      cSub t (J ⊓ cSub t⁻¹ (A ⊓ cSub s⁻¹ K)) = A ⊓ cSub s⁻¹ K ⊓ cSub t J := by
  refine ⟨?_, mc J _ t⟩; rw [cSub_inf, cSub_inf, cSub_comp, mul_inv_cancel, cSub_one, cSub_comp]
  ext; exact ⟨fun ⟨⟨_, hk⟩, hj⟩ ↦ ⟨hk, hj⟩, fun ⟨hk, j, hjJ, hjx⟩ ↦
    ⟨⟨⟨t * j * t⁻¹, A.mul_mem (A.mul_mem ht (hJA hjJ)) (A.inv_mem ht),
      by simpa [MulAut.conj_apply, mul_assoc] using hjx⟩, hk⟩, j, hjJ, hjx⟩⟩

omit [Finite G] in
private lemma rc_aux {J K A : Subgroup G} {s t : G} (ht : t ∈ K) (hJK : J ≤ K) :
    cSub s (A ⊓ cSub (t * s)⁻¹ J) = K ⊓ cSub s A ⊓ cSub t⁻¹ J ∧
      J ⊓ cSub t (K ⊓ cSub s A) = J ⊓ cSub (t * s) A := by
  refine ⟨?_, ?_⟩
  · rw [cSub_inf, cSub_comp, show s * (t * s)⁻¹ = t⁻¹ by group]; ext
    refine ⟨fun ⟨ha, j, hjJ, hjx⟩ ↦ ⟨⟨?_, ha⟩, j, hjJ, hjx⟩, fun ⟨⟨_, ha⟩, hj⟩ ↦ ⟨ha, hj⟩⟩
    rw [← hjx]; simpa [MulAut.conj_apply] using K.mul_mem (K.mul_mem (K.inv_mem ht) (hJK hjJ)) ht
  · rw [cSub_inf, cSub_self ht, cSub_comp]; ext; exact ⟨fun ⟨hj, _, ha⟩ ↦ ⟨hj, ha⟩,
      fun ⟨hj, ha⟩ ↦ ⟨hj, hJK hj, ha⟩⟩

private lemma mackey_cr (P : MackeyFunctor.{v, u, w} R G) {K J A : Subgroup G} {s t : G}
    (hI : cSub s (A ⊓ cSub s⁻¹ K ⊓ cSub t J) = K ⊓ cSub (s * t) J)
    (hDE : cSub t (J ⊓ cSub t⁻¹ (A ⊓ cSub s⁻¹ K)) = A ⊓ cSub s⁻¹ K ⊓ cSub t J) (p : P.obj J) :
    P.conj 1 ((cSub_one _).trans hI) (P.conj s rfl (P.conj t hDE (P.res inf_le_left p))) =
      mkMack P J K (s * t) p := by
  rw [conj_eq P rfl hDE rfl (cSub_mul_eq hDE rfl)]
  exact conj_conj_res_eq P J.one_mem (by group) inf_le_left inf_le_left (cSub_mul_eq hDE rfl) _ _ p

private lemma mkMack_one (P : MackeyFunctor.{v, u, w} R G) {K A : Subgroup G} (p : P.obj A) :
    P.conj 1 ((cSub_one _).trans (congrArg (K ⊓ ·) (cSub_one A))) (mkMack P A K 1 p) =
      P.res inf_le_right p := by
  rw [mkMack, comp_apply, conj_conj_res_eq P A.one_mem (by group) _ inf_le_right _ _ (cSub_one _) p,
    P.conj_one_apply]

private lemma mkMack_dc (P : MackeyFunctor.{v, u, w} R G) {K A : Subgroup G} {s₁ k a : G}
    (hk : k ∈ K) (ha : a ∈ A) (p : P.obj A) :
    P.conj k (cSub_mackey_cod hk ha (s₁ := s₁)) (mkMack P A K s₁ p) = mkMack P A K (k * s₁ * a) p :=
  conj_conj_res_eq P (A.inv_mem ha) (by group) inf_le_left inf_le_left (mc A K s₁) _ _ p

private lemma mkMack_cs (P : MackeyFunctor.{v, u, w} R G) {K A A' : Subgroup G} {g s : G}
    (hA : cSub g A = A') (hcod : K ⊓ cSub (s * g⁻¹) A' = K ⊓ cSub s A)
    (hdom : cSub g (A ⊓ cSub s⁻¹ K) = A' ⊓ cSub (s * g⁻¹)⁻¹ K) (p : P.obj A) :
    P.conj 1 ((cSub_one _).trans hcod) (mkMack P A' K (s * g⁻¹) (P.conj g hA p)) =
      mkMack P A K s p := by
  simp only [mkMack, comp_apply]
  rw [show P.res (inf_le_left : A' ⊓ cSub (s * g⁻¹)⁻¹ K ≤ A') (P.conj g hA p) =
    P.res inf_le_left (P.conj g hA (P.res le_rfl p)) by rw [P.res_refl_apply]]
  exact c1_cr_cr P A.one_mem (by group) le_rfl inf_le_left inf_le_left hA hdom inf_le_left
    (mc A' K _) ((cSub_one _).trans hcod) _ p

private lemma mkMack_bcr (P : MackeyFunctor.{v, u, w} R G) {K K' A : Subgroup G} {g s : G}
    (hcod : cSub g (K ⊓ cSub s A) = K' ⊓ cSub (g * s * g⁻¹) (cSub g A))
    (hdom : cSub g (A ⊓ cSub s⁻¹ K) = cSub g A ⊓ cSub (g * s * g⁻¹)⁻¹ K') (p : P.obj A) :
    P.conj 1 ((cSub_one _).trans hcod) (P.conj g rfl (mkMack P A K s p)) =
      mkMack P (cSub g A) K' (g * s * g⁻¹) (P.conj g rfl p) := by
  simp only [mkMack, comp_apply]
  have h1 : P.res (inf_le_left : cSub g A ⊓ cSub (g * s * g⁻¹)⁻¹ K' ≤ _) (P.conj g rfl p) =
      P.res inf_le_left (P.conj g rfl (P.res le_rfl p)) := by rw [P.res_refl_apply]
  have hgs' := cSub_mul_eq (mc A K s) (rfl : cSub g (K ⊓ cSub s A) = _)
  have hgs := cSub_mul_eq (mc A K s) hcod
  have hgs'' : cSub ((g * s * g⁻¹) * g) (A ⊓ cSub s⁻¹ K) =
      K' ⊓ cSub (g * s * g⁻¹) (cSub g A) := by
    rw [show (g * s * g⁻¹) * g = g * s by group]; exact hgs
  rw [h1, conj_conj_res_eq P A.one_mem (by group) inf_le_left inf_le_left (mc A K s) rfl hgs' p,
    conj_eq P (one_mul _) hgs' ((cSub_one _).trans hcod) hgs (P.res inf_le_left p),
    ← comp_apply (P.res inf_le_left), ← P.conj_res g inf_le_left hdom rfl inf_le_left, comp_apply,
    ← comp_apply (P.res inf_le_left), P.res_comp,
    conj_congr P (by group : g * s = (g * s * g⁻¹) * g) hgs hgs'']
  exact (conj_conj_res_eq P A.one_mem (by group) inf_le_left inf_le_left hdom _ hgs'' p).symm

private lemma mkMack_rc (P : MackeyFunctor.{v, u, w} R G) {J K A : Subgroup G} {s : G} {t : K}
    (hJK : J ≤ K) (p : P.obj A) :
    P.conj 1 ((cSub_one _).trans (rc_aux (A := A) t.2 hJK (s := s)).2)
      (mkMack P (K ⊓ cSub s A) J (t : G) (mkMack P A K s p)) = mkMack P A J ((t : G) * s) p := by
  obtain ⟨hD_map, hC_eq⟩ := rc_aux (A := A) t.2 hJK (s := s)
  have hD_le : A ⊓ cSub ((t : G) * s)⁻¹ J ≤ A ⊓ cSub s⁻¹ K := fun x ⟨hxA, j, hjJ, hjx⟩ ↦ by
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hjx
    exact ⟨hxA, (t : G)⁻¹ * j * t, K.mul_mem (K.mul_mem (K.inv_mem t.2) (hJK hjJ)) t.2,
      by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; rw [← hjx]; group⟩
  exact c1_cr_cr P A.one_mem (by group) inf_le_left hD_le inf_le_left _ hD_map inf_le_left _
    ((cSub_one _).trans hC_eq) _ p
variable (M : MackeyFunctor.{v, u, w₁} R G) (N : MackeyFunctor.{v, u, w₂} R G)
private noncomputable def bSwap (H : Subgroup G) : BoxObj M N H →ₗ[R] BoxObj N M H :=
  bl ⟨fun {_} hKH ↦ (bt H hKH).flip, fun {_ _} h₁ h₂ {_} hg hK m n ↦ bt_conj (M := N) (N := M)
    h₁ h₂ hg hK n m, fun h₁ h₂ m n ↦ bt_trR (M := N) (N := M) h₁ h₂ n m,
    fun h₁ h₂ m n ↦ bt_trL (M := N) (N := M) h₁ h₂ n m⟩

@[simp] private lemma bSwap_raw {H K : Subgroup G} (hKH : K ≤ H) (m : M.obj K) (n : N.obj K) :
    bSwap M N H (bt H hKH m n) = bt H hKH n m := bl_raw _ hKH m n

private lemma bSwap_inj (H : Subgroup G) : Function.Injective (bSwap M N H) :=
  Function.LeftInverse.injective (DFunLike.congr_fun
    (bext (f := (bSwap N M H).comp (bSwap M N H)) (g := LinearMap.id) fun _ _ _ ↦ by simp))

private noncomputable def bTr {K H : Subgroup G} (hKH : K ≤ H) : BoxObj M N K →ₗ[R] BoxObj M N H :=
  bl ⟨fun {_} hJK ↦ bt H (hJK.trans hKH), fun {_ _} h₁ h₂ {_} hg hJ m n ↦ bt_conj (h₁.trans hKH)
    (h₂.trans hKH) (hKH hg) hJ m n, fun h₁ _ m n ↦ bt_trL h₁ _ m n, fun h₁ _ m n ↦ bt_trR h₁ _ m n⟩

@[simp] private lemma bTr_raw {J K H : Subgroup G} (hJK : J ≤ K) (hKH : K ≤ H) (m : M.obj J)
    (n : N.obj J) : bTr M N hKH (bt K hJK m n) = bt H (hJK.trans hKH) m n := bl_raw _ hJK m n

omit [Finite G] in
private lemma bcLe {H H' A : Subgroup G} {g : G} (hAH : A ≤ H) (hHH' : cSub g H = H') :
    cSub g A ≤ H' := hHH' ▸ Subgroup.map_mono hAH

private noncomputable def bConj {H H' : Subgroup G} (g : G) (hHH' : cSub g H = H') :
    BoxObj M N H →ₗ[R] BoxObj M N H' :=
  bl ⟨fun {A} hAH ↦ (bt H' (bcLe hAH hHH')).compl₁₂ (M.conj g rfl) (N.conj g rfl),
    fun {A A'} hAH hA'H {s} hs hA m n ↦ by
      have hgs : cSub (g * s * g⁻¹) (cSub g A) = cSub g A' := by
        rw [cSub_comp, congrArg (cSub · _) (by group : (g * s * g⁻¹) * g = g * s), ← cSub_comp, hA]
      have h1 : cSub (g * s) A = cSub g A' := by rw [← hA, cSub_comp]
      simp only [compl₁₂_apply]
      rw [(conj_eq M rfl hA rfl h1 m).trans (conj_eq M (by group) rfl hgs h1 m).symm,
        (conj_eq N rfl hA rfl h1 n).trans (conj_eq N (by group) rfl hgs h1 n).symm]
      exact bt_conj (bcLe hAH hHH') (bcLe hA'H hHH')
        (hHH' ▸ Subgroup.mem_map.mpr ⟨s, hs, rfl⟩) hgs _ _,
    fun {J _} hJA hAH m n ↦ by
      simp only [compl₁₂_apply]; rw [← comp_apply (M.conj g rfl),
        M.conj_tr g hJA rfl rfl (Subgroup.map_mono hJA), ← comp_apply (N.conj g rfl),
        N.conj_res g hJA rfl rfl (Subgroup.map_mono hJA)]
      exact bt_trL (Subgroup.map_mono hJA) (bcLe hAH hHH') _ _,
    fun {J _} hJA hAH m n ↦ by
      simp only [compl₁₂_apply]; rw [← comp_apply (M.conj g rfl),
        M.conj_res g hJA rfl rfl (Subgroup.map_mono hJA), ← comp_apply (N.conj g rfl),
        N.conj_tr g hJA rfl rfl (Subgroup.map_mono hJA)]
      exact bt_trR (Subgroup.map_mono hJA) (bcLe hAH hHH') _ _⟩

@[simp] private lemma bConj_raw {H H' A : Subgroup G} (hAH : A ≤ H) (g : G) (hHH' : cSub g H = H')
    (m : M.obj A) (n : N.obj A) :
    bConj M N g hHH' (bt H hAH m n) = bt H' (bcLe hAH hHH') (M.conj g rfl m) (N.conj g rfl n) :=
  bl_raw _ hAH m n

private noncomputable def brt (K A : Subgroup G) (s : G) :
    M.obj A →ₗ[R] N.obj A →ₗ[R] BoxObj M N K :=
  (bt K (inf_le_left : K ⊓ cSub s A ≤ K)).compl₁₂ (mkMack M A K s) (mkMack N A K s)

private lemma brt_one (K A : Subgroup G) (m : M.obj A) (n : N.obj A) :
    brt M N K A 1 m n = bt K inf_le_left (M.res inf_le_right m) (N.res inf_le_right n) := by
  simp only [brt, compl₁₂_apply]
  exact bt_eq (by rw [cSub_one]) inf_le_left inf_le_left (mkMack_one M m) (mkMack_one N n)

private lemma brt_dc {K A : Subgroup G} {s₁ s₂ k a : G} (hk : k ∈ K) (ha : a ∈ A)
    (hs : s₂ = k * s₁ * a) : brt M N K A s₂ = brt M N K A s₁ := by
  subst hs; refine LinearMap.ext₂ fun m n ↦ ?_; simp only [brt, compl₁₂_apply]
  rw [← bt_conj inf_le_left inf_le_left hk (cSub_mackey_cod hk ha (s₁ := s₁)) _ _,
    mkMack_dc M hk ha m, mkMack_dc N hk ha n]

private noncomputable def brs {K H A : Subgroup G} (_ : K ≤ H) (_ : A ≤ H) :
    M.obj A →ₗ[R] N.obj A →ₗ[R] BoxObj M N K :=
  LinearMap.mk₂ R (fun m n ↦ dcSum K A H fun D ↦ brt M N K A (dcRep D : G) m n)
    (fun _ _ _ ↦ by simp only [dcSum, map_add, LinearMap.add_apply, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [dcSum, map_smul, LinearMap.smul_apply, Finset.smul_sum])
    (fun _ _ _ ↦ by simp only [dcSum, map_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [dcSum, map_smul, Finset.smul_sum])

private lemma brs_one {K H A : Subgroup G} (hKH : K ≤ H) (hAH : A ≤ H)
    (huniq : ∀ D : dcSub K A H, D = dcMk K A H 1) (m : M.obj A) (n : N.obj A) :
    brs M N hKH hAH m n = bt K inf_le_left (M.res inf_le_right m) (N.res inf_le_right n) := by
  change dcSum K A H (fun D ↦ brt M N K A (dcRep D : G) m n) = _
  rw [show dcSum K A H (fun D ↦ brt M N K A (dcRep D : G) m n) =
      brt M N K A (dcRep (dcMk K A H 1) : G) m n by
    simp only [dcSum]
    exact Finset.sum_eq_single (dcMk K A H 1) (fun _ _ h ↦ absurd (huniq _) h) (by simp)]
  obtain ⟨k, hk, a, ha, hrel⟩ := dc_coe_rel (dcRep_eq (dcMk K A H 1))
  have h1 : (dcRep (dcMk K A H 1) : G) = (k : G)⁻¹ * 1 * (a : G)⁻¹ := by
    simp only [Subgroup.coe_one] at hrel; rw [hrel]; group
  rw [lm₂ (brt_dc M N (K.inv_mem hk) (A.inv_mem ha) h1) m n, brt_one]

private lemma bSwap_brs {K H A : Subgroup G} (hKH : K ≤ H) (hAH : A ≤ H)
    (m : M.obj A) (n : N.obj A) : bSwap M N K (brs M N hKH hAH m n) = brs N M hKH hAH n m := by
  change bSwap M N K (dcSum K A H _) = _; rw [map_dcSum]
  exact dcSum_congr fun D ↦ bSwap_raw M N inf_le_left _ _

private lemma brs_trL_step {K J A : Subgroup G} (hJA : J ≤ A) {s t : G} (ht : t ∈ A)
    (m : M.obj J) (n : N.obj A) :
    bt K inf_le_left (M.conj s (mc A K s) (M.mackeySummand J _ t m))
      (N.conj s (mc A K s) (N.res inf_le_left n)) = brt M N K J (s * t) m (N.res hJA n) := by
  obtain ⟨hI_eq, hDE⟩ := trL_aux (K := K) (t := t) ht hJA (s := s)
  have hm1 := M.conj_tr s (inf_le_left : A ⊓ cSub s⁻¹ K ⊓ cSub t J ≤ _) rfl (mc A K s)
    ((Subgroup.map_mono inf_le_left).trans_eq (mc A K s))
  have hres_n := (N.conj_res s (inf_le_left : A ⊓ cSub s⁻¹ K ⊓ cSub t J ≤ _) rfl (mc A K s)
    ((Subgroup.map_mono inf_le_left).trans_eq (mc A K s))).symm
  rw [mackeySummand_apply, ← comp_apply (M.conj s _), hm1, comp_apply, bt_trL _ inf_le_left]
  simp only [brt, compl₁₂_apply]
  refine bt_eq hI_eq _ inf_le_left (mackey_cr M hI_eq hDE m) ?_
  rw [← comp_apply (N.res _) (N.conj s _), hres_n, comp_apply, ← comp_apply (N.conj 1 _),
    N.conj_mul s 1 _ _ (cSub_mul_eq hI_eq (cSub_one _)), mkMack, comp_apply,
    ← comp_apply (N.res _), N.res_comp, ← comp_apply (N.res _), N.res_comp]
  exact conj_res_eq_of_mul_right N (A.inv_mem ht) (by group) _ _ _ _ n

private lemma brs_trL {K H J A : Subgroup G} (hKH : K ≤ H) (hJA : J ≤ A) (hAH : A ≤ H)
    (m : M.obj J) (n : N.obj A) :
    brs M N hKH hAH (M.tr hJA m) n = brs M N hKH (hJA.trans hAH) m (N.res hJA n) := by
  change dcSum K A H _ = dcSum K J H _
  refine (dcSum_congr fun D ↦ ?_).trans (dcSum_sigma_equiv (dcFibR hAH hJA)
    (fun D E ↦ brt M N K J ((dcRep D : G) * (dcRep E : G)) m (N.res hJA n)) _ fun ⟨D, E⟩ ↦ ?_)
  · set s := (dcRep D : G)
    let φ : M.obj (A ⊓ cSub s⁻¹ K) →ₗ[R] BoxObj M N K :=
      ((bt K inf_le_left).flip (N.conj s (mc A K s) (N.res inf_le_left n))).comp
        (M.conj s (mc A K s))
    change φ (M.res inf_le_left (M.tr hJA m)) = _
    let _ := Fintype.ofFinite (dcSub (A ⊓ cSub s⁻¹ K) J A)
    rw [← comp_apply (M.res inf_le_left),
      M.res_comp_tr_eq_finsum_transversal hJA inf_le_left dcRep dcRep_eq,
      finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum, dcSum_eq_sum]
    exact dcSum_congr fun E ↦ brs_trL_step M N hJA (dcRep E).2 m n
  · obtain ⟨k, hk, j, hj, hrel⟩ := dcRep_eq_rel (dcFibR hAH hJA ⟨D, E⟩) rfl
    exact lm₂ (brt_dc M N hk hj hrel) m (N.res hJA n)

private lemma brs_trR {K H J A : Subgroup G} (hKH : K ≤ H) (hJA : J ≤ A) (hAH : A ≤ H)
    (m : M.obj A) (n : N.obj J) :
    brs M N hKH hAH m (N.tr hJA n) = brs M N hKH (hJA.trans hAH) (M.res hJA m) n := by
  apply bSwap_inj M N K; rw [bSwap_brs, bSwap_brs, brs_trL N M hKH hJA hAH n m]

private lemma brs_conj {K H A A' : Subgroup G} (hKH : K ≤ H) (hAH : A ≤ H) (hA'H : A' ≤ H) {g : G}
    (hg : g ∈ H) (hA : cSub g A = A') (m : M.obj A) (n : N.obj A) :
    brs M N hKH hA'H (M.conj g hA m) (N.conj g hA n) = brs M N hKH hAH m n := by
  change dcSum K A' H _ = dcSum K A H _
  refine (dcSum_equiv (dcMulR hg hA) _ _ fun D ↦ ?_).symm
  obtain ⟨k, hk, a', ha', hs⟩ := dcRep_eq_rel (dcMulR hg hA D) (by nth_rw 1 [← dcRep_eq D]; rfl)
  set s := (dcRep D : G); rw [lm₂ (brt_dc M N hk ha' hs).symm (M.conj g hA m) (N.conj g hA n)]
  have hcod : K ⊓ cSub (s * g⁻¹) A' = K ⊓ cSub s A := by
    rw [← hA, cSub_comp]; exact congrArg (K ⊓ cSub · A) (by group)
  have hdom : cSub g (A ⊓ cSub s⁻¹ K) = A' ⊓ cSub (s * g⁻¹)⁻¹ K := by
    rw [cSub_inf, hA, cSub_comp]; exact congrArg (A' ⊓ cSub · K) (by group)
  simp only [brt, compl₁₂_apply]
  exact (bt_eq hcod inf_le_left inf_le_left (mkMack_cs M hA hcod hdom m)
    (mkMack_cs N hA hcod hdom n)).symm

private noncomputable def bRes {K H : Subgroup G} (hKH : K ≤ H) : BoxObj M N H →ₗ[R] BoxObj M N K :=
  bl ⟨brs M N hKH, fun {_ _} h₁ h₂ {_} hg h m n ↦ brs_conj M N hKH h₁ h₂ hg h m n,
    fun h₁ h₂ m n ↦ brs_trL M N hKH h₁ h₂ m n, fun h₁ h₂ m n ↦ brs_trR M N hKH h₁ h₂ m n⟩

@[simp] private lemma bRes_raw {K H A : Subgroup G} (hKH : K ≤ H) (hAH : A ≤ H) (m : M.obj A)
    (n : N.obj A) : bRes M N hKH (bt H hAH m n) = brs M N hKH hAH m n := bl_raw _ hAH m n

private lemma box_res_refl (H : Subgroup G) : bRes M N (le_rfl : H ≤ H) = LinearMap.id := by
  refine bext fun {A} hAH m n ↦ ?_
  rw [bRes_raw, id_apply, brs_one M N le_rfl hAH
    (Quotient.ind' fun x ↦ DoubleCoset.eq.mpr ⟨x⁻¹, H.inv_mem x.2, 1, A.one_mem,
      Subtype.ext (by simp)⟩)]
  exact bt_eq (inf_of_le_right hAH) inf_le_left hAH
    (by rw [conj_res_eq_of_mul_right M A.one_mem (by group) inf_le_right le_rfl _ (cSub_one _) m,
      M.conj_one_apply, M.res_refl_apply])
    (by rw [conj_res_eq_of_mul_right N A.one_mem (by group) inf_le_right le_rfl _ (cSub_one _) n,
      N.conj_one_apply, N.res_refl_apply])

private lemma box_res_comp {J K H : Subgroup G} (hJK : J ≤ K) (hKH : K ≤ H) :
    (bRes M N hJK).comp (bRes M N hKH) = bRes M N (hJK.trans hKH) := by
  refine bext fun {A} hAH m n ↦ ?_; rw [comp_apply, bRes_raw, bRes_raw]
  change (bRes M N hJK) (dcSum K A H _) = dcSum J A H _; rw [map_dcSum]
  refine (dcSum_congr fun E ↦ ?_).trans (dcSum_sigma_equiv (dcFibL hJK hKH)
    (fun E F ↦ brt M N J A ((dcRep F : G) * (dcRep E : G)) m n) _ fun ⟨E, F⟩ ↦ ?_)
  · change bRes M N hJK (bt K inf_le_left _ _) = _; rw [bRes_raw]
    refine dcSum_congr fun F ↦ ?_; simp only [brt, compl₁₂_apply]
    exact bt_eq (rc_aux (A := A) (dcRep F).2 hJK (s := (dcRep E : G))).2 inf_le_left inf_le_left
      (mkMack_rc M hJK m) (mkMack_rc N hJK n)
  · obtain ⟨j, hj, a, ha, hs⟩ := dcRep_eq_rel (dcFibL hJK hKH ⟨E, F⟩) rfl
    exact lm₂ (brt_dc M N hj ha hs) m n

private lemma box_conj_res {K H K' H' : Subgroup G} (g : G) (hKH : K ≤ H) (hK : cSub g K = K')
    (hH : cSub g H = H') (hK'H' : K' ≤ H') :
    (bConj M N g hK).comp (bRes M N hKH) = (bRes M N hK'H').comp (bConj M N g hH) := by
  refine bext fun {A} hAH m n ↦ ?_; rw [comp_apply, comp_apply, bRes_raw]
  change (bConj M N g hK) (dcSum K A H _) = _; rw [map_dcSum, bConj_raw, bRes_raw]
  refine dcSum_equiv (dcConj g rfl hK hH) _ _ fun D ↦ ?_; set s := (dcRep D : G)
  obtain ⟨k', hk', a', ha', hs'⟩ :=
    dcRep_eq_rel (dcConj g rfl hK hH D) (by nth_rw 1 [← dcRep_eq D]; rfl)
  rw [lm₂ (brt_dc M N hk' ha' hs').symm _ _]
  have hcod : cSub g (K ⊓ cSub s A) = K' ⊓ cSub (g * s * g⁻¹) (cSub g A) := by
    rw [cSub_inf, hK, cSub_comp, cSub_comp]; exact congrArg (K' ⊓ cSub · A) (by group)
  have hdom : cSub g (A ⊓ cSub s⁻¹ K) = cSub g A ⊓ cSub (g * s * g⁻¹)⁻¹ K' := by
    rw [cSub_inf, cSub_comp, ← hK, cSub_comp]; exact congrArg (cSub g A ⊓ cSub · K) (by group)
  simp only [brt, compl₁₂_apply, bConj_raw]
  exact bt_eq hcod _ inf_le_left (mkMack_bcr M hcod hdom m) (mkMack_bcr N hcod hdom n)

private lemma box_mackey {H K L : Subgroup G} (hHL : H ≤ L) (hKL : K ≤ L) [Fintype (dcSub K H L)] :
    (bRes M N hKL).comp (bTr M N hHL) = ∑ D : dcSub K H L,
      (bTr M N (inf_le_left : K ⊓ cSub ((Quotient.out D : L) : G) H ≤ K)).comp
        ((bConj M N ((Quotient.out D : L) : G) (mc H K _)).comp
          (bRes M N (inf_le_left : H ⊓ cSub ((Quotient.out D : L) : G)⁻¹ K ≤ H))) := by
  refine bext fun {A} hAH m n ↦ ?_; rw [comp_apply, bTr_raw, bRes_raw, LinearMap.sum_apply]
  change dcSum K A L _ = _; rw [dcSum_eq_sum]
  refine (dcSum_sigma_equiv (dcFibR hHL hAH)
    (fun D E ↦ brt M N K A ((dcRep D : G) * (dcRep E : G)) m n)
    _ fun p ↦ ?_).symm.trans (dcSum_congr fun D ↦ ?_)
  · obtain ⟨k, hk, a, ha, hs⟩ := dcRep_eq_rel (dcFibR hHL hAH p) rfl
    exact lm₂ (brt_dc M N hk ha hs) m n
  · set s := (dcRep D : G); simp only [comp_apply, bRes_raw]
    change _ = (bTr M N _) ((bConj M N s _)
      (dcSum (H ⊓ cSub s⁻¹ K) A H fun E ↦ brt M N (H ⊓ cSub s⁻¹ K) A (dcRep E : G) m n))
    rw [map_dcSum, map_dcSum]; refine dcSum_congr fun E ↦ ?_; set t := (dcRep E : G)
    obtain ⟨hI_eq, hDE⟩ := trL_aux (K := K) (t := t) (dcRep E).2 hAH (s := s)
    simp only [brt, compl₁₂_apply, mkMack, comp_apply]
    rw [bConj_raw M N inf_le_left (dcRep D : G) (mc H K _),
      bTr_raw M N (bcLe inf_le_left (mc H K _)) inf_le_left]
    exact (bt_eq hI_eq (hI_eq ▸ inf_le_left) inf_le_left
      (mackey_cr M hI_eq hDE m) (mackey_cr N hI_eq hDE n)).symm
end BoxOps

/-- Day-convolution box product `M □ N` of two Dress–Green Mackey functors over a commutative
ring `R`. -/
noncomputable def boxProduct (M : MackeyFunctor.{v, u, w₁} R G)
    (N : MackeyFunctor.{v, u, w₂} R G) : MackeyFunctor.{v, u, max u w₁ w₂} R G where
  obj := BoxObj M N; addCommMonoid _ := inferInstance; module _ := inferInstance
  res := bRes M N; tr := bTr M N; conj := bConj M N
  res_refl H := box_res_refl M N H; res_comp h₁ h₂ := box_res_comp M N h₁ h₂
  tr_refl H := bext fun {K} hKH m n ↦ by change bTr M N le_rfl (bt H hKH m n) = _; simp
  tr_comp {J K H} hJK hKH := bext fun {A} hAJ m n ↦ by
    change bTr M N hKH (bTr M N hJK (bt J hAJ m n)) = bTr M N (hJK.trans hKH) _; simp
  conj_one H h := bext fun {K} hKH m n ↦ by
    change bConj M N 1 h (bt H hKH m n) = _
    rw [bConj_raw]; exact bt_conj hKH (bcLe hKH h) H.one_mem rfl m n
  conj_mul {H K L} g₁ g₂ h₁ h₂ h := bext fun {A} hAH m n ↦ by
    change bConj M N g₂ h₂ (bConj M N g₁ h₁ (bt _ hAH m n)) = bConj M N (g₂ * g₁) h _
    simp only [bConj_raw]
    have hA12 : cSub (g₂ * g₁) A = cSub g₂ (cSub g₁ A) := (cSub_comp A g₁ g₂).symm
    exact (bt_eq hA12 (bcLe hAH h) (bcLe (bcLe hAH h₁) h₂)
      ((conj_eq M (one_mul _) rfl ((cSub_one _).trans hA12) hA12 m).trans
        (conj_eq M rfl rfl rfl hA12 m).symm)
      ((conj_eq N (one_mul _) rfl ((cSub_one _).trans hA12) hA12 n).trans
        (conj_eq N rfl rfl rfl hA12 n).symm)).symm
  conj_mem {H h} hh e := bext fun {A} hAH m n ↦ by
    change bConj M N h e (bt H hAH m n) = _
    rw [bConj_raw]; exact bt_conj hAH (bcLe hAH e) hh rfl m n
  conj_res g hKH hK hH hK'H' := box_conj_res M N g hKH hK hH hK'H'
  conj_tr g hKH hK hH hK'H' := bext fun {A} hAJ m n ↦ by
    change bConj M N g hH (bTr M N hKH (bt _ hAJ m n)) = bTr M N hK'H' (bConj M N g hK _)
    simp only [bConj_raw, bTr_raw]
  mackey {H K L} hHL hKL := by
    let _ := Fintype.ofFinite
      (DoubleCoset.Quotient (K.subgroupOf L : Set L) (H.subgroupOf L : Set L))
    rw [finsum_eq_sum_of_fintype]
    exact box_mackey M N hHL hKL

section BoxProductAPI
variable {M : MackeyFunctor.{v, u, w₁} R G} {N : MackeyFunctor.{v, u, w₂} R G}

/-- Bilinear generator `m ⊠_K^H n` in `(boxProduct M N).obj H` for `K ≤ H`. -/
noncomputable def boxTmul (H : Subgroup G) {K : Subgroup G} (hKH : K ≤ H) :
    M.obj K →ₗ[R] N.obj K →ₗ[R] (boxProduct M N).obj H := bt H hKH

/-- Linear maps out of `(boxProduct M N).obj H` are determined by their values on `boxTmul`. -/
theorem boxProduct_ext_linear {H : Subgroup G} {Q : Type*} [AddCommMonoid Q] [Module R Q]
    {f g : (boxProduct M N).obj H →ₗ[R] Q}
    (h : ∀ {K : Subgroup G} (hKH : K ≤ H) (m : M.obj K) (n : N.obj K),
      f (boxTmul H hKH m n) = g (boxTmul H hKH m n)) : f = g := bext h

/-- Universal linear lift `(boxProduct M N).obj H →ₗ[R] Q` from compatible bilinear maps. -/
noncomputable def boxProductLift {H : Subgroup G} {Q : Type*} [AddCommMonoid Q] [Module R Q]
    (f : ∀ {K : Subgroup G}, K ≤ H → M.obj K →ₗ[R] N.obj K →ₗ[R] Q)
    (hc : ∀ {K K' : Subgroup G} (h₁ : K ≤ H) (h₂ : K' ≤ H) {g : G}, g ∈ H →
      ∀ (hK : K.map (MulAut.conj g).toMonoidHom = K') (m : M.obj K) (n : N.obj K),
        f h₂ (M.conj g hK m) (N.conj g hK n) = f h₁ m n)
    (hL : ∀ {J K : Subgroup G} (h₁ : J ≤ K) (h₂ : K ≤ H) (m : M.obj J) (n : N.obj K),
      f h₂ (M.tr h₁ m) n = f (h₁.trans h₂) m (N.res h₁ n))
    (hR : ∀ {J K : Subgroup G} (h₁ : J ≤ K) (h₂ : K ≤ H) (m : M.obj K) (n : N.obj J),
      f h₂ m (N.tr h₁ n) = f (h₁.trans h₂) (M.res h₁ m) n) :
    (boxProduct M N).obj H →ₗ[R] Q :=
  bl ⟨f, hc, hL, hR⟩

/-- Evaluates `boxProductLift` on the box-product generator `boxTmul H hKH m n`. -/
@[simp, grind =] theorem boxProductLift_boxTmul {H : Subgroup G} {Q : Type*} [AddCommMonoid Q]
    [Module R Q] {f : ∀ {K : Subgroup G}, K ≤ H → M.obj K →ₗ[R] N.obj K →ₗ[R] Q}
    {hc : ∀ {K K' : Subgroup G} (h₁ : K ≤ H) (h₂ : K' ≤ H) {g : G}, g ∈ H →
      ∀ (hK : K.map (MulAut.conj g).toMonoidHom = K') (m : M.obj K) (n : N.obj K),
        f h₂ (M.conj g hK m) (N.conj g hK n) = f h₁ m n}
    {hL : ∀ {J K : Subgroup G} (h₁ : J ≤ K) (h₂ : K ≤ H) (m : M.obj J) (n : N.obj K),
      f h₂ (M.tr h₁ m) n = f (h₁.trans h₂) m (N.res h₁ n)}
    {hR : ∀ {J K : Subgroup G} (h₁ : J ≤ K) (h₂ : K ≤ H) (m : M.obj K) (n : N.obj J),
      f h₂ m (N.tr h₁ n) = f (h₁.trans h₂) (M.res h₁ m) n}
    {K : Subgroup G} (hKH : K ≤ H) (m : M.obj K) (n : N.obj K) :
    boxProductLift f hc hL hR (boxTmul H hKH m n) = f hKH m n :=
  bl_raw _ hKH m n

/-- Conjugation invariance of box-product elementary generators inside `H`. -/
@[simp, grind =] theorem boxTmul_conj {H K K' : Subgroup G} (h₁ : K ≤ H) (h₂ : K' ≤ H) {g : G}
    (hg : g ∈ H) (hK : K.map (MulAut.conj g).toMonoidHom = K') (m : M.obj K) (n : N.obj K) :
    boxTmul H h₂ (M.conj g hK m) (N.conj g hK n) = boxTmul H h₁ m n := bt_conj h₁ h₂ hg hK m n

/-- Left Frobenius transfer-restriction identity on box-product generators. -/
@[simp, grind =] theorem boxTmul_tr_left {J K H : Subgroup G} (h₁ : J ≤ K) (h₂ : K ≤ H)
    (m : M.obj J) (n : N.obj K) :
    boxTmul H h₂ (M.tr h₁ m) n = boxTmul H (h₁.trans h₂) m (N.res h₁ n) := bt_trL h₁ h₂ m n

/-- Right Frobenius transfer-restriction identity on box-product generators. -/
@[simp, grind =] theorem boxTmul_tr_right {J K H : Subgroup G} (h₁ : J ≤ K) (h₂ : K ≤ H)
    (m : M.obj K) (n : N.obj J) :
    boxTmul H h₂ m (N.tr h₁ n) = boxTmul H (h₁.trans h₂) (M.res h₁ m) n := bt_trR h₁ h₂ m n

private lemma boxTmul_congr_eq {H K K' : Subgroup G} (hEq : K = K') (h₁ : K ≤ H) (h₂ : K' ≤ H)
    (m : M.obj K) (n : N.obj K) : boxTmul H h₁ m n = boxTmul H h₂
      (M.conj 1 ((cSub_one K).trans hEq) m) (N.conj 1 ((cSub_one K).trans hEq) n) :=
  (boxTmul_conj h₁ h₂ H.one_mem ((cSub_one K).trans hEq) m n).symm

/-- Evaluates transfer along `K ≤ H` on a box-product generator. -/
@[simp, grind =] theorem boxProduct_tr_boxTmul {J K H : Subgroup G} (hJK : J ≤ K) (hKH : K ≤ H)
    (m : M.obj J) (n : N.obj J) :
    (boxProduct M N).tr hKH (boxTmul K hJK m n) = boxTmul H (hJK.trans hKH) m n :=
  bTr_raw M N hJK hKH m n

/-- Evaluates conjugation on a general box-product generator. -/
@[grind =] theorem boxProduct_conj_boxTmul {H H' K : Subgroup G} (hKH : K ≤ H) (g : G)
    (hHH' : H.map (MulAut.conj g).toMonoidHom = H') (m : M.obj K) (n : N.obj K) :
    (boxProduct M N).conj g hHH' (boxTmul H hKH m n) =
      boxTmul H' (hHH' ▸ Subgroup.map_mono hKH : K.map (MulAut.conj g).toMonoidHom ≤ H')
        (M.conj g rfl m) (N.conj g rfl n) := bConj_raw M N hKH g hHH' m n

/-- Evaluates conjugation on a diagonal box-product generator `boxTmul H le_rfl m n`. -/
@[simp, grind =] theorem boxProduct_conj_boxTmul_self {H H' : Subgroup G} (g : G)
    (hHH' : H.map (MulAut.conj g).toMonoidHom = H') (m : M.obj H) (n : N.obj H) :
    (boxProduct M N).conj g hHH' (boxTmul H le_rfl m n) =
      boxTmul H' le_rfl (M.conj g hHH' m) (N.conj g hHH' n) := by
  rw [boxProduct_conj_boxTmul, boxTmul_congr_eq hHH' _ le_rfl,
    conj_eq M (one_mul _) rfl ((cSub_one _).trans hHH') hHH' m,
    conj_eq N (one_mul _) rfl ((cSub_one _).trans hHH') hHH' n]

/-- Evaluates restriction on a general box-product generator `boxTmul H hAH m n`
via the double-coset Mackey formula. -/
@[grind =] theorem boxProduct_res_boxTmul {K H A : Subgroup G} (hKH : K ≤ H) (hAH : A ≤ H)
    (m : M.obj A) (n : N.obj A) :
    (boxProduct M N).res hKH (boxTmul H hAH m n) =
      ∑ᶠ D : DoubleCoset.Quotient (K.subgroupOf H : Set H) (A.subgroupOf H : Set H),
        boxTmul K inf_le_left
          (M.conj ((Quotient.out D : H) : G)
            (_root_.AlgebraicTopology.map_conj_inf_map_conj_inv_eq A K _)
            (M.res inf_le_left m))
          (N.conj ((Quotient.out D : H) : G)
            (_root_.AlgebraicTopology.map_conj_inf_map_conj_inv_eq A K _)
            (N.res inf_le_left n)) := by
  let _ := Fintype.ofFinite
    (DoubleCoset.Quotient (K.subgroupOf H : Set H) (A.subgroupOf H : Set H))
  rw [finsum_eq_sum_of_fintype]
  change bRes M N hKH (bt H hAH m n) = _
  rw [bRes_raw]
  exact (dcSum_eq_sum K A H _).symm

/-- Evaluates restriction on a diagonal box-product generator `boxTmul H le_rfl m n`. -/
@[simp, grind =] theorem boxProduct_res_boxTmul_self {K H : Subgroup G} (hKH : K ≤ H)
    (m : M.obj H) (n : N.obj H) :
    (boxProduct M N).res hKH (boxTmul H le_rfl m n) =
      boxTmul K le_rfl (M.res hKH m) (N.res hKH n) := by
  change bRes M N hKH (bt H le_rfl m n) = bt K le_rfl _ _
  rw [bRes_raw, brs_one M N hKH le_rfl (Quotient.ind' fun x ↦
    DoubleCoset.eq.mpr ⟨1, K.one_mem, x⁻¹, H.inv_mem x.2, Subtype.ext (by simp)⟩)]
  exact bt_eq (inf_of_le_left hKH) inf_le_left le_rfl
    (by rw [conj_res_eq_of_mul_right M H.one_mem (by group) inf_le_right hKH _ (cSub_one _) m,
      M.conj_one_apply])
    (by rw [conj_res_eq_of_mul_right N H.one_mem (by group) inf_le_right hKH _ (cSub_one _) n,
      N.conj_one_apply])
end BoxProductAPI
end BoxProduct

/-! ### 2. Private Non-Degeneracy Witness -/

private theorem boxProduct_const_zmod2_witness :
    let G := Multiplicative (ZMod 2)
    let M := MackeyFunctor.const ℤ G ℤ
    boxTmul (M := M) (N := M) ⊤ le_rfl (2 : ℤ) (3 : ℤ) ≠ 0 ∧
      Nontrivial ((boxProduct M M).obj ⊤) ∧
      (boxProduct M M).tr (bot_le : (⊥ : Subgroup G) ≤ ⊤)
        (boxTmul (M := M) (N := M) ⊥ le_rfl (1 : ℤ) (1 : ℤ)) =
        boxTmul (M := M) (N := M) ⊤ le_rfl (2 : ℤ) (1 : ℤ) := by
  let G := Multiplicative (ZMod 2)
  let M := MackeyFunctor.const ℤ G ℤ
  let f : ∀ {K : Subgroup G}, K ≤ ⊤ → M.obj K →ₗ[ℤ] M.obj K →ₗ[ℤ] ℤ :=
    fun {K} _ ↦ K.relIndex ⊤ • LinearMap.mul ℤ ℤ
  have hc : ∀ {K K' : Subgroup G} (_ : K ≤ ⊤) (_ : K' ≤ ⊤) {g : G}, g ∈ (⊤ : Subgroup G) →
      ∀ (hK : K.map (MulAut.conj g).toMonoidHom = K') (m : M.obj K) (n : M.obj K),
        f (le_top : K' ≤ ⊤) (M.conj g hK m) (M.conj g hK n) = f (le_top : K ≤ ⊤) m n := by
    intro K K' _ _ g _ hK m n
    let a : ℤ := m
    let b : ℤ := n
    have hidx : K'.relIndex ⊤ = K.relIndex ⊤ := by
      rw [← hK]
      conv_lhs =>
        rw [← Subgroup.map_top_of_surjective (MulAut.conj g).toMonoidHom
          (MulAut.conj g).surjective]
      exact Subgroup.relIndex_map_map_of_injective K ⊤ (MulAut.conj g).injective
    change K'.relIndex ⊤ • (a * b) = K.relIndex ⊤ • (a * b)
    rw [hidx]
  have hL : ∀ {J K : Subgroup G} (h₁ : J ≤ K) (h₂ : K ≤ ⊤) (m : M.obj J) (n : M.obj K),
      f h₂ (M.tr h₁ m) n = f (h₁.trans h₂) m (M.res h₁ n) := by
    intro J K h₁ h₂ m n
    let a : ℤ := m
    let b : ℤ := n
    change K.relIndex ⊤ • ((J.relIndex K • a) * b) = J.relIndex ⊤ • (a * b)
    rw [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
    have hmul : (K.relIndex ⊤ : ℤ) * (J.relIndex K : ℤ) = (J.relIndex ⊤ : ℤ) := by
      exact_mod_cast (mul_comm (J.relIndex K) (K.relIndex ⊤)).symm.trans
        (Subgroup.relIndex_mul_relIndex J K ⊤ h₁ h₂)
    rw [hmul, mul_assoc]
  have hR : ∀ {J K : Subgroup G} (h₁ : J ≤ K) (h₂ : K ≤ ⊤) (m : M.obj K) (n : M.obj J),
      f h₂ m (M.tr h₁ n) = f (h₁.trans h₂) (M.res h₁ m) n := by
    intro J K h₁ h₂ m n
    let a : ℤ := m
    let b : ℤ := n
    change K.relIndex ⊤ • (a * (J.relIndex K • b)) = J.relIndex ⊤ • (a * b)
    rw [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
      mul_left_comm a (J.relIndex K : ℤ) b, ← mul_assoc]
    have hmul : (K.relIndex ⊤ : ℤ) * (J.relIndex K : ℤ) = (J.relIndex ⊤ : ℤ) := by
      exact_mod_cast (mul_comm (J.relIndex K) (K.relIndex ⊤)).symm.trans
        (Subgroup.relIndex_mul_relIndex J K ⊤ h₁ h₂)
    rw [hmul]
  let φ : (boxProduct M M).obj ⊤ →ₗ[ℤ] ℤ := boxProductLift f hc hL hR
  have h6 : φ (boxTmul (M := M) (N := M) ⊤ le_rfl (2 : ℤ) (3 : ℤ)) = 6 := by
    refine (boxProductLift_boxTmul (M := M) (N := M) (hc := hc) (hL := hL) (hR := hR)
      (le_rfl : (⊤ : Subgroup G) ≤ ⊤) (2 : ℤ) (3 : ℤ)).trans ?_
    change (⊤ : Subgroup G).relIndex ⊤ • ((2 : ℤ) * (3 : ℤ)) = 6
    simp
  have hne : boxTmul (M := M) (N := M) ⊤ le_rfl (2 : ℤ) (3 : ℤ) ≠ 0 := by
    intro h0
    have hval := congrArg φ h0
    rw [h6, map_zero] at hval
    norm_num at hval
  refine ⟨hne, ⟨⟨boxTmul (M := M) (N := M) ⊤ le_rfl (2 : ℤ) (3 : ℤ), 0, hne⟩⟩, ?_⟩
  have h1 : (boxProduct M M).tr (bot_le : (⊥ : Subgroup G) ≤ ⊤)
      (boxTmul (M := M) (N := M) ⊥ le_rfl (1 : ℤ) (1 : ℤ)) =
      boxTmul (M := M) (N := M) ⊤ (bot_le : (⊥ : Subgroup G) ≤ ⊤) (1 : ℤ) (1 : ℤ) :=
    boxProduct_tr_boxTmul (M := M) (N := M) le_rfl (bot_le : (⊥ : Subgroup G) ≤ ⊤)
      (1 : ℤ) (1 : ℤ)
  have htr : M.tr (bot_le : (⊥ : Subgroup G) ≤ ⊤) (1 : ℤ) = (2 : ℤ) := by
    change ((⊥ : Subgroup G).relIndex ⊤ • (1 : ℤ)) = 2
    rw [Subgroup.relIndex_top_right, Subgroup.index_bot, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card]
    rfl
  refine h1.trans ?_
  refine (boxTmul_tr_left (M := M) (N := M) (bot_le : (⊥ : Subgroup G) ≤ ⊤) le_rfl
    (1 : ℤ) (1 : ℤ)).symm.trans ?_
  exact congrArg (fun x : M.obj ⊤ ↦ boxTmul (M := M) (N := M) ⊤ le_rfl x (1 : ℤ)) htr

end BoxProductSection
end PaperLib.AlgebraicTopology.GenuineBurnsideTomDieck
