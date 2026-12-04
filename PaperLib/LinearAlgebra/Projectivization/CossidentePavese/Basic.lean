module

public import PaperLib.LinearAlgebra.Projectivization.QuadricOvoid

import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The General Cossidente–Pavese Partial Ovoid Construction

This module formalizes the geometric Cossidente–Pavese partial ovoid construction on 6-dimensional
nondegenerate quadratic spaces over finite fields: given a Cossidente–Pavese configuration
`(S, S', P, P₁, P₂)`, `Projectivization.cossidentePaveseSet` forms a partial ovoid of cardinality
$(q + 1)^2$.

## Main declarations

- `Projectivization.cossidentePaveseSet`, `Projectivization.cossidentePaveseSet_def`,
  `Projectivization.cossidentePavese_partialOvoid`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Matrix
open Polynomial

namespace Projectivization

section CossidentePaveseGeneral

/-- The Cossidente–Pavese point set `Ω = ((ℙ(S) ∩ Q) \ C) ∪ (C' \ {P₁, P₂}) ∪ B` built from
solids `S, S' ≤ V`, an external point `P ∈ ℙ(S) \ Q`, and secant points `P₁, P₂ ∈ ℙ(S^⊥) ∩ Q`. -/
def cossidentePaveseSet {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (S S' : Submodule K V) (P P₁ P₂ : ℙ K V) : Set (ℙ K V) :=
  let H := LinearMap.BilinForm.orthogonal Q.polarBilin P.submodule
  let π := H ⊓ S
  let C := (π.projectivization : Set (ℙ K V)) ∩ projectiveQuadric Q
  let C' := ((LinearMap.BilinForm.orthogonal Q.polarBilin π).projectivization : Set (ℙ K V)) ∩
    projectiveQuadric Q
  let B := {x ∈ (S'.projectivization : Set (ℙ K V)) |
    ∃ c ∈ C, x ∈ joinLine P₁ c ∨ x ∈ joinLine P₂ c}
  (((S.projectivization : Set (ℙ K V)) ∩ projectiveQuadric Q) \ C) ∪ (C' \ {P₁, P₂}) ∪ B

/-- Definitional unfolding of `Projectivization.cossidentePaveseSet`. -/
theorem cossidentePaveseSet_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (S S' : Submodule K V) (P P₁ P₂ : ℙ K V) :
    cossidentePaveseSet Q S S' P P₁ P₂ =
      let H := LinearMap.BilinForm.orthogonal Q.polarBilin P.submodule
      let π := H ⊓ S
      let C := (π.projectivization : Set (ℙ K V)) ∩ projectiveQuadric Q
      let C' := ((LinearMap.BilinForm.orthogonal Q.polarBilin π).projectivization : Set (ℙ K V)) ∩
        projectiveQuadric Q
      let B := {x ∈ (S'.projectivization : Set (ℙ K V)) |
        ∃ c ∈ C, x ∈ joinLine P₁ c ∨ x ∈ joinLine P₂ c}
      (((S.projectivization : Set (ℙ K V)) ∩ projectiveQuadric Q) \ C) ∪ (C' \ {P₁, P₂}) ∪ B :=
  rfl

private lemma finrank_add_finrank_orthogonal_polarBilin {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V}
    (hker : LinearMap.ker Q.polarBilin = ⊥) (W : Submodule F V) :
    Module.finrank F W + Module.finrank F (LinearMap.BilinForm.orthogonal Q.polarBilin W) =
      Module.finrank F V := by
  let φ : V →ₗ[F] Module.Dual F W :=
    { toFun := fun v ↦ (Q.polarBilin v).comp W.subtype
      map_add' := fun u v ↦ by ext ⟨w, _⟩; simp
      map_smul' := fun c v ↦ by ext ⟨w, _⟩; simp }
  have hkerφ : LinearMap.ker φ = LinearMap.BilinForm.orthogonal Q.polarBilin W := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.ext_iff,
      LinearMap.zero_apply, Subtype.forall]
    exact forall₂_congr fun w _ ↦ by
      change QuadraticMap.polar Q v w = 0 ↔ QuadraticMap.polar Q w v = 0
      rw [QuadraticMap.polar_comm]
  have hsurjQ : Function.Surjective Q.polarBilin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
      (LinearMap.ker_eq_bot.mp hker)
  obtain ⟨r, hr⟩ := W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)
  have hsurj : Function.Surjective φ := fun f ↦ by
    obtain ⟨v, hv⟩ := hsurjQ (f.comp r)
    refine ⟨v, LinearMap.ext fun w ↦ ?_⟩
    change Q.polarBilin v (W.subtype w) = f w
    rw [hv]; exact congrArg f (LinearMap.congr_fun hr w)
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hkerφ] at hrn
  exact hrn

private lemma rep_mem_of_mem_proj {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {W : Submodule F V} {p : ℙ F V} (hp : p ∈ W.projectivization) : p.rep ∈ W :=
  (Submodule.mk_mem_projectivization_iff W p.rep_ne_zero).mp (by rwa [p.mk_rep])

private lemma mem_proj_of_rep_mem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {W : Submodule F V} {p : ℙ F V} (hp : p.rep ∈ W) : p ∈ W.projectivization := by
  rw [← p.mk_rep]; exact (Submodule.mk_mem_projectivization_iff W p.rep_ne_zero).mpr hp

private lemma cp_hyperbolic_secant {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : QuadraticForm F V} (hdim : Module.finrank F V = 6)
    (hker : LinearMap.ker Q.polarBilin = ⊥) {S : Submodule F V} (hS_dim : Module.finrank F S = 4)
    {P P₁ P₂ : ℙ F V} (hPS : P ∈ S.projectivization) (hP₁₂ : P₁ ≠ P₂)
    (hℓQ : ((LinearMap.BilinForm.orthogonal Q.polarBilin S).projectivization : Set (ℙ F V)) ∩
      projectiveQuadric Q = {P₁, P₂}) :
    let H := LinearMap.BilinForm.orthogonal Q.polarBilin P.submodule
    let ℓ := LinearMap.BilinForm.orthogonal Q.polarBilin S
    let πPerp := LinearMap.BilinForm.orthogonal Q.polarBilin (H ⊓ S)
    ∃ (v₁ v₂ : V) (hv₁0 : v₁ ≠ 0) (hv₂0 : v₂ ≠ 0), mk F v₁ hv₁0 = P₁ ∧
      mk F v₂ hv₂0 = P₂ ∧ Q v₁ = 0 ∧ Q v₂ = 0 ∧ QuadraticMap.polar Q v₁ v₂ = 1 ∧
      v₁ ∈ ℓ ∧ v₂ ∈ ℓ ∧ (F ∙ v₁) ⊔ (F ∙ v₂) = ℓ ∧ Disjoint S ℓ ∧ P.submodule ⊔ ℓ = πPerp := by
  intro H ℓ πPerp
  have hℓ_dim : Module.finrank F ℓ = 2 := by
    have h := finrank_add_finrank_orthogonal_polarBilin hker S
    change Module.finrank F S + Module.finrank F ℓ = Module.finrank F V at h; omega
  have hP₁ : P₁ ∈ (ℓ.projectivization : Set (ℙ F V)) ∩ projectiveQuadric Q :=
    hℓQ ▸ Set.mem_insert P₁ {P₂}
  have hP₂ : P₂ ∈ (ℓ.projectivization : Set (ℙ F V)) ∩ projectiveQuadric Q :=
    hℓQ ▸ Set.mem_insert_of_mem P₁ rfl
  have hpol12_ne : QuadraticMap.polar Q P₁.rep P₂.rep ≠ 0 := fun hperp ↦ by
    have hv12_ne : P₁.rep + P₂.rep ≠ 0 := fun h0 ↦ hP₁₂ <| by
      rw [← P₁.mk_rep, ← P₂.mk_rep, mk_eq_mk_iff']
      exact ⟨-1, by simpa [neg_one_smul] using (eq_neg_of_add_eq_zero_left h0).symm⟩
    have hsumQ : mk F (P₁.rep + P₂.rep) hv12_ne ∈ projectiveQuadric Q := by
      rw [mk_mem_projectiveQuadric_iff, QuadraticMap.map_add Q,
        mem_projectiveQuadric_iff_rep.mp hP₁.2, mem_projectiveQuadric_iff_rep.mp hP₂.2,
        hperp, add_zero, add_zero]
    have hsumℓ : mk F (P₁.rep + P₂.rep) hv12_ne ∈ ℓ.projectivization :=
      (Submodule.mk_mem_projectivization_iff ℓ hv12_ne).mpr
        (ℓ.add_mem (rep_mem_of_mem_proj hP₁.1) (rep_mem_of_mem_proj hP₂.1))
    rcases (hℓQ ▸ ⟨hsumℓ, hsumQ⟩ : mk F (P₁.rep + P₂.rep) hv12_ne ∈ ({P₁, P₂} : Set _)) with h1 | h2
    · obtain ⟨c, hc⟩ := (mk_eq_mk_iff F _ _ _ _).mp (h1.trans P₁.mk_rep.symm)
      have hP₂eq : P₂.rep = ((c : F) - 1) • P₁.rep := by
        rw [sub_smul, one_smul, ← Units.smul_def, hc, add_sub_cancel_left]
      have hc1 : (c : F) - 1 ≠ 0 := fun h0 ↦ P₂.rep_ne_zero (by simp [hP₂eq, h0])
      exact hP₁₂ <| by
        rw [← P₁.mk_rep, ← P₂.mk_rep, mk_eq_mk_iff']
        exact ⟨((c : F) - 1)⁻¹, by rw [hP₂eq, inv_smul_smul₀ hc1]⟩
    · obtain ⟨c, hc⟩ :=
        (mk_eq_mk_iff F _ _ _ _).mp ((Set.mem_singleton_iff.mp h2).trans P₂.mk_rep.symm)
      exact hP₁₂ <| by
        rw [← P₁.mk_rep, ← P₂.mk_rep, mk_eq_mk_iff']
        exact ⟨(c : F) - 1, by rw [sub_smul, one_smul, ← Units.smul_def, hc, add_sub_cancel_right]⟩
  set v₁ : V := P₁.rep
  set v₂ : V := (QuadraticMap.polar Q v₁ P₂.rep)⁻¹ • P₂.rep
  have hv₁0 : v₁ ≠ 0 := P₁.rep_ne_zero
  have hv₂0 : v₂ ≠ 0 := smul_ne_zero (inv_ne_zero hpol12_ne) P₂.rep_ne_zero
  have hv₁Q : Q v₁ = 0 := mem_projectiveQuadric_iff_rep.mp hP₁.2
  have hv₂Q : Q v₂ = 0 := by
    rw [QuadraticMap.map_smul, mem_projectiveQuadric_iff_rep.mp hP₂.2, smul_zero]
  have hv₁ℓ : v₁ ∈ ℓ := rep_mem_of_mem_proj hP₁.1
  have hv₂ℓ : v₂ ∈ ℓ := ℓ.smul_mem _ (rep_mem_of_mem_proj hP₂.1)
  have hpol12 : QuadraticMap.polar Q v₁ v₂ = 1 := by
    rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hpol12_ne]
  have hP₂_mk : mk F v₂ hv₂0 = P₂ := by
    rw [← P₂.mk_rep, mk_eq_mk_iff]
    exact ⟨Units.mk0 (QuadraticMap.polar Q v₁ P₂.rep)⁻¹ (inv_ne_zero hpol12_ne), rfl⟩
  have hℓ_span : (F ∙ v₁) ⊔ (F ∙ v₂) = ℓ := by
    refine Submodule.eq_of_le_of_finrank_eq
      (sup_le ((Submodule.span_singleton_le_iff_mem v₁ ℓ).mpr hv₁ℓ)
        ((Submodule.span_singleton_le_iff_mem v₂ ℓ).mpr hv₂ℓ)) ?_
    rw [← submodule_mk (K := F) v₁ hv₁0, ← submodule_mk (K := F) v₂ hv₂0, ← submodule_joinLine,
      P₁.mk_rep, hP₂_mk, finrank_submodule_joinLine_eq_two_iff.mpr hP₁₂, hℓ_dim]
  have hSℓ_disj : Disjoint S ℓ := Submodule.disjoint_def.mpr fun x hxS hxℓ ↦ by
    rw [← hℓ_span] at hxℓ
    obtain ⟨_, hu₁, _, hu₂, rfl⟩ := Submodule.mem_sup.mp hxℓ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
    have hb : b = 0 := by
      simpa [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self,
        hv₁Q, QuadraticMap.polar_comm Q v₂ v₁, hpol12] using
          (LinearMap.BilinForm.mem_orthogonal_iff.mp hv₁ℓ) _ hxS
    have ha : a = 0 := by
      simpa [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self,
        hv₂Q, hpol12] using (LinearMap.BilinForm.mem_orthogonal_iff.mp hv₂ℓ) _ hxS
    simp [ha, hb]
  have hH_dim : Module.finrank F H = 5 := by
    have h := finrank_add_finrank_orthogonal_polarBilin hker P.submodule
    change Module.finrank F P.submodule + Module.finrank F H = Module.finrank F V at h
    rw [P.finrank_submodule] at h; omega
  have hS_not_le_H : ¬ S ≤ H := fun hle ↦ P.rep_ne_zero <|
    Submodule.disjoint_def.mp hSℓ_disj P.rep (rep_mem_of_mem_proj hPS) <|
      LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w hw ↦ by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
        exact (LinearMap.BilinForm.mem_orthogonal_iff.mp (hle hw)) P.rep
          (P.submodule_eq ▸ Submodule.mem_span_singleton_self P.rep)
  have hH_sup_S : H ⊔ S = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    have hlt := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne le_sup_left fun h ↦ hS_not_le_H (le_sup_right.trans_eq h.symm))
    have hle := Submodule.finrank_le (H ⊔ S); omega
  have hπ_dim : Module.finrank F (H ⊓ S : Submodule F V) = 3 := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq H S; rw [hH_sup_S, finrank_top] at hg; omega
  have hπPerp_dim : Module.finrank F πPerp = 3 := by
    have h := finrank_add_finrank_orthogonal_polarBilin hker (H ⊓ S)
    change Module.finrank F (H ⊓ S : Submodule F V) + Module.finrank F πPerp =
      Module.finrank F V at h; omega
  have hP_disj_ℓ : Disjoint P.submodule ℓ :=
    hSℓ_disj.mono_left ((Submodule.mem_projectivization_iff_submodule_le S P).mp hPS)
  have hπPerp_eq : P.submodule ⊔ ℓ = πPerp := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le
      (fun x hx ↦ LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w hw ↦ by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
        exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hw.1) x hx)
      (fun x hx ↦ LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w hw ↦
        (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) w hw.2)) ?_
    have hg := Submodule.finrank_sup_add_finrank_inf_eq P.submodule ℓ
    rw [hP_disj_ℓ.eq_bot, finrank_bot, P.finrank_submodule, hℓ_dim] at hg; omega
  exact ⟨v₁, v₂, hv₁0, hv₂0, P₁.mk_rep, hP₂_mk, hv₁Q, hv₂Q, hpol12, hv₁ℓ, hv₂ℓ, hℓ_span,
    hSℓ_disj, hπPerp_eq⟩

private lemma cp_polarPlane_conic {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {πPerp : Submodule F V} {P P₁ P₂ : ℙ F V} {v₁ v₂ : V}
    (hv₁0 : v₁ ≠ 0) (hv₂0 : v₂ ≠ 0) (hP₁ : mk F v₁ hv₁0 = P₁) (hP₂ : mk F v₂ hv₂0 = P₂)
    (hPQ : Q P.rep ≠ 0) (hv₁Q : Q v₁ = 0) (hv₂Q : Q v₂ = 0)
    (hpol12 : QuadraticMap.polar Q v₁ v₂ = 1)
    (hpolP1 : QuadraticMap.polar Q P.rep v₁ = 0) (hpolP2 : QuadraticMap.polar Q P.rep v₂ = 0)
    (hdisj : Disjoint P.submodule ((F ∙ v₁) ⊔ (F ∙ v₂)))
    (hπPerp : P.submodule ⊔ ((F ∙ v₁) ⊔ (F ∙ v₂)) = πPerp) :
    let C' := (πPerp.projectivization : Set (ℙ F V)) ∩ projectiveQuadric Q
    IsPartialOvoid Q C' ∧ P₁ ∈ C' ∧ P₂ ∈ C' ∧ C'.ncard = Nat.card F + 1 := by
  classical
  intro C'
  set vP := P.rep
  have hQ : ∀ a b c : F, Q (a • vP + b • v₁ + c • v₂) = a ^ 2 * Q vP + b * c := fun a b c ↦ by
    rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.map_smul,
      QuadraticMap.map_smul, QuadraticMap.map_smul, QuadraticMap.polar_add_left,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      hv₁Q, hv₂Q, hpolP1, hpolP2, hpol12]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]; ring
  have hpol : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : F,
      QuadraticMap.polar Q (a₁ • vP + b₁ • v₁ + c₁ • v₂) (a₂ • vP + b₂ • v₁ + c₂ • v₂) =
        2 * a₁ * a₂ * Q vP + b₁ * c₂ + b₂ * c₁ := fun a₁ b₁ c₁ a₂ b₂ c₂ ↦ by
    have hadd : (a₁ • vP + b₁ • v₁ + c₁ • v₂) + (a₂ • vP + b₂ • v₁ + c₂ • v₂) =
        (a₁ + a₂) • vP + (b₁ + b₂) • v₁ + (c₁ + c₂) • v₂ := by module
    simp only [QuadraticMap.polar, hadd, hQ]; ring
  have hdecomp : ∀ w ∈ πPerp, ∃ a b c : F, w = a • vP + b • v₁ + c • v₂ := fun w hw ↦ by
    rw [← hπPerp, P.submodule_eq] at hw
    obtain ⟨_, huP, _, huℓ, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp huP
    obtain ⟨_, hu1, _, hu2, rfl⟩ := Submodule.mem_sup.mp huℓ
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu2
    exact ⟨a, b, c, (add_assoc _ _ _).symm⟩
  have hlin : ∀ a b c : F, a • vP + b • v₁ + c • v₂ = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c h0
    have hPmem : a • vP ∈ P.submodule ⊓ ((F ∙ v₁) ⊔ (F ∙ v₂)) := by
      refine ⟨Submodule.smul_mem _ a (P.submodule_eq ▸ Submodule.mem_span_singleton_self vP), ?_⟩
      have heq : a • vP = (-b) • v₁ + (-c) • v₂ := by
        rw [neg_smul, neg_smul, ← neg_add]
        exact eq_neg_of_add_eq_zero_left (by rwa [add_assoc] at h0)
      rw [heq]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₁))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₂))
    rw [hdisj.eq_bot, Submodule.mem_bot, smul_eq_zero] at hPmem
    have ha : a = 0 := hPmem.resolve_right P.rep_ne_zero
    subst ha; simp only [zero_smul, zero_add] at h0
    exact ⟨rfl,
      by simpa [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self,
        hv₂Q, hpol12] using congrArg (fun z ↦ QuadraticMap.polar Q z v₂) h0,
      by simpa [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_self, hv₁Q, hpol12] using
          congrArg (fun z ↦ QuadraticMap.polar Q v₁ z) h0⟩
  have hC'_ovoid : IsPartialOvoid Q C' := by
    refine ⟨Set.inter_subset_right, fun x hx y hy hne hp ↦ ?_⟩
    obtain ⟨a₁, b₁, c₁, hx_eq⟩ := hdecomp x.rep (rep_mem_of_mem_proj hx.1)
    obtain ⟨a₂, b₂, c₂, hy_eq⟩ := hdecomp y.rep (rep_mem_of_mem_proj hy.1)
    have hQx : a₁ ^ 2 * Q vP + b₁ * c₁ = 0 := by
      rw [← hQ, ← hx_eq]; exact mem_projectiveQuadric_iff_rep.mp hx.2
    have hQy : a₂ ^ 2 * Q vP + b₂ * c₂ = 0 := by
      rw [← hQ, ← hy_eq]; exact mem_projectiveQuadric_iff_rep.mp hy.2
    have hxy : 2 * a₁ * a₂ * Q vP + b₁ * c₂ + b₂ * c₁ = 0 := by
      rw [← hpol, ← hx_eq, ← hy_eq]; exact arePolarOrthogonal_iff_rep.mp hp
    by_cases hb₁ : b₁ = 0
    · subst hb₁
      have ha₁ : a₁ = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp (by simpa using hQx)).resolve_right hPQ)
      subst ha₁
      have hc₁ : c₁ ≠ 0 := fun hc ↦ x.rep_ne_zero (by simp [hx_eq, hc])
      have hb₂ : b₂ = 0 := (mul_eq_zero.mp (by simpa using hxy)).resolve_right hc₁
      subst hb₂
      have ha₂ : a₂ = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp (by simpa using hQy)).resolve_right hPQ)
      subst ha₂
      have hc₂ : c₂ ≠ 0 := fun hc ↦ y.rep_ne_zero (by simp [hy_eq, hc])
      exact hne <| by
        rw [← x.mk_rep, ← y.mk_rep, mk_eq_mk_iff']
        exact ⟨c₁ / c₂, by rw [hx_eq, hy_eq]; simp [smul_smul, div_mul_cancel₀ _ hc₂]⟩
    · by_cases hb₂ : b₂ = 0
      · subst hb₂
        have ha₂ : a₂ = 0 :=
          sq_eq_zero_iff.mp ((mul_eq_zero.mp (by simpa using hQy)).resolve_right hPQ)
        subst ha₂
        exact hb₁ ((mul_eq_zero.mp (by simpa using hxy)).resolve_right
          (fun hc ↦ y.rep_ne_zero (by simp [hy_eq, hc])))
      · have hab : b₂ * a₁ = b₁ * a₂ := sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
          (mul_eq_zero.mp (show -(Q vP) * (b₂ * a₁ - b₁ * a₂) ^ 2 = 0 by
            linear_combination b₁ * b₂ * hxy - b₂ ^ 2 * hQx - b₁ ^ 2 * hQy)).resolve_left
              (neg_ne_zero.mpr hPQ)
        have hbc : b₂ * c₁ = b₁ * c₂ := sub_eq_zero.mp <|
          (mul_eq_zero.mp (show b₁ * b₂ * (b₂ * c₁ - b₁ * c₂) = 0 by
            linear_combination b₂ ^ 2 * hQx - b₁ ^ 2 * hQy -
              Q vP * (b₂ * a₁ + b₁ * a₂) * (sub_eq_zero.mpr hab))).resolve_left
                (mul_ne_zero hb₁ hb₂)
        have hvec : b₂ • x.rep = b₁ • y.rep := by
          rw [hx_eq, hy_eq]; simp only [smul_add, smul_smul, hab, hbc, mul_comm b₂ b₁]
        exact hne <| by
          rw [← x.mk_rep, ← y.mk_rep, mk_eq_mk_iff']
          exact ⟨b₁ / b₂, by rw [div_eq_mul_inv, mul_comm, mul_smul, ← hvec, inv_smul_smul₀ hb₂]⟩
  let cMap : F → ℙ F V := fun a ↦
    mk F (a • vP + (1 : F) • v₁ + (-(a ^ 2 * Q vP)) • v₂) (fun h ↦ one_ne_zero (hlin a 1 _ h).2.1)
  have hcMap_inj : Function.Injective cMap := fun a₁ a₂ h ↦ by
    obtain ⟨u, hu⟩ := (mk_eq_mk_iff F _ _ _ _).mp h
    have hl := hlin ((u : F) * a₂ - a₁) ((u : F) - 1)
      ((u : F) * -(a₂ ^ 2 * Q vP) - -(a₁ ^ 2 * Q vP)) (by
        have hu' : (u : F) • (a₂ • vP + (1 : F) • v₁ + (-(a₂ ^ 2 * Q vP)) • v₂) -
            (a₁ • vP + (1 : F) • v₁ + (-(a₁ ^ 2 * Q vP)) • v₂) = 0 := by
          rw [← Units.smul_def, hu, sub_self]
        convert hu' using 1; module)
    rw [sub_eq_zero.mp hl.2.1, one_mul, sub_eq_zero] at hl; exact hl.1.symm
  have hP₂_not_range : P₂ ∉ Set.range cMap := fun ⟨a, ha⟩ ↦ by
    obtain ⟨u, hu⟩ := (mk_eq_mk_iff F _ _ _ _).mp (hP₂ ▸ ha)
    exact neg_ne_zero.mpr one_ne_zero (hlin (-a) (-1) ((u : F) - -(a ^ 2 * Q vP)) (by
      have hu' : (u : F) • v₂ - (a • vP + (1 : F) • v₁ + (-(a ^ 2 * Q vP)) • v₂) = 0 := by
        rw [← Units.smul_def, hu, sub_self]
      convert hu' using 1; module)).2.1
  have hP₁C' : P₁ ∈ C' := ⟨hP₁ ▸ (Submodule.mk_mem_projectivization_iff πPerp hv₁0).mpr
    (hπPerp ▸ Submodule.mem_sup_right (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self v₁))), hP₁ ▸ (mk_mem_projectiveQuadric_iff hv₁0).mpr hv₁Q⟩
  have hP₂C' : P₂ ∈ C' := ⟨hP₂ ▸ (Submodule.mk_mem_projectivization_iff πPerp hv₂0).mpr
    (hπPerp ▸ Submodule.mem_sup_right (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self v₂))), hP₂ ▸ (mk_mem_projectiveQuadric_iff hv₂0).mpr hv₂Q⟩
  have hC'_eq : C' = insert P₂ (Set.range cMap) := by
    ext x; constructor
    · intro hx
      obtain ⟨a, b, c, hx_eq⟩ := hdecomp x.rep (rep_mem_of_mem_proj hx.1)
      have hQx : a ^ 2 * Q vP + b * c = 0 := by
        rw [← hQ, ← hx_eq]; exact mem_projectiveQuadric_iff_rep.mp hx.2
      by_cases hb : b = 0
      · subst hb
        have ha : a = 0 :=
          sq_eq_zero_iff.mp ((mul_eq_zero.mp (by simpa using hQx)).resolve_right hPQ)
        subst ha
        have hc : c ≠ 0 := fun hc0 ↦ x.rep_ne_zero (by simp [hx_eq, hc0])
        exact Or.inl <| by
          rw [← x.mk_rep, ← hP₂, mk_eq_mk_iff]
          exact ⟨Units.mk0 c hc, by rw [hx_eq]; simp [Units.smul_def]⟩
      · refine Or.inr ⟨a / b, ?_⟩
        rw [← x.mk_rep, mk_eq_mk_iff]
        refine ⟨Units.mk0 b⁻¹ (inv_ne_zero hb), ?_⟩
        have hc_eq : b⁻¹ * c = -((a / b) ^ 2 * Q vP) := by field_simp [hb]; linear_combination hQx
        rw [hx_eq]
        simp only [Units.smul_def, Units.val_mk0, smul_add, smul_smul, inv_mul_cancel₀ hb, hc_eq]
        rw [div_eq_mul_inv, mul_comm a b⁻¹]
    · rintro (rfl | ⟨a, rfl⟩)
      · exact hP₂C'
      · refine ⟨(Submodule.mk_mem_projectivization_iff πPerp _).mpr ?_,
          (mk_mem_projectiveQuadric_iff _).mpr (by rw [hQ]; ring)⟩
        rw [← hπPerp, P.submodule_eq]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self vP)))
          (Submodule.mem_sup_right (Submodule.mem_sup_left
            (Submodule.smul_mem _ 1 (Submodule.mem_span_singleton_self v₁)))))
          (Submodule.mem_sup_right (Submodule.mem_sup_right
            (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₂))))
  refine ⟨hC'_ovoid, hP₁C', hP₂C', ?_⟩
  rw [hC'_eq, Set.ncard_insert_of_notMem hP₂_not_range (Set.toFinite _),
    Set.ncard_range_of_injective hcMap_inj]

private lemma cp_generators_section {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V}
    {S S' : Submodule F V} (hS'_dim : Module.finrank F S' = 4)
    {P P₁ P₂ : ℙ F V} (hPS : P ∈ S.projectivization) (hP₁₂ : P₁ ≠ P₂)
    (hS'_le : S' ≤ LinearMap.BilinForm.orthogonal Q.polarBilin P.submodule)
    (hH_dim : Module.finrank F (LinearMap.BilinForm.orthogonal Q.polarBilin P.submodule) = 5)
    (hP₁ : P₁ ∈ ((LinearMap.BilinForm.orthogonal Q.polarBilin S).projectivization : Set (ℙ F V)) ∩
      projectiveQuadric Q)
    (hP₂ : P₂ ∈ ((LinearMap.BilinForm.orthogonal Q.polarBilin S).projectivization : Set (ℙ F V)) ∩
      projectiveQuadric Q)
    (hSℓ_disj : Disjoint S (LinearMap.BilinForm.orthogonal Q.polarBilin S))
    (hS'ℓ : Disjoint ((S' ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin S).projectivization :
      Set (ℙ F V)) (projectiveQuadric Q))
    (hS'π : Disjoint ((S' ⊓ (LinearMap.BilinForm.orthogonal Q.polarBilin P.submodule ⊓
      S)).projectivization : Set (ℙ F V)) (projectiveQuadric Q)) :
    let H := LinearMap.BilinForm.orthogonal Q.polarBilin P.submodule
    let π := H ⊓ S
    let C : Set (ℙ F V) := (π.projectivization : Set (ℙ F V)) ∩ projectiveQuadric Q
    let B : Set (ℙ F V) := {x ∈ (S'.projectivization : Set (ℙ F V)) |
      ∃ c ∈ C, x ∈ joinLine P₁ c ∨ x ∈ joinLine P₂ c}
    B ⊆ (S'.projectivization : Set (ℙ F V)) ∩ projectiveQuadric Q ∧
    (∀ (i : Bool) {c : ℙ F V}, c ∈ C → ∀ {x : ℙ F V}, x ∈ S'.projectivization →
      x ∈ joinLine (cond i P₂ P₁) c →
        ∃ α β : F, α ≠ 0 ∧ β ≠ 0 ∧ x.rep = α • (cond i P₂ P₁).rep + β • c.rep) ∧
    B.ncard = 2 * C.ncard := by
  classical
  intro H π C B
  set ℓ := LinearMap.BilinForm.orthogonal Q.polarBilin S
  have hPi_mem : ∀ i : Bool, cond i P₂ P₁ ∈ (ℓ.projectivization : Set (ℙ F V)) ∩
      projectiveQuadric Q := fun i ↦ by cases i <;> assumption
  have hPi_ne_c : ∀ (i : Bool) {c : ℙ F V}, c ∈ C → cond i P₂ P₁ ≠ c := fun i c hc heq ↦ by
    have hS_mem : c ∈ S.projectivization := (Submodule.projectivization.monotone inf_le_right) hc.1
    rw [← heq] at hS_mem
    exact (cond i P₂ P₁).rep_ne_zero (Submodule.disjoint_def.mp hSℓ_disj _
      (rep_mem_of_mem_proj hS_mem) (rep_mem_of_mem_proj (hPi_mem i).1))
  have hPi_H : ∀ i : Bool, cond i P₂ P₁ ∈ H.projectivization := fun i ↦
    (Submodule.mem_projectivization_iff_submodule_le H _).mpr fun x hx ↦
      LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy ↦
        (LinearMap.BilinForm.mem_orthogonal_iff.mp
          ((Submodule.mem_projectivization_iff_submodule_le ℓ _).mp (hPi_mem i).1 hx))
          y ((Submodule.mem_projectivization_iff_submodule_le S P).mp hPS hy)
  have hB_sub : B ⊆ (S'.projectivization : Set (ℙ F V)) ∩ projectiveQuadric Q := by
    rintro x ⟨hxS', c, hcC, hxL⟩
    refine ⟨hxS', ?_⟩
    have hcS : c.rep ∈ S :=
      rep_mem_of_mem_proj ((Submodule.projectivization.monotone inf_le_right) hcC.1)
    rcases hxL with hx1 | hx2
    · exact ((joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hP₁.2 hcC.2).mpr
        (arePolarOrthogonal_symm (arePolarOrthogonal_iff_rep.mpr
          ((LinearMap.BilinForm.mem_orthogonal_iff.mp (rep_mem_of_mem_proj hP₁.1)) c.rep hcS)))) hx1
    · exact ((joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hP₂.2 hcC.2).mpr
        (arePolarOrthogonal_symm (arePolarOrthogonal_iff_rep.mpr
          ((LinearMap.BilinForm.mem_orthogonal_iff.mp (rep_mem_of_mem_proj hP₂.1)) c.rep hcS)))) hx2
  have hdecomp : ∀ (i : Bool) {c : ℙ F V}, c ∈ C → ∀ {x : ℙ F V}, x ∈ S'.projectivization →
      x ∈ joinLine (cond i P₂ P₁) c →
        ∃ α β : F, α ≠ 0 ∧ β ≠ 0 ∧ x.rep = α • (cond i P₂ P₁).rep + β • c.rep := by
    intro i c hcC x hxS' hxL
    set Pi := cond i P₂ P₁
    have hxQ : x ∈ projectiveQuadric Q :=
      (hB_sub ⟨hxS', c, hcC, by
        cases i with | false => exact Or.inl hxL | true => exact Or.inr hxL⟩).2
    have hxm : x.rep ∈ Pi.submodule ⊔ c.submodule := by
      rw [← submodule_joinLine]
      exact (Subspace.mem_submodule_iff _ x.rep_ne_zero).mpr (by rwa [x.mk_rep])
    rw [Pi.submodule_eq, c.submodule_eq] at hxm
    obtain ⟨_, hu, _, hw, hsum⟩ := Submodule.mem_sup.mp hxm
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hα : α ≠ 0 := fun h0 ↦ by
      subst h0; simp only [zero_smul, zero_add] at hsum
      exact Set.disjoint_left.mp hS'π (mem_proj_of_rep_mem
        ⟨rep_mem_of_mem_proj hxS', hsum ▸ π.smul_mem β (rep_mem_of_mem_proj hcC.1)⟩) hxQ
    have hβ : β ≠ 0 := fun h0 ↦ by
      subst h0; simp only [zero_smul, add_zero] at hsum
      exact Set.disjoint_left.mp hS'ℓ (mem_proj_of_rep_mem
        ⟨rep_mem_of_mem_proj hxS', hsum ▸ ℓ.smul_mem α (rep_mem_of_mem_proj (hPi_mem i).1)⟩) hxQ
    exact ⟨α, β, hα, hβ, hsum.symm⟩
  have hEU : ∀ (i : Bool) (c : C),
      ∃! x : ℙ F V, x ∈ S'.projectivization ∧ x ∈ joinLine (cond i P₂ P₁) c.1 := by
    intro i c
    set Pi := cond i P₂ P₁
    set L : Submodule F V := (joinLine Pi c.1).submodule
    have hL_dim : Module.finrank F L = 2 :=
      finrank_submodule_joinLine_eq_two_iff.mpr (hPi_ne_c i c.2)
    have hL_le_H : L ≤ H := by
      rw [show L = Pi.submodule ⊔ c.1.submodule from submodule_joinLine Pi c.1]
      exact sup_le ((Submodule.mem_projectivization_iff_submodule_le H Pi).mp (hPi_H i))
        (le_trans ((Submodule.mem_projectivization_iff_submodule_le π c.1).mp c.2.1) inf_le_left)
    have hL_not_le : ¬ L ≤ S' := fun hle ↦
      Set.disjoint_left.mp hS'ℓ (mem_proj_of_rep_mem
        ⟨hle (by rw [show L = Pi.submodule ⊔ c.1.submodule from submodule_joinLine Pi c.1]
                 exact Submodule.mem_sup_left
                   (Pi.submodule_eq ▸ Submodule.mem_span_singleton_self Pi.rep)),
          rep_mem_of_mem_proj (hPi_mem i).1⟩) (hPi_mem i).2
    have hinf_one : Module.finrank F (L ⊓ S' : Submodule F V) = 1 := by
      have hg := Submodule.finrank_sup_add_finrank_inf_eq L S'
      have hsup : Module.finrank F (L ⊔ S' : Submodule F V) ≤ 5 :=
        hH_dim ▸ Submodule.finrank_mono (sup_le hL_le_H hS'_le)
      have hlt : Module.finrank F (L ⊓ S' : Submodule F V) < 2 :=
        hL_dim ▸ Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne inf_le_left fun heq ↦ hL_not_le (inf_eq_left.mp heq))
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := L ⊓ S') (fun hb ↦ by rw [hb, finrank_bot] at hinf_one; omega)
    refine ⟨mk F v hv0, ⟨(Submodule.mk_mem_projectivization_iff S' hv0).mpr hv.2,
      (Subspace.mem_submodule_iff (joinLine Pi c.1) hv0).mp hv.1⟩, fun y ⟨hyS', hyL⟩ ↦ ?_⟩
    have hy_le : y.submodule ≤ L ⊓ S' := le_inf
      (by rw [y.submodule_eq, Submodule.span_singleton_le_iff_mem]
          exact (Subspace.mem_submodule_iff _ y.rep_ne_zero).mpr (by rwa [y.mk_rep]))
      ((Submodule.mem_projectivization_iff_submodule_le S' y).mp hyS')
    have hv_le : (mk F v hv0).submodule ≤ L ⊓ S' := by
      rw [submodule_mk]; exact (Submodule.span_singleton_le_iff_mem v _).mpr hv
    exact submodule_injective <|
      (Submodule.eq_of_le_of_finrank_eq hy_le (by rw [y.finrank_submodule, hinf_one])).trans
        (Submodule.eq_of_le_of_finrank_eq hv_le
          (by rw [(mk F v hv0).finrank_submodule, hinf_one])).symm
  let bMap : Bool × C → ℙ F V := fun p ↦ (hEU p.1 p.2).choose
  have hbMap_spec : ∀ p : Bool × C,
      bMap p ∈ S'.projectivization ∧ bMap p ∈ joinLine (cond p.1 P₂ P₁) p.2.1 :=
    fun p ↦ (hEU p.1 p.2).choose_spec.1
  have hbMap_range : Set.range bMap = B := by
    ext x; constructor
    · rintro ⟨⟨i, c⟩, rfl⟩
      refine ⟨(hbMap_spec (i, c)).1, c.1, c.2, ?_⟩
      cases i with
      | false => exact Or.inl (hbMap_spec (false, c)).2
      | true => exact Or.inr (hbMap_spec (true, c)).2
    · rintro ⟨hxS', c, hcC, hx1 | hx2⟩
      · exact ⟨(false, ⟨c, hcC⟩), ((hEU false ⟨c, hcC⟩).choose_spec.2 x ⟨hxS', hx1⟩).symm⟩
      · exact ⟨(true, ⟨c, hcC⟩), ((hEU true ⟨c, hcC⟩).choose_spec.2 x ⟨hxS', hx2⟩).symm⟩
  have hbMap_inj : Function.Injective bMap := by
    rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ heq
    obtain ⟨α₁, β₁, hα₁, hβ₁, h1⟩ :=
      hdecomp i₁ c₁.2 (hbMap_spec (i₁, c₁)).1 (hbMap_spec (i₁, c₁)).2
    obtain ⟨α₂, β₂, hα₂, hβ₂, h2⟩ :=
      hdecomp i₂ c₂.2 (hbMap_spec (i₂, c₂)).1 (hbMap_spec (i₂, c₂)).2
    rw [heq] at h1
    have hdiff : α₁ • (cond i₁ P₂ P₁).rep - α₂ • (cond i₂ P₂ P₁).rep =
        β₂ • c₂.1.rep - β₁ • c₁.1.rep := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm (β₂ • _), ← h1, ← h2]
    have h0ℓ : α₁ • (cond i₁ P₂ P₁).rep = α₂ • (cond i₂ P₂ P₁).rep :=
      sub_eq_zero.mp (Submodule.disjoint_def.mp hSℓ_disj _
        (hdiff ▸ S.sub_mem (S.smul_mem _ (rep_mem_of_mem_proj
          ((Submodule.projectivization.monotone inf_le_right) c₂.2.1)))
          (S.smul_mem _ (rep_mem_of_mem_proj
            ((Submodule.projectivization.monotone inf_le_right) c₁.2.1))))
        (ℓ.sub_mem (ℓ.smul_mem _ (rep_mem_of_mem_proj (hPi_mem i₁).1))
          (ℓ.smul_mem _ (rep_mem_of_mem_proj (hPi_mem i₂).1))))
    have h0S : β₁ • c₁.1.rep = β₂ • c₂.1.rep :=
      (sub_eq_zero.mp (hdiff.symm.trans (sub_eq_zero.mpr h0ℓ))).symm
    have hi : i₁ = i₂ := by
      have heqP : cond i₁ P₂ P₁ = cond i₂ P₂ P₁ := by
        rw [← (cond i₁ P₂ P₁).mk_rep, ← (cond i₂ P₂ P₁).mk_rep, mk_eq_mk_iff']
        exact ⟨α₂ / α₁, by rw [div_eq_mul_inv, mul_comm, mul_smul, ← h0ℓ, inv_smul_smul₀ hα₁]⟩
      cases i₁ <;> cases i₂ <;> first | rfl | exact absurd heqP hP₁₂ | exact absurd heqP hP₁₂.symm
    have hc : c₁ = c₂ := Subtype.ext <| by
      rw [← c₁.1.mk_rep, ← c₂.1.mk_rep, mk_eq_mk_iff']
      exact ⟨β₂ / β₁, by rw [div_eq_mul_inv, mul_comm, mul_smul, ← h0S, inv_smul_smul₀ hβ₁]⟩
    exact Prod.ext hi hc
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  refine ⟨hB_sub, hdecomp, ?_⟩
  rw [← hbMap_range, Set.ncard_range_of_injective hbMap_inj, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_coe_set_eq]

/-- **Cossidente–Pavese theorem**: over any finite field `F` of cardinality `q` (in arbitrary
characteristic) and any 6-dimensional quadratic space `(V, Q)` whose polar form has trivial kernel,
the Cossidente–Pavese configuration `(S, S', P, P₁, P₂)` produces an explicit partial ovoid
`cossidentePaveseSet Q S S' P P₁ P₂` of cardinality `(q + 1) ^ 2`. -/
theorem cossidentePavese_partialOvoid
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {Q : QuadraticForm F V} (hdim : Module.finrank F V = 6) (hker : LinearMap.ker Q.polarBilin = ⊥)
    {S S' : Submodule F V} (hS_dim : Module.finrank F S = 4) (hS'_dim : Module.finrank F S' = 4)
    (hS_ovoid : IsPartialOvoid Q ((S.projectivization : Set (ℙ F V)) ∩ projectiveQuadric Q))
    (hS_card : ((S.projectivization : Set (ℙ F V)) ∩ projectiveQuadric Q).ncard =
      Nat.card F ^ 2 + 1)
    (hS'_ovoid : IsPartialOvoid Q ((S'.projectivization : Set (ℙ F V)) ∩ projectiveQuadric Q))
    {P : ℙ F V} (hPS : P ∈ S.projectivization) (hPQ : P ∉ projectiveQuadric Q)
    (hS'_le : S' ≤ LinearMap.BilinForm.orthogonal Q.polarBilin P.submodule)
    (hC_card : (((LinearMap.BilinForm.orthogonal Q.polarBilin P.submodule ⊓ S).projectivization :
      Set (ℙ F V)) ∩ projectiveQuadric Q).ncard = Nat.card F + 1)
    {P₁ P₂ : ℙ F V} (hP₁₂ : P₁ ≠ P₂)
    (hℓQ : ((LinearMap.BilinForm.orthogonal Q.polarBilin S).projectivization : Set (ℙ F V)) ∩
      projectiveQuadric Q = {P₁, P₂})
    (hS'ℓ : Disjoint ((S' ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin S).projectivization :
      Set (ℙ F V)) (projectiveQuadric Q))
    (hS'π : Disjoint ((S' ⊓ (LinearMap.BilinForm.orthogonal Q.polarBilin P.submodule ⊓
      S)).projectivization : Set (ℙ F V)) (projectiveQuadric Q)) :
    IsPartialOvoid Q (cossidentePaveseSet Q S S' P P₁ P₂) ∧
      (cossidentePaveseSet Q S S' P P₁ P₂).ncard = (Nat.card F + 1) ^ 2 := by
  classical
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  set q := Nat.card F
  have hq2 : 2 ≤ q := by
    have : Fintype F := Fintype.ofFinite F
    rw [show q = Fintype.card F from Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  set H := LinearMap.BilinForm.orthogonal Q.polarBilin P.submodule
  set π := H ⊓ S
  set ℓ := LinearMap.BilinForm.orthogonal Q.polarBilin S
  set πPerp := LinearMap.BilinForm.orthogonal Q.polarBilin π
  set C : Set (ℙ F V) := (π.projectivization : Set (ℙ F V)) ∩ projectiveQuadric Q
  set C' : Set (ℙ F V) := (πPerp.projectivization : Set (ℙ F V)) ∩ projectiveQuadric Q
  set A : Set (ℙ F V) := ((S.projectivization : Set (ℙ F V)) ∩ projectiveQuadric Q) \ C
  set D : Set (ℙ F V) := C' \ {P₁, P₂}
  set B : Set (ℙ F V) := {x ∈ (S'.projectivization : Set (ℙ F V)) |
    ∃ c ∈ C, x ∈ joinLine P₁ c ∨ x ∈ joinLine P₂ c}
  obtain ⟨v₁, v₂, hv₁0, hv₂0, hP₁_mk, hP₂_mk, hv₁Q, hv₂Q, hpol12, hv₁ℓ, hv₂ℓ, hℓ_span,
    hSℓ_disj, hπPerp_eq⟩ := cp_hyperbolic_secant hdim hker hS_dim hPS hP₁₂ hℓQ
  have hP₁ : P₁ ∈ (ℓ.projectivization : Set (ℙ F V)) ∩ projectiveQuadric Q :=
    hℓQ ▸ Set.mem_insert P₁ {P₂}
  have hP₂ : P₂ ∈ (ℓ.projectivization : Set (ℙ F V)) ∩ projectiveQuadric Q :=
    hℓQ ▸ Set.mem_insert_of_mem P₁ rfl
  have hH_dim : Module.finrank F H = 5 := by
    have h := finrank_add_finrank_orthogonal_polarBilin hker P.submodule
    change Module.finrank F P.submodule + Module.finrank F H = Module.finrank F V at h
    rw [P.finrank_submodule] at h; omega
  obtain ⟨hC'_ovoid, hP₁C', hP₂C', hC'_card⟩ := cp_polarPlane_conic hv₁0 hv₂0 hP₁_mk hP₂_mk
    (fun h ↦ hPQ (mem_projectiveQuadric_iff_rep.mpr h)) hv₁Q hv₂Q hpol12
    ((LinearMap.BilinForm.mem_orthogonal_iff.mp hv₁ℓ) P.rep (rep_mem_of_mem_proj hPS))
    ((LinearMap.BilinForm.mem_orthogonal_iff.mp hv₂ℓ) P.rep (rep_mem_of_mem_proj hPS))
    (hℓ_span.symm ▸
      hSℓ_disj.mono_left ((Submodule.mem_projectivization_iff_submodule_le S P).mp hPS))
    (hℓ_span.symm ▸ hπPerp_eq)
  obtain ⟨hB_sub, hbMap_decomp, hB_card⟩ := cp_generators_section hS'_dim hPS hP₁₂ hS'_le hH_dim
    hP₁ hP₂ hSℓ_disj hS'ℓ hS'π
  have hAD : ∀ a ∈ A, ∀ d ∈ D, ¬ ArePolarOrthogonal Q a d := fun a ha d hd hpol ↦ by
    have hd_mem : d.rep ∈ P.submodule ⊔ ℓ := hπPerp_eq.symm ▸ rep_mem_of_mem_proj hd.1.1
    obtain ⟨uP, huP, uℓ, huℓ, hd_eq⟩ := Submodule.mem_sup.mp hd_mem
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp (P.submodule_eq ▸ huP)
    have hα : α ≠ 0 := fun h0 ↦ by
      subst h0; simp only [zero_smul, zero_add] at hd_eq
      exact hd.2 (hℓQ ▸ ⟨mem_proj_of_rep_mem (hd_eq ▸ huℓ), hd.1.2⟩)
    have haS : a.rep ∈ S := rep_mem_of_mem_proj ha.1.1
    have hpolℓ : QuadraticMap.polar Q a.rep uℓ = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.mp huℓ) a.rep haS
    have hpolP : QuadraticMap.polar Q a.rep P.rep = 0 := by
      have h := arePolarOrthogonal_iff_rep.mp hpol
      rw [← hd_eq, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hpolℓ, add_zero,
        smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hα
    exact ha.2 ⟨mem_proj_of_rep_mem ⟨LinearMap.BilinForm.mem_orthogonal_iff.mpr fun u hu ↦ by
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (P.submodule_eq ▸ hu)
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_comm, hpolP, smul_zero], haS⟩, ha.1.2⟩
  have hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ ArePolarOrthogonal Q a b := fun a ha b hb hpol ↦ by
    rcases hb with ⟨hbS', c, hcC, hbL⟩
    obtain ⟨i, hbi⟩ : ∃ i : Bool, b ∈ joinLine (cond i P₂ P₁) c :=
      hbL.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
    obtain ⟨α, β, _, hβ, hb_eq⟩ := hbMap_decomp i hcC hbS' hbi
    have hPiℓ : (cond i P₂ P₁).rep ∈ ℓ := by
      cases i with
      | false => exact rep_mem_of_mem_proj hP₁.1
      | true => exact rep_mem_of_mem_proj hP₂.1
    have hpolP : QuadraticMap.polar Q a.rep (cond i P₂ P₁).rep = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.mp hPiℓ) a.rep (rep_mem_of_mem_proj ha.1.1)
    have hpolc : QuadraticMap.polar Q a.rep c.rep = 0 := by
      have h := arePolarOrthogonal_iff_rep.mp hpol
      rw [hb_eq, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_smul_right, hpolP, smul_zero, zero_add, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hβ
    have hac : a = c := by_contra fun hne ↦
      hS_ovoid.2 a ha.1 c ⟨(Submodule.projectivization.monotone inf_le_right) hcC.1, hcC.2⟩ hne
        (arePolarOrthogonal_iff_rep.mpr hpolc)
    exact ha.2 (hac ▸ hcC)
  have hDB : ∀ d ∈ D, ∀ b ∈ B, ¬ ArePolarOrthogonal Q d b := fun d hd b hb hpol ↦ by
    rcases hb with ⟨hbS', c, hcC, hbL⟩
    obtain ⟨i, hbi⟩ : ∃ i : Bool, b ∈ joinLine (cond i P₂ P₁) c :=
      hbL.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
    obtain ⟨α, β, hα, _, hb_eq⟩ := hbMap_decomp i hcC hbS' hbi
    have hpolc : QuadraticMap.polar Q d.rep c.rep = 0 := by
      rw [QuadraticMap.polar_comm]
      exact (LinearMap.BilinForm.mem_orthogonal_iff.mp (rep_mem_of_mem_proj hd.1.1))
        c.rep (rep_mem_of_mem_proj hcC.1)
    have hpolP : QuadraticMap.polar Q d.rep (cond i P₂ P₁).rep = 0 := by
      have h := arePolarOrthogonal_iff_rep.mp hpol
      rw [hb_eq, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_smul_right, hpolc, smul_zero, add_zero, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hα
    have hdi : d = cond i P₂ P₁ := by_contra fun hne ↦
      hC'_ovoid.2 d hd.1 _ (by cases i with | false => exact hP₁C' | true => exact hP₂C') hne
        (arePolarOrthogonal_iff_rep.mpr hpolP)
    refine hd.2 ?_; rw [hdi]
    cases i with
    | false => exact Set.mem_insert P₁ {P₂}
    | true => exact Set.mem_insert_of_mem P₁ rfl
  have hA_ovoid : IsPartialOvoid Q A := hS_ovoid.mono Set.sdiff_subset
  have hD_ovoid : IsPartialOvoid Q D := hC'_ovoid.mono Set.sdiff_subset
  have hB_ovoid : IsPartialOvoid Q B := hS'_ovoid.mono hB_sub
  refine ⟨⟨Set.union_subset (Set.union_subset hA_ovoid.1 hD_ovoid.1) hB_ovoid.1, ?_⟩, ?_⟩
  · rintro x ((hxA | hxD) | hxB) y ((hyA | hyD) | hyB) hne
    · exact hA_ovoid.2 x hxA y hyA hne
    · exact hAD x hxA y hyD
    · exact hAB x hxA y hyB
    · exact fun h ↦ hAD y hyA x hxD (arePolarOrthogonal_symm h)
    · exact hD_ovoid.2 x hxD y hyD hne
    · exact hDB x hxD y hyB
    · exact fun h ↦ hAB y hyA x hxB (arePolarOrthogonal_symm h)
    · exact fun h ↦ hDB y hyD x hxB (arePolarOrthogonal_symm h)
    · exact hB_ovoid.2 x hxB y hyB hne
  · have hdisj_AD : Disjoint A D := Set.disjoint_left.mpr fun x hxA hxD ↦
      hAD x hxA x hxD (arePolarOrthogonal_self_of_mem_projectiveQuadric (hA_ovoid.1 hxA))
    have hdisj_AB : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦
      hAB x hxA x hxB (arePolarOrthogonal_self_of_mem_projectiveQuadric (hA_ovoid.1 hxA))
    have hdisj_DB : Disjoint D B := Set.disjoint_left.mpr fun x hxD hxB ↦
      hDB x hxD x hxB (arePolarOrthogonal_self_of_mem_projectiveQuadric (hD_ovoid.1 hxD))
    have hA_card : A.ncard = q ^ 2 - q := by
      rw [Set.ncard_sdiff (Set.inter_subset_inter_left _ (Submodule.projectivization.monotone
        inf_le_right)) (Set.toFinite _), hS_card, hC_card]; omega
    have hD_card : D.ncard = q - 1 := by
      rw [Set.ncard_sdiff (Set.pair_subset hP₁C' hP₂C') (Set.toFinite _), hC'_card,
        Set.ncard_pair hP₁₂]; omega
    rw [cossidentePaveseSet_def,
      Set.ncard_union_eq (Disjoint.union_left hdisj_AB hdisj_DB) (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisj_AD (Set.toFinite _) (Set.toFinite _), hA_card, hD_card, hB_card,
      hC_card]
    have hq_le : q ≤ q ^ 2 := by nlinarith
    zify [hq_le, show 1 ≤ q by omega]; ring

end CossidentePaveseGeneral

end Projectivization
