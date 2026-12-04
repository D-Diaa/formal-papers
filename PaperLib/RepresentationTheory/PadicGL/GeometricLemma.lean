/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.PadicGL.OrbitFiltration
public import PaperLib.RepresentationTheory.SmoothAdmissible.CompactInduction.OpenSubgroup

import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Bernstein--Zelevinsky Geometric Lemma and Closed-Orbit Distinction

This module proves under standard Lean axioms Hom-space exactness along filtrations, closed-orbit
restriction
surjectivity and Frobenius reciprocity, and the finite-orbit Bernstein--Zelevinsky geometric lemma
filtration on $\mathrm{GL}_{a+b}(F)$ over any non-Archimedean local field $F$.

## Main declarations

* `PadicGL.precompIntertwining`, `PadicGL.precompHomSpace`,
  `PadicGL.homSpace_injective_of_surjective`, `PadicGL.isDistinguished_of_surjective_to_rep`,
  `PadicGL.isDistinguished_of_surjective_intertwining`, `PadicGL.homSpace_exact_injective`,
  `PadicGL.subrepComap`, `PadicGL.subrepInclusion`, `PadicGL.subrepQuotient`, `PadicGL.subrepMkQ`,
  `PadicGL.homSpace_exact_injective_subrep`,
  `PadicGL.exists_filtration_quotient_nontrivial_of_nontrivial`.
* `PadicGL.orbitStabilizerFrobeniusEquiv`,
  `PadicGL.exists_compact_mul_subgroupOf_twoBlockParabolic`,
  `PadicGL.restrictToClosedOrbitMap_surjective`, `PadicGL.closedOrbitFrobeniusEquiv`,
  `PadicGL.closedOrbit_restrict_and_frobenius`,
  `PadicGL.closedOrbit_distinguished_of_stabilizer_hom`.
* `PadicGL.orbitFiltrationSubquotientEquiv`, `PadicGL.orbitFiltrationFrobeniusEquiv`,
  `PadicGL.geometricLemma_filtration_hom`,
  `PadicGL.exists_orbit_stabilizer_hom_of_isTrivDistinguished`.
* `PadicGL.openSubgroupCompactSmoothIndHomEquiv`,
  `PadicGL.discrete_restrictToClosedOrbit_surjective`,
  `PadicGL.exists_nonclosed_subgroup_restrict_not_mem_compactSmoothInd`,
  `PadicGL.exists_twoBlockParabolic_modulus_sharpness`,
  `PadicGL.not_injective_precompIntertwining_of_nontrivial_quotient`.
-/

@[expose] public section

open MeasureTheory Filter Topology ValuativeRel
open scoped NNReal ENNReal Pointwise TensorProduct

namespace PadicGL

open PaperLib.ZelevinskyLanglands

universe u v w

/-! ### Section 1: standard Lean axioms Hom-space exactness, surjectivity, and filtrations -/

section HomExactness

variable {H V₁ V₂ V₃ : Type*} [Group H] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃]

/-- Precomposition by an $H$-equivariant linear map $r : \rho_1 \to \rho_2$ on
$\mathrm{Hom}_H(-, \chi)$. -/
def precompIntertwining {χ : H →* ℂ} {ρ₁ : Representation ℂ H V₁} {ρ₂ : Representation ℂ H V₂}
    (r : Representation.IntertwiningMap ρ₁ ρ₂) :
    Representation.IntertwiningMap ρ₂ (charRep χ) →ₗ[ℂ]
      Representation.IntertwiningMap ρ₁ (charRep χ) where
  toFun ℓ := ℓ.comp r
  map_add' _ _ := by apply Representation.IntertwiningMap.ext; ext v; rfl
  map_smul' _ _ := by apply Representation.IntertwiningMap.ext; ext v; rfl

lemma precompIntertwining_def {χ : H →* ℂ} {ρ₁ : Representation ℂ H V₁}
    {ρ₂ : Representation ℂ H V₂} (r : Representation.IntertwiningMap ρ₁ ρ₂)
    (ℓ : Representation.IntertwiningMap ρ₂ (charRep χ)) :
    precompIntertwining (χ := χ) r ℓ = ℓ.comp r := rfl

@[simp, grind =] lemma precompIntertwining_apply {χ : H →* ℂ} {ρ₁ : Representation ℂ H V₁}
    {ρ₂ : Representation ℂ H V₂} (r : Representation.IntertwiningMap ρ₁ ρ₂)
    (ℓ : Representation.IntertwiningMap ρ₂ (charRep χ)) (v : V₁) :
    precompIntertwining (χ := χ) r ℓ v = ℓ (r v) := rfl

/-- Precomposition by a surjective $H$-equivariant map is injective on $\mathrm{Hom}_H(-, \chi)$. -/
theorem homSpace_injective_of_surjective {χ : H →* ℂ} {ρ₁ : Representation ℂ H V₁}
    {ρ₂ : Representation ℂ H V₂} {r : Representation.IntertwiningMap ρ₁ ρ₂}
    (hr : Function.Surjective r) : Function.Injective (precompIntertwining (χ := χ) r) := by
  intro ℓ₁ ℓ₂ hEq
  apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro w
  obtain ⟨v, rfl⟩ := hr w; exact DFunLike.congr_fun hEq v

/-- Left-exactness of $\mathrm{Hom}_H(-, \chi)$: for an exact sequence
$A \xrightarrow{i} B \xrightarrow{q} C \to 0$ of $H$-representations with
$\mathrm{Hom}_H(C, \chi) = 0$, precomposition by $i$ is injective. -/
theorem homSpace_exact_injective {χ : H →* ℂ}
    {ρA : Representation ℂ H V₁} {ρB : Representation ℂ H V₂} {ρC : Representation ℂ H V₃}
    (i : Representation.IntertwiningMap ρA ρB) (q : Representation.IntertwiningMap ρB ρC)
    (hq : Function.Surjective q) (hexact : ∀ b : V₂, q b = 0 → ∃ a : V₁, i a = b)
    (hC : Subsingleton (Representation.IntertwiningMap ρC (charRep χ))) :
    Function.Injective (precompIntertwining (χ := χ) i) := by
  classical
  intro ℓ₁ ℓ₂ hEq
  let ℓ : Representation.IntertwiningMap ρB (charRep χ) := ℓ₁ - ℓ₂
  have hℓi : ∀ a : V₁, ℓ (i a) = 0 := fun a ↦
    sub_eq_zero.mpr (DFunLike.congr_fun hEq a)
  have hwd : ∀ b₁ b₂ : V₂, q b₁ = q b₂ → ℓ b₁ = ℓ b₂ := fun b₁ b₂ hqEq ↦ by
    obtain ⟨a, ha⟩ := hexact (b₁ - b₂) (by rw [map_sub, hqEq, sub_self])
    exact sub_eq_zero.mp (by simpa [map_sub] using show ℓ (b₁ - b₂) = 0 by rw [← ha, hℓi a])
  let ψ : Representation.IntertwiningMap ρC (charRep χ) :=
    { toLinearMap :=
        { toFun c := ℓ (hq c).choose
          map_add' c₁ c₂ := by
            have hq_eq : q (hq (c₁ + c₂)).choose = q ((hq c₁).choose + (hq c₂).choose) := by
              rw [map_add, (hq (c₁ + c₂)).choose_spec, (hq c₁).choose_spec, (hq c₂).choose_spec]
            exact (hwd _ _ hq_eq).trans (map_add _ _ _)
          map_smul' z c := by
            have hq_eq : q (hq (z • c)).choose = q (z • (hq c).choose) := by
              rw [map_smul, (hq (z • c)).choose_spec, (hq c).choose_spec]
            exact (hwd _ _ hq_eq).trans (map_smul _ _ _) }
      isIntertwining' h := LinearMap.ext fun c ↦ by
        change ℓ (hq (ρC h c)).choose = charRep χ h (ℓ (hq c).choose)
        have hq_eq : q (hq (ρC h c)).choose = q (ρB h (hq c).choose) := by
          rw [(hq (ρC h c)).choose_spec, Representation.IntertwiningMap.isIntertwining ρB ρC q h,
            (hq c).choose_spec]
        rw [hwd _ _ hq_eq, Representation.IntertwiningMap.isIntertwining ρB (charRep χ) ℓ h] }
  have hψ0 : ψ = 0 := hC.elim ψ 0
  apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro b
  have hb : ℓ b = ψ (q b) := hwd b (hq (q b)).choose (hq (q b)).choose_spec.symm
  have h0 : ℓ b = 0 := by rw [hb, hψ0]; rfl
  exact sub_eq_zero.mp h0

/-- Precomposition by an $H$-equivariant map between restrictions of $G$-representations. -/
def precompHomSpace {G : Type*} [Group G] {K : Subgroup G} {χ : K →* ℂ}
    {π₁ : Representation ℂ G V₁} {π₂ : Representation ℂ G V₂}
    (r : Representation.IntertwiningMap (π₁.comp K.subtype) (π₂.comp K.subtype)) :
    HomSpace K π₂ χ →ₗ[ℂ] HomSpace K π₁ χ := precompIntertwining (χ := χ) r

lemma precompHomSpace_def {G : Type*} [Group G] {K : Subgroup G} {χ : K →* ℂ}
    {π₁ : Representation ℂ G V₁} {π₂ : Representation ℂ G V₂}
    (r : Representation.IntertwiningMap (π₁.comp K.subtype) (π₂.comp K.subtype))
    (ℓ : HomSpace K π₂ χ) : precompHomSpace r ℓ = ℓ.comp r := rfl

@[simp, grind =] lemma precompHomSpace_apply {G : Type*} [Group G] {K : Subgroup G} {χ : K →* ℂ}
    {π₁ : Representation ℂ G V₁} {π₂ : Representation ℂ G V₂}
    (r : Representation.IntertwiningMap (π₁.comp K.subtype) (π₂.comp K.subtype))
    (ℓ : HomSpace K π₂ χ) (v : V₁) : precompHomSpace r ℓ v = ℓ (r v) := rfl

/-- If $r : \pi|_K \to \tau$ is a surjective $K$-equivariant map and
$\mathrm{Hom}_K(\tau, \chi) \neq 0$, then $\pi$ is $(K, \chi)$-distinguished. -/
theorem isDistinguished_of_surjective_to_rep {G : Type*} [Group G] {K : Subgroup G}
    {χ : K →* ℂ} {π : Representation ℂ G V₁} {τ : Representation ℂ K V₂}
    (r : Representation.IntertwiningMap (π.comp K.subtype) τ) (hr : Function.Surjective r)
    (hτ : Nontrivial (Representation.IntertwiningMap τ (charRep χ))) :
    IsDistinguished K χ π := (homSpace_injective_of_surjective (χ := χ) hr).nontrivial

/-- If $r : \pi_1|_K \to \pi_2|_K$ is a surjective $K$-equivariant map and $\pi_2$ is
$(K, \chi)$-distinguished, then $\pi_1$ is $(K, \chi)$-distinguished. -/
theorem isDistinguished_of_surjective_intertwining {G : Type*} [Group G] {K : Subgroup G}
    {χ : K →* ℂ} {π₁ : Representation ℂ G V₁} {π₂ : Representation ℂ G V₂}
    (r : Representation.IntertwiningMap (π₁.comp K.subtype) (π₂.comp K.subtype))
    (hr : Function.Surjective r) (h₂ : IsDistinguished K χ π₂) :
    IsDistinguished K χ π₁ := isDistinguished_of_surjective_to_rep r hr h₂

/-- Pullback of a subrepresentation $W_1$ inside $W_2$. -/
def subrepComap {ρ : Representation ℂ H V₁} (W₁ W₂ : Subrepresentation ρ) :
    Subrepresentation W₂.toRepresentation where
  toSubmodule := W₁.toSubmodule.comap W₂.toSubmodule.subtype
  apply_mem_toSubmodule g _ hv := W₁.apply_mem_toSubmodule g hv

lemma subrepComap_def {ρ : Representation ℂ H V₁} (W₁ W₂ : Subrepresentation ρ) :
    (subrepComap W₁ W₂).toSubmodule = W₁.toSubmodule.comap W₂.toSubmodule.subtype := rfl

@[simp, grind =] lemma mem_subrepComap_iff {ρ : Representation ℂ H V₁}
    {W₁ W₂ : Subrepresentation ρ} {v : W₂.toSubmodule} :
    v ∈ subrepComap W₁ W₂ ↔ (v : V₁) ∈ W₁ := Iff.rfl

/-- Canonical $H$-equivariant inclusion $W_1 \hookrightarrow W_2$ for $W_1 \le W_2$. -/
def subrepInclusion {ρ : Representation ℂ H V₁} {W₁ W₂ : Subrepresentation ρ} (h : W₁ ≤ W₂) :
    Representation.IntertwiningMap W₁.toRepresentation W₂.toRepresentation where
  toLinearMap := Submodule.inclusion h
  isIntertwining' _ := LinearMap.ext fun _ ↦ Subtype.ext rfl

@[simp, grind =] lemma coe_subrepInclusion_apply {ρ : Representation ℂ H V₁}
    {W₁ W₂ : Subrepresentation ρ} (h : W₁ ≤ W₂) (v : W₁.toSubmodule) :
    ((subrepInclusion h v : W₂.toSubmodule) : V₁) = v.1 := rfl

/-- The quotient representation $W_2 / (W_1 \cap W_2)$ associated to subrepresentations
$W_1, W_2 \le \rho$. -/
def subrepQuotient {ρ : Representation ℂ H V₁} (W₁ W₂ : Subrepresentation ρ) :
    Representation ℂ H (W₂.toSubmodule ⧸ (subrepComap W₁ W₂).toSubmodule) :=
  (subrepComap W₁ W₂).quotient

lemma subrepQuotient_def {ρ : Representation ℂ H V₁} (W₁ W₂ : Subrepresentation ρ) :
    subrepQuotient W₁ W₂ = (subrepComap W₁ W₂).quotient := rfl

/-- Canonical $H$-equivariant quotient projection $W_2 \twoheadrightarrow W_2 / (W_1 \cap W_2)$. -/
def subrepMkQ {ρ : Representation ℂ H V₁} (W₁ W₂ : Subrepresentation ρ) :
    Representation.IntertwiningMap W₂.toRepresentation (subrepQuotient W₁ W₂) where
  toLinearMap := (subrepComap W₁ W₂).toSubmodule.mkQ
  isIntertwining' _ := LinearMap.ext fun _ ↦ rfl

@[simp, grind =] lemma subrepMkQ_apply {ρ : Representation ℂ H V₁} (W₁ W₂ : Subrepresentation ρ)
    (v : W₂.toSubmodule) : subrepMkQ W₁ W₂ v = Submodule.Quotient.mk v := rfl

/-- Exactness along a nested pair of subrepresentations $W_1 \le W_2$: if
$\mathrm{Hom}_H(W_2 / W_1, \chi) = 0$, then restriction
$\mathrm{Hom}_H(W_2, \chi) \to \mathrm{Hom}_H(W_1, \chi)$ is injective. -/
theorem homSpace_exact_injective_subrep {χ : H →* ℂ} {ρ : Representation ℂ H V₁}
    {W₁ W₂ : Subrepresentation ρ} (h : W₁ ≤ W₂)
    (hQ : Subsingleton (Representation.IntertwiningMap (subrepQuotient W₁ W₂) (charRep χ))) :
    Function.Injective (precompIntertwining (χ := χ) (subrepInclusion h)) := by
  refine homSpace_exact_injective (subrepInclusion h) (subrepMkQ W₁ W₂)
    (Submodule.mkQ_surjective _) (fun b hb ↦ ?_) hQ
  rw [subrepMkQ_apply, Submodule.Quotient.mk_eq_zero] at hb
  exact ⟨⟨b.1, hb⟩, Subtype.ext rfl⟩

/-- Finite filtration pigeonhole principle: given a finite $H$-stable filtration
$0 = W_0 \le W_1 \le \cdots \le W_N = \rho$, if $\mathrm{Hom}_H(\rho, \chi) \neq 0$, then
$\mathrm{Hom}_H(W_{i+1} / W_i, \chi) \neq 0$ for some $i \in \mathrm{Fin}\ N$. -/
theorem exists_filtration_quotient_nontrivial_of_nontrivial {χ : H →* ℂ}
    {ρ : Representation ℂ H V₁} {N : ℕ} (W : Fin (N + 1) → Subrepresentation ρ)
    (h0 : W 0 = ⊥) (hN : W (Fin.last N) = ⊤) (hmono : ∀ i : Fin N, W i.castSucc ≤ W i.succ)
    (hρ : Nontrivial (Representation.IntertwiningMap ρ (charRep χ))) :
    ∃ i : Fin N, Nontrivial (Representation.IntertwiningMap
      (subrepQuotient (W i.castSucc) (W i.succ)) (charRep χ)) := by
  by_contra hAll
  push Not at hAll
  have hSub : ∀ k : ℕ, (hk : k ≤ N) → Subsingleton (Representation.IntertwiningMap
      (W ⟨k, Nat.lt_succ_of_le hk⟩).toRepresentation (charRep χ)) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨fun f₁ f₂ ↦ Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)⟩
      have hv : (v : V₁) ∈ (W 0).toSubmodule := v.2
      rw [h0] at hv
      have hv_eq : v = 0 := Subtype.ext hv
      rw [hv_eq, map_zero, map_zero]
    | succ m ih =>
      intro hm
      let i : Fin N := ⟨m, Nat.lt_of_succ_le hm⟩
      exact ⟨fun x y ↦ homSpace_exact_injective_subrep (χ := χ) (hmono i) (hAll i)
        ((ih (Nat.le_of_succ_le hm)).elim _ _)⟩
  let topEquiv : (W (Fin.last N)).toRepresentation.Equiv ρ :=
    { toLinearEquiv :=
        { toFun v := v.1, invFun v := ⟨v, by rw [hN]; trivial⟩
          left_inv _ := Subtype.ext rfl, right_inv _ := rfl
          map_add' _ _ := rfl, map_smul' _ _ := rfl }
      isIntertwining' _ := LinearMap.ext fun _ ↦ rfl }
  have hsurj : Function.Surjective topEquiv.toIntertwiningMap :=
    fun w ↦ ⟨topEquiv.symm w, topEquiv.apply_symm_apply w⟩
  exact not_subsingleton_iff_nontrivial.mpr hρ
    ⟨fun x y ↦ homSpace_injective_of_surjective (χ := χ) hsurj ((hSub N le_rfl).elim _ _)⟩

end HomExactness

/-! ### Section 2: Under standard Lean axioms, closed-orbit restriction and Frobenius reciprocity
-/

section ClosedOrbitDistinction

/-- Conjugation group isomorphism $H_\eta \simeq P_\eta = P_{a,b} \cap \eta H \eta^{-1}$
sending $h \mapsto \eta h \eta^{-1}$. -/
def orbitInducingToStabilizerMulEquiv {F : Type u} [Field F] {a b : ℕ}
    (H : Subgroup (GL (Fin (a + b)) F)) (η : GL (Fin (a + b)) F) :
    orbitInducingSubgroup (twoBlockParabolic F a b) H η ≃* orbitStabilizerSubgroup F a b H η where
  toFun k := ⟨η * (k.1 : GL (Fin (a + b)) F) * η⁻¹,
    ⟨mem_orbitInducingSubgroup_iff.mp k.2,
      Subgroup.mem_map.mpr ⟨(k.1 : GL (Fin (a + b)) F), k.1.2, rfl⟩⟩⟩
  invFun p := ⟨⟨η⁻¹ * (p.1 : GL (Fin (a + b)) F) * η, by
      rcases Subgroup.mem_map.mp p.2.2 with ⟨h, hh, hEq⟩
      have hconj : η * h * η⁻¹ = (p.1 : GL (Fin (a + b)) F) := hEq
      have hrew : η⁻¹ * (p.1 : GL (Fin (a + b)) F) * η = h := by rw [← hconj]; group
      rwa [hrew]⟩,
    mem_orbitInducingSubgroup_iff.mpr <| by
      change η * (η⁻¹ * (p.1 : GL (Fin (a + b)) F) * η) * η⁻¹ ∈ twoBlockParabolic F a b
      rw [show η * (η⁻¹ * (p.1 : GL (Fin (a + b)) F) * η) * η⁻¹ = p.1 by group]
      exact p.2.1⟩
  left_inv k := Subtype.ext <| Subtype.ext <| by
    change η⁻¹ * (η * (k.1 : GL (Fin (a + b)) F) * η⁻¹) * η = k.1; group
  right_inv p := Subtype.ext <| by
    change η * (η⁻¹ * (p.1 : GL (Fin (a + b)) F) * η) * η⁻¹ = p.1; group
  map_mul' _ _ := Subtype.ext <| by
    change η * (_ * _) * η⁻¹ = (η * _ * η⁻¹) * (η * _ * η⁻¹); group

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Stabilizer Frobenius transport**: for any closed unimodular subgroup $H \le
\mathrm{GL}_{a+b}(F)$, smooth representations $\sigma_1, \sigma_2$, and $\eta \in
\mathrm{GL}_{a+b}(F)$, Frobenius reciprocity plus conjugation by $\eta$ yields a canonical
$\mathbb{C}$-linear isomorphism
$\mathrm{Hom}_H(\mathrm{c\text{-}Ind}_{H_\eta}^H(\tau_\eta), \mathbf{1}) \simeq_{\mathbb{C}}
\mathrm{Hom}_{P_\eta}(\sigma_1 \boxtimes \sigma_2, \delta_{P_\eta}\delta_{P_{a,b}}^{-1/2})$. -/
noncomputable def orbitStabilizerFrobeniusEquiv {a b : ℕ}
    {H : Subgroup (GL (Fin (a + b)) F)}
    (hH_closed : IsClosed (H : Set (GL (Fin (a + b)) F)))
    (hH_uni : let _ : LocallyCompactSpace H := hH_closed.locallyCompactSpace
      MeasureTheory.IsUnimodularGroup H)
    (η : GL (Fin (a + b)) F)
    {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {σ₁ : Representation ℂ (GL (Fin a) F) V₁} {σ₂ : Representation ℂ (GL (Fin b) F) V₂}
    (hσ₁ : σ₁.IsSmooth) (hσ₂ : σ₂.IsSmooth) :
    Representation.IntertwiningMap
      (Representation.compactSmoothInd
        (orbitInducingSubgroup (twoBlockParabolic F a b) H η)
        (orbitInducingRep (twoBlockParabolic F a b) H (twoBlockLeviProj F a b)
          (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂) η))
      (charRep (1 : H →* ℂ)) ≃ₗ[ℂ]
    Representation.IntertwiningMap
      (inflateTwoBlockRep σ₁ σ₂ (orbitStabilizerSubgroup F a b H η) inf_le_left)
      (charRep (orbitModulusChar (orbitStabilizerSubgroup F a b H η) inf_le_left
        (isClosed_orbitStabilizerSubgroup hH_closed η))) := by
  let P := twoBlockParabolic F a b
  let Hη := orbitInducingSubgroup P H η
  let Pη := orbitStabilizerSubgroup F a b H η
  let hPη_closed := isClosed_orbitStabilizerSubgroup hH_closed η
  have _ : LocallyCompactSpace H := hH_closed.locallyCompactSpace
  have _ : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : LocallyCompactSpace Pη := hPη_closed.locallyCompactSpace
  have hHη_closed : IsClosed (Hη : Set H) := by
    have heq : (Hη : Set H) =
        (fun h : H ↦ η * (h : GL (Fin (a + b)) F) * η⁻¹) ⁻¹'
          (P : Set (GL (Fin (a + b)) F)) := by
      ext h; exact mem_orbitInducingSubgroup_iff
    rw [heq]
    exact (isClosed_twoBlockParabolic F a b).preimage
      (((continuous_const_mul η).comp continuous_subtype_val).mul_const η⁻¹)
  have _ : LocallyCompactSpace Hη := hHη_closed.locallyCompactSpace
  have hconjP_cont : Continuous (conjSubgroupToParabolic P H η) := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const_mul η).comp
      (continuous_subtype_val.comp continuous_subtype_val)).mul_const η⁻¹
  have hτ_smooth : (orbitInducingRep P H (twoBlockLeviProj F a b)
      (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂) η).IsSmooth := by
    have hP_sm := isSmooth_twoBlockParabolicRep hσ₁ hσ₂
    rw [Representation.isSmooth_iff] at hP_sm ⊢
    intro w; obtain ⟨U, hU⟩ := hP_sm w
    exact ⟨U.comap (conjSubgroupToParabolic P H η) hconjP_cont,
      fun k hk ↦ hU (conjSubgroupToParabolic P H η k) hk⟩
  let e₁ := frobeniusReciprocityCompactSmoothInd hH_uni hHη_closed hτ_smooth
  let iso := orbitInducingToStabilizerMulEquiv H η
  have hiso_cont : Continuous iso := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const_mul η).comp
      (continuous_subtype_val.comp continuous_subtype_val)).mul_const η⁻¹
  have hiso_symm_cont : Continuous iso.symm := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.subtype_mk
      (((continuous_const_mul η⁻¹).comp continuous_subtype_val).mul_const η) _
  have hmod_iso : ∀ k : Hη, modularCharComplex Pη (iso k) = modularCharComplex Hη k := fun k ↦ by
    simp only [modularCharComplex_apply]
    exact congrArg (fun r : ℝ≥0 ↦ ((r : ℝ) : ℂ))
      (modularCharacter_map_homeomorph iso hiso_cont hiso_symm_cont k)
  let δPη : Pη →* ℂˣ := (twoBlockModularSqrtUnit F a b).comp
    ((twoBlockLeviProj F a b).comp (Subgroup.inclusion (inf_le_left : Pη ≤ P)))
  let e₂ : Representation.IntertwiningMap
      (orbitInducingRep P H (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b)
        (extTensor σ₁ σ₂) η)
      (charRep (modularCharComplex Hη)) ≃ₗ[ℂ]
    Representation.IntertwiningMap
      ((inflateTwoBlockRep σ₁ σ₂ Pη inf_le_left).charTwist δPη)
      (charRep (modularCharComplex Pη)) :=
    { toFun ℓ :=
        { toLinearMap := ℓ.toLinearMap
          isIntertwining' p := LinearMap.ext fun w ↦ by
            change ℓ (((inflateTwoBlockRep σ₁ σ₂ Pη inf_le_left).charTwist δPη) p w) =
              modularCharComplex Pη p * ℓ w
            have h := Representation.IntertwiningMap.isIntertwining _ _ ℓ (iso.symm p) w
            simp only [charRep_apply] at h
            have hact : orbitInducingRep P H (twoBlockLeviProj F a b)
                (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂) η (iso.symm p) w =
                ((inflateTwoBlockRep σ₁ σ₂ Pη inf_le_left).charTwist δPη) p w := by
              have hproj : conjSubgroupToParabolic P H η (iso.symm p) =
                  Subgroup.inclusion (inf_le_left : Pη ≤ P) p := by
                have hp := congrArg Subtype.val (iso.apply_symm_apply p)
                exact Subtype.ext hp
              simp only [orbitInducingRep_def, MonoidHom.comp_apply,
                Representation.charTwist_apply, LinearMap.smul_apply, δPη, hproj]
              rfl
            have hm : modularCharComplex Hη (iso.symm p) = modularCharComplex Pη p := by
              rw [← hmod_iso (iso.symm p), iso.apply_symm_apply]
            rwa [hact, hm] at h }
      invFun ℓ :=
        { toLinearMap := ℓ.toLinearMap
          isIntertwining' k := LinearMap.ext fun w ↦ by
            change ℓ (orbitInducingRep P H (twoBlockLeviProj F a b)
                (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂) η k w) =
              modularCharComplex Hη k * ℓ w
            have h := Representation.IntertwiningMap.isIntertwining _ _ ℓ (iso k) w
            simp only [charRep_apply] at h
            have hact : ((inflateTwoBlockRep σ₁ σ₂ Pη inf_le_left).charTwist δPη) (iso k) w =
                orbitInducingRep P H (twoBlockLeviProj F a b)
                  (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂) η k w := by
              simp only [orbitInducingRep_def, MonoidHom.comp_apply,
                Representation.charTwist_apply, LinearMap.smul_apply, δPη]
              rfl
            rwa [hact, hmod_iso k] at h }
      map_add' _ _ := by apply Representation.IntertwiningMap.ext; ext w; rfl
      map_smul' _ _ := by apply Representation.IntertwiningMap.ext; ext w; rfl
      left_inv _ := by apply Representation.IntertwiningMap.ext; ext w; rfl
      right_inv _ := by apply Representation.IntertwiningMap.ext; ext w; rfl }
  have hchar_eq : modularCharComplex Pη * (Units.coeHom ℂ).comp δPη⁻¹ =
      orbitModulusChar Pη inf_le_left hPη_closed := by
    ext p; rfl
  let e₃ := intertwiningMapCharTwistEquiv (inflateTwoBlockRep σ₁ σ₂ Pη inf_le_left) δPη
    (modularCharComplex Pη)
  exact e₁.trans (e₂.trans (hchar_eq ▸ e₃))

/-- Identity-coset equality `doubleCoset P H 1 = P * H`. -/
private lemma doubleCoset_one_eq_mul {G : Type*} [Group G] (P H : Subgroup G) :
    doubleCoset P H 1 = (P : Set G) * (H : Set G) := by
  ext g
  simp only [mem_doubleCoset_iff, mul_one, Set.mem_mul, SetLike.mem_coe]
  exact ⟨fun ⟨p, hp, h, hh, hEq⟩ ↦ ⟨p, hp, h, hh, hEq.symm⟩,
    fun ⟨p, hp, h, hh, hEq⟩ ↦ ⟨p, hp, h, hh, hEq.symm⟩⟩

/-- When $H \le \mathrm{GL}_{a+b}(F)$ is closed and $P_{a,b} \cdot H$ is closed, the quotient
$(P_{a,b} \cap H) \backslash H$ is compact (`(P.subgroupOf H) * C = Set.univ`). -/
theorem exists_compact_mul_subgroupOf_twoBlockParabolic {a b : ℕ}
    {H : Subgroup (GL (Fin (a + b)) F)}
    (hH_closed : IsClosed (H : Set (GL (Fin (a + b)) F)))
    (hPH_closed : IsClosed ((twoBlockParabolic F a b : Set (GL (Fin (a + b)) F)) *
      (H : Set (GL (Fin (a + b)) F)))) :
    ∃ C : Set H, IsCompact C ∧
      (((twoBlockParabolic F a b).subgroupOf H : Subgroup H) : Set H) * C = Set.univ := by
  let P := twoBlockParabolic F a b
  let π : GL (Fin (a + b)) F → Quotient (QuotientGroup.rightRel P) :=
    Quotient.mk (QuotientGroup.rightRel P)
  have hP_closed := isClosed_twoBlockParabolic F a b
  have _ : CompactSpace (Quotient (QuotientGroup.rightRel P)) :=
    compactSpace_quotient_twoBlockParabolic (F := F) a b
  have _ : T2Space (Quotient (QuotientGroup.rightRel P)) := t2Space_rightRel hP_closed
  have _ : LocallyCompactSpace H := hH_closed.locallyCompactSpace
  have hDC_closed : IsClosed (doubleCoset P H 1) := by
    rwa [doubleCoset_one_eq_mul]
  have hcompl_open : IsOpen (Set.univ \ doubleCoset P H 1) := by
    rw [← Set.compl_eq_univ_sdiff]; exact hDC_closed.isOpen_compl
  have hΦ := orbitQuotientHomeomorph hP_closed hH_closed (1 : GL (Fin (a + b)) F) isOpen_univ
    (Set.subset_univ _) hcompl_open
  have hZ_closed : IsClosed (π '' doubleCoset P H 1) := by
    rw [← isOpen_compl_iff]
    have hEq : (π '' doubleCoset P H 1)ᶜ = π '' (Set.univ \ doubleCoset P H 1) := by
      ext q; induction q using Quotient.inductionOn with | h g =>
      simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and]
      constructor
      · intro hnot; exact ⟨g, fun hg ↦ hnot ⟨g, hg, rfl⟩, rfl⟩
      · rintro ⟨y, hynot, hπeq⟩ ⟨x, hxDC, hπx⟩
        have hrel : y * x⁻¹ ∈ P :=
          QuotientGroup.rightRel_apply.mp (Quotient.exact (hπx.trans hπeq.symm))
        rcases hxDC with ⟨p, hp, h, hh, rfl⟩
        exact hynot ⟨(y * (p * 1 * h)⁻¹) * p, P.mul_mem hrel hp, h, hh, by group⟩
    rw [hEq]; exact isOpenMap_rightRel_mk P _ hcompl_open
  have _ : CompactSpace (Quotient.mk (QuotientGroup.rightRel P) '' doubleCoset P H 1) :=
    isCompact_iff_compactSpace.mp hZ_closed.isCompact
  have _ : CompactSpace
      (Quotient (QuotientGroup.rightRel (orbitInducingSubgroup P H 1))) := hΦ.symm.compactSpace
  obtain ⟨C, hC_comp, hC_univ⟩ := exists_compact_mul_of_isCompact_quotient
    (orbitInducingSubgroup P H 1) (S := Set.univ) isCompact_univ
  have hH1_eq : orbitInducingSubgroup P H 1 = P.subgroupOf H := by
    ext h; simp [mem_orbitInducingSubgroup_iff, Subgroup.mem_subgroupOf]
  rw [hH1_eq, Set.preimage_univ] at hC_univ
  exact ⟨C, hC_comp, Set.Subset.antisymm (Set.subset_univ _) hC_univ⟩

/-- **Closed-orbit restriction surjectivity** (`thm:pgl_bernstein_zelevinsky_geometric`(ii)): when
$H \le \mathrm{GL}_{a+b}(F)$ is closed and $P_{a,b} \cdot H$ is closed, restriction from
`parabolicInd σ₁ σ₂` to compact smooth induction on $H$ is surjective for all smooth
$\sigma_1, \sigma_2$. -/
theorem restrictToClosedOrbitMap_surjective {a b : ℕ}
    {H : Subgroup (GL (Fin (a + b)) F)}
    (hH_closed : IsClosed (H : Set (GL (Fin (a + b)) F)))
    (hPH_closed : IsClosed ((twoBlockParabolic F a b : Set (GL (Fin (a + b)) F)) *
      (H : Set (GL (Fin (a + b)) F))))
    (hcomp : ∃ C : Set H, IsCompact C ∧
      (((twoBlockParabolic F a b).subgroupOf H : Subgroup H) : Set H) * C = Set.univ)
    {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {σ₁ : Representation ℂ (GL (Fin a) F) V₁} {σ₂ : Representation ℂ (GL (Fin b) F) V₂}
    (hσ₁ : σ₁.IsSmooth) (hσ₂ : σ₂.IsSmooth) :
    Function.Surjective (restrictToClosedOrbitMap (twoBlockParabolic F a b) H
      (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂) hcomp) := by
  intro φ
  let P := twoBlockParabolic F a b
  have hH1_eq : orbitInducingSubgroup P H 1 = P.subgroupOf H := by
    ext h; simp [mem_orbitInducingSubgroup_iff, Subgroup.mem_subgroupOf]
  have hDC_closed : IsClosed (doubleCoset P H 1) := by rwa [doubleCoset_one_eq_mul]
  have hcompl_open : IsOpen (Set.univ \ doubleCoset P H 1) := by
    rw [← Set.compl_eq_univ_sdiff]; exact hDC_closed.isOpen_compl
  let φ₁ : Representation.compactSmoothIndSubmodule (orbitInducingSubgroup P H 1)
      (orbitInducingRep P H (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b)
        (extTensor σ₁ σ₂) 1) :=
    ⟨(φ : H → V₁ ⊗[ℂ] V₂), by
      obtain ⟨⟨hφL, Uφ, hφR⟩, C, hC, hsupp⟩ :=
        Representation.mem_compactSmoothIndSubmodule_iff.mp φ.2
      refine Representation.mem_compactSmoothIndSubmodule_iff.mpr
        ⟨⟨fun k h ↦ ?_, Uφ, hφR⟩, C, hC, by rwa [hH1_eq]⟩
      let p : P.subgroupOf H := ⟨k.1, hH1_eq ▸ k.2⟩
      have hact := hφL p h
      have hproj : conjSubgroupToParabolic P H 1 k = subgroupOfToLeft P H p :=
        Subtype.ext (by simp [p])
      simpa only [orbitInducingRep_def, parabolicSubgroupRep_def, MonoidHom.comp_apply, hproj, p]
        using hact⟩
  obtain ⟨f, _, hf_eq⟩ := exists_parabolicInd_lift_of_orbit_locallyClosed
    (isClosed_twoBlockParabolic F a b) hH_closed 1 isOpen_univ (fun _ _ _ _ ↦ trivial)
    (Set.subset_univ _) hcompl_open (isSmooth_twoBlockParabolicRep hσ₁ hσ₂) φ₁
  refine ⟨f, Subtype.ext (funext fun h ↦ ?_)⟩
  change (f : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) (h : GL (Fin (a + b)) F) = (φ : H → V₁ ⊗[ℂ] V₂) h
  simpa [φ₁] using hf_eq h

/-- **Closed-orbit Frobenius reciprocity**: for a closed unimodular subgroup
$H \le \mathrm{GL}_{a+b}(F)$ and smooth representations $\sigma_1, \sigma_2$,
$\mathrm{Hom}_H(\mathrm{c\text{-}Ind}_{P_0}^H((\delta_P^{1/2}\sigma)|_{P_0}), \mathbf{1})
\simeq_{\mathbb{C}} \mathrm{Hom}_{P_0}(\sigma_1 \boxtimes \sigma_2,
\delta_{P_0}\delta_{P_{a,b}}^{-1/2})$ where $P_0 = P_{a,b} \cap H$. -/
noncomputable def closedOrbitFrobeniusEquiv {a b : ℕ}
    {H : Subgroup (GL (Fin (a + b)) F)}
    (hH_closed : IsClosed (H : Set (GL (Fin (a + b)) F)))
    (hH_uni : let _ : LocallyCompactSpace H := hH_closed.locallyCompactSpace
      MeasureTheory.IsUnimodularGroup H)
    {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {σ₁ : Representation ℂ (GL (Fin a) F) V₁} {σ₂ : Representation ℂ (GL (Fin b) F) V₂}
    (hσ₁ : σ₁.IsSmooth) (hσ₂ : σ₂.IsSmooth) :
    Representation.IntertwiningMap
      (Representation.compactSmoothInd ((twoBlockParabolic F a b).subgroupOf H)
        (parabolicSubgroupRep (twoBlockParabolic F a b) H (twoBlockLeviProj F a b)
          (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂)))
      (charRep (1 : H →* ℂ)) ≃ₗ[ℂ]
    Representation.IntertwiningMap
      (inflateTwoBlockRep σ₁ σ₂ (twoBlockParabolic F a b ⊓ H) inf_le_left)
      (charRep (orbitModulusChar (twoBlockParabolic F a b ⊓ H) inf_le_left
        ((isClosed_twoBlockParabolic F a b).inter hH_closed))) := by
  let P := twoBlockParabolic F a b
  have hH1_eq : orbitInducingSubgroup P H 1 = P.subgroupOf H := by
    ext h; simp [mem_orbitInducingSubgroup_iff, Subgroup.mem_subgroupOf]
  have hP1_eq : orbitStabilizerSubgroup F a b H 1 = P ⊓ H := by
    ext g; simp [P, orbitStabilizerSubgroup_def, Subgroup.mem_inf, Subgroup.mem_map]
  let e_cInd : (Representation.compactSmoothInd (P.subgroupOf H)
      (parabolicSubgroupRep P H (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b)
        (extTensor σ₁ σ₂))).Equiv
      (Representation.compactSmoothInd (orbitInducingSubgroup P H 1)
        (orbitInducingRep P H (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b)
          (extTensor σ₁ σ₂) 1)) :=
    { toLinearEquiv :=
        { toFun φ := ⟨φ.1, by
            obtain ⟨⟨hL, U, hR⟩, C, hC, hsupp⟩ :=
              Representation.mem_compactSmoothIndSubmodule_iff.mp φ.2
            refine Representation.mem_compactSmoothIndSubmodule_iff.mpr
              ⟨⟨fun k h ↦ ?_, U, hR⟩, C, hC, by rwa [hH1_eq]⟩
            let p : P.subgroupOf H := ⟨k.1, hH1_eq ▸ k.2⟩
            have hp := hL p h
            have hproj : conjSubgroupToParabolic P H 1 k = subgroupOfToLeft P H p :=
              Subtype.ext (by simp [p])
            simpa only [orbitInducingRep_def, parabolicSubgroupRep_def, MonoidHom.comp_apply,
              hproj, p] using hp⟩
          invFun φ := ⟨φ.1, by
            obtain ⟨⟨hL, U, hR⟩, C, hC, hsupp⟩ :=
              Representation.mem_compactSmoothIndSubmodule_iff.mp φ.2
            refine Representation.mem_compactSmoothIndSubmodule_iff.mpr
              ⟨⟨fun p h ↦ ?_, U, hR⟩, C, hC, by rwa [← hH1_eq]⟩
            let k : orbitInducingSubgroup P H 1 := ⟨p.1, hH1_eq.symm ▸ p.2⟩
            have hk := hL k h
            have hproj : conjSubgroupToParabolic P H 1 k = subgroupOfToLeft P H p :=
              Subtype.ext (by simp [k])
            simpa only [orbitInducingRep_def, parabolicSubgroupRep_def, MonoidHom.comp_apply,
              hproj, k] using hk⟩
          left_inv _ := Subtype.ext rfl
          right_inv _ := Subtype.ext rfl
          map_add' _ _ := Subtype.ext rfl
          map_smul' _ _ := Subtype.ext rfl }
      isIntertwining' _ := LinearMap.ext fun _ ↦ Subtype.ext rfl }
  let e_hom₁ : Representation.IntertwiningMap
      (Representation.compactSmoothInd (P.subgroupOf H)
        (parabolicSubgroupRep P H (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b)
          (extTensor σ₁ σ₂)))
      (charRep (1 : H →* ℂ)) ≃ₗ[ℂ]
    Representation.IntertwiningMap
      (Representation.compactSmoothInd (orbitInducingSubgroup P H 1)
        (orbitInducingRep P H (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b)
          (extTensor σ₁ σ₂) 1))
      (charRep (1 : H →* ℂ)) :=
    { toFun L := L.comp e_cInd.symm.toIntertwiningMap
      invFun L := L.comp e_cInd.toIntertwiningMap
      left_inv L := Representation.IntertwiningMap.ext (LinearMap.ext fun f ↦
        congrArg L (e_cInd.symm_apply_apply f))
      right_inv L := Representation.IntertwiningMap.ext (LinearMap.ext fun f ↦
        congrArg L (e_cInd.apply_symm_apply f))
      map_add' _ _ := by apply Representation.IntertwiningMap.ext; ext f; rfl
      map_smul' _ _ := by apply Representation.IntertwiningMap.ext; ext f; rfl }
  let e_stab := orbitStabilizerFrobeniusEquiv hH_closed hH_uni 1 hσ₁ hσ₂
  let isoP1 : orbitStabilizerSubgroup F a b H 1 ≃* (P ⊓ H : Subgroup (GL (Fin (a + b)) F)) :=
    MulEquiv.subgroupCongr hP1_eq
  have hisoP1_cont : Continuous isoP1 := by
    exact Continuous.subtype_mk continuous_subtype_val _
  have hisoP1_symm_cont : Continuous isoP1.symm := by
    exact Continuous.subtype_mk continuous_subtype_val _
  have _ : LocallyCompactSpace (orbitStabilizerSubgroup F a b H 1) :=
    (isClosed_orbitStabilizerSubgroup hH_closed 1).locallyCompactSpace
  have _ : LocallyCompactSpace (P ⊓ H : Subgroup (GL (Fin (a + b)) F)) :=
    ((isClosed_twoBlockParabolic F a b).inter hH_closed).locallyCompactSpace
  have hmod_eq : ∀ p : orbitStabilizerSubgroup F a b H 1,
      orbitModulusChar (P ⊓ H) inf_le_left
        ((isClosed_twoBlockParabolic F a b).inter hH_closed) (isoP1 p) =
      orbitModulusChar (orbitStabilizerSubgroup F a b H 1) inf_le_left
        (isClosed_orbitStabilizerSubgroup hH_closed 1) p := fun p ↦ by
    simp only [orbitModulusChar_apply]
    have hmc := modularCharacter_map_homeomorph isoP1 hisoP1_cont hisoP1_symm_cont p
    rw [hmc]; rfl
  let e_hom₂ : Representation.IntertwiningMap
      (inflateTwoBlockRep σ₁ σ₂ (orbitStabilizerSubgroup F a b H 1) inf_le_left)
      (charRep (orbitModulusChar (orbitStabilizerSubgroup F a b H 1) inf_le_left
        (isClosed_orbitStabilizerSubgroup hH_closed 1))) ≃ₗ[ℂ]
    Representation.IntertwiningMap
      (inflateTwoBlockRep σ₁ σ₂ (P ⊓ H) inf_le_left)
      (charRep (orbitModulusChar (P ⊓ H) inf_le_left
        ((isClosed_twoBlockParabolic F a b).inter hH_closed))) :=
    { toFun ℓ :=
        { toLinearMap := ℓ.toLinearMap
          isIntertwining' p := LinearMap.ext fun w ↦ by
            change ℓ (inflateTwoBlockRep σ₁ σ₂ (P ⊓ H) inf_le_left p w) =
              orbitModulusChar (P ⊓ H) inf_le_left
                ((isClosed_twoBlockParabolic F a b).inter hH_closed) p * ℓ w
            have h := Representation.IntertwiningMap.isIntertwining _ _ ℓ (isoP1.symm p) w
            simp only [charRep_apply] at h
            have hact : inflateTwoBlockRep σ₁ σ₂ (orbitStabilizerSubgroup F a b H 1) inf_le_left
                (isoP1.symm p) w = inflateTwoBlockRep σ₁ σ₂ (P ⊓ H) inf_le_left p w := rfl
            have hm := hmod_eq (isoP1.symm p)
            rw [isoP1.apply_symm_apply] at hm
            rwa [hact, ← hm] at h }
      invFun ℓ :=
        { toLinearMap := ℓ.toLinearMap
          isIntertwining' p := LinearMap.ext fun w ↦ by
            change ℓ (inflateTwoBlockRep σ₁ σ₂ (orbitStabilizerSubgroup F a b H 1)
                inf_le_left p w) =
              orbitModulusChar (orbitStabilizerSubgroup F a b H 1) inf_le_left
                (isClosed_orbitStabilizerSubgroup hH_closed 1) p * ℓ w
            have h := Representation.IntertwiningMap.isIntertwining _ _ ℓ (isoP1 p) w
            simp only [charRep_apply] at h
            have hact : inflateTwoBlockRep σ₁ σ₂ (P ⊓ H) inf_le_left (isoP1 p) w =
                inflateTwoBlockRep σ₁ σ₂ (orbitStabilizerSubgroup F a b H 1) inf_le_left p w := rfl
            rwa [hact, hmod_eq p] at h }
      map_add' _ _ := by apply Representation.IntertwiningMap.ext; ext w; rfl
      map_smul' _ _ := by apply Representation.IntertwiningMap.ext; ext w; rfl
      left_inv _ := by apply Representation.IntertwiningMap.ext; ext w; rfl
      right_inv _ := by apply Representation.IntertwiningMap.ext; ext w; rfl }
  exact e_hom₁.trans (e_stab.trans e_hom₂)

/-- Combined closed-orbit restriction surjectivity and Frobenius reciprocity equivalence. -/
theorem closedOrbit_restrict_and_frobenius {a b : ℕ}
    {H : Subgroup (GL (Fin (a + b)) F)}
    (hH_closed : IsClosed (H : Set (GL (Fin (a + b)) F)))
    (hH_uni : let _ : LocallyCompactSpace H := hH_closed.locallyCompactSpace
      MeasureTheory.IsUnimodularGroup H)
    (hPH_closed : IsClosed ((twoBlockParabolic F a b : Set (GL (Fin (a + b)) F)) *
      (H : Set (GL (Fin (a + b)) F))))
    {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {σ₁ : Representation ℂ (GL (Fin a) F) V₁} {σ₂ : Representation ℂ (GL (Fin b) F) V₂}
    (hσ₁ : σ₁.IsSmooth) (hσ₂ : σ₂.IsSmooth) :
    (∃ hcomp : ∃ C : Set H, IsCompact C ∧
        (((twoBlockParabolic F a b).subgroupOf H : Subgroup H) : Set H) * C = Set.univ,
      Function.Surjective (restrictToClosedOrbitMap (twoBlockParabolic F a b) H
        (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂) hcomp)) ∧
    Nonempty (Representation.IntertwiningMap
      (Representation.compactSmoothInd ((twoBlockParabolic F a b).subgroupOf H)
        (parabolicSubgroupRep (twoBlockParabolic F a b) H (twoBlockLeviProj F a b)
          (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂)))
      (charRep (1 : H →* ℂ)) ≃ₗ[ℂ]
      Representation.IntertwiningMap
        (inflateTwoBlockRep σ₁ σ₂ (twoBlockParabolic F a b ⊓ H) inf_le_left)
        (charRep (orbitModulusChar (twoBlockParabolic F a b ⊓ H) inf_le_left
          ((isClosed_twoBlockParabolic F a b).inter hH_closed)))) :=
  ⟨⟨exists_compact_mul_subgroupOf_twoBlockParabolic hH_closed hPH_closed,
    restrictToClosedOrbitMap_surjective hH_closed hPH_closed _ hσ₁ hσ₂⟩,
    ⟨closedOrbitFrobeniusEquiv hH_closed hH_uni hσ₁ hσ₂⟩⟩

/-- **Closed-orbit distinction criterion** (`prop:pgl_closed_orbit_criterion`): if $H \le
\mathrm{GL}_{a+b}(F)$ is a closed unimodular subgroup such that the identity double coset
$P_{a,b} \cdot H$ is closed, and
$\mathrm{Hom}_{P_0}(\sigma_1 \boxtimes \sigma_2, \delta_{P_0} \delta_{P_{a,b}}^{-1/2}) \neq 0$
for $P_0 = P_{a,b} \cap H$, then $\sigma_1 \times \sigma_2$ is $H$-distinguished. -/
theorem closedOrbit_distinguished_of_stabilizer_hom {a b : ℕ}
    {H : Subgroup (GL (Fin (a + b)) F)}
    (hH_closed : IsClosed (H : Set (GL (Fin (a + b)) F)))
    (hH_uni : let _ : LocallyCompactSpace H := hH_closed.locallyCompactSpace
      MeasureTheory.IsUnimodularGroup H)
    (hPH_closed : IsClosed ((twoBlockParabolic F a b : Set (GL (Fin (a + b)) F)) *
      (H : Set (GL (Fin (a + b)) F))))
    {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {σ₁ : Representation ℂ (GL (Fin a) F) V₁} {σ₂ : Representation ℂ (GL (Fin b) F) V₂}
    (hσ₁ : σ₁.IsSmooth) (hσ₂ : σ₂.IsSmooth)
    (hHom : Nontrivial (Representation.IntertwiningMap
      (inflateTwoBlockRep σ₁ σ₂ (twoBlockParabolic F a b ⊓ H) inf_le_left)
      (charRep (orbitModulusChar (twoBlockParabolic F a b ⊓ H) inf_le_left
        ((isClosed_twoBlockParabolic F a b).inter hH_closed))))) :
    IsTrivDistinguished H (parabolicInd σ₁ σ₂) := by
  have hcomp := exists_compact_mul_subgroupOf_twoBlockParabolic hH_closed hPH_closed
  have hsurj := restrictToClosedOrbitMap_surjective hH_closed hPH_closed hcomp hσ₁ hσ₂
  let e := closedOrbitFrobeniusEquiv hH_closed hH_uni hσ₁ hσ₂
  exact isDistinguished_of_surjective_to_rep
    (restrictToClosedOrbitMap (twoBlockParabolic F a b) H (twoBlockLeviProj F a b)
      (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂) hcomp)
    hsurj (e.toEquiv.nontrivial_congr.mpr hHom)

end ClosedOrbitDistinction

/-! ### Section 3: standard Lean axioms Bernstein--Zelevinsky finite-orbit geometric lemma -/

section FiniteOrbitGeometricLemma

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Under standard Lean axioms, orbit filtration subquotient isomorphism**
(`thm:pgl_bernstein_zelevinsky_geometric`(iii)): for finitely many pairwise disjoint
$(P_{a,b}, H)$-double cosets whose partial unions $Y_k$ are open, the filtration subquotient
$V_{i+1} / V_i$ is canonically $H$-equivariantly isomorphic to
$\mathrm{c\text{-}Ind}_{H_i}^H(\tau_i)$. -/
noncomputable def orbitFiltrationSubquotientEquiv {a b : ℕ}
    {H : Subgroup (GL (Fin (a + b)) F)}
    (hH_closed : IsClosed (H : Set (GL (Fin (a + b)) F)))
    {N : ℕ} (η : Fin N → GL (Fin (a + b)) F)
    (hopen : ∀ k : Fin (N + 1), IsOpen (orbitPartialUnion (twoBlockParabolic F a b) H η k))
    (hdisj : ∀ i j : Fin N, i ≠ j →
      Disjoint (doubleCoset (twoBlockParabolic F a b) H (η i))
        (doubleCoset (twoBlockParabolic F a b) H (η j)))
    {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {σ₁ : Representation ℂ (GL (Fin a) F) V₁} {σ₂ : Representation ℂ (GL (Fin b) F) V₂}
    (hσ₁ : σ₁.IsSmooth) (hσ₂ : σ₂.IsSmooth) (i : Fin N) :
    let V : Fin (N + 1) → Subrepresentation ((parabolicInd σ₁ σ₂).comp H.subtype) :=
      fun k ↦ orbitSupportSubrep σ₁ σ₂ H (orbitPartialUnion (twoBlockParabolic F a b) H η k)
        (fun _ hg h ↦ orbitPartialUnion_right_mul_mem (twoBlockParabolic F a b) H η k hg h)
    (subrepQuotient (V i.castSucc) (V i.succ)).Equiv
      (Representation.compactSmoothInd
        (orbitInducingSubgroup (twoBlockParabolic F a b) H (η i))
        (orbitInducingRep (twoBlockParabolic F a b) H (twoBlockLeviProj F a b)
          (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂) (η i))) := by
  intro V
  let P := twoBlockParabolic F a b
  let Ysucc := orbitPartialUnion P H η i.succ
  let Yprev := orbitPartialUnion P H η i.castSucc
  let Hi := orbitInducingSubgroup P H (η i)
  let τi := orbitInducingRep P H (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b)
    (extTensor σ₁ σ₂) (η i)
  have hP_closed := isClosed_twoBlockParabolic F a b
  have _ : T2Space (Quotient (QuotientGroup.rightRel P)) := t2Space_rightRel hP_closed
  have _ : CompactSpace (Quotient (QuotientGroup.rightRel P)) :=
    compactSpace_quotient_twoBlockParabolic (F := F) a b
  have _ : LocallyCompactSpace H := hH_closed.locallyCompactSpace
  have hsub_DC : doubleCoset P H (η i) ⊆ Ysucc := fun g hg ↦
    Set.mem_iUnion₂.mpr ⟨i, Nat.lt_succ_self i.1, hg⟩
  have hdiff_eq : Ysucc \ doubleCoset P H (η i) = Yprev :=
    orbitPartialUnion_succ_diff P H η hdisj i
  have hcompl_open : IsOpen (Ysucc \ doubleCoset P H (η i)) :=
    hdiff_eq ▸ hopen i.castSucc
  have hYsucc_left : ∀ p ∈ P, ∀ g ∈ Ysucc, p * g ∈ Ysucc := by
    intro p hp g hg
    simp only [Ysucc, orbitPartialUnion_def, Set.mem_iUnion, mem_doubleCoset_iff] at hg ⊢
    obtain ⟨j, hj, p', hp', h, hh, rfl⟩ := hg
    exact ⟨j, hj, p * p', P.mul_mem hp hp', h, hh, by group⟩
  let hΦ := orbitQuotientHomeomorph hP_closed hH_closed (η i) (hopen i.succ) hsub_DC hcompl_open
  let π : GL (Fin (a + b)) F → Quotient (QuotientGroup.rightRel P) :=
    Quotient.mk (QuotientGroup.rightRel P)
  let Z : Set (Quotient (QuotientGroup.rightRel P)) := π '' doubleCoset P H (η i)
  let resFun : (V i.succ).toSubmodule →
      Representation.compactSmoothIndSubmodule Hi τi := fun f ↦
    ⟨fun h : H ↦ (f.1 : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) (η i * (h : GL (Fin (a + b)) F)), by
      obtain ⟨hfL, Kf, hfR⟩ := Representation.mem_smoothParabolicIndSubmodule_iff.mp f.1.2
      have hsupp_Ysucc : Function.support (f.1 : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) ⊆ Ysucc := f.2
      have hsmooth : (fun h : H ↦
          (f.1 : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) (η i * (h : GL (Fin (a + b)) F))) ∈
          Representation.smoothIndSubmodule Hi τi := by
        refine ⟨fun k h ↦ ?_, Kf.comap H.subtype continuous_subtype_val, fun u hu h ↦ ?_⟩
        · dsimp only
          have hrew : η i * ((k.1 * h : H) : GL (Fin (a + b)) F) =
              (conjSubgroupToParabolic P H (η i) k : GL (Fin (a + b)) F) *
                (η i * (h : GL (Fin (a + b)) F)) := by
            change η i * ((k.1 : GL (Fin (a + b)) F) * (h : GL (Fin (a + b)) F)) =
              (η i * ((k.1 : H) : GL (Fin (a + b)) F) * (η i)⁻¹) *
                (η i * (h : GL (Fin (a + b)) F)); group
          rw [hrew, hfL (conjSubgroupToParabolic P H (η i) k) (η i * (h : GL (Fin (a + b)) F))]
          simp only [τi, orbitInducingRep_def, MonoidHom.comp_apply,
            Representation.charTwist_apply, LinearMap.smul_apply, Units.smul_def]
        · dsimp only
          change (f.1 : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂)
            (η i * ((h : GL (Fin (a + b)) F) * (u : GL (Fin (a + b)) F))) = _
          rw [← mul_assoc]
          exact hfR (u : GL (Fin (a + b)) F) hu (η i * (h : GL (Fin (a + b)) F))
      let SF : Set (Quotient (QuotientGroup.rightRel P)) :=
        π '' Function.support (f.1 : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂)
      have hSF_closed : IsClosed SF := by
        rw [← isOpen_compl_iff]
        have hSF_compl : SFᶜ =
            π '' {g : GL (Fin (a + b)) F |
              (f.1 : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) g = 0} := by
          ext q; induction q using Quotient.inductionOn with | h g =>
          simp only [SF, Set.mem_compl_iff, Set.mem_image, Function.mem_support, Set.mem_ofPred_eq]
          constructor
          · intro hnot
            exact ⟨g, by_contra fun hg0 ↦ hnot ⟨g, hg0, rfl⟩, rfl⟩
          · rintro ⟨x, hx0, hπeq⟩ ⟨y, hy_ne, hπy⟩
            have hrel : y * x⁻¹ ∈ P :=
              QuotientGroup.rightRel_apply.mp (Quotient.exact (hπeq.trans hπy.symm))
            have hy_eq : y = (⟨y * x⁻¹, hrel⟩ : P).1 * x := by simp [inv_mul_cancel_right]
            have hfy := hfL ⟨y * x⁻¹, hrel⟩ x
            rw [← hy_eq, hx0, map_zero, smul_zero] at hfy
            exact hy_ne hfy
        rw [hSF_compl]
        refine (isOpenMap_rightRel_mk P) _ (isOpen_iff_mem_nhds.mpr fun g hg0 ↦ ?_)
        have hnhds : (fun u : GL (Fin (a + b)) F ↦ g * u) ''
            (Kf : Set (GL (Fin (a + b)) F)) ∈ 𝓝 g :=
          ((Homeomorph.mulLeft g).isOpenMap _ Kf.isOpen).mem_nhds ⟨1, Kf.one_mem, mul_one g⟩
        refine Filter.mem_of_superset hnhds ?_
        rintro _ ⟨u, hu, rfl⟩
        change (f.1 : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) (g * u) = 0
        rw [hfR u hu g]; exact hg0
      let SZ : Set Z := (Subtype.val : Z → _) ⁻¹' SF
      have hSZ_comp : IsCompact SZ := by
        have hSF_sub_UY : SF ⊆ π '' Ysucc := Set.image_mono hsupp_Ysucc
        have hSFZ_closed : IsClosed (SF ∩ Z) := by
          rw [← isOpen_compl_iff]
          have hcompl_eq : (SF ∩ Z)ᶜ = SFᶜ ∪ (π '' (Ysucc \ doubleCoset P H (η i))) := by
            ext q; constructor
            · intro hnot
              by_cases hqSF : q ∈ SF
              · right
                have hqZ : q ∉ Z := fun hz ↦ hnot ⟨hqSF, hz⟩
                rcases hSF_sub_UY hqSF with ⟨y, hyY, rfl⟩
                exact ⟨y, ⟨hyY, fun hyDC ↦ hqZ ⟨y, hyDC, rfl⟩⟩, rfl⟩
              · exact Or.inl hqSF
            · rintro (hqnotSF | ⟨y, ⟨_, hynotDC⟩, rfl⟩) ⟨hqSF, hqZ⟩
              · exact hqnotSF hqSF
              · rcases hqZ with ⟨x, hxDC, hπeq⟩
                have hrel : y * x⁻¹ ∈ P :=
                  QuotientGroup.rightRel_apply.mp (Quotient.exact hπeq)
                rcases hxDC with ⟨p, hp, h, hh, rfl⟩
                exact hynotDC ⟨(y * (p * η i * h)⁻¹) * p, P.mul_mem hrel hp, h, hh, by group⟩
          rw [hcompl_eq]
          exact hSF_closed.isOpen_compl.union ((isOpenMap_rightRel_mk P) _ hcompl_open)
        have hSZ_img : (Subtype.val : Z → _) '' SZ = SF ∩ Z := by
          ext q; constructor
          · rintro ⟨⟨_, hqZ⟩, hqSF, rfl⟩; exact ⟨hqSF, hqZ⟩
          · rintro ⟨hqSF, hqZ⟩; exact ⟨⟨q, hqZ⟩, hqSF, rfl⟩
        exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (hSZ_img ▸ hSFZ_closed.isCompact)
      have hSH_comp : IsCompact (hΦ ⁻¹' SZ) := hΦ.isCompact_preimage.mpr hSZ_comp
      obtain ⟨C, hC_comp, hC_sub⟩ := exists_compact_mul_of_isCompact_quotient Hi hSH_comp
      refine Representation.mem_compactSmoothIndSubmodule_iff.mpr ⟨hsmooth, C, hC_comp, fun h hh ↦
        hC_sub ?_⟩
      change (hΦ (Quotient.mk (QuotientGroup.rightRel Hi) h)).1 ∈ SF
      exact ⟨η i * (h : GL (Fin (a + b)) F), hh, rfl⟩⟩
  let resMap : Representation.IntertwiningMap (V i.succ).toRepresentation
      (Representation.compactSmoothInd Hi τi) :=
    { toLinearMap :=
        { toFun := resFun
          map_add' _ _ := Subtype.ext rfl
          map_smul' _ _ := Subtype.ext rfl }
      isIntertwining' x := LinearMap.ext fun f ↦ Subtype.ext <| funext fun h ↦ by
        change (f.1 : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂)
            (η i * (h : GL (Fin (a + b)) F) * (x : GL (Fin (a + b)) F)) =
          (f.1 : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂)
            (η i * ((h : GL (Fin (a + b)) F) * (x : GL (Fin (a + b)) F)))
        rw [mul_assoc] }
  have hker : ∀ f : (V i.succ).toSubmodule,
      resMap f = 0 ↔ f ∈ subrepComap (V i.castSucc) (V i.succ) := by
    intro f
    constructor
    · intro h0 g hg
      have hfY : g ∈ Ysucc := f.2 hg
      by_contra hgprev
      have hgprev' : g ∉ Yprev := hgprev
      have hgDC : g ∈ doubleCoset P H (η i) := by
        by_contra hgnotDC
        have hmem : g ∈ Ysucc \ doubleCoset P H (η i) := ⟨hfY, hgnotDC⟩
        rw [hdiff_eq] at hmem
        exact hgprev' hmem
      rcases hgDC with ⟨p, hp, h, hh, rfl⟩
      obtain ⟨hfL, _, _⟩ := Representation.mem_smoothParabolicIndSubmodule_iff.mp f.1.2
      have hval0 : (f.1 : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) (η i * h) = 0 :=
        congrFun (congrArg Subtype.val h0) ⟨h, hh⟩
      have hmul : p * η i * h = (⟨p, hp⟩ : P).1 * (η i * h) := by simp [mul_assoc]
      have hfp := hfL ⟨p, hp⟩ (η i * h)
      rw [← hmul, hval0, map_zero, smul_zero] at hfp
      exact hg hfp
    · intro hfprev
      apply Subtype.ext; funext h
      change (f.1 : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) (η i * (h : GL (Fin (a + b)) F)) = 0
      by_contra hne
      have hprev_mem : η i * (h : GL (Fin (a + b)) F) ∈ Yprev := hfprev hne
      rw [← hdiff_eq] at hprev_mem
      exact hprev_mem.2 ⟨1, P.one_mem, (h : GL (Fin (a + b)) F), h.2, by simp⟩
  have hsurj : Function.Surjective resMap := fun φ ↦ by
    obtain ⟨f, hf_supp, hf_eq⟩ := exists_parabolicInd_lift_of_orbit_locallyClosed
      hP_closed hH_closed (η i) (hopen i.succ) hYsucc_left hsub_DC hcompl_open
      (isSmooth_twoBlockParabolicRep hσ₁ hσ₂) φ
    refine ⟨⟨f, hf_supp⟩, Subtype.ext (funext hf_eq)⟩
  let linEquiv :
      ((V i.succ).toSubmodule ⧸ (subrepComap (V i.castSucc) (V i.succ)).toSubmodule) ≃ₗ[ℂ]
        Representation.compactSmoothIndSubmodule Hi τi :=
    LinearEquiv.ofBijective
      ((subrepComap (V i.castSucc) (V i.succ)).toSubmodule.liftQ resMap.toLinearMap
        fun f hf ↦ LinearMap.mem_ker.mpr ((hker f).mpr hf))
      ⟨fun q₁ q₂ hEq ↦ by
        induction q₁ using Submodule.Quotient.induction_on with | _ f₁ =>
        induction q₂ using Submodule.Quotient.induction_on with | _ f₂ =>
        rw [Submodule.Quotient.eq]
        refine (hker (f₁ - f₂)).mp ?_
        change resMap.toLinearMap (f₁ - f₂) = 0
        rw [map_sub, sub_eq_zero]
        exact hEq,
      fun φ ↦ by
        obtain ⟨f, rfl⟩ := hsurj φ
        exact ⟨Submodule.Quotient.mk f, rfl⟩⟩
  exact
    { toLinearEquiv := linEquiv
      isIntertwining' h := LinearMap.ext fun q ↦ by
        induction q using Submodule.Quotient.induction_on with | _ f =>
        exact LinearMap.congr_fun (resMap.isIntertwining' h) f }

/-- **Under standard Lean axioms, orbit filtration Hom isomorphism**
(`thm:pgl_bernstein_zelevinsky_geometric`(iii)): for a closed unimodular subgroup $H$ and pairwise
disjoint $(P_{a,b}, H)$-double cosets with open partial unions,
$\mathrm{Hom}_H(V_{i+1} / V_i, \mathbf{1}) \simeq_{\mathbb{C}}
\mathrm{Hom}_{P_i}(\sigma_1 \boxtimes \sigma_2, \delta_{P_i}\delta_{P_{a,b}}^{-1/2})$. -/
noncomputable def orbitFiltrationFrobeniusEquiv {a b : ℕ}
    {H : Subgroup (GL (Fin (a + b)) F)}
    (hH_closed : IsClosed (H : Set (GL (Fin (a + b)) F)))
    (hH_uni : let _ : LocallyCompactSpace H := hH_closed.locallyCompactSpace
      MeasureTheory.IsUnimodularGroup H)
    {N : ℕ} (η : Fin N → GL (Fin (a + b)) F)
    (hopen : ∀ k : Fin (N + 1), IsOpen (orbitPartialUnion (twoBlockParabolic F a b) H η k))
    (hdisj : ∀ i j : Fin N, i ≠ j →
      Disjoint (doubleCoset (twoBlockParabolic F a b) H (η i))
        (doubleCoset (twoBlockParabolic F a b) H (η j)))
    {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {σ₁ : Representation ℂ (GL (Fin a) F) V₁} {σ₂ : Representation ℂ (GL (Fin b) F) V₂}
    (hσ₁ : σ₁.IsSmooth) (hσ₂ : σ₂.IsSmooth) (i : Fin N) :
    let V : Fin (N + 1) → Subrepresentation ((parabolicInd σ₁ σ₂).comp H.subtype) :=
      fun k ↦ orbitSupportSubrep σ₁ σ₂ H (orbitPartialUnion (twoBlockParabolic F a b) H η k)
        (fun _ hg h ↦ orbitPartialUnion_right_mul_mem (twoBlockParabolic F a b) H η k hg h)
    Representation.IntertwiningMap
      (subrepQuotient (V i.castSucc) (V i.succ)) (charRep (1 : H →* ℂ)) ≃ₗ[ℂ]
    Representation.IntertwiningMap
      (inflateTwoBlockRep σ₁ σ₂ (orbitStabilizerSubgroup F a b H (η i)) inf_le_left)
      (charRep (orbitModulusChar (orbitStabilizerSubgroup F a b H (η i)) inf_le_left
        (isClosed_orbitStabilizerSubgroup hH_closed (η i)))) := by
  intro V
  let e_sub := orbitFiltrationSubquotientEquiv hH_closed η hopen hdisj hσ₁ hσ₂ i
  let e_hom : Representation.IntertwiningMap
      (subrepQuotient (V i.castSucc) (V i.succ)) (charRep (1 : H →* ℂ)) ≃ₗ[ℂ]
    Representation.IntertwiningMap
      (Representation.compactSmoothInd
        (orbitInducingSubgroup (twoBlockParabolic F a b) H (η i))
        (orbitInducingRep (twoBlockParabolic F a b) H (twoBlockLeviProj F a b)
          (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂) (η i)))
      (charRep (1 : H →* ℂ)) :=
    { toFun L := L.comp e_sub.symm.toIntertwiningMap
      invFun L := L.comp e_sub.toIntertwiningMap
      left_inv L := Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦
        congrArg L (e_sub.symm_apply_apply x))
      right_inv L := Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦
        congrArg L (e_sub.apply_symm_apply x))
      map_add' _ _ := by apply Representation.IntertwiningMap.ext; ext x; rfl
      map_smul' _ _ := by apply Representation.IntertwiningMap.ext; ext x; rfl }
  exact e_hom.trans (orbitStabilizerFrobeniusEquiv hH_closed hH_uni (η i) hσ₁ hσ₂)

/-- **Finite-orbit geometric lemma filtration** (`thm:pgl_bernstein_zelevinsky_geometric`(iii)):
for finitely many pairwise disjoint $(P_{a,b}, H)$-double cosets whose partial unions are open,
each filtration quotient $V_{i+1} / V_i$ satisfies
$V_{i+1} / V_i \simeq_H \mathrm{c\text{-}Ind}_{H_i}^H(\tau_i)$ and
$\mathrm{Hom}_H(V_{i+1} / V_i, \mathbf{1}) \simeq_{\mathbb{C}}
\mathrm{Hom}_{P_i}(\sigma_1 \boxtimes \sigma_2, \delta_{P_i} \delta_P^{-1/2})$. -/
theorem geometricLemma_filtration_hom {a b : ℕ}
    {H : Subgroup (GL (Fin (a + b)) F)}
    (hH_closed : IsClosed (H : Set (GL (Fin (a + b)) F)))
    (hH_uni : let _ : LocallyCompactSpace H := hH_closed.locallyCompactSpace
      MeasureTheory.IsUnimodularGroup H)
    {N : ℕ} (η : Fin N → GL (Fin (a + b)) F)
    (hopen : ∀ k : Fin (N + 1), IsOpen (orbitPartialUnion (twoBlockParabolic F a b) H η k))
    (hdisj : ∀ i j : Fin N, i ≠ j →
      Disjoint (doubleCoset (twoBlockParabolic F a b) H (η i))
        (doubleCoset (twoBlockParabolic F a b) H (η j)))
    {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {σ₁ : Representation ℂ (GL (Fin a) F) V₁} {σ₂ : Representation ℂ (GL (Fin b) F) V₂}
    (hσ₁ : σ₁.IsSmooth) (hσ₂ : σ₂.IsSmooth) (i : Fin N) :
    let V : Fin (N + 1) → Subrepresentation ((parabolicInd σ₁ σ₂).comp H.subtype) :=
      fun k ↦ orbitSupportSubrep σ₁ σ₂ H (orbitPartialUnion (twoBlockParabolic F a b) H η k)
        (fun _ hg h ↦ orbitPartialUnion_right_mul_mem (twoBlockParabolic F a b) H η k hg h)
    Nonempty ((subrepQuotient (V i.castSucc) (V i.succ)).Equiv
      (Representation.compactSmoothInd
        (orbitInducingSubgroup (twoBlockParabolic F a b) H (η i))
        (orbitInducingRep (twoBlockParabolic F a b) H (twoBlockLeviProj F a b)
          (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂) (η i)))) ∧
    Nonempty (Representation.IntertwiningMap
      (subrepQuotient (V i.castSucc) (V i.succ)) (charRep (1 : H →* ℂ)) ≃ₗ[ℂ]
      Representation.IntertwiningMap
        (inflateTwoBlockRep σ₁ σ₂ (orbitStabilizerSubgroup F a b H (η i)) inf_le_left)
        (charRep (orbitModulusChar (orbitStabilizerSubgroup F a b H (η i)) inf_le_left
          (isClosed_orbitStabilizerSubgroup hH_closed (η i))))) :=
  ⟨⟨orbitFiltrationSubquotientEquiv hH_closed η hopen hdisj hσ₁ hσ₂ i⟩,
    ⟨orbitFiltrationFrobeniusEquiv hH_closed hH_uni η hopen hdisj hσ₁ hσ₂ i⟩⟩

/-- Necessary condition from the geometric lemma: if `parabolicInd σ₁ σ₂` is $H$-distinguished and
the open partial unions cover $\mathrm{GL}_{a+b}(F)$, then
$\mathrm{Hom}_{P_i}(\sigma_1 \boxtimes \sigma_2, \delta_{P_i} \delta_P^{-1/2}) \neq 0$ for at least
one orbit $i \in \mathrm{Fin}\ N$. -/
theorem exists_orbit_stabilizer_hom_of_isTrivDistinguished {a b : ℕ}
    {H : Subgroup (GL (Fin (a + b)) F)}
    (hH_closed : IsClosed (H : Set (GL (Fin (a + b)) F)))
    (hH_uni : let _ : LocallyCompactSpace H := hH_closed.locallyCompactSpace
      MeasureTheory.IsUnimodularGroup H)
    {N : ℕ} (η : Fin N → GL (Fin (a + b)) F)
    (hopen : ∀ k : Fin (N + 1), IsOpen (orbitPartialUnion (twoBlockParabolic F a b) H η k))
    (hdisj : ∀ i j : Fin N, i ≠ j →
      Disjoint (doubleCoset (twoBlockParabolic F a b) H (η i))
        (doubleCoset (twoBlockParabolic F a b) H (η j)))
    (hcover : orbitPartialUnion (twoBlockParabolic F a b) H η (Fin.last N) = Set.univ)
    {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {σ₁ : Representation ℂ (GL (Fin a) F) V₁} {σ₂ : Representation ℂ (GL (Fin b) F) V₂}
    (hσ₁ : σ₁.IsSmooth) (hσ₂ : σ₂.IsSmooth)
    (hdist : IsTrivDistinguished H (parabolicInd σ₁ σ₂)) :
    ∃ i : Fin N, Nontrivial (Representation.IntertwiningMap
      (inflateTwoBlockRep σ₁ σ₂ (orbitStabilizerSubgroup F a b H (η i)) inf_le_left)
      (charRep (orbitModulusChar (orbitStabilizerSubgroup F a b H (η i)) inf_le_left
        (isClosed_orbitStabilizerSubgroup hH_closed (η i))))) := by
  let V : Fin (N + 1) → Subrepresentation ((parabolicInd σ₁ σ₂).comp H.subtype) :=
    fun k ↦ orbitSupportSubrep σ₁ σ₂ H (orbitPartialUnion (twoBlockParabolic F a b) H η k)
      (fun _ hg h ↦ orbitPartialUnion_right_mul_mem (twoBlockParabolic F a b) H η k hg h)
  have h0 : V 0 = ⊥ := by
    apply Subrepresentation.toSubmodule_injective; ext f
    change Function.support (f : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) ⊆
      orbitPartialUnion (twoBlockParabolic F a b) H η 0 ↔ f = 0
    rw [orbitPartialUnion_zero, Set.subset_empty_iff, Function.support_eq_empty_iff]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ by rw [h]; rfl⟩
  have hN : V (Fin.last N) = ⊤ := by
    apply Subrepresentation.toSubmodule_injective; ext f
    change Function.support (f : GL (Fin (a + b)) F → V₁ ⊗[ℂ] V₂) ⊆
      orbitPartialUnion (twoBlockParabolic F a b) H η (Fin.last N) ↔ True
    rw [hcover]; simp
  have hmono : ∀ i : Fin N, V i.castSucc ≤ V i.succ := fun i f hf ↦
    Set.Subset.trans hf (orbitPartialUnion_mono (twoBlockParabolic F a b) H η
      (Fin.castSucc_le_succ i))
  obtain ⟨i, hi⟩ := exists_filtration_quotient_nontrivial_of_nontrivial V h0 hN hmono hdist
  let e := orbitFiltrationFrobeniusEquiv hH_closed hH_uni η hopen hdisj hσ₁ hσ₂ i
  exact ⟨i, e.toEquiv.nontrivial_congr.mp hi⟩

end FiniteOrbitGeometricLemma

/-! ### Section 4: Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples
-/

section StandardAxiomsBaseCasesAndSharpness

/-- **Base case (under standard Lean axioms) 1 (open-subgroup Frobenius reciprocity)**: for any
topological group $H$,
open subgroup $U \le H$, smooth representation $\tau$ of $U$, and character $\chi : H \to
\mathbb{C}$, Frobenius reciprocity yields a $\mathbb{C}$-linear isomorphism
$\mathrm{Hom}_H(\mathrm{c\text{-}Ind}_U^H(\tau), \chi) \simeq_{\mathbb{C}}
\mathrm{Hom}_U(\tau, \chi|_U)$. -/
noncomputable def openSubgroupCompactSmoothIndHomEquiv {H W : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup W] [Module ℂ W]
    (U : OpenSubgroup H) {τ : Representation ℂ U.toSubgroup W} (hτ : τ.IsSmooth) (χ : H →* ℂ) :
    Representation.IntertwiningMap (Representation.compactSmoothInd U.toSubgroup τ) (charRep χ)
      ≃ₗ[ℂ] Representation.IntertwiningMap τ (charRep (χ.comp U.toSubgroup.subtype)) :=
  Representation.compactSmoothIndFrobeniusEquiv U hτ (charRep χ)

/-- **Base case (under standard Lean axioms) 2 (discrete closed-orbit restriction surjectivity)**:
  on
any discrete
topological group $G$, the restriction map from smooth parabolic induction on $G$ to compact smooth
induction on a subgroup $H$ with $(P \cap H) \backslash H$ compact is surjective. -/
theorem discrete_restrictToClosedOrbit_surjective {G M W : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [IsTopologicalGroup G] [Group M] [AddCommGroup W] [Module ℂ W]
    (P H : Subgroup G) (q : P →* M) (δ : M →* ℂˣ) (σ : Representation ℂ M W)
    (hcomp : ∃ C : Set H, IsCompact C ∧ ((P.subgroupOf H : Subgroup H) : Set H) * C = Set.univ) :
    Function.Surjective (restrictToClosedOrbitMap P H q δ σ hcomp) := by
  classical
  intro φ
  have hwd : ∀ {p₁ p₂ : P} {h₁ h₂ : H}, (p₁ : G) * (h₁ : G) = (p₂ : G) * (h₂ : G) →
      (δ (q p₁) : ℂˣ) • σ (q p₁) ((φ : H → W) h₁) =
        (δ (q p₂) : ℂˣ) • σ (q p₂) ((φ : H → W) h₂) := by
    intro p₁ p₂ h₁ h₂ heq
    have hre : (h₂ : G) * (h₁ : G)⁻¹ = (p₂ : G)⁻¹ * (p₁ : G) := by
      calc (h₂ : G) * (h₁ : G)⁻¹ = (p₂ : G)⁻¹ * ((p₂ : G) * (h₂ : G)) * (h₁ : G)⁻¹ := by group
        _ = (p₂ : G)⁻¹ * ((p₁ : G) * (h₁ : G)) * (h₁ : G)⁻¹ := by rw [← heq]
        _ = (p₂ : G)⁻¹ * (p₁ : G) := by group
    have hmemP : ((h₂ * h₁⁻¹ : H) : G) ∈ P := by
      change (h₂ : G) * (h₁ : G)⁻¹ ∈ P; rw [hre]; exact P.mul_mem (P.inv_mem p₂.2) p₁.2
    let u : P.subgroupOf H := ⟨h₂ * h₁⁻¹, hmemP⟩
    have hφ2 : (φ : H → W) h₂ = parabolicSubgroupRep P H q δ σ u ((φ : H → W) h₁) := by
      simpa only [u, inv_mul_cancel_right] using
        Representation.compactSmoothIndSubmodule_apply_mul_left φ u h₁
    have hu_eq : subgroupOfToLeft P H u = p₂⁻¹ * p₁ := Subtype.ext hre
    rw [hφ2, parabolicSubgroupRep_apply, hu_eq]
    simp only [map_mul, map_inv, Units.smul_def, LinearMap.map_smul, smul_smul, mul_apply_eq_comp,
      Units.val_mul]
    rw [← mul_assoc, Units.mul_inv, one_mul, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,
      map_one, one_apply_eq_self]
  let f : G → W := fun g ↦
    if hg : ∃ (p : P) (h : H), (p : G) * (h : G) = g then
      (δ (q hg.choose) : ℂˣ) • σ (q hg.choose) ((φ : H → W) hg.choose_spec.choose)
    else 0
  have hf_on : ∀ (p : P) (h : H),
      f ((p : G) * (h : G)) = (δ (q p) : ℂˣ) • σ (q p) ((φ : H → W) h) := fun p h ↦ by
    have hg : ∃ (p' : P) (h' : H), (p' : G) * (h' : G) = (p : G) * (h : G) := ⟨p, h, rfl⟩
    simp only [f, dite_eq_left hg]
    exact hwd hg.choose_spec.choose_spec
  have hf_mem : f ∈ Representation.smoothParabolicIndSubmodule P q δ σ := by
    refine ⟨fun p g ↦ ?_, ⟨⊥, isOpen_discrete _⟩, fun x hx g ↦ by
      have hx1 : x = 1 := hx; rw [hx1, mul_one]⟩
    by_cases hg : ∃ (p' : P) (h' : H), (p' : G) * (h' : G) = g
    · obtain ⟨p', h', rfl⟩ := hg
      have hmul : (p : G) * ((p' : G) * (h' : G)) = ((p * p' : P) : G) * (h' : G) := by
        simp [mul_assoc]
      rw [hmul, hf_on (p * p') h', hf_on p' h']
      simp only [map_mul, Units.smul_def, LinearMap.map_smul, smul_smul, mul_apply_eq_comp,
        Units.val_mul]
    · have hpg : ¬ ∃ (p' : P) (h' : H), (p' : G) * (h' : G) = (p : G) * g := fun ⟨p', h', hEq⟩ ↦
        hg ⟨p⁻¹ * p', h', by
          change ((p : G)⁻¹ * (p' : G)) * (h' : G) = g
          rw [mul_assoc, hEq, inv_mul_cancel_left]⟩
      simp only [f, dite_eq_right hg, dite_eq_right hpg, map_zero, smul_zero]
  refine ⟨⟨f, hf_mem⟩, Subtype.ext (funext fun h ↦ ?_)⟩
  simpa using hf_on 1 h

/-- **Sharpness (under standard Lean axioms) counterexample 1 (necessity of closedness of $P \cdot
H$)**: in
$G = \mathbb{N} \to \mathrm{Multiplicative}(\mathrm{ZMod}\ 2)$, the finitely supported subgroup
$H = \bigoplus_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ is not closed, and the constant function
$1 \in \mathrm{Ind}_\bot^G(\mathbf{1})$ restricts on $H$ outside
$\mathrm{c\text{-}Ind}_\bot^H(\mathbf{1})$. -/
theorem exists_nonclosed_subgroup_restrict_not_mem_compactSmoothInd :
    ∃ (H : Subgroup (ℕ → Multiplicative (ZMod 2))),
      ¬ IsClosed (H : Set (ℕ → Multiplicative (ZMod 2))) ∧
      ∃ f : Representation.smoothParabolicIndSubmodule
        (⊥ : Subgroup (ℕ → Multiplicative (ZMod 2)))
        (1 : (⊥ : Subgroup (ℕ → Multiplicative (ZMod 2))) →* Unit) (1 : Unit →* ℂˣ)
        (charRep (1 : Unit →* ℂ)),
        (fun h : H ↦ (f : (ℕ → Multiplicative (ZMod 2)) → ℂ) (h : ℕ → Multiplicative (ZMod 2))) ∉
          Representation.compactSmoothIndSubmodule
            ((⊥ : Subgroup (ℕ → Multiplicative (ZMod 2))).subgroupOf H)
            (parabolicSubgroupRep (⊥ : Subgroup (ℕ → Multiplicative (ZMod 2))) H
              (1 : (⊥ : Subgroup (ℕ → Multiplicative (ZMod 2))) →* Unit) (1 : Unit →* ℂˣ)
              (charRep (1 : Unit →* ℂ))) := by
  let G := ℕ → Multiplicative (ZMod 2)
  let H : Subgroup G :=
    { carrier := {x : G | {n : ℕ | x n ≠ 1}.Finite}
      one_mem' := by
        have h : {n : ℕ | (1 : G) n ≠ 1} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h rfl
        rw [Set.mem_ofPred_eq, h]; exact Set.finite_empty
      mul_mem' := fun {a b} ha hb ↦ (ha.union hb).subset fun n hn ↦ by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hn (show a n * b n = 1 by rw [h.1, h.2, mul_one])
      inv_mem' := fun {a} ha ↦ ha.subset fun n hn ↦ fun h0 ↦
        hn (show (a n)⁻¹ = 1 by rw [h0, inv_one]) }
  have hH_not_closed : ¬ IsClosed (H : Set G) := by
    intro hcl
    let x₀ : G := fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
    have hx₀_mem : x₀ ∈ closure (H : Set G) := by
      rw [mem_closure_iff]; intro U hU hx₀U; rw [isOpen_pi_iff] at hU
      obtain ⟨I, u, hu, hIU⟩ := hU x₀ hx₀U
      let y : G := fun n ↦ if n ∈ I then Multiplicative.ofAdd (1 : ZMod 2) else 1
      have hyH : y ∈ H := I.finite_toSet.subset fun n hn ↦ by
        by_contra hnI
        have hnI' : n ∉ I := by simpa using hnI
        exact hn (show y n = 1 by simp [y, hnI'])
      have hyU : y ∈ U := hIU fun n hnI ↦ by
        have hnI' : n ∈ I := by simpa using hnI
        have hyn : y n = x₀ n := by simp [y, x₀, hnI']
        rw [hyn]; exact (hu n hnI').2
      exact ⟨y, hyU, hyH⟩
    rw [hcl.closure_eq] at hx₀_mem
    have hinf : ({n : ℕ | x₀ n ≠ 1}).Infinite := by
      have heq : {n : ℕ | x₀ n ≠ 1} = Set.univ := Set.eq_univ_of_forall fun _ h ↦
        one_ne_zero (Multiplicative.ofAdd.injective h)
      rw [heq]; exact Set.infinite_univ
    exact hinf hx₀_mem
  let f₁ : Representation.smoothParabolicIndSubmodule
      (⊥ : Subgroup G) (1 : (⊥ : Subgroup G) →* Unit) (1 : Unit →* ℂˣ)
      (charRep (1 : Unit →* ℂ)) :=
    ⟨fun _ ↦ 1, ⟨fun _ _ ↦ by simp, ⊤, fun _ _ _ ↦ rfl⟩⟩
  refine ⟨H, hH_not_closed, f₁, fun hmem ↦ ?_⟩
  obtain ⟨_, C, hC, hsupp⟩ := Representation.mem_compactSmoothIndSubmodule_iff.mp hmem
  have hC_univ : C = Set.univ := Set.eq_univ_of_forall fun h ↦ by
    rcases Set.mem_mul.mp (hsupp (show h ∈ Function.support (fun _ : H ↦ (1 : ℂ)) by simp)) with
      ⟨p, hp, c, hc, hpc⟩
    have hp1 : p = 1 := Subtype.ext hp
    rw [hp1, one_mul] at hpc; exact hpc ▸ hc
  have hH_comp : IsCompact (H : Set G) := by
    have hC_img := hC.image continuous_subtype_val
    rwa [hC_univ, Set.image_univ, Subtype.range_coe] at hC_img
  exact hH_not_closed hH_comp.isClosed

/-- **Sharpness (under standard Lean axioms) counterexample 2 (modulus-twist sharpness on
$P_{1,1}(F)$)**: over every
non-Archimedean local field $F$, $\mathrm{Hom}_{P_{1,1}}(\mathbf{1} \boxtimes \mathbf{1},
\mathbf{1}) \neq 0$ whereas $\mathrm{Hom}_{P_{1,1}}(\mathbf{1} \boxtimes \mathbf{1},
\delta_{P_{1,1}}^{-1/2}) = 0$. -/
theorem exists_twoBlockParabolic_modulus_sharpness
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    let σ₁ : Representation ℂ (GL (Fin 1) F) ℂ := charRep 1
    let σ₂ : Representation ℂ (GL (Fin 1) F) ℂ := charRep 1
    let ρ : Representation ℂ (twoBlockParabolic F 1 1) (ℂ ⊗[ℂ] ℂ) :=
      inflateTwoBlockRep σ₁ σ₂ (twoBlockParabolic F 1 1) le_rfl
    let δInvHalf : twoBlockParabolic F 1 1 →* ℂ :=
      (Units.coeHom ℂ).comp (((twoBlockModularSqrtUnit F 1 1)⁻¹).comp (twoBlockLeviProj F 1 1))
    Nontrivial (Representation.IntertwiningMap ρ (charRep (1 : twoBlockParabolic F 1 1 →* ℂ))) ∧
    Subsingleton (Representation.IntertwiningMap ρ (charRep δInvHalf)) := by
  intro σ₁ σ₂ ρ δInvHalf
  have hρ_tmul : ∀ (p : twoBlockParabolic F 1 1) (z w : ℂ), ρ p (z ⊗ₜ[ℂ] w) = z ⊗ₜ[ℂ] w := by
    intro p z w
    change (σ₁.externalTensor σ₂ (twoBlockLeviProj F 1 1 p)) (z ⊗ₜ[ℂ] w) = z ⊗ₜ[ℂ] w
    rw [Representation.externalTensor_apply_tmul]
    simp [σ₁, σ₂]
  constructor
  · rw [nontrivial_iff_exists_ne 0]
    let ℓ : Representation.IntertwiningMap ρ (charRep (1 : twoBlockParabolic F 1 1 →* ℂ)) :=
      { toLinearMap := TensorProduct.lid ℂ ℂ
        isIntertwining' p := TensorProduct.ext' fun z w ↦ by
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hρ_tmul, charRep_apply,
            MonoidHom.one_apply, one_mul] }
    refine ⟨ℓ, fun h0 ↦ ?_⟩
    have h1 := DFunLike.congr_fun h0 ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)); simp [ℓ] at h1
  · obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := F) (Multiplicative.ofAdd (1 : ℤ))
    let g₁ : GL (Fin 1) F := diagUnit fun _ ↦ ϖ
    obtain ⟨p, hp⟩ := twoBlockLeviProj_surjective F 1 1 (g₁, 1)
    have hν_ne : nuChar F 1 g₁ ≠ 1 := by
      have hdet : g₁.det = ϖ := Units.ext <| by
        rw [Matrix.GeneralLinearGroup.val_det_apply, diagUnit_def, Matrix.det_diagonal]; simp
      have hq : (1 : ℝ) < (Nat.card 𝓀[F] : ℝ) := by
        exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
      have hval : (nuChar F 1 g₁ : ℝ) = (Nat.card 𝓀[F] : ℝ) ^ (-1 : ℤ) := by
        rw [nuChar_apply, hdet, TauCeti.normalizedAbsoluteValue_coe, hϖ]; push_cast; rfl
      intro heq
      have h1 : (Nat.card 𝓀[F] : ℝ) ^ (-1 : ℤ) = 1 := by rw [← hval, heq, NNReal.coe_one]
      rw [zpow_neg_one, inv_eq_one] at h1; linarith
    have hδ_ne : δInvHalf p ≠ 1 := by
      intro h1
      have hinv1 : ((twoBlockModularSqrtUnit F 1 1 (g₁, 1))⁻¹ : ℂ) = 1 := by
        simpa [δInvHalf, hp] using h1
      have hval1 : (twoBlockModularSqrtUnit F 1 1 (g₁, 1) : ℂ) = 1 := by
        simpa using congrArg Inv.inv hinv1
      have hsq := twoBlockModularSqrtUnit_sq F 1 1 (g₁, 1)
      rw [hval1, one_pow, twoBlockModularChar_apply, pow_one, map_one, inv_one, one_pow,
        mul_one] at hsq
      exact hν_ne (NNReal.coe_injective (Complex.ofReal_injective hsq.symm))
    refine ⟨fun f₁ f₂ ↦ Representation.IntertwiningMap.ext (TensorProduct.ext' fun z w ↦ ?_)⟩
    have hzero : ∀ f : Representation.IntertwiningMap ρ (charRep δInvHalf),
        f (z ⊗ₜ[ℂ] w) = 0 := fun f ↦ by
      have h := Representation.IntertwiningMap.isIntertwining ρ (charRep δInvHalf) f p (z ⊗ₜ[ℂ] w)
      rw [hρ_tmul, charRep_apply] at h
      exact (mul_eq_zero.mp (show (δInvHalf p - 1) * f (z ⊗ₜ[ℂ] w) = 0 by
        linear_combination -h)).resolve_left (sub_ne_zero.mpr hδ_ne)
    change f₁ (z ⊗ₜ[ℂ] w) = f₂ (z ⊗ₜ[ℂ] w)
    rw [hzero f₁, hzero f₂]

/-- **Sharpness (under standard Lean axioms) counterexample 3 (necessity of $\mathrm{Hom}_H(C, \chi)
= 0$ in
`homSpace_exact_injective`)**: on `Multiplicative ℤ` acting trivially on
$0 \to \mathbb{C} \to \mathbb{C} \times \mathbb{C} \to \mathbb{C} \to 0$, restriction
$\mathrm{Hom}_H(\mathbb{C} \times \mathbb{C}, \mathbf{1}) \to \mathrm{Hom}_H(\mathbb{C},
\mathbf{1})$ is not injective. -/
theorem not_injective_precompIntertwining_of_nontrivial_quotient :
    let H := Multiplicative ℤ
    let ρA : Representation ℂ H ℂ := Representation.trivial ℂ H ℂ
    let ρB : Representation ℂ H (ℂ × ℂ) := Representation.trivial ℂ H (ℂ × ℂ)
    let i : Representation.IntertwiningMap ρA ρB :=
      { toLinearMap := LinearMap.inl ℂ ℂ ℂ
        isIntertwining' _ := LinearMap.ext fun _ ↦ rfl }
    ¬ Function.Injective (precompIntertwining (χ := (1 : H →* ℂ)) i) := by
  intro H ρA ρB i hinj
  let ℓ₁ : Representation.IntertwiningMap ρB (charRep (1 : H →* ℂ)) :=
    { toLinearMap := LinearMap.snd ℂ ℂ ℂ
      isIntertwining' _ := LinearMap.ext fun _ ↦ by simp [ρB] }
  have h0 : ℓ₁ = 0 := hinj (Representation.IntertwiningMap.ext (LinearMap.ext fun z ↦ by
    simp [ℓ₁, i]))
  have h1 := DFunLike.congr_fun h0 ((0 : ℂ), (1 : ℂ)); simp [ℓ₁] at h1

end StandardAxiomsBaseCasesAndSharpness

end PadicGL
