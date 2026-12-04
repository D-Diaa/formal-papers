/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Combinatorics.Polytope.Maniplex.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Regularity, Hereditary Maniplexes, and the Flat Amalgamation Property

Foundational theory of facet stabilizers, hereditary maniplexes, the normal closure `N⁺_{n-1}` and
the Flat Amalgamation Property (`HasFacetFAP`) on regular maniplexes, together with the rank-2
regularity theorem (`isRegular_of_rank_two`) and its rank-3 facet corollary.

## Main declarations

* `PaperLib.Maniplex.facetStabilizer`, `PaperLib.Maniplex.restrictFacetStabilizer`,
  `PaperLib.Maniplex.restrictFacetStabilizer_injective`.
* `PaperLib.Maniplex.IsHereditary`, `PaperLib.Maniplex.isHereditary_def`,
  `PaperLib.Maniplex.isHereditary_iff_surjective`.
* `PaperLib.Maniplex.regularTopNormalClosure`,
  `PaperLib.Maniplex.regularTopNormalClosure_eq`,
  `PaperLib.Maniplex.regularTopNormalClosure_sup_facetStabilizer`,
  `PaperLib.Maniplex.HasFacetFAP`, `PaperLib.Maniplex.hasFacetFAP_iff_exists`,
  `PaperLib.Maniplex.hasFacetFAP_iff_regular_facet_action`,
  `PaperLib.Maniplex.hasFacetFAP_iff_existsUnique_facet`,
  `PaperLib.Maniplex.HasFacetFAP.mulEquivSemidirect`.
* `PaperLib.Maniplex.isRegular_of_rank_two`,
  `PaperLib.Maniplex.isRegular_facetSubgraph_of_rank_three`.

## References

* E. Schulte, *Amalgamation of Regular Incidence-Polytopes*, Proc. London Math. Soc. (3) 56
  (1988), 303–328, DOI: 10.1112/plms/s3-56.2.303.
* S. Wilson, *Maniplexes: Part 1: Maps, Polytopes, Symmetry and Operators*, Symmetry 4 (2012),
  265–275, DOI: 10.3390/sym4020265.
* B. Monson, D. Pellicer, G. Williams, *Mixing and monodromy of abstract polytopes*,
  Trans. Amer. Math. Soc. 366 (2014), 2651–2681, DOI: 10.1090/s0002-9947-2013-05954-5.
-/

public section

universe u v

namespace PaperLib.Maniplex

open scoped Pointwise

section
variable {n : ℕ} [NeZero n] (X : EdgeColoredGraph.{u, v} n)

/-- Subgroup of `ColorAut X` stabilizing a facet `F : Facet X`. -/
@[expose] noncomputable def facetStabilizer (F : Facet X) : Subgroup (ColorAut X) where
  carrier := { φ : ColorAut X | (MulOpposite.op φ) • F = F }
  one_mem' := by change (1 : (ColorAut X)ᵐᵒᵖ) • F = F; exact one_smul _ F
  mul_mem' {φ ψ} hφ hψ := by
    change (MulOpposite.op ψ * MulOpposite.op φ) • F = F
    rw [mul_smul, hφ, hψ]
  inv_mem' {φ} hφ := by
    change (MulOpposite.op φ)⁻¹ • F = F
    exact inv_smul_eq_iff.mpr hφ.symm

@[simp, grind =] theorem mem_facetStabilizer (F : Facet X) (φ : ColorAut X) :
    φ ∈ facetStabilizer X F ↔ (MulOpposite.op φ) • F = F := Iff.rfl

theorem facetOf_actV_eq_of_mem_facetStabilizer {F : Facet X} {φ : ColorAut X}
    (hφ : φ ∈ facetStabilizer X F) {v : X.V} (hv : facetOf X v = F) :
    facetOf X (φ.actV v) = F := by
  have h1 : (MulOpposite.op φ) • facetOf X v = facetOf X (φ.actV v) :=
    smul_sectionOf X {topColor}ᶜ (MulOpposite.op φ) v
  rw [← h1, hv]; exact hφ

/-- Restriction homomorphism from `facetStabilizer X F` to `ColorAut (facetSubgraph X F)`. -/
@[expose] noncomputable def restrictFacetStabilizer (F : Facet X) :
    facetStabilizer X F →* ColorAut (facetSubgraph X F) where
  toFun φ :=
    ColorAut.ofEquivV
      { toFun := fun v ↦
          Subtype.mk (φ.1.actV (Subtype.val v))
            (facetOf_actV_eq_of_mem_facetStabilizer X φ.2 v.2)
        invFun := fun v ↦
          Subtype.mk (φ.1⁻¹.actV (Subtype.val v))
            (facetOf_actV_eq_of_mem_facetStabilizer X (Subgroup.inv_mem _ φ.2) v.2)
        left_inv := fun v ↦ Subtype.ext (ColorAut.actV_cancel_inv φ.1 (Subtype.val v))
        right_inv := fun v ↦ Subtype.ext (ColorAut.actV_inv_cancel φ.1 (Subtype.val v)) }
      fun v j ↦ Subtype.ext (by
        let w : (facetSubgraph X F).V :=
          Subtype.mk (φ.1.actV (Subtype.val v))
            (facetOf_actV_eq_of_mem_facetStabilizer X φ.2 v.2)
        change φ.1.actV (Subtype.val ((facetSubgraph X F).adj v j)) =
          Subtype.val ((facetSubgraph X F).adj w j)
        rw [facetSubgraph_adj X F v j, facetSubgraph_adj X F w j, ColorAut.actV_adj])
  map_one' := ColorAut.ext_actV fun _ ↦ Subtype.ext rfl
  map_mul' _ _ := ColorAut.ext_actV fun _ ↦ Subtype.ext rfl

@[simp, grind =] theorem restrictFacetStabilizer_actV (F : Facet X) (φ : facetStabilizer X F)
    (v : (facetSubgraph X F).V) :
    Subtype.val ((restrictFacetStabilizer X F φ).actV v) = φ.1.actV (Subtype.val v) := rfl

theorem restrictFacetStabilizer_injective (hconn : X.toDartGraph.Connected) (F : Facet X) :
    Function.Injective (restrictFacetStabilizer X F) := by
  intro φ ψ h
  obtain ⟨v₀, hv₀⟩ := Quotient.exists_rep F
  let v : (facetSubgraph X F).V := ⟨v₀, hv₀⟩
  have hv := congrArg (fun τ : ColorAut (facetSubgraph X F) ↦ Subtype.val (τ.actV v)) h
  rw [restrictFacetStabilizer_actV, restrictFacetStabilizer_actV] at hv
  exact Subtype.ext (ColorAut.eq_of_actV_eq hconn hv)

end

section
variable {n : ℕ} [NeZero n] (X : EdgeColoredGraph.{u, v} n)

/-- An `n`-edge-colored graph (`n ≥ 1`) is *hereditary* if every automorphism of every facet
subgraph extends to an automorphism of `X` stabilizing that facet. -/
@[expose] def IsHereditary : Prop :=
  ∀ (F : Facet X) (ψ : ColorAut (facetSubgraph X F)),
    ∃ φ : ColorAut X, (MulOpposite.op φ) • F = F ∧
      ∀ v : (facetSubgraph X F).V, φ.actV (Subtype.val v) = Subtype.val (ψ.actV v)

theorem isHereditary_def :
    IsHereditary X = ∀ (F : Facet X) (ψ : ColorAut (facetSubgraph X F)),
      ∃ φ : ColorAut X, (MulOpposite.op φ) • F = F ∧
        ∀ v : (facetSubgraph X F).V, φ.actV (Subtype.val v) = Subtype.val (ψ.actV v) := rfl

theorem isHereditary_iff_surjective :
    IsHereditary X ↔ ∀ F : Facet X, Function.Surjective (restrictFacetStabilizer X F) := by
  constructor
  · intro h F ψ
    obtain ⟨φ, hF, hact⟩ := h F ψ
    refine ⟨⟨φ, (mem_facetStabilizer X F φ).mpr hF⟩, ColorAut.ext_actV fun v ↦ Subtype.ext ?_⟩
    rw [restrictFacetStabilizer_actV, hact v]
  · intro h F ψ
    obtain ⟨⟨φ, hF⟩, hφ⟩ := h F ψ
    refine ⟨φ, (mem_facetStabilizer X F φ).mp hF, fun v ↦ ?_⟩
    rw [← restrictFacetStabilizer_actV X F ⟨φ, hF⟩ v, hφ]

end

section
variable {n : ℕ} [NeZero n] {X : EdgeColoredGraph.{u, v} n}

/-- Normal closure `N⁺_{n-1}` of the distinguished top generator `ρ_{n-1}` in `ColorAut X` for a
regular `n`-edge-colored graph `X` at base flag `v₀`. -/
@[expose] noncomputable def regularTopNormalClosure (hreg : IsRegularGraph X) (v₀ : X.V) :
    Subgroup (ColorAut X) :=
  Subgroup.normalClosure ({hreg.rho v₀ topColor} : Set (ColorAut X))

theorem regularTopNormalClosure_def (hreg : IsRegularGraph X) (v₀ : X.V) :
    regularTopNormalClosure hreg v₀ =
      Subgroup.normalClosure ({hreg.rho v₀ topColor} : Set (ColorAut X)) := rfl

instance instNormalRegularTopNormalClosure (hreg : IsRegularGraph X) (v₀ : X.V) :
    (regularTopNormalClosure hreg v₀).Normal :=
  Subgroup.normalClosure_normal

/-- `regularTopNormalClosure hreg v₀` is independent of the choice of base flag `v₀`. -/
theorem regularTopNormalClosure_eq (hreg : IsRegularGraph X) (v₀ v₁ : X.V) :
    regularTopNormalClosure hreg v₀ = regularTopNormalClosure hreg v₁ := by
  have hpre : MulAction.IsPretransitive (ColorAut X)ᵐᵒᵖ X.V := hreg.2
  obtain ⟨φ, hφ⟩ := MulAction.exists_smul_eq (ColorAut X)ᵐᵒᵖ v₀ v₁
  change φ.unop.actV v₀ = v₁ at hφ
  have hrho : hreg.rho v₁ topColor = φ.unop⁻¹ * hreg.rho v₀ topColor * φ.unop := by
    refine hreg.rho_eq v₁ topColor ?_ |>.symm
    rw [ColorAut.actV_mul, ColorAut.actV_mul, ← hφ, ColorAut.actV_cancel_inv,
      hreg.rho_actV, ColorAut.actV_adj]
  have hN0 : (regularTopNormalClosure hreg v₀).Normal :=
    instNormalRegularTopNormalClosure hreg v₀
  have hN1 : (regularTopNormalClosure hreg v₁).Normal :=
    instNormalRegularTopNormalClosure hreg v₁
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr ?_)
    have h0 : hreg.rho v₀ topColor = φ.unop * hreg.rho v₁ topColor * φ.unop⁻¹ := by
      rw [hrho]; simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
    rw [h0]
    exact hN1.conj_mem _ (Subgroup.subset_normalClosure rfl) φ.unop
  · refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr ?_)
    rw [hrho]
    exact hN0.conj_mem' _ (Subgroup.subset_normalClosure rfl) φ.unop

theorem regularTopNormalClosure_sup_facetStabilizer (hreg : IsRegularGraph X) (v₀ : X.V) :
    regularTopNormalClosure hreg v₀ ⊔ facetStabilizer X (facetOf X v₀) = ⊤ := by
  rw [eq_top_iff, ← hreg.closure_range_rho v₀, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  by_cases hi : i = topColor
  · subst hi
    exact Subgroup.mem_sup_left (Subgroup.subset_normalClosure rfl)
  · refine Subgroup.mem_sup_right ?_
    rw [mem_facetStabilizer, smul_sectionOf]
    change facetOf X ((hreg.rho v₀ i).actV v₀) = facetOf X v₀
    rw [hreg.rho_actV]
    exact sectionOf_adj_of_mem X hi v₀

theorem regularTopNormalClosure_mul_facetStabilizer_eq_univ (hreg : IsRegularGraph X) (v₀ : X.V) :
    ((regularTopNormalClosure hreg v₀ : Set (ColorAut X)) *
      (facetStabilizer X (facetOf X v₀) : Set (ColorAut X))) = Set.univ := by
  ext g
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  let N := regularTopNormalClosure hreg v₀
  let K := facetStabilizer X (facetOf X v₀)
  have hN : N.Normal := instNormalRegularTopNormalClosure hreg v₀
  have hmem : g ∈ N ⊔ K := by
    rw [regularTopNormalClosure_sup_facetStabilizer hreg v₀]; trivial
  have hsub : (N ⊔ K : Subgroup (ColorAut X)) ≤
      Subgroup.closure ((N : Set (ColorAut X)) ∪ (K : Set (ColorAut X))) :=
    sup_le (fun _ hx ↦ Subgroup.subset_closure (Or.inl hx))
      (fun _ hx ↦ Subgroup.subset_closure (Or.inr hx))
  have hrec : ∀ x ∈ Subgroup.closure ((N : Set (ColorAut X)) ∪ (K : Set (ColorAut X))),
      x ∈ (N : Set (ColorAut X)) * (K : Set (ColorAut X)) := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with hyN | hyK
      · exact ⟨y, hyN, 1, K.one_mem, mul_one y⟩
      · exact ⟨1, N.one_mem, y, hyK, one_mul y⟩
    | one => exact ⟨1, N.one_mem, 1, K.one_mem, mul_one 1⟩
    | mul _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨n₁, hn₁, k₁, hk₁, rfl⟩
      rcases ih2 with ⟨n₂, hn₂, k₂, hk₂, rfl⟩
      refine ⟨n₁ * (k₁ * n₂ * k₁⁻¹), N.mul_mem hn₁ (hN.conj_mem n₂ hn₂ k₁),
        k₁ * k₂, K.mul_mem hk₁ hk₂, ?_⟩
      simp only [mul_assoc, inv_mul_cancel_left]
    | inv _ _ ih =>
      rcases ih with ⟨n₁, hn₁, k₁, hk₁, rfl⟩
      refine ⟨k₁⁻¹ * n₁⁻¹ * k₁, hN.conj_mem' n₁⁻¹ (N.inv_mem hn₁) k₁,
        k₁⁻¹, K.inv_mem hk₁, ?_⟩
      simp only [mul_inv_rev, mul_assoc, mul_inv_cancel, mul_one]
  exact hrec g (hsub hmem)

theorem facetStabilizer_mul_regularTopNormalClosure_eq_univ (hreg : IsRegularGraph X) (v₀ : X.V) :
    ((facetStabilizer X (facetOf X v₀) : Set (ColorAut X)) *
      (regularTopNormalClosure hreg v₀ : Set (ColorAut X))) = Set.univ := by
  ext g
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have hmem : g⁻¹ ∈ (regularTopNormalClosure hreg v₀ : Set (ColorAut X)) *
      (facetStabilizer X (facetOf X v₀) : Set (ColorAut X)) := by
    rw [regularTopNormalClosure_mul_facetStabilizer_eq_univ hreg v₀]; trivial
  rcases hmem with ⟨n, hn, k, hk, hnk⟩
  refine ⟨k⁻¹, Subgroup.inv_mem _ hk, n⁻¹, Subgroup.inv_mem _ hn, ?_⟩
  change n * k = g⁻¹ at hnk
  change k⁻¹ * n⁻¹ = g
  rw [← mul_inv_rev, hnk, inv_inv]

/-- Flat Amalgamation Property (`HasFacetFAP`) with respect to facets of a regular `n`-edge-colored
graph `X`: `N⁺_{n-1} ∩ Γ_{n-1} = {1}` (so `Aut(X) = N⁺_{n-1} ⋊ Γ_{n-1}`). -/
@[expose] def HasFacetFAP (X : EdgeColoredGraph.{u, v} n) (hreg : IsRegularGraph X) : Prop :=
  ∀ v₀ : X.V, Disjoint (regularTopNormalClosure hreg v₀) (facetStabilizer X (facetOf X v₀))

theorem hasFacetFAP_def (X : EdgeColoredGraph.{u, v} n) (hreg : IsRegularGraph X) :
    HasFacetFAP X hreg =
      ∀ v₀ : X.V, Disjoint (regularTopNormalClosure hreg v₀) (facetStabilizer X (facetOf X v₀)) :=
  rfl

theorem hasFacetFAP_iff_exists (hreg : IsRegularGraph X) :
    HasFacetFAP X hreg ↔
      ∃ v₀ : X.V,
        Disjoint (regularTopNormalClosure hreg v₀) (facetStabilizer X (facetOf X v₀)) := by
  refine ⟨fun h ↦ let ⟨v₀⟩ := hreg.1.1; ⟨v₀, h v₀⟩, fun ⟨v₀, hv₀⟩ v₁ ↦ ?_⟩
  have hpre : MulAction.IsPretransitive (ColorAut X)ᵐᵒᵖ X.V := hreg.2
  obtain ⟨φ, hφ⟩ := MulAction.exists_smul_eq (ColorAut X)ᵐᵒᵖ v₀ v₁
  change φ.unop.actV v₀ = v₁ at hφ
  have hN0 : (regularTopNormalClosure hreg v₀).Normal :=
    instNormalRegularTopNormalClosure hreg v₀
  have hN : regularTopNormalClosure hreg v₁ = regularTopNormalClosure hreg v₀ :=
    regularTopNormalClosure_eq hreg v₁ v₀
  have hK : facetStabilizer X (facetOf X v₁) =
      (facetStabilizer X (facetOf X v₀)).map (MulAut.conj φ.unop⁻¹).toMonoidHom := by
    ext ψ
    simp only [mem_facetStabilizer, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    constructor
    · intro hψ
      refine ⟨φ.unop * ψ * φ.unop⁻¹, ?_,
        by simp only [inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]⟩
      have hfac : facetOf X v₁ = (MulOpposite.op φ.unop) • facetOf X v₀ := by
        rw [← hφ]; rfl
      rw [hfac] at hψ
      change (MulOpposite.op (φ.unop * ψ * φ.unop⁻¹)) • facetOf X v₀ = facetOf X v₀
      simp only [MulOpposite.op_mul, mul_smul] at hψ ⊢
      have hsm := congrArg (fun F ↦ (MulOpposite.op φ.unop⁻¹) • F) hψ
      simpa only [← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel,
        MulOpposite.op_one, one_smul] using hsm
    · rintro ⟨τ, hτ, rfl⟩
      have hfac : facetOf X v₁ = (MulOpposite.op φ.unop) • facetOf X v₀ := by
        rw [← hφ]; rfl
      have hconj : φ.unop⁻¹ * τ * (φ.unop⁻¹)⁻¹ = φ.unop⁻¹ * (τ * φ.unop) := by
        rw [inv_inv, mul_assoc]
      rw [hconj, hfac, MulOpposite.op_mul, MulOpposite.op_mul, mul_smul, mul_smul]
      rw [← mul_smul (MulOpposite.op φ.unop⁻¹), ← MulOpposite.op_mul, mul_inv_cancel,
        MulOpposite.op_one, one_smul, hτ]
  rw [disjoint_iff, Subgroup.eq_bot_iff_forall] at hv₀
  rw [hN, hK, disjoint_iff, Subgroup.eq_bot_iff_forall]
  intro x hx
  rcases Subgroup.mem_inf.mp hx with ⟨hxN, hxK⟩
  rcases hxK with ⟨y, hyK, rfl⟩
  have hyN : y ∈ regularTopNormalClosure hreg v₀ := by
    have h1 : φ.unop * (φ.unop⁻¹ * y * (φ.unop⁻¹)⁻¹) * φ.unop⁻¹ ∈
        regularTopNormalClosure hreg v₀ :=
      hN0.conj_mem _ hxN φ.unop
    simpa only [inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using h1
  have hy1 : y = 1 := hv₀ y (Subgroup.mem_inf.mpr ⟨hyN, hyK⟩)
  subst hy1; simp

theorem hasFacetFAP_iff_regular_facet_action (hreg : IsRegularGraph X) :
    HasFacetFAP X hreg ↔ ∀ v₀ : X.V, ∀ φ ∈ regularTopNormalClosure hreg v₀,
      (MulOpposite.op φ) • facetOf X v₀ = facetOf X v₀ → φ = 1 := by
  simp only [HasFacetFAP, disjoint_iff, Subgroup.eq_bot_iff_forall, Subgroup.mem_inf,
    mem_facetStabilizer, and_imp]

theorem regularTopNormalClosure_transitive_facet (hreg : IsRegularGraph X) (v₀ : X.V)
    (F : Facet X) :
    ∃ φ ∈ regularTopNormalClosure hreg v₀, (MulOpposite.op φ) • facetOf X v₀ = F := by
  obtain ⟨w, rfl⟩ := Quotient.exists_rep F
  have hpre : MulAction.IsPretransitive (ColorAut X)ᵐᵒᵖ X.V := hreg.2
  obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq (ColorAut X)ᵐᵒᵖ v₀ w
  change γ.unop.actV v₀ = w at hγ
  have hmem : γ.unop ∈ (facetStabilizer X (facetOf X v₀) : Set (ColorAut X)) *
      (regularTopNormalClosure hreg v₀ : Set (ColorAut X)) := by
    rw [facetStabilizer_mul_regularTopNormalClosure_eq_univ hreg v₀]; trivial
  rcases hmem with ⟨k, hk, n, hn, hkn⟩
  refine ⟨n, hn, ?_⟩
  change (MulOpposite.op k) • facetOf X v₀ = facetOf X v₀ at hk
  have hsm : (MulOpposite.op γ.unop) • facetOf X v₀ = facetOf X w := by
    rw [smul_sectionOf, MulOpposite.unop_op, hγ]
  rw [← hkn, MulOpposite.op_mul, mul_smul, hk] at hsm
  exact hsm

/-- Under `HasFacetFAP`, `ColorAut X` decomposes as a semidirect product
`regularTopNormalClosure hreg v₀ ⋊[...] facetStabilizer X (facetOf X v₀)`. -/
@[expose] noncomputable def HasFacetFAP.mulEquivSemidirect {hreg : IsRegularGraph X}
    (hfap : HasFacetFAP X hreg) (v₀ : X.V) :
    (regularTopNormalClosure hreg v₀) ⋊[
      ((regularTopNormalClosure hreg v₀).normalizerMonoidHom).comp
        (Subgroup.inclusion
          ((regularTopNormalClosure hreg v₀).normalizer_eq_top ▸ le_top))]
      (facetStabilizer X (facetOf X v₀)) ≃* ColorAut X :=
  SemidirectProduct.mulEquivSubgroup
    (Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (hfap v₀)
      (regularTopNormalClosure_mul_facetStabilizer_eq_univ hreg v₀))

end

section
variable (X : EdgeColoredGraph.{u, v} 2)

private lemma zpow_conj_left {G : Type*} [Group G] (s t : G) (hst : s * t = t⁻¹ * s)
    (k : ℤ) : s * t ^ k = t ^ (-k) * s := by
  have hc : MulAut.conj s t = t⁻¹ := by
    simp only [MulAut.conj_apply]; rw [hst, mul_inv_cancel_right]
  have hz : s * t ^ k * s⁻¹ = t ^ (-k) := by
    have hm := map_zpow (MulAut.conj s) t k
    simpa only [MulAut.conj_apply, hc, inv_zpow, zpow_neg] using hm
  calc s * t ^ k = (s * t ^ k * s⁻¹) * s := by simp only [mul_assoc, inv_mul_cancel, mul_one]
    _ = t ^ (-k) * s := by rw [hz]

private lemma rankTwo_rot_inv :
    (X.adjPerm 0 * X.adjPerm 1)⁻¹ = X.adjPerm 1 * X.adjPerm 0 := by
  have hs₀ : (X.adjPerm 0)⁻¹ = X.adjPerm 0 := inv_eq_of_mul_eq_one_right (X.adjPerm_sq 0)
  have hs₁ : (X.adjPerm 1)⁻¹ = X.adjPerm 1 := inv_eq_of_mul_eq_one_right (X.adjPerm_sq 1)
  simp only [mul_inv_rev, hs₀, hs₁]

private lemma rankTwo_conj :
    X.adjPerm 0 * (X.adjPerm 0 * X.adjPerm 1) = (X.adjPerm 0 * X.adjPerm 1)⁻¹ * X.adjPerm 0 := by
  rw [rankTwo_rot_inv, ← mul_assoc, X.adjPerm_sq 0, one_mul, mul_assoc, X.adjPerm_sq 0, mul_one]

variable [IsManiplex X]

private lemma odd_zpow_adj0_ne_self (v₀ : X.V) (k : ℤ) :
    ((X.adjPerm 0 * X.adjPerm 1) ^ k * X.adjPerm 0) v₀ ≠ v₀ := by
  let s₀ := X.adjPerm 0
  let s₁ := X.adjPerm 1
  let t := s₀ * s₁
  have hs₀ : s₀⁻¹ = s₀ := inv_eq_of_mul_eq_one_right (X.adjPerm_sq 0)
  have hst : s₀ * t = t⁻¹ * s₀ := rankTwo_conj X
  have hconj : ∀ m : ℤ, s₀ * t ^ m = t ^ (-m) * s₀ := zpow_conj_left s₀ t hst
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · have hpow : t ^ (2 * m) * s₀ = t ^ m * s₀ * (t ^ m)⁻¹ := by
      calc t ^ (2 * m) * s₀ = (t ^ m * t ^ m) * s₀ := by rw [two_mul, zpow_add]
        _ = t ^ m * (t ^ m * s₀) := by rw [mul_assoc]
        _ = t ^ m * (s₀ * t ^ (-m)) := by rw [hconj (-m), neg_neg]
        _ = t ^ m * s₀ * (t ^ m)⁻¹ := by rw [mul_assoc, zpow_neg]
    intro heq
    rw [hpow] at heq
    let u := (t ^ m)⁻¹ v₀
    have hu : s₀ u = u := by
      have h1 := congrArg (fun x : X.V ↦ (t ^ m)⁻¹ x) heq
      rw [← Equiv.Perm.mul_apply, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
        Equiv.Perm.mul_apply] at h1
      exact h1
    exact IsManiplex.adj_ne_self 0 u hu
  · have hpow : t ^ (2 * m + 1) * s₀ = (t ^ m * s₀) * s₁ * (t ^ m * s₀)⁻¹ := by
      have hinv : (t ^ m * s₀)⁻¹ = s₀ * t ^ (-m) := by rw [mul_inv_rev, hs₀, zpow_neg]
      calc t ^ (2 * m + 1) * s₀
          = (t ^ m * t * t ^ m) * s₀ := by
              rw [show (2 * m + 1 : ℤ) = (m + 1) + m by omega, zpow_add, zpow_add, zpow_one]
        _ = t ^ m * t * (s₀ * t ^ (-m)) := by rw [mul_assoc, hconj (-m), neg_neg]
        _ = t ^ m * (s₀ * s₁) * (s₀ * t ^ (-m)) := rfl
        _ = (t ^ m * s₀) * s₁ * (t ^ m * s₀)⁻¹ := by rw [hinv]; simp only [mul_assoc]
    intro heq
    rw [hpow] at heq
    let u := (t ^ m * s₀)⁻¹ v₀
    have hu : s₁ u = u := by
      have h1 := congrArg (fun x : X.V ↦ (t ^ m * s₀)⁻¹ x) heq
      rw [← Equiv.Perm.mul_apply, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
        Equiv.Perm.mul_apply] at h1
      exact h1
    exact IsManiplex.adj_ne_self 1 u hu

private lemma rank_two_orbit_dichotomy (v₀ v : X.V) :
    (∃ k : ℤ, ((X.adjPerm 0 * X.adjPerm 1) ^ k) v₀ = v) ∨
      (∃ k : ℤ, (X.adjPerm 0 * (X.adjPerm 0 * X.adjPerm 1) ^ k) v₀ = v) := by
  have : Nonempty X.V := ‹IsManiplex X›.connected.1
  let s₀ := X.adjPerm 0
  let s₁ := X.adjPerm 1
  let t := s₀ * s₁
  have htinv : t⁻¹ = s₁ * s₀ := rankTwo_rot_inv X
  have htr : MulAction.IsPretransitive (monodromyGroup X) X.V :=
    (monodromyGroup_isPretransitive_iff_connected X).mpr ‹IsManiplex X›.connected
  obtain ⟨⟨_, w₀, rfl⟩, hw⟩ := htr.exists_smul_eq v₀ v
  change (monodromyHom X w₀) v₀ = v at hw
  suffices h : ∀ w : UniversalStringGroup 2,
      (∃ k : ℤ, (t ^ k) v₀ = monodromyHom X w v₀) ∨
        (∃ k : ℤ, (s₀ * t ^ k) v₀ = monodromyHom X w v₀) from
    hw ▸ h w₀
  intro w
  induction w using UniversalStringGroup.induction_left with
  | one => exact Or.inl ⟨0, by simp⟩
  | mul_gen_left w i ih =>
    rw [map_mul, monodromyHom_gen, Equiv.Perm.mul_apply]
    fin_cases i
    · rcases ih with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Or.inr ⟨k, by rw [Equiv.Perm.mul_apply, hk]; rfl⟩
      · refine Or.inl ⟨k, ?_⟩
        change (t ^ k) v₀ = s₀ (monodromyHom X w v₀)
        rw [← hk, ← Equiv.Perm.mul_apply, ← mul_assoc, X.adjPerm_sq 0, one_mul]
    · rcases ih with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine Or.inr ⟨k + 1, ?_⟩
        change (s₀ * t ^ (k + 1)) v₀ = s₁ (monodromyHom X w v₀)
        rw [show k + 1 = 1 + k by omega, zpow_add, zpow_one, ← mul_assoc,
          show s₀ * t = s₁ by simp only [t, ← mul_assoc]; rw [X.adjPerm_sq 0, one_mul],
          Equiv.Perm.mul_apply, hk]
      · refine Or.inl ⟨k - 1, ?_⟩
        change (t ^ (k - 1)) v₀ = s₁ (monodromyHom X w v₀)
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, htinv, mul_assoc,
          Equiv.Perm.mul_apply, hk]

private lemma zpow_neg_congr {X : Type*} (t : Equiv.Perm X) (v₀ : X) {k l : ℤ}
    (h : (t ^ k) v₀ = (t ^ l) v₀) : (t ^ (-k)) v₀ = (t ^ (-l)) v₀ := by
  have hkl : (t ^ (k - l)) v₀ = v₀ := by
    have h1 := congrArg (fun x : X ↦ (t ^ (-l)) x) h
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add,
      show -l + k = k - l by omega, show -l + l = 0 by omega, zpow_zero,
      Equiv.Perm.one_apply] at h1
    exact h1
  have hlk : (t ^ (l - k)) v₀ = v₀ := by
    have h1 := congrArg (fun x : X ↦ (t ^ (l - k)) x) hkl
    rw [← Equiv.Perm.mul_apply, ← zpow_add, show (l - k) + (k - l) = 0 by omega,
      zpow_zero, Equiv.Perm.one_apply] at h1
    exact h1.symm
  calc (t ^ (-k)) v₀ = (t ^ (-l + (l - k))) v₀ := by rw [show -l + (l - k) = -k by omega]
    _ = (t ^ (-l)) ((t ^ (l - k)) v₀) := by rw [zpow_add, Equiv.Perm.mul_apply]
    _ = (t ^ (-l)) v₀ := by rw [hlk]

/-- **Rank-2 regularity theorem**: every connected `2`-maniplex is regular. -/
theorem isRegular_of_rank_two : IsRegularGraph X := by
  classical
  refine ⟨‹IsManiplex X›.connected, ⟨fun v₁ v₂ ↦ ?_⟩⟩
  obtain ⟨v₀⟩ := ‹IsManiplex X›.connected.1
  let s₀ := X.adjPerm 0
  let s₁ := X.adjPerm 1
  let t := s₀ * s₁
  have htinv : t⁻¹ = s₁ * s₀ := rankTwo_rot_inv X
  have hst : s₀ * t = t⁻¹ * s₀ := rankTwo_conj X
  have hconj : ∀ k : ℤ, s₀ * t ^ k = t ^ (-k) * s₀ := zpow_conj_left s₀ t hst
  let E : Set X.V := { v | ∃ k : ℤ, (t ^ k) v₀ = v }
  have hdisj : ∀ {v : X.V}, v ∈ E → ¬ ∃ k : ℤ, (s₀ * t ^ k) v₀ = v := by
    rintro v ⟨k, hk⟩ ⟨l, hl⟩
    have h1 : (t ^ (-l) * s₀) v₀ = (t ^ k) v₀ := by
      rw [← hconj l]; exact hl.trans hk.symm
    have h2 := congrArg (fun x : X.V ↦ (t ^ (-k)) x) h1
    rw [← Equiv.Perm.mul_apply, ← mul_assoc, ← zpow_add, ← Equiv.Perm.mul_apply, ← zpow_add,
      neg_add_cancel, zpow_zero, Equiv.Perm.one_apply, show -k + -l = -(k + l) by omega] at h2
    exact odd_zpow_adj0_ne_self X v₀ (-(k + l)) h2
  have hmem_t : ∀ {v : X.V}, t v ∈ E ↔ v ∈ E := fun {v} ↦ by
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, ?_⟩⟩
    · calc (t ^ (k - 1)) v₀ = t⁻¹ ((t ^ k) v₀) := by
            rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        _ = t⁻¹ (t v) := by rw [hk]
        _ = v := by rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    · rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hk]
  have hmem_tinv : ∀ {v : X.V}, t⁻¹ v ∈ E ↔ v ∈ E := fun {v} ↦ by
    have h1 := hmem_t (v := t⁻¹ v)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h1
    exact h1.symm
  have hmem_s₀ : ∀ {v : X.V}, s₀ v ∈ E ↔ v ∉ E := fun {v} ↦ by
    constructor
    · rintro ⟨l, hl⟩ ⟨k, hk⟩
      have hs : (s₀ * t ^ l) v₀ = v := by
        rw [Equiv.Perm.mul_apply, hl, ← Equiv.Perm.mul_apply, X.adjPerm_sq 0, Equiv.Perm.one_apply]
      exact hdisj ⟨k, hk⟩ ⟨l, hs⟩
    · intro hv
      obtain ⟨k, hk⟩ := (rank_two_orbit_dichotomy X v₀ v).resolve_left hv
      refine ⟨k, ?_⟩
      rw [← hk, ← Equiv.Perm.mul_apply, ← mul_assoc, X.adjPerm_sq 0, one_mul]
  have hmem_s₁ : ∀ {v : X.V}, s₁ v ∈ E ↔ v ∉ E := fun {v} ↦ by
    have hs₁ : s₁ v = s₀ (t v) := by
      rw [← Equiv.Perm.mul_apply, show s₁ = s₀ * t by
        simp only [t, ← mul_assoc]; rw [X.adjPerm_sq 0, one_mul]]
    rw [hs₁, hmem_s₀, hmem_t]
  let rotFun : X.V → X.V := fun v ↦ if v ∈ E then t v else t⁻¹ v
  let rotInv : X.V → X.V := fun v ↦ if v ∈ E then t⁻¹ v else t v
  let rotEquiv : Equiv.Perm X.V :=
    { toFun := rotFun
      invFun := rotInv
      left_inv := fun v ↦ by
        dsimp only [rotFun, rotInv]
        by_cases hv : v ∈ E
        · have ht : t v ∈ E := hmem_t.mpr hv
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv h),
            ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
            ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
        · have ht : t⁻¹ v ∉ E := mt hmem_tinv.mp hv
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv),
            ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
            ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      right_inv := fun v ↦ by
        dsimp only [rotFun, rotInv]
        by_cases hv : v ∈ E
        · have ht : t⁻¹ v ∈ E := hmem_tinv.mpr hv
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv h),
            ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
            ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        · have ht : t v ∉ E := mt hmem_t.mp hv
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv),
            ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
            ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] }
  have hst_inv : t * s₀ = s₀ * t⁻¹ := by
    rw [htinv]; simp only [t, mul_assoc]
  have hs₁t : s₁ * t = t⁻¹ * s₁ := by
    rw [htinv]; simp only [t, mul_assoc]
  have hts₁ : t * s₁ = s₁ * t⁻¹ := by
    rw [htinv]
    calc (s₀ * s₁) * s₁ = s₀ * (s₁ * s₁) := mul_assoc _ _ _
      _ = s₀ * 1 := by rw [X.adjPerm_sq 1]
      _ = (s₁ * s₁) * s₀ := by rw [mul_one, X.adjPerm_sq 1, one_mul]
      _ = s₁ * (s₁ * s₀) := mul_assoc _ _ _
  let rot : ColorAut X := ColorAut.ofEquivV rotEquiv fun v i ↦ by
    change rotFun (X.adj v i) = X.adj (rotFun v) i
    dsimp only [rotFun]
    fin_cases i
    · change rotFun (s₀ v) = s₀ (if v ∈ E then t v else t⁻¹ v)
      dsimp only [rotFun]
      by_cases hv : v ∈ E
      · have hs : s₀ v ∉ E := fun h ↦ hmem_s₀.mp h hv
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs),
          ite_eq_left_iff.mpr (fun h ↦ absurd hv h),
          ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← hst]
      · have hs : s₀ v ∈ E := hmem_s₀.mpr hv
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hv),
          ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, hst_inv]
    · change rotFun (s₁ v) = s₁ (if v ∈ E then t v else t⁻¹ v)
      dsimp only [rotFun]
      by_cases hv : v ∈ E
      · have hs : s₁ v ∉ E := fun h ↦ hmem_s₁.mp h hv
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs),
          ite_eq_left_iff.mpr (fun h ↦ absurd hv h),
          ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← hs₁t]
      · have hs : s₁ v ∈ E := hmem_s₁.mpr hv
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hv),
          ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, hts₁]
  have hrot_inv : ∀ u : X.V, rot⁻¹.actV u = rotInv u := fun u ↦ by
    calc rot⁻¹.actV u
        = rot⁻¹.actV (rot.actV (rotInv u)) := by
            rw [ColorAut.ofEquivV_actV]
            exact congrArg _ (rotEquiv.right_inv u).symm
      _ = rotInv u := ColorAut.actV_cancel_inv rot (rotInv u)
  have hrot_pos : ∀ m : ℕ, (rot ^ m).actV v₀ = (t ^ m) v₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ColorAut.actV_mul, ih, ColorAut.ofEquivV_actV]
      change rotFun ((t ^ m) v₀) = (t ^ (m + 1)) v₀
      have hm : (t ^ m) v₀ ∈ E := ⟨(m : ℤ), rfl⟩
      dsimp only [rotFun]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), ← Equiv.Perm.mul_apply, ← pow_succ']
  have hrot_neg : ∀ m : ℕ, (rot ^ (-(m : ℤ))).actV v₀ = (t ^ (-(m : ℤ))) v₀ := by
    intro m
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ColorAut.actV_mul, ih, hrot_inv]
      have hm : (t ^ (-(m : ℤ))) v₀ ∈ E := ⟨-(m : ℤ), rfl⟩
      dsimp only [rotInv]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), ← Equiv.Perm.mul_apply,
        Nat.cast_succ, neg_add, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one]
  have hrot_zpow : ∀ k : ℤ, (rot ^ k).actV v₀ = (t ^ k) v₀ := fun k ↦ by
    cases k with
    | ofNat m => exact hrot_pos m
    | negSucc m =>
      rw [Int.negSucc_eq, ← Nat.cast_succ]
      exact hrot_neg (m + 1)
  have hrot_odd_pos : ∀ m : ℕ, (rot ^ m).actV (s₀ v₀) = (s₀ * t ^ m) v₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ColorAut.actV_mul, ih, ColorAut.ofEquivV_actV]
      change rotFun ((s₀ * t ^ m) v₀) = (s₀ * t ^ (m + 1)) v₀
      have hm : (s₀ * t ^ m) v₀ ∉ E := fun hE ↦ hdisj hE ⟨(m : ℤ), rfl⟩
      dsimp only [rotFun]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), ← Equiv.Perm.mul_apply,
        ← mul_assoc, ← hst, mul_assoc, ← pow_succ']
  have hrot_odd_neg : ∀ m : ℕ,
      (rot ^ (-(m : ℤ))).actV (s₀ v₀) = (s₀ * t ^ (-(m : ℤ))) v₀ := by
    intro m
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ColorAut.actV_mul, ih, hrot_inv]
      have hm : (s₀ * t ^ (-(m : ℤ))) v₀ ∉ E := fun hE ↦ hdisj hE ⟨-(m : ℤ), rfl⟩
      dsimp only [rotInv]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), ← Equiv.Perm.mul_apply,
        ← mul_assoc, hst_inv, mul_assoc, Nat.cast_succ, neg_add,
        add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one]
  have hrot_odd : ∀ k : ℤ, (rot ^ k).actV (s₀ v₀) = (s₀ * t ^ k) v₀ := fun k ↦ by
    cases k with
    | ofNat m => exact hrot_odd_pos m
    | negSucc m =>
      rw [Int.negSucc_eq, ← Nat.cast_succ]
      exact hrot_odd_neg (m + 1)
  let reflFun : X.V → X.V := fun v ↦
    if hv : v ∈ E then s₀ ((t ^ (-hv.choose)) v₀)
    else (t ^ (-((rank_two_orbit_dichotomy X v₀ v).resolve_left hv).choose)) v₀
  have hrefl_even : ∀ (k : ℤ) {v : X.V}, (t ^ k) v₀ = v →
      reflFun v = s₀ ((t ^ (-k)) v₀) := by
    intro k v hk
    have hv : v ∈ E := ⟨k, hk⟩
    dsimp only [reflFun]
    rw [dite_eq_left_of_eq_true (eq_true hv)]
    exact congrArg s₀ (zpow_neg_congr t v₀ (hv.choose_spec.trans hk.symm))
  have hrefl_odd : ∀ (k : ℤ) {v : X.V}, (s₀ * t ^ k) v₀ = v →
      reflFun v = (t ^ (-k)) v₀ := by
    intro k v hk
    have hv : v ∉ E := fun hE ↦ hdisj hE ⟨k, hk⟩
    dsimp only [reflFun]
    rw [dite_eq_right_of_eq_false (eq_false hv)]
    have hl := ((rank_two_orbit_dichotomy X v₀ v).resolve_left hv).choose_spec
    have hkl : (t ^ ((rank_two_orbit_dichotomy X v₀ v).resolve_left hv).choose) v₀ =
        (t ^ k) v₀ := by
      have h1 := congrArg s₀ (hl.trans hk.symm)
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← mul_assoc, ← mul_assoc,
        show s₀ * s₀ = 1 from X.adjPerm_sq 0, one_mul] at h1
      exact h1
    exact zpow_neg_congr t v₀ hkl
  have hrefl_invol : ∀ v : X.V, reflFun (reflFun v) = v := fun v ↦ by
    rcases rank_two_orbit_dichotomy X v₀ v with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hrefl_even k hk]
      have h1 : (s₀ * t ^ (-k)) v₀ = s₀ ((t ^ (-k)) v₀) := rfl
      rw [hrefl_odd (-k) h1, neg_neg, hk]
    · rw [hrefl_odd k hk]
      rw [hrefl_even (-k) rfl, neg_neg]
      exact hk
  let reflEquiv : Equiv.Perm X.V :=
    { toFun := reflFun
      invFun := reflFun
      left_inv := hrefl_invol
      right_inv := hrefl_invol }
  let refl : ColorAut X := ColorAut.ofEquivV reflEquiv fun v i ↦ by
    change reflFun (X.adj v i) = X.adj (reflFun v) i
    fin_cases i
    · change reflFun (s₀ v) = s₀ (reflFun v)
      rcases rank_two_orbit_dichotomy X v₀ v with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hs : (s₀ * t ^ k) v₀ = s₀ v := by rw [Equiv.Perm.mul_apply, hk]
        rw [hrefl_odd k hs, hrefl_even k hk, ← Equiv.Perm.mul_apply, X.adjPerm_sq 0,
          Equiv.Perm.one_apply]
      · have hs : (t ^ k) v₀ = s₀ v := by
          rw [← hk, ← Equiv.Perm.mul_apply, ← mul_assoc, X.adjPerm_sq 0, one_mul]
        rw [hrefl_even k hs, hrefl_odd k hk]
    · change reflFun (s₁ v) = s₁ (reflFun v)
      rcases rank_two_orbit_dichotomy X v₀ v with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hs : (s₀ * t ^ (k + 1)) v₀ = s₁ v := by
          rw [show k + 1 = 1 + k by omega, zpow_add, zpow_one, ← mul_assoc,
            show s₀ * t = s₁ by simp only [t, ← mul_assoc]; rw [X.adjPerm_sq 0, one_mul],
            Equiv.Perm.mul_apply, hk]
        rw [hrefl_odd (k + 1) hs, hrefl_even k hk, ← Equiv.Perm.mul_apply,
          show s₁ * s₀ = t⁻¹ from htinv.symm, ← Equiv.Perm.mul_apply, ← zpow_neg_one t,
          ← zpow_add, show (-1 : ℤ) + -k = -(k + 1) by omega]
      · have hs : (t ^ (k - 1)) v₀ = s₁ v := by
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, htinv, mul_assoc,
            Equiv.Perm.mul_apply, hk]
        have hz : t ^ (-(k - 1)) = t * t ^ (-k) := by
          rw [show -(k - 1 : ℤ) = 1 + -k by omega, zpow_add, zpow_one]
        rw [hrefl_even (k - 1) hs, hrefl_odd k hk, ← Equiv.Perm.mul_apply,
          show s₁ = s₀ * t by simp only [t, ← mul_assoc]; rw [X.adjPerm_sq 0, one_mul],
          ← Equiv.Perm.mul_apply, mul_assoc, ← hz]
  have hreach : ∀ v : X.V, ∃ φ : ColorAut X, φ.actV v₀ = v := fun v ↦ by
    rcases rank_two_orbit_dichotomy X v₀ v with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨rot ^ k, (hrot_zpow k).trans hk⟩
    · refine ⟨refl * rot ^ k, ?_⟩
      rw [ColorAut.actV_mul, ColorAut.ofEquivV_actV]
      change (rot ^ k).actV (reflFun v₀) = v
      rw [hrefl_even 0 (by simp), neg_zero, zpow_zero, Equiv.Perm.one_apply]
      exact (hrot_odd k).trans hk
  obtain ⟨φ₁, hφ₁⟩ := hreach v₁
  obtain ⟨φ₂, hφ₂⟩ := hreach v₂
  refine ⟨MulOpposite.op (φ₁⁻¹ * φ₂), ?_⟩
  rw [ColorAut.op_smul_eq_actV, ColorAut.actV_mul, ← hφ₁, ColorAut.actV_cancel_inv, hφ₂]

end

/-- Every facet of a `3`-maniplex (a map) is regular. -/
theorem isRegular_facetSubgraph_of_rank_three (X : EdgeColoredGraph.{u, v} 3) [IsManiplex X]
    (F : Facet X) : IsRegularGraph (facetSubgraph X F) :=
  isRegular_of_rank_two (facetSubgraph X F)

end PaperLib.Maniplex
