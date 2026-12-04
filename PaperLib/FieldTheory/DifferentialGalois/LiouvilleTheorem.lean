/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.FieldTheory.DifferentialGalois.LiouvilleIntegration

import PaperLib.FieldTheory.DifferentialGalois.ConstantBaseChange
import PaperLib.FieldTheory.DifferentialGalois.ElementaryExtension
import PaperLib.FieldTheory.DifferentialGalois.LiouvilleDescent
import Mathlib.FieldTheory.RatFunc.IntermediateField
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.RingTheory.Derivation.Localization

/-!
# Rosenlicht--Liouville Integration Theorem

This module proves, under standard Lean axioms, the Rosenlicht--Liouville theorem on integration
in finite terms over characteristic-zero differential fields with an algebraically closed constant
subfield, both under `HasNoNewConstants` and unconditionally (via base change to the algebraic
closure of the extension's constant subfield and specialization by Hilbert's Nullstellensatz),
together with the full equivalence characterizing `Derivation.HasElementaryIntegral`.

## Main results

* `Derivation.liouville_elementary_integration_of_hasNoNewConstants`: Rosenlicht--Liouville
  integration theorem assuming `HasNoNewConstants D_F D_E`.
* `Derivation.liouville_elementary_integration`: universe-polymorphic Rosenlicht--Liouville
  theorem without `HasNoNewConstants`, via algebraic closure and Nullstellensatz specialization.
* `Derivation.hasElementaryIntegral_iff`: full equivalence between `HasElementaryIntegral D_F f`
  and `f = D_F v + ∑ i, c_i * (D_F u_i / u_i)`.

## References

* M. Rosenlicht, *Liouville's theorem on functions with elementary integrals*,
  Pacific Journal of Mathematics 24 (1968), 153–161. DOI: `10.2140/pjm.1968.24.153`.
* M. Rosenlicht, *Integration in finite terms*,
  American Mathematical Monthly 79 (1972), 963–972. DOI: `10.2307/2318066`.
* M. Rosenlicht, *On Liouville's theory of elementary functions*,
  Pacific Journal of Mathematics 65 (1976), 485–492. DOI: `10.2140/pjm.1976.65.485`.
* M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed.,
  Algorithms and Computation in Mathematics 1, Springer, 2005. DOI: `10.1007/b138171`.

## Tags

differential Galois theory, Liouville theorem, Rosenlicht theorem, elementary integral,
differential field
-/

public section

open scoped IntermediateField TensorProduct
noncomputable section

namespace Derivation

section Helpers

private lemma isAlgClosed_of_ringEquiv {K L : Type*} [Field K] [Field L]
    [IsAlgClosed K] (e : K ≃+* L) : IsAlgClosed L := by
  apply IsAlgClosed.of_exists_root
  intro p _ hp_irr
  have hp_deg : (p.map e.symm.toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective e.symm.injective]
    exact (Polynomial.degree_pos_of_irreducible hp_irr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map e.symm.toRingHom) hp_deg
  refine ⟨e x, ?_⟩
  apply e.symm.injective
  simp only [map_zero, Polynomial.IsRoot.def] at hx ⊢
  change e.symm.toRingHom (Polynomial.eval₂ (RingHom.id L) (e x) p) = 0
  rw [Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map]
  exact (congrArg (fun z ↦ Polynomial.eval z (p.map e.symm.toRingHom))
    (e.symm_apply_apply x)).trans hx

private lemma isAlgClosed_constantSubfield_of_surj {k K F : Type*} [CommRing k] [Field K]
    [Field F] [IsAlgClosed K] [Algebra k F] (D : Derivation k F F)
    (f : K →+* F) (h_const : ∀ c : K, D (f c) = 0)
    (h_surj : ∀ z ∈ D.constantSubfield, ∃ c : K, f c = z) :
    IsAlgClosed D.constantSubfield := by
  let fConst : K →+* D.constantSubfield :=
    { toFun := fun c ↦ ⟨f c, mem_constantSubfield_iff.mpr (h_const c)⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul f _ _)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun _ _ ↦ Subtype.ext (map_add f _ _) }
  let e : K ≃+* D.constantSubfield :=
    RingEquiv.ofBijective fConst
      ⟨fun a b hab ↦ f.injective (congrArg Subtype.val hab),
        fun z ↦ by
          obtain ⟨c, hc⟩ := h_surj z.1 z.2
          exact ⟨c, Subtype.ext hc⟩⟩
  exact isAlgClosed_of_ringEquiv e

private lemma isDifferential_adjoin_set {k F E : Type*} [CommRing k] [Field F] [Field E]
    [Algebra k E] [Algebra F E] {D_E : Derivation k E E} {S : Set E}
    (hF : ∀ x : F, D_E (algebraMap F E x) ∈ IntermediateField.adjoin F S)
    (hS : ∀ s ∈ S, D_E s ∈ IntermediateField.adjoin F S) :
    (IntermediateField.adjoin F S).IsDifferentialIntermediateField D_E := by
  let L := IntermediateField.adjoin F S
  let M : IntermediateField F E :=
    { carrier := {x ∈ L | D_E x ∈ L}
      zero_mem' := ⟨zero_mem L, by rw [map_zero]; exact zero_mem L⟩
      one_mem' := ⟨one_mem L, by rw [D_E.map_one_eq_zero]; exact zero_mem L⟩
      add_mem' := fun hx hy ↦ ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
      mul_mem' := fun hx hy ↦ ⟨mul_mem hx.1 hy.1, by
        rw [D_E.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)⟩
      inv_mem' := fun {x} hx ↦ by
        refine ⟨inv_mem hx.1, ?_⟩
        by_cases hx0 : x = 0
        · rw [hx0, inv_zero, map_zero]; exact zero_mem L
        · have h1 := congrArg D_E (mul_inv_cancel₀ hx0)
          rw [D_E.leibniz, D_E.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h1
          have hinv : D_E x⁻¹ = -(x⁻¹ * (x⁻¹ * D_E x)) := by
            have hx_eq : x * D_E x⁻¹ = -(x⁻¹ * D_E x) := eq_neg_of_add_eq_zero_left h1
            calc D_E x⁻¹ = x⁻¹ * (x * D_E x⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
              _ = -(x⁻¹ * (x⁻¹ * D_E x)) := by rw [hx_eq, mul_neg]
          rw [hinv]; exact neg_mem (mul_mem (inv_mem hx.1) (mul_mem (inv_mem hx.1) hx.2))
      algebraMap_mem' := fun c ↦ ⟨IntermediateField.algebraMap_mem L c, hF c⟩ }
  have hle : L ≤ M := IntermediateField.adjoin_le_iff.mpr fun s hs ↦
    ⟨IntermediateField.subset_adjoin F S hs, hS s hs⟩
  exact fun _ hx ↦ (hle hx).2

private lemma isRischElementaryStepOver_congr_eq_bot {k F E : Type*} [CommSemiring k] [Field F]
    [Field E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {D_F : Derivation k F F} {D_E : Derivation k E E}
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    {K₀ : IntermediateField F E} (hK₀_diff : K₀.IsDifferentialIntermediateField D_E)
    (hK₀_bot : K₀ = ⊥) {K₁ : IntermediateField F E}
    (hK₁_diff : K₁.IsDifferentialIntermediateField D_E) {t : E} (ht_mem : t ∈ K₁)
    (ht : IsRischElementaryStepOver K₀ hK₀_diff.restrictDerivation D_E t) :
    IsRischElementaryStepOver F D_F hK₁_diff.restrictDerivation ⟨t, ht_mem⟩ := by
  subst hK₀_bot
  let eBot : (⊥ : IntermediateField F E) ≃ₐ[F] F := IntermediateField.botEquiv F E
  rcases ht with ⟨p, hp0, hp⟩ | ⟨u, hu0, hu⟩ | ⟨ht0, u, hu⟩
  · refine Or.inl ⟨p.map eBot.toRingHom, Polynomial.map_ne_zero hp0, ?_⟩
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero]
    have hcomp : (algebraMap K₁ E).comp
        ((algebraMap F K₁).comp eBot.toRingEquiv.toRingHom) =
        algebraMap (⊥ : IntermediateField F E) E := by
      ext ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
      change algebraMap F E (eBot (algebraMap F (⊥ : IntermediateField F E) c)) = algebraMap F E c
      rw [eBot.commutes c, Algebra.algebraMap_self, RingHom.id_apply]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    change ((algebraMap K₁ E) (Polynomial.eval₂ ((algebraMap F K₁).comp eBot.toRingEquiv.toRingHom)
        ⟨t, ht_mem⟩ p)) = 0
    rw [Polynomial.hom_eval₂, hcomp, ← Polynomial.aeval_def]
    exact hp
  · obtain ⟨u₀, hu₀_eq⟩ := IntermediateField.mem_bot.mp u.2
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hu0 (Subtype.ext (by
      change (u : E) = 0; rw [← hu₀_eq, h0, map_zero]))
    refine Or.inr (Or.inl ⟨u₀, hu₀_ne, ?_⟩)
    apply Subtype.ext
    change D_E t = algebraMap F E (u₀⁻¹ * D_F u₀)
    have hu' : D_E t = (u : E)⁻¹ * (hK₀_diff.restrictDerivation u : E) := by
      rw [hu]; simp [IntermediateField.algebraMap_apply]
    rw [hu', hK₀_diff.coe_restrictDerivation_apply, ← hu₀_eq, map_mul, map_inv₀, h_ext u₀]
  · obtain ⟨u₀, hu₀_eq⟩ := IntermediateField.mem_bot.mp u.2
    refine Or.inr (Or.inr ⟨fun h0 ↦ ht0 (congrArg Subtype.val h0), u₀, ?_⟩)
    apply Subtype.ext
    change t⁻¹ * D_E t = algebraMap F E (D_F u₀)
    have hu' : t⁻¹ * D_E t = (hK₀_diff.restrictDerivation u : E) := by
      rw [hu]; rfl
    rw [hu', hK₀_diff.coe_restrictDerivation_apply, ← hu₀_eq, h_ext u₀]

private lemma isRischElementaryStepOver_congr_ringHom {k F₁ F₂ E : Type*} [CommSemiring k]
    [Field F₁] [Field F₂] [Field E] [Algebra k F₁] [Algebra k F₂] [Algebra k E]
    [Algebra F₁ E] [Algebra F₂ E]
    {D₁ : Derivation k F₁ F₁} {D₂ : Derivation k F₂ F₂} {D_E : Derivation k E E}
    (φ : F₁ →+* F₂) (h_alg : ∀ x : F₁, algebraMap F₂ E (φ x) = algebraMap F₁ E x)
    (h_der : ∀ x : F₁, D₂ (φ x) = φ (D₁ x)) {t : E}
    (ht : IsRischElementaryStepOver F₁ D₁ D_E t) :
    IsRischElementaryStepOver F₂ D₂ D_E t := by
  rcases ht with ⟨p, hp0, hp⟩ | ⟨u, hu0, hu⟩ | ⟨ht0, u, hu⟩
  · refine Or.inl ⟨p.map φ, Polynomial.map_ne_zero hp0, ?_⟩
    have hcomp : (algebraMap F₂ E).comp φ = algebraMap F₁ E := RingHom.ext h_alg
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def, hp]
  · refine Or.inr (Or.inl ⟨φ u, fun h0 ↦ hu0 (φ.injective (h0.trans (map_zero φ).symm)), ?_⟩)
    rw [hu]
    simp only [map_mul, map_inv₀, h_alg, h_der]
  · refine Or.inr (Or.inr ⟨ht0, φ u, ?_⟩)
    rw [hu, h_der, h_alg]

private lemma finset_sum_tmul_eq_zero_of_linearIndependent {C M R : Type*} [Field C]
    [AddCommGroup M] [Module C M] [AddCommGroup R] [Module C R] {n : ℕ} {v : Fin n → M}
    (hv : LinearIndependent C v) {r : Fin n → R}
    (hr : (∑ i : Fin n, v i ⊗ₜ[C] r i) = 0) :
    ∀ i : Fin n, r i = 0 := by
  intro i₀
  let V : Submodule C M := Submodule.span C (Set.range v)
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let proj : M →ₗ[C] V := Submodule.projectionOnto V W hVW
  let bV : Module.Basis (Fin n) C V := Module.Basis.span hv
  let φ : M →ₗ[C] C := (bV.coord i₀).comp proj
  have hφ_apply : ∀ j : Fin n, φ (v j) = if j = i₀ then 1 else 0 := fun j ↦ by
    have hvj : (⟨v j, Submodule.subset_span (Set.mem_range_self j)⟩ : V) = bV j := by
      rw [Module.Basis.span_apply]
    change bV.coord i₀ (proj (v j)) = _
    rw [show proj (v j) = ⟨v j, Submodule.subset_span (Set.mem_range_self j)⟩ from
      Submodule.projectionOnto_apply_left hVW ⟨v j, _⟩, hvj, bV.coord_apply,
      bV.repr_self, Finsupp.single_apply, eq_comm]
  let Ψ : (M ⊗[C] R) →ₗ[C] R :=
    (TensorProduct.lid C R).toLinearMap.comp (LinearMap.rTensor R φ)
  have hΨ := congrArg Ψ hr
  rw [map_zero, map_sum] at hΨ
  have hsum : ∑ j : Fin n, Ψ (v j ⊗ₜ[C] r j) = r i₀ := by
    have hterm : ∀ j : Fin n, Ψ (v j ⊗ₜ[C] r j) = if j = i₀ then r j else 0 := fun j ↦ by
      dsimp only [Ψ]
      rw [LinearMap.comp_apply, LinearMap.rTensor_tmul, hφ_apply j]
      split_ifs
      · exact (TensorProduct.lid_tmul (r j) (1 : C)).trans (one_smul C (r j))
      · rw [TensorProduct.zero_tmul, map_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq' Finset.univ i₀]
    simp
  exact hsum.symm.trans hΨ

private lemma exists_finset_basis_left_tensor {C L F : Type*} [Field C] [CommRing L]
    [Field F] [Algebra C L] [Algebra C F] (x : L ⊗[C] F) :
    let bF := Module.Basis.ofVectorSpace C F
    ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex C F))
      (l : Module.Basis.ofVectorSpaceIndex C F → L),
      x = ∑ k ∈ s, l k ⊗ₜ[C] bF k := by
  classical
  let bF := Module.Basis.ofVectorSpace C F
  induction x using TensorProduct.inductionOn with
  | tmul l₀ f₀ =>
    refine ⟨(bF.repr f₀).support, fun k ↦ (bF.repr f₀ k) • l₀, ?_⟩
    have hf₀ : f₀ = ∑ k ∈ (bF.repr f₀).support, bF.repr f₀ k • bF k := by
      have h := (bF.linearCombination_repr f₀).symm
      rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h
    conv_lhs => rw [hf₀]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TensorProduct.smul_tmul]
  | add x₁ x₂ h₁ h₂ =>
    obtain ⟨s₁, l₁, rfl⟩ := h₁
    obtain ⟨s₂, l₂, rfl⟩ := h₂
    refine ⟨s₁ ∪ s₂, fun k ↦ (if k ∈ s₁ then l₁ k else 0) + (if k ∈ s₂ then l₂ k else 0), ?_⟩
    have hpad : ∀ (s : Finset _), s ⊆ s₁ ∪ s₂ → ∀ (l : _ → L),
        ∑ k ∈ s, l k ⊗ₜ[C] bF k = ∑ k ∈ s₁ ∪ s₂, (if k ∈ s then l k else 0) ⊗ₜ[C] bF k := by
      intro s hsub l
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      · intro k _ hks; simp [hks]
    rw [hpad s₁ Finset.subset_union_left l₁, hpad s₂ Finset.subset_union_right l₂,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [TensorProduct.add_tmul]

end Helpers

section TowerDescent

universe u_E

private theorem liouville_elementary_succ_of_rec {k : Type*} {F : Type*} {E : Type u_E}
    (m : ℕ) [CommRing k] [Field F] [Field E] [CharZero F]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {D_F : Derivation k F F} {D_E : Derivation k E E} [IsAlgClosed D_F.constantSubfield]
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    (h_nnc : HasNoNewConstants D_F D_E)
    (K : Fin (m + 2) → IntermediateField F E)
    (hK : ∀ r : Fin (m + 2), (K r).IsDifferentialIntermediateField D_E)
    (hK0 : K 0 = ⊥) (hKm : K (Fin.last (m + 1)) = ⊤)
    (hstep : ∀ i : Fin (m + 1), K i.castSucc ≤ K i.succ ∧
      ∃ t ∈ K i.succ,
        IntermediateField.adjoin F ((K i.castSucc : Set E) ∪ {t}) = K i.succ ∧
        IsRischElementaryStepOver (K i.castSucc) (hK i.castSucc).restrictDerivation D_E t)
    (ih : ∀ {F' : Type u_E} [Field F'] [CharZero F'] [Algebra k F'] [Algebra F' E]
      [IsScalarTower k F' E] {D_F' : Derivation k F' F'} [IsAlgClosed D_F'.constantSubfield],
      (∀ f' : F', D_E (algebraMap F' E f') = algebraMap F' E (D_F' f')) →
      HasNoNewConstants D_F' D_E →
      ∀ (K' : Fin (m + 1) → IntermediateField F' E)
        (hK' : ∀ r : Fin (m + 1), (K' r).IsDifferentialIntermediateField D_E),
        K' 0 = ⊥ → K' (Fin.last m) = ⊤ →
        (∀ i : Fin m, K' i.castSucc ≤ K' i.succ ∧
          ∃ t ∈ K' i.succ,
            IntermediateField.adjoin F' ((K' i.castSucc : Set E) ∪ {t}) = K' i.succ ∧
            IsRischElementaryStepOver (K' i.castSucc)
              (hK' i.castSucc).restrictDerivation D_E t) →
        ∀ (f' : F') (g' : E), D_E g' = algebraMap F' E f' →
          ∃ (v : F') (n : ℕ) (c : Fin n → D_F'.constantSubfield) (u : Fin n → F'),
            (∀ i, u i ≠ 0) ∧ f' = D_F' v + ∑ i : Fin n, (c i : F') * (D_F' (u i) / u i))
    {f : F} {g : E} (hg : D_E g = algebraMap F E f) :
    ∃ (v : F) (n : ℕ) (c : Fin n → D_F.constantSubfield) (u : Fin n → F),
      (∀ i, u i ≠ 0) ∧ f = D_F v + ∑ i : Fin n, (c i : F) * (D_F (u i) / u i) := by
  -- Step 1: Equip `K₁ = K 1` with the restricted derivation `D₁` and transfer constant hypotheses.
  let K₁ : IntermediateField F E := K 1
  have : IsScalarTower k (↥K₁) E := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap k E c = ((algebraMap k (↥K₁) c : K₁) : E)
    rw [IsScalarTower.algebraMap_apply k F (↥K₁), IntermediateField.coe_algebraMap_apply,
      ← IsScalarTower.algebraMap_apply k F E]
  let D₁ : Derivation k K₁ K₁ := (hK 1).restrictDerivation
  have h_ext_01 : ∀ x : F, D₁ (algebraMap F K₁ x) = algebraMap F K₁ (D_F x) := fun x ↦ by
    apply Subtype.ext
    change D_E (algebraMap F E x) = algebraMap F E (D_F x)
    exact h_ext x
  have h_ext_1E : ∀ x : K₁, D_E (algebraMap K₁ E x) = algebraMap K₁ E (D₁ x) := fun x ↦
    ((hK 1).coe_restrictDerivation_apply x).symm
  have h_nnc_01 : HasNoNewConstants D_F D₁ := by
    rw [hasNoNewConstants_iff]
    intro c hc
    rw [mem_constantSubring_iff] at hc
    have hcE : (c : E) ∈ D_E.constantSubring := by
      rw [mem_constantSubring_iff, ← (hK 1).coe_restrictDerivation_apply c, hc,
        ZeroMemClass.coe_zero]
    obtain ⟨c₀, hc₀, hc₀_eq⟩ := h_nnc (c : E) hcE
    exact ⟨c₀, hc₀, Subtype.ext hc₀_eq⟩
  have h_nnc_1E : HasNoNewConstants D₁ D_E := by
    rw [hasNoNewConstants_iff]
    intro c hc
    obtain ⟨c₀, hc₀, hc₀_eq⟩ := h_nnc c hc
    refine ⟨algebraMap F K₁ c₀, ?_, ?_⟩
    · rw [mem_constantSubfield_iff, h_ext_01, mem_constantSubfield_iff.mp hc₀, map_zero]
    · exact hc₀_eq
  have : CharZero K₁ := charZero_of_injective_algebraMap (algebraMap F K₁).injective
  have : IsAlgClosed D₁.constantSubfield :=
    isAlgClosed_constantSubfield_of_surj D₁ ((algebraMap F K₁).comp D_F.constantSubfield.subtype)
      (fun c ↦ by rw [RingHom.comp_apply, Subfield.coe_subtype, h_ext_01,
        mem_constantSubfield_iff.mp c.2, map_zero])
      (fun z hz ↦ by
        obtain ⟨c₀, hc₀, hc₀_eq⟩ := h_nnc_01 z (mem_constantSubring_iff.mpr
          (mem_constantSubfield_iff.mp hz))
        exact ⟨⟨c₀, hc₀⟩, hc₀_eq⟩)
  -- Step 2: Re-index `K 1 ≤ … ≤ K (m + 1)` as a length-`m` elementary tower of `E / K₁`.
  have hK_mono : ∀ ⦃a b : ℕ⦄ (ha : a ≤ b) (hb : b < m + 2),
      K ⟨a, by omega⟩ ≤ K ⟨b, hb⟩ := by
    intro a b ha hb
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      exact le_rfl
    | succ b ihb =>
      rcases eq_or_lt_of_le ha with rfl | hlt
      · exact le_rfl
      · exact (ihb (by omega) (by omega)).trans (hstep ⟨b, by omega⟩).1
  have hle_K1 : ∀ r : Fin (m + 1), K₁ ≤ K r.succ := fun r ↦
    hK_mono (by simp) (by omega)
  let K' : Fin (m + 1) → IntermediateField K₁ E := fun r ↦
    ({ carrier := (K r.succ : Set E)
       zero_mem' := zero_mem (K r.succ)
       one_mem' := one_mem (K r.succ)
       add_mem' := fun hx hy ↦ add_mem hx hy
       mul_mem' := fun hx hy ↦ mul_mem hx hy
       inv_mem' := fun {x} hx ↦ (K r.succ).inv_mem hx
       algebraMap_mem' := fun x ↦ hle_K1 r x.2 } : IntermediateField K₁ E)
  have hK' : ∀ r : Fin (m + 1), (K' r).IsDifferentialIntermediateField D_E := fun r ↦ hK r.succ
  have hK'0 : K' 0 = ⊥ := by
    ext x
    change x ∈ K 1 ↔ x ∈ (⊥ : IntermediateField K₁ E)
    rw [IntermediateField.mem_bot]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  have hK'm : K' (Fin.last m) = ⊤ := by
    ext x
    change x ∈ K (Fin.last (m + 1)) ↔ x ∈ (⊤ : IntermediateField K₁ E)
    rw [hKm]; simp
  have hstep' : ∀ i : Fin m, K' i.castSucc ≤ K' i.succ ∧
      ∃ t ∈ K' i.succ,
        IntermediateField.adjoin K₁ ((K' i.castSucc : Set E) ∪ {t}) = K' i.succ ∧
        IsRischElementaryStepOver (K' i.castSucc) (hK' i.castSucc).restrictDerivation D_E t := by
    intro i
    obtain ⟨hle_i, t, ht_mem, hadj_i, hstep_i⟩ := hstep i.succ
    have hadj_K1 : IntermediateField.adjoin K₁ ((K' i.castSucc : Set E) ∪ {t}) = K' i.succ := by
      refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) ?_
      · rintro y (hy | rfl)
        · exact hle_i hy
        · exact ht_mem
      · intro y hy
        have hy' : y ∈ IntermediateField.adjoin F ((K i.succ.castSucc : Set E) ∪ {t}) := by
          rw [hadj_i]; exact hy
        have hsub : IntermediateField.adjoin F ((K i.succ.castSucc : Set E) ∪ {t}) ≤
            (IntermediateField.adjoin K₁ ((K' i.castSucc : Set E) ∪ {t})).restrictScalars F := by
          rw [IntermediateField.adjoin_le_iff]
          rintro z (hz | rfl)
          · exact IntermediateField.subset_adjoin K₁ _ (Or.inl hz)
          · exact IntermediateField.subset_adjoin K₁ _ (Or.inr rfl)
        exact hsub hy'
    refine ⟨hle_i, t, ht_mem, hadj_K1, ?_⟩
    let φ : K i.succ.castSucc →+* K' i.castSucc :=
      { toFun := fun a ↦ ⟨a.1, a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    exact isRischElementaryStepOver_congr_ringHom
      (D₁ := (hK i.succ.castSucc).restrictDerivation)
      (D₂ := (hK' i.castSucc).restrictDerivation)
      φ (fun _ ↦ rfl) (fun x ↦ Subtype.ext (by
        rw [(hK' i.castSucc).coe_restrictDerivation_apply]
        exact ((hK i.succ.castSucc).coe_restrictDerivation_apply x).symm)) hstep_i
  -- Step 3: Apply the induction hypothesis to `E / K₁`, then descend across `K₁ = F(t₀)` to `F`.
  have hg1 : D_E g = algebraMap (↥K₁) E (algebraMap F K₁ f) := by
    change D_E g = ((algebraMap F K₁ f : K₁) : E)
    rw [IntermediateField.coe_algebraMap_apply]; exact hg
  obtain ⟨v₁, n₁, c₁, u₁, hu₁, hK1_eq⟩ := ih h_ext_1E h_nnc_1E K' hK' hK'0
    hK'm hstep' (algebraMap F K₁ f) g hg1
  obtain ⟨_, t₀, ht₀_mem, hadj₀, hstep₀⟩ := hstep 0
  let t₁ : K₁ := ⟨t₀, ht₀_mem⟩
  have hgen : F⟮t₁⟯ = ⊤ := by
    rw [eq_top_iff]; intro ⟨x, hx⟩ _
    have hx' : x ∈ IntermediateField.adjoin F ((K (Fin.castSucc 0) : Set E) ∪ {t₀}) := by
      rw [hadj₀]; exact hx
    have hsub : IntermediateField.adjoin F ((K (Fin.castSucc 0) : Set E) ∪ {t₀}) ≤
        F⟮t₁⟯.map (IsScalarTower.toAlgHom F K₁ E) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y (hy | rfl)
      · rw [Fin.castSucc_zero, hK0] at hy
        obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hy
        exact ⟨algebraMap F K₁ c, IntermediateField.algebraMap_mem _ c, rfl⟩
      · exact ⟨t₁, IntermediateField.mem_adjoin_simple_self F t₁, rfl⟩
    obtain ⟨y, hy, hy_eq⟩ := hsub hx'
    have hy_sub : y = ⟨x, hx⟩ := Subtype.ext hy_eq
    rwa [← hy_sub]
  have hstep₁ : IsRischElementaryStepOver F D_F D₁ t₁ :=
    isRischElementaryStepOver_congr_eq_bot h_ext (hK 0) hK0 (hK 1) ht₀_mem hstep₀
  rcases hstep₁ with halg | hlog | hexp
  · have : FiniteDimensional F K₁ := by
      have hfin := IntermediateField.adjoin.finiteDimensional halg.isIntegral
      rw [hgen] at hfin
      exact (IntermediateField.topEquiv (F := F) (E := K₁)).toLinearEquiv.finiteDimensional
    exact descent_algebraic h_ext_01 hu₁ hK1_eq
  · exact descent_logarithmic h_ext_01 h_nnc_01 hgen hlog hu₁ hK1_eq
  · exact descent_exponential h_ext_01 h_nnc_01 hgen hexp hu₁ hK1_eq

private theorem liouville_elementary_zero {k F E : Type*} [CommRing k] [Field F] [Field E]
    [CharZero F] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {D_F : Derivation k F F} {D_E : Derivation k E E} [IsAlgClosed D_F.constantSubfield]
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    (K : Fin 1 → IntermediateField F E) (hK0 : K 0 = ⊥) (hKm : K (Fin.last 0) = ⊤)
    {f : F} {g : E} (hg : D_E g = algebraMap F E f) :
    ∃ (v : F) (n : ℕ) (c : Fin n → D_F.constantSubfield) (u : Fin n → F),
      (∀ i, u i ≠ 0) ∧ f = D_F v + ∑ i : Fin n, (c i : F) * (D_F (u i) / u i) := by
  have hbot_top : (⊥ : IntermediateField F E) = ⊤ := by
    rw [← hK0, ← hKm]; rfl
  have : FiniteDimensional F E :=
    Module.Finite.equiv
      ((IntermediateField.equivOfEq hbot_top).trans IntermediateField.topEquiv).toLinearEquiv
  exact descent_algebraic h_ext (s := 0) (c := fun j : Fin 0 ↦ Fin.elim0 j)
    (w := fun j : Fin 0 ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
    (by rw [hg, Fin.sum_univ_zero, add_zero])

private theorem liouville_elementary_of_tower_same_univ {k : Type*} {E : Type u_E} [CommRing k]
    [Field E] [Algebra k E] {D_E : Derivation k E E} :
    ∀ (m : ℕ) {F : Type u_E} [Field F] [CharZero F] [Algebra k F] [Algebra F E]
      [IsScalarTower k F E] {D_F : Derivation k F F} [IsAlgClosed D_F.constantSubfield],
      (∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f)) →
      HasNoNewConstants D_F D_E →
      ∀ (K : Fin (m + 1) → IntermediateField F E)
        (hK : ∀ r : Fin (m + 1), (K r).IsDifferentialIntermediateField D_E),
        K 0 = ⊥ → K (Fin.last m) = ⊤ →
        (∀ i : Fin m, K i.castSucc ≤ K i.succ ∧
          ∃ t ∈ K i.succ,
            IntermediateField.adjoin F ((K i.castSucc : Set E) ∪ {t}) = K i.succ ∧
            IsRischElementaryStepOver (K i.castSucc) (hK i.castSucc).restrictDerivation D_E t) →
        ∀ (f : F) (g : E), D_E g = algebraMap F E f →
          ∃ (v : F) (n : ℕ) (c : Fin n → D_F.constantSubfield) (u : Fin n → F),
            (∀ i, u i ≠ 0) ∧ f = D_F v + ∑ i : Fin n, (c i : F) * (D_F (u i) / u i) := by
  intro m
  induction m with
  | zero =>
    intro F _ _ _ _ _ D_F _ h_ext _ K _ hK0 hKm _ f g hg
    exact liouville_elementary_zero h_ext K hK0 hKm hg
  | succ m ih =>
    intro F _ _ _ _ _ D_F _ h_ext h_nnc K hK hK0 hKm hstep f g hg
    exact liouville_elementary_succ_of_rec m h_ext h_nnc K hK hK0 hKm hstep
      (fun h1 h2 K' hK' h3 h4 h5 f' g' hg' ↦ ih h1 h2 K' hK' h3 h4 h5 f' g' hg') hg

private theorem liouville_elementary_of_tower {k : Type*} (m : ℕ) {F E : Type*} [CommRing k]
    [Field F] [Field E] [CharZero F] [Algebra k F] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] {D_F : Derivation k F F} {D_E : Derivation k E E}
    [IsAlgClosed D_F.constantSubfield]
    (h_ext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    (h_nnc : HasNoNewConstants D_F D_E)
    (K : Fin (m + 1) → IntermediateField F E)
    (hK : ∀ r : Fin (m + 1), (K r).IsDifferentialIntermediateField D_E)
    (hK0 : K 0 = ⊥) (hKm : K (Fin.last m) = ⊤)
    (hstep : ∀ i : Fin m, K i.castSucc ≤ K i.succ ∧
      ∃ t ∈ K i.succ,
        IntermediateField.adjoin F ((K i.castSucc : Set E) ∪ {t}) = K i.succ ∧
        IsRischElementaryStepOver (K i.castSucc) (hK i.castSucc).restrictDerivation D_E t)
    {f : F} {g : E} (hg : D_E g = algebraMap F E f) :
    ∃ (v : F) (n : ℕ) (c : Fin n → D_F.constantSubfield) (u : Fin n → F),
      (∀ i, u i ≠ 0) ∧ f = D_F v + ∑ i : Fin n, (c i : F) * (D_F (u i) / u i) := by
  cases m with
  | zero => exact liouville_elementary_zero h_ext K hK0 hKm hg
  | succ m =>
    exact liouville_elementary_succ_of_rec m h_ext h_nnc K hK hK0 hKm hstep
      (fun h1 h2 K' hK' h3 h4 h5 f' g' hg' ↦
        liouville_elementary_of_tower_same_univ m h1 h2 K' hK' h3 h4 h5 f' g' hg') hg

/-- Rosenlicht--Liouville integration theorem under `HasNoNewConstants`: if `(E, D_E)` is an
elementary differential extension of `(F, D_F)` in characteristic zero with
`[IsAlgClosed D_F.constantSubfield]` and `HasNoNewConstants D_F D_E`, and `D_E g = f`, then
`f = D_F v + ∑ i, c_i * (D_F u_i / u_i)` for some `v ∈ F`, `c_i ∈ D_F.constantSubfield`, and
`u_i ∈ Fˣ`. -/
theorem liouville_elementary_integration_of_hasNoNewConstants {k F E : Type*} [CommRing k]
    [Field F] [Field E] [CharZero F] [Algebra k F] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] {D_F : Derivation k F F} {D_E : Derivation k E E}
    (hext : IsElementaryExtension D_F D_E) [IsAlgClosed D_F.constantSubfield]
    (h_nnc : HasNoNewConstants D_F D_E)
    {f : F} {g : E} (hg : D_E g = algebraMap F E f) :
    ∃ (v : F) (n : ℕ) (c : Fin n → D_F.constantSubfield) (u : Fin n → F),
      (∀ i, u i ≠ 0) ∧ f = D_F v + ∑ i : Fin n, (c i : F) * (D_F (u i) / u i) := by
  obtain ⟨h_ext, m, K, hK, hK0, hKm, hstep⟩ := hext
  exact liouville_elementary_of_tower m h_ext h_nnc K hK hK0 hKm hstep hg

end TowerDescent

section MainTheorem

private lemma localization_extends_of_hom {L A B F_L E_bar : Type*} [Field L] [CommRing A]
    [IsDomain A] [CommRing B] [Algebra L A] [Algebra L B] [Field F_L] [Algebra A F_L]
    [IsFractionRing A F_L] [Algebra L F_L] [IsScalarTower L A F_L] [Field E_bar] [Algebra B E_bar]
    [IsFractionRing B E_bar] [Algebra L E_bar] [IsScalarTower L B E_bar]
    (φ₀ : A →ₐ[L] B) (ι : F_L →+* E_bar)
    (hι : ∀ a : A, ι (algebraMap A F_L a) = algebraMap B E_bar (φ₀ a))
    (D_A : Derivation L A A) (D_B : Derivation L B B)
    (hDB_φ₀ : ∀ a : A, D_B (φ₀ a) = φ₀ (D_A a)) :
    ∀ x : F_L, (D_B.localization (nonZeroDivisors B) E_bar) (ι x) =
      ι ((D_A.localization (nonZeroDivisors A) F_L) x) := by
  intro x
  let D_FL := D_A.localization (nonZeroDivisors A) F_L
  let D_Ebar := D_B.localization (nonZeroDivisors B) E_bar
  obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors A) x
  have hb_ne_FL : algebraMap A F_L (b : A) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hx_eq : x = algebraMap A F_L a / algebraMap A F_L (b : A) :=
    eq_div_of_mul_eq hb_ne_FL hx
  have hιx_eq : ι x = algebraMap B E_bar (φ₀ a) / algebraMap B E_bar (φ₀ (b : A)) := by
    rw [hx_eq, map_div₀, hι a, hι (b : A)]
  change D_Ebar (ι x) = ι (D_FL x)
  rw [hιx_eq, D_Ebar.leibniz_div, hx_eq, D_FL.leibniz_div]
  dsimp only [D_Ebar, D_FL]
  rw [D_B.localization_algebraMap (nonZeroDivisors B) E_bar (φ₀ a),
    D_B.localization_algebraMap (nonZeroDivisors B) E_bar (φ₀ (b : A)),
    D_A.localization_algebraMap (nonZeroDivisors A) F_L a,
    D_A.localization_algebraMap (nonZeroDivisors A) F_L (b : A)]
  simp only [smul_eq_mul, map_mul, map_inv₀, map_pow, map_sub, hι, hDB_φ₀]

private lemma isElementaryExtension_baseChange {k F E L F_L E_bar : Type*} [CommSemiring k]
    [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    (_D_F : Derivation k F F) (D_E : Derivation k E E) {m : ℕ}
    {K : Fin (m + 1) → IntermediateField F E}
    (hK : ∀ r : Fin (m + 1), (K r).IsDifferentialIntermediateField D_E)
    (hK0 : K 0 = ⊥) (hKm : K (Fin.last m) = ⊤)
    (hstep : ∀ i : Fin m, K i.castSucc ≤ K i.succ ∧
      ∃ t ∈ K i.succ, IntermediateField.adjoin F ((K i.castSucc : Set E) ∪ {t}) = K i.succ ∧
        IsRischElementaryStepOver (K i.castSucc) (hK i.castSucc).restrictDerivation D_E t)
    [Field L] [Field F_L] [Field E_bar] [Algebra L F_L] [Algebra L E_bar] [Algebra F_L E_bar]
    [IsScalarTower L F_L E_bar] (D_FL : Derivation L F_L F_L) (D_Ebar : Derivation L E_bar E_bar)
    (h_ext_bar : ∀ x : F_L, D_Ebar (algebraMap F_L E_bar x) = algebraMap F_L E_bar (D_FL x))
    (j : E →+* E_bar) (hj_deriv : ∀ e : E, D_Ebar (j e) = j (D_E e))
    (hj_F : ∀ x : F, j (algebraMap F E x) ∈ Set.range (algebraMap F_L E_bar))
    (hgen : ∀ z : E_bar, z ∈ IntermediateField.adjoin F_L (j '' (⊤ : Set E))) :
    IsElementaryExtension D_FL D_Ebar := by
  let K_L : Fin (m + 1) → IntermediateField F_L E_bar :=
    fun r ↦ IntermediateField.adjoin F_L (j '' (K r : Set E))
  have hK_L_diff : ∀ r : Fin (m + 1), (K_L r).IsDifferentialIntermediateField D_Ebar := by
    intro r
    refine isDifferential_adjoin_set (fun x ↦ ?_) (fun s hs ↦ ?_)
    · rw [h_ext_bar]; exact IntermediateField.algebraMap_mem (K_L r) (D_FL x)
    · obtain ⟨e, he, rfl⟩ := hs
      rw [hj_deriv]
      exact IntermediateField.subset_adjoin F_L _ ⟨D_E e, hK r he, rfl⟩
  have hK_L_0 : K_L 0 = ⊥ := by
    rw [eq_bot_iff]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨e, he, rfl⟩
    rw [hK0] at he
    obtain ⟨x, rfl⟩ := IntermediateField.mem_bot.mp he
    obtain ⟨y, hy⟩ := hj_F x
    rw [← hy]
    exact IntermediateField.algebraMap_mem ⊥ y
  have hK_L_top : K_L (Fin.last m) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz := hgen z
    rw [show (⊤ : Set E) = ((⊤ : IntermediateField F E) : Set E) from rfl, ← hKm] at hz
    exact hz
  have hstep_L : ∀ i : Fin m, K_L i.castSucc ≤ K_L i.succ ∧
      ∃ t ∈ K_L i.succ,
        IntermediateField.adjoin F_L ((K_L i.castSucc : Set E_bar) ∪ {t}) = K_L i.succ ∧
        IsRischElementaryStepOver (K_L i.castSucc) (hK_L_diff i.castSucc).restrictDerivation
          D_Ebar t := by
    intro i
    obtain ⟨hle_i, t, ht_mem, hadj_i, hstep_i⟩ := hstep i
    have hle_L : K_L i.castSucc ≤ K_L i.succ :=
      IntermediateField.adjoin.mono F_L _ _ (Set.image_mono hle_i)
    have ht_mem_L : j t ∈ K_L i.succ :=
      IntermediateField.subset_adjoin F_L _ ⟨t, ht_mem, rfl⟩
    have hadj_L : IntermediateField.adjoin F_L ((K_L i.castSucc : Set E_bar) ∪ {j t}) =
        K_L i.succ := by
      refine le_antisymm (IntermediateField.adjoin_le_iff.mpr (Set.union_subset hle_L
        (Set.singleton_subset_iff.mpr ht_mem_L))) (IntermediateField.adjoin_le_iff.mpr ?_)
      rintro _ ⟨e, he, rfl⟩
      have he_adj : e ∈ IntermediateField.adjoin F ((K i.castSucc : Set E) ∪ {t}) := by
        rw [hadj_i]; exact he
      let S : IntermediateField F E :=
        { carrier := {x : E | j x ∈ IntermediateField.adjoin F_L
            ((K_L i.castSucc : Set E_bar) ∪ {j t})}
          zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact zero_mem _
          one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; exact one_mem _
          add_mem' := fun hx hy ↦ by
            simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; exact add_mem hx hy
          mul_mem' := fun hx hy ↦ by
            simp only [Set.mem_ofPred_eq, map_mul] at hx hy ⊢; exact mul_mem hx hy
          inv_mem' := fun {x} hx ↦ by
            simp only [Set.mem_ofPred_eq, map_inv₀] at hx ⊢; exact inv_mem hx
          algebraMap_mem' := fun c ↦ by
            simp only [Set.mem_ofPred_eq]
            obtain ⟨y, hy⟩ := hj_F c
            rw [← hy]
            exact IntermediateField.algebraMap_mem _ y }
      have hle_S : IntermediateField.adjoin F ((K i.castSucc : Set E) ∪ {t}) ≤ S := by
        rw [IntermediateField.adjoin_le_iff]
        rintro x (hx | rfl)
        · exact IntermediateField.subset_adjoin F_L _
            (Or.inl (IntermediateField.subset_adjoin F_L _ ⟨x, hx, rfl⟩))
        · exact IntermediateField.subset_adjoin F_L _ (Or.inr rfl)
      exact hle_S he_adj
    let j_i : K i.castSucc →+* K_L i.castSucc :=
      { toFun := fun a ↦ ⟨j a.1, IntermediateField.subset_adjoin F_L _ ⟨a.1, a.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one j)
        map_mul' := fun a b ↦ Subtype.ext (map_mul j a.1 b.1)
        map_zero' := Subtype.ext (map_zero j)
        map_add' := fun a b ↦ Subtype.ext (map_add j a.1 b.1) }
    have hstep_L_t : IsRischElementaryStepOver (K_L i.castSucc)
        (hK_L_diff i.castSucc).restrictDerivation D_Ebar (j t) := by
      rcases hstep_i with ⟨p, hp0, hp⟩ | ⟨u, hu0, hu⟩ | ⟨ht0, u, hu⟩
      · refine Or.inl ⟨p.map j_i, Polynomial.map_ne_zero hp0, ?_⟩
        have hcomp : (algebraMap (K_L i.castSucc) E_bar).comp j_i =
            j.comp (algebraMap (K i.castSucc) E) := RingHom.ext fun _ ↦ rfl
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂,
          ← Polynomial.aeval_def, hp, map_zero]
      · refine Or.inr (Or.inl ⟨j_i u, fun h0 ↦ hu0 (Subtype.ext (j.injective
          ((congrArg Subtype.val h0).trans (map_zero j).symm))), ?_⟩)
        rw [hj_deriv, hu]
        change j ((u : E)⁻¹ * D_E (u : E)) = (j (u : E))⁻¹ * D_Ebar (j (u : E))
        rw [map_mul, map_inv₀, hj_deriv]
      · refine Or.inr (Or.inr ⟨fun h0 ↦ ht0 (j.injective (h0.trans (map_zero j).symm)), j_i u, ?_⟩)
        rw [hj_deriv]
        change (j t)⁻¹ * j (D_E t) =
          (((hK_L_diff i.castSucc).restrictDerivation (j_i u) : ↥(K_L i.castSucc)) : E_bar)
        rw [(hK_L_diff i.castSucc).coe_restrictDerivation_apply]
        change (j t)⁻¹ * j (D_E t) = D_Ebar (j u.1)
        rw [← map_inv₀, ← map_mul, hu]
        change j (((hK i.castSucc).restrictDerivation u : ↥(K i.castSucc)) : E) = D_Ebar (j u.1)
        rw [(hK i.castSucc).coe_restrictDerivation_apply, hj_deriv]
    exact ⟨hle_L, j t, ht_mem_L, hadj_L, hstep_L_t⟩
  exact ⟨h_ext_bar, m, K_L, hK_L_diff, hK_L_0, hK_L_top, hstep_L⟩

private lemma tensor_left_algHom_injective {k F E L : Type*} [CommRing k] [Field F] [Field E]
    [Field L] [Algebra k F] [Algebra k E] [Algebra F E]
    (D_F : Derivation k F F) (D_E : Derivation k E E)
    (hext : ∀ f : F, D_E (algebraMap F E f) = algebraMap F E (D_F f))
    [Algebra D_F.constantSubfield L] [Algebra D_E.constantSubfield L]
    (φ₀ : (L ⊗[D_F.constantSubfield] F) →ₐ[L] (L ⊗[D_E.constantSubfield] E))
    (hφ₀_tmul : ∀ (l : L) (x : F),
      φ₀ (l ⊗ₜ[D_F.constantSubfield] x) = l ⊗ₜ[D_E.constantSubfield] algebraMap F E x) :
    Function.Injective φ₀ := by
  classical
  let C := D_F.constantSubfield
  let M := D_E.constantSubfield
  rw [injective_iff_map_eq_zero]
  intro a ha
  let bF := Module.Basis.ofVectorSpace C F
  obtain ⟨s, l, ha_sum⟩ := exists_finset_basis_left_tensor a
  let e := s.equivFin
  let l' : Fin s.card → L := fun j ↦ l (e.symm j).1
  let f' : Fin s.card → F := fun j ↦ bF (e.symm j).1
  have ha_fin : a = ∑ j : Fin s.card, l' j ⊗ₜ[C] f' j := by
    rw [ha_sum]
    exact (Finset.sum_bij (fun j _ ↦ (e.symm j).1) (fun j _ ↦ (e.symm j).2)
      (fun _ _ _ _ h ↦ e.symm.injective (Subtype.ext h))
      (fun i hi ↦ ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)).symm
  have hli_f' : LinearIndependent C f' :=
    bF.linearIndependent.comp (fun j ↦ (e.symm j).1) fun _ _ h ↦
      e.symm.injective (Subtype.ext h)
  have hli_e' : LinearIndependent M (fun j : Fin s.card ↦ algebraMap F E (f' j)) := by
    rw [linearIndependent_iff']
    intro t m hm j₀ hj₀
    let algCE_sub : Algebra C D_E.constantSubring := constantAlgebra hext
    let _ := algCE_sub
    let m_sub : Fin s.card → D_E.constantSubring := fun j ↦
      if j ∈ t then ⟨(m j : E), mem_constantSubring_iff.mpr (mem_constantSubfield_iff.mp (m j).2)⟩
      else 0
    have hmul0 : constantTensorMul hext (∑ j : Fin s.card, f' j ⊗ₜ[C] m_sub j) = 0 := by
      rw [map_sum]
      have hterm : ∑ j : Fin s.card, constantTensorMul hext (f' j ⊗ₜ[C] m_sub j) =
          ∑ j ∈ t, m j • algebraMap F E (f' j) := by
        have hite : ∀ j : Fin s.card, constantTensorMul hext (f' j ⊗ₜ[C] m_sub j) =
            if j ∈ t then m j • algebraMap F E (f' j) else 0 := fun j ↦ by
          rw [constantTensorMul_tmul]
          by_cases hj : j ∈ t
          · simp only [m_sub, hj, ↓reduceIte, Algebra.smul_def]
            rw [mul_comm]
            rfl
          · simp [m_sub, hj]
        rw [Finset.sum_congr rfl fun j _ ↦ hite j, Finset.sum_ite_mem, Finset.univ_inter]
      exact hterm.trans hm
    have hten0 : (∑ j : Fin s.card, f' j ⊗ₜ[C] m_sub j) = 0 :=
      (constantTensorMul_injective hext) (hmul0.trans (map_zero _).symm)
    have hm_sub_zero := finset_sum_tmul_eq_zero_of_linearIndependent hli_f' hten0 j₀
    exact Subtype.ext (by
      have h1 := congrArg Subtype.val hm_sub_zero
      simpa [m_sub, hj₀] using h1)
  have hcomm0 : (∑ j : Fin s.card, algebraMap F E (f' j) ⊗ₜ[M] l' j) = 0 := by
    have hφ_sum : (∑ j : Fin s.card, l' j ⊗ₜ[M] algebraMap F E (f' j)) = 0 := by
      have h := congrArg φ₀ ha_fin
      rw [ha, map_sum] at h
      refine (Finset.sum_congr rfl fun j _ ↦ (hφ₀_tmul (l' j) (f' j)).symm).trans h.symm
    have hc := congrArg (Algebra.TensorProduct.comm M L E) hφ_sum
    rw [map_zero, map_sum] at hc
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hc
    exact (Algebra.TensorProduct.comm_tmul (R := M) (A := L) (B := E)
      (l' j) (algebraMap F E (f' j))).symm
  have hl'_zero : ∀ j : Fin s.card, l' j = 0 :=
    finset_sum_tmul_eq_zero_of_linearIndependent hli_e' hcomm0
  rw [ha_fin]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hl'_zero j, TensorProduct.zero_tmul]

private lemma liouville_descend_to_baseChange {k F E L B F_L E_bar : Type*} [CommRing k]
    [Field F] [Field E] [Field L] [CharZero L] [IsAlgClosed L] [CommRing B]
    [Nontrivial B] [Field F_L] [Field E_bar] [Algebra k F] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] (D_F : Derivation k F F) (D_E : Derivation k E E)
    [Algebra B E_bar] [IsFractionRing B E_bar] [Algebra L F_L] [Algebra L E_bar]
    (D_FL : Derivation L F_L F_L) (D_Ebar : Derivation L E_bar E_bar) (ι : F_L →+* E_bar)
    (h_tower_L : ∀ l : L, ι (algebraMap L F_L l) = algebraMap L E_bar l)
    (h_ext_bar : ∀ x : F_L, D_Ebar (ι x) = ι (D_FL x))
    (h_const_FL : ∀ z ∈ D_FL.constantSubfield, ∃ l : L, algebraMap L F_L l = z)
    (h_const_Ebar : ∀ z ∈ D_Ebar.constantSubfield, ∃ l : L, algebraMap L E_bar l = z)
    (j : E →+* E_bar) (hj_deriv : ∀ e : E, D_Ebar (j e) = j (D_E e))
    (toFL : F → F_L) (hj_F : ∀ x : F, j (algebraMap F E x) = ι (toFL x))
    (hgen_B : ∀ b : B, ∃ (n : ℕ) (l : Fin n → L) (e : Fin n → E),
      algebraMap B E_bar b = ∑ i : Fin n, algebraMap L E_bar (l i) * j (e i))
    (hext : D_F.IsElementaryExtension D_E) {f : F} {g : E} (hg : D_E g = algebraMap F E f) :
    ∃ (v : F_L) (n : ℕ) (c : Fin n → D_FL.constantSubfield) (u : Fin n → F_L),
      (∀ i, u i ≠ 0) ∧ toFL f = D_FL v + ∑ i : Fin n, (c i : F_L) * (D_FL (u i) / u i) := by
  -- Step 1: Establish `HasNoNewConstants` and algebraic closedness of constants on `F_L`.
  let algFLE : Algebra F_L E_bar := ι.toAlgebra
  let _ := algFLE
  have : IsScalarTower L F_L E_bar := IsScalarTower.of_algebraMap_eq fun l ↦ (h_tower_L l).symm
  have : CharZero F_L := charZero_of_injective_algebraMap (algebraMap L F_L).injective
  have h_nnc_bar : HasNoNewConstants D_FL D_Ebar := by
    rw [hasNoNewConstants_iff]
    intro c hc
    obtain ⟨l, hl⟩ := h_const_Ebar c (mem_constantSubfield_iff.mpr (mem_constantSubring_iff.mp hc))
    refine ⟨algebraMap L F_L l, ?_, ?_⟩
    · rw [mem_constantSubfield_iff, D_FL.map_algebraMap]
    · exact (h_tower_L l).trans hl
  have h_algClosed_FL : IsAlgClosed D_FL.constantSubfield :=
    isAlgClosed_constantSubfield_of_surj D_FL (algebraMap L F_L)
      (fun l ↦ D_FL.map_algebraMap l) h_const_FL
  -- Step 2: Transfer the elementary tower of `E / F` to `E_bar / F_L` and apply the NNC theorem.
  have hgen_Ebar : ∀ z : E_bar, z ∈ IntermediateField.adjoin F_L (j '' (⊤ : Set E)) := by
    intro z
    obtain ⟨⟨b₁, b₂⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors B) z
    have hb₂_ne : algebraMap B E_bar (b₂ : B) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b₂.2
    rw [eq_div_of_mul_eq hb₂_ne hz]
    have hB_mem : ∀ b₀ : B,
        algebraMap B E_bar b₀ ∈ IntermediateField.adjoin F_L (j '' (⊤ : Set E)) := fun b₀ ↦ by
      obtain ⟨n, l, e, hsum⟩ := hgen_B b₀
      rw [hsum]
      refine sum_mem fun i _ ↦ mul_mem ?_
        (IntermediateField.subset_adjoin F_L _ ⟨e i, Set.mem_univ _, rfl⟩)
      rw [← h_tower_L (l i)]
      exact IntermediateField.algebraMap_mem _ (algebraMap L F_L (l i))
    exact div_mem (hB_mem b₁) (hB_mem (b₂ : B))
  obtain ⟨_, m, K, hK, hK0, hKm, hstep⟩ := hext
  have hext_bar : IsElementaryExtension D_FL D_Ebar :=
    isElementaryExtension_baseChange D_F D_E hK hK0 hKm hstep D_FL D_Ebar h_ext_bar j hj_deriv
      (fun x ↦ ⟨toFL x, (hj_F x).symm⟩) hgen_Ebar
  have hDg_bar : D_Ebar (j g) = algebraMap F_L E_bar (toFL f) := by
    rw [hj_deriv, hg, hj_F]
    rfl
  exact liouville_elementary_integration_of_hasNoNewConstants hext_bar h_nnc_bar hDg_bar

private lemma liouville_of_frac_tensor {k F E L : Type*} [CommRing k] [Field F]
    [Field E] [Field L] [CharZero L] [IsAlgClosed L] [Algebra k F] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] (D_F : Derivation k F F) (D_E : Derivation k E E)
    [IsAlgClosed D_F.constantSubfield] [Algebra D_F.constantSubfield L]
    [Algebra D_E.constantSubfield L] [IsDomain (L ⊗[D_F.constantSubfield] F)]
    [IsDomain (L ⊗[D_E.constantSubfield] E)]
    (ι : FractionRing (L ⊗[D_F.constantSubfield] F) →+*
      FractionRing (L ⊗[D_E.constantSubfield] E))
    (h_tower_L : ∀ l : L,
      ι (algebraMap L (FractionRing (L ⊗[D_F.constantSubfield] F)) l) =
      algebraMap L (FractionRing (L ⊗[D_E.constantSubfield] E)) l)
    (h_ext_bar : ∀ x : FractionRing (L ⊗[D_F.constantSubfield] F),
      ((tensorLeftDeriv (L := L) D_E).localization
        (nonZeroDivisors (L ⊗[D_E.constantSubfield] E))
        (FractionRing (L ⊗[D_E.constantSubfield] E))) (ι x) =
      ι (((tensorLeftDeriv (L := L) D_F).localization
        (nonZeroDivisors (L ⊗[D_F.constantSubfield] F))
        (FractionRing (L ⊗[D_F.constantSubfield] F))) x))
    (hι_tmul : ∀ x : F,
      algebraMap (L ⊗[D_E.constantSubfield] E)
        (FractionRing (L ⊗[D_E.constantSubfield] E))
        ((1 : L) ⊗ₜ[D_E.constantSubfield] algebraMap F E x) =
      ι (algebraMap (L ⊗[D_F.constantSubfield] F)
        (FractionRing (L ⊗[D_F.constantSubfield] F))
        ((1 : L) ⊗ₜ[D_F.constantSubfield] x)))
    (hext : D_F.IsElementaryExtension D_E) {f : F} {g : E} (hg : D_E g = algebraMap F E f) :
    ∃ (v : F) (n : ℕ) (c : Fin n → D_F.constantSubfield) (u : Fin n → F),
      (∀ i, u i ≠ 0) ∧ f = D_F v + ∑ i : Fin n, (c i : F) * (D_F (u i) / u i) := by
  let C := D_F.constantSubfield
  let M := D_E.constantSubfield
  let A := L ⊗[C] F
  let B := L ⊗[M] E
  let F_L := FractionRing A
  let E_bar := FractionRing B
  let D_A := tensorLeftDeriv D_F (L := L)
  let D_B := tensorLeftDeriv D_E (L := L)
  let D_FL : Derivation L F_L F_L := D_A.localization (nonZeroDivisors A) F_L
  let D_Ebar : Derivation L E_bar E_bar := D_B.localization (nonZeroDivisors B) E_bar
  let j : E →+* E_bar :=
    { toFun := fun e ↦ algebraMap B E_bar ((1 : L) ⊗ₜ[M] e)
      map_one' := by change algebraMap B E_bar 1 = 1; rw [map_one]
      map_mul' := fun e₁ e₂ ↦ by
        change algebraMap B E_bar ((1 : L) ⊗ₜ[M] (e₁ * e₂)) =
          algebraMap B E_bar ((1 : L) ⊗ₜ[M] e₁) * algebraMap B E_bar ((1 : L) ⊗ₜ[M] e₂)
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      map_zero' := by simp only [TensorProduct.tmul_zero, map_zero]
      map_add' := fun e₁ e₂ ↦ by simp only [TensorProduct.tmul_add, map_add] }
  have hj_deriv : ∀ e : E, D_Ebar (j e) = j (D_E e) := fun e ↦ by
    change D_B.localization (nonZeroDivisors B) E_bar (algebraMap B E_bar ((1 : L) ⊗ₜ[M] e)) = _
    rw [D_B.localization_algebraMap (nonZeroDivisors B) E_bar, tensorLeftDeriv_tmul]
    rfl
  have hgen_B : ∀ b : B, ∃ (n : ℕ) (l : Fin n → L) (e : Fin n → E),
      algebraMap B E_bar b = ∑ i : Fin n, algebraMap L E_bar (l i) * j (e i) := fun b ↦ by
    induction b using TensorProduct.inductionOn with
    | tmul l₀ e₀ =>
      refine ⟨1, fun _ ↦ l₀, fun _ ↦ e₀, ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [IsScalarTower.algebraMap_apply L B E_bar]
      change algebraMap B E_bar (l₀ ⊗ₜ[M] e₀) =
        algebraMap B E_bar (l₀ ⊗ₜ[M] (1 : E)) * algebraMap B E_bar ((1 : L) ⊗ₜ[M] e₀)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy =>
      obtain ⟨n₁, l₁, e₁, hx_eq⟩ := hx
      obtain ⟨n₂, l₂, e₂, hy_eq⟩ := hy
      refine ⟨n₁ + n₂, Fin.append l₁ l₂, Fin.append e₁ e₂, ?_⟩
      rw [map_add, hx_eq, hy_eq, Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp
  obtain ⟨v, n, c', u', hu', hFL_eq⟩ :=
    liouville_descend_to_baseChange D_F D_E D_FL D_Ebar ι h_tower_L h_ext_bar
      (fun _ hz ↦ constantSubfield_tensorLeftDeriv_frac D_F hz)
      (fun _ hz ↦ constantSubfield_tensorLeftDeriv_frac D_E hz)
      j hj_deriv (fun x ↦ algebraMap A F_L ((1 : L) ⊗ₜ[C] x)) hι_tmul hgen_B hext hg
  exact exists_logDeriv_of_frac_tensor D_F hu' hFL_eq

private lemma liouville_of_algClosed_constants {k F E L : Type*} [CommRing k] [Field F]
    [Field E] [Field L] [CharZero L] [IsAlgClosed L] [Algebra k F] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] (D_F : Derivation k F F) (D_E : Derivation k E E)
    [IsAlgClosed D_F.constantSubfield] [Algebra D_F.constantSubfield D_E.constantSubfield]
    [Algebra D_F.constantSubfield L] [Algebra D_E.constantSubfield L]
    [IsScalarTower D_F.constantSubfield D_E.constantSubfield L]
    (h_cM : ∀ c : D_F.constantSubfield,
      ((algebraMap D_F.constantSubfield D_E.constantSubfield c : D_E.constantSubfield) : E) =
        algebraMap F E (c : F))
    [IsDomain (L ⊗[D_E.constantSubfield] E)]
    (hext : D_F.IsElementaryExtension D_E) {f : F} {g : E} (hg : D_E g = algebraMap F E f) :
    ∃ (v : F) (n : ℕ) (c : Fin n → D_F.constantSubfield) (u : Fin n → F),
      (∀ i, u i ≠ 0) ∧ f = D_F v + ∑ i : Fin n, (c i : F) * (D_F (u i) / u i) := by
  -- Step 1: Build the canonical injective `L`-algebra map `φ₀ : L ⊗[C] F → L ⊗[M] E`.
  let C := D_F.constantSubfield
  let M := D_E.constantSubfield
  let A := L ⊗[C] F
  let B := L ⊗[M] E
  let φ_right : F →ₐ[C] B :=
    { toFun := fun x ↦ (1 : L) ⊗ₜ[M] algebraMap F E x
      map_one' := by rw [map_one]; rfl
      map_mul' := fun x y ↦ by rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
      map_add' := fun x y ↦ by rw [map_add, TensorProduct.tmul_add]
      commutes' := fun c ↦ by
        have hcm : algebraMap F E (algebraMap C F c) = algebraMap M E (algebraMap C M c) :=
          (h_cM c).symm
        calc (1 : L) ⊗ₜ[M] algebraMap F E (algebraMap C F c)
            = (1 : L) ⊗ₜ[M] algebraMap M E (algebraMap C M c) := by rw [hcm]
          _ = (1 : L) ⊗ₜ[M] (algebraMap C M c • (1 : E)) := by
              rw [Algebra.algebraMap_eq_smul_one]
          _ = (algebraMap C M c • (1 : L)) ⊗ₜ[M] (1 : E) :=
              (TensorProduct.smul_tmul (algebraMap C M c) (1 : L) (1 : E)).symm
          _ = (algebraMap M L (algebraMap C M c)) ⊗ₜ[M] (1 : E) := by
              rw [← Algebra.algebraMap_eq_smul_one]
          _ = (algebraMap C L c) ⊗ₜ[M] (1 : E) := by
              rw [← IsScalarTower.algebraMap_apply C M L]
          _ = (c • (1 : L)) ⊗ₜ[M] (1 : E) := by rw [Algebra.algebraMap_eq_smul_one]
          _ = c • ((1 : L) ⊗ₜ[M] (1 : E)) := (TensorProduct.smul_tmul' c (1 : L) (1 : E)).symm
          _ = c • (1 : B) := rfl
          _ = algebraMap C B c := (Algebra.algebraMap_eq_smul_one c).symm }
  let φ₀ : A →ₐ[L] B := Algebra.TensorProduct.lift (Algebra.ofId L B) φ_right fun l x ↦ by
    dsimp only [Algebra.ofId_apply, φ_right]
    change ((l : L) ⊗ₜ[M] (1 : E)) * ((1 : L) ⊗ₜ[M] algebraMap F E x) =
      ((1 : L) ⊗ₜ[M] algebraMap F E x) * ((l : L) ⊗ₜ[M] (1 : E))
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, mul_one, one_mul]
  have hφ₀_tmul : ∀ (l : L) (x : F), φ₀ (l ⊗ₜ[C] x) = l ⊗ₜ[M] algebraMap F E x := fun l x ↦ by
    dsimp only [φ₀, φ_right]
    rw [Algebra.TensorProduct.lift_tmul]
    change (l ⊗ₜ[M] (1 : E)) * ((1 : L) ⊗ₜ[M] algebraMap F E x) = l ⊗ₜ[M] algebraMap F E x
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hφ₀_inj : Function.Injective φ₀ :=
    tensor_left_algHom_injective D_F D_E hext.1 φ₀ hφ₀_tmul
  have hdomA : IsDomain A := hφ₀_inj.isDomain φ₀.toRingHom
  -- Step 2: Lift `φ₀` to fraction fields, match the localized derivations, and specialize back.
  let F_L := FractionRing A
  let E_bar := FractionRing B
  let ι : F_L →+* E_bar :=
    IsFractionRing.lift (g := (algebraMap B E_bar).comp φ₀.toRingHom)
      ((IsFractionRing.injective B E_bar).comp hφ₀_inj)
  have h_tower_L : ∀ l : L, ι (algebraMap L F_L l) = algebraMap L E_bar l := fun l ↦ by
    rw [IsScalarTower.algebraMap_apply L A F_L, IsFractionRing.lift_algebraMap,
      RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      IsScalarTower.algebraMap_apply L B E_bar]
    change algebraMap B E_bar (φ₀ (l ⊗ₜ[C] (1 : F))) = algebraMap B E_bar (l ⊗ₜ[M] (1 : E))
    rw [hφ₀_tmul, map_one]
  let D_A := tensorLeftDeriv D_F (L := L)
  let D_B := tensorLeftDeriv D_E (L := L)
  have hDB_φ₀ : ∀ a : A, D_B (φ₀ a) = φ₀ (D_A a) := fun a ↦ by
    induction a using TensorProduct.inductionOn with
    | tmul l x =>
      rw [hφ₀_tmul, tensorLeftDeriv_tmul, tensorLeftDeriv_tmul, hφ₀_tmul, hext.1]
    | add a₁ a₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  have hι_A : ∀ a' : A, ι (algebraMap A F_L a') = algebraMap B E_bar (φ₀ a') := fun a' ↦
    IsFractionRing.lift_algebraMap _ a'
  have h_ext_bar : ∀ x : F_L,
      (D_B.localization (nonZeroDivisors B) E_bar) (ι x) =
        ι ((D_A.localization (nonZeroDivisors A) F_L) x) :=
    localization_extends_of_hom φ₀ ι hι_A D_A D_B hDB_φ₀
  have hι_tmul : ∀ x : F,
      algebraMap B E_bar ((1 : L) ⊗ₜ[M] algebraMap F E x) =
      ι (algebraMap A F_L ((1 : L) ⊗ₜ[C] x)) := fun x ↦ by
    rw [hι_A, hφ₀_tmul]
  exact liouville_of_frac_tensor D_F D_E ι h_tower_L h_ext_bar hι_tmul hext hg

/-- Rosenlicht--Liouville theorem on integration in finite terms: over a characteristic-zero
differential field `(F, D_F)` with `[IsAlgClosed D_F.constantSubfield]`, every `f : F` admitting
an elementary integral satisfies `f = D_F v + ∑ i, c_i * (D_F u_i / u_i)` for some `v ∈ F`,
`c_i ∈ D_F.constantSubfield`, and `u_i ∈ Fˣ`. -/
theorem liouville_elementary_integration {k : Type*} {F : Type*} [CommRing k] [Field F]
    [CharZero F] [Algebra k F] (D_F : Derivation k F F)
    [IsAlgClosed D_F.constantSubfield] {f : F} (hf : HasElementaryIntegral D_F f) :
    ∃ (v : F) (n : ℕ) (c : Fin n → D_F.constantSubfield) (u : Fin n → F),
      (∀ i, u i ≠ 0) ∧ f = D_F v + ∑ i : Fin n, (c i : F) * (D_F (u i) / u i) := by
  classical
  obtain ⟨E, _, _, _, _, D_E, hext, g, hg⟩ := hf
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let C := D_F.constantSubfield
  let M := D_E.constantSubfield
  let L := AlgebraicClosure M
  have : CharZero M :=
    ⟨fun a b h ↦ Nat.cast_injective (show (a : E) = (b : E) from congrArg Subtype.val h)⟩
  let cToM : C →+* M :=
    ((algebraMap F E).comp C.subtype).codRestrict M fun c ↦ by
      rw [mem_constantSubfield_iff, RingHom.comp_apply, Subfield.coe_subtype, hext.1,
        mem_constantSubfield_iff.mp c.2, map_zero]
  let algCM : Algebra C M := cToM.toAlgebra
  let _ := algCM
  have hdomEL : IsDomain (E ⊗[M] L) :=
    TauCeti.isDomain_tensorProduct_of_isIntegrallyClosedIn
      (isIntegrallyClosedIn_constantSubfield D_E) L
  have hdomB : IsDomain (L ⊗[M] E) :=
    (Algebra.TensorProduct.comm M E L).symm.toMulEquiv.isDomain
  exact liouville_of_algClosed_constants (L := L) D_F D_E (fun _ ↦ rfl) hext hg

/-- Full characterization of elementary integrability: in characteristic zero with
`[IsAlgClosed D_F.constantSubfield]`, `f : F` has an elementary integral if and only if
`f = D_F v + ∑ i, c_i * (D_F u_i / u_i)` for some `v ∈ F`, `c_i ∈ D_F.constantSubfield`, and
`u_i ∈ Fˣ`. -/
theorem hasElementaryIntegral_iff {k : Type*} {F : Type*} [CommRing k] [Field F] [CharZero F]
    [Algebra k F] (D_F : Derivation k F F) [IsAlgClosed D_F.constantSubfield] (f : F) :
    HasElementaryIntegral D_F f ↔
      ∃ (v : F) (n : ℕ) (c : Fin n → D_F.constantSubfield) (u : Fin n → F),
        (∀ i, u i ≠ 0) ∧ f = D_F v + ∑ i : Fin n, (c i : F) * (D_F (u i) / u i) := by
  refine ⟨fun hf ↦ liouville_elementary_integration D_F hf, ?_⟩
  rintro ⟨v, n, c, u, hu, rfl⟩
  refine (HasElementaryIntegral.of_mem_range ⟨v, rfl⟩).add ?_
  clear v
  induction n with
  | zero => simpa using HasElementaryIntegral.zero D_F
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    refine HasElementaryIntegral.add ?_ (ih (fun i ↦ c i.succ) (fun i ↦ u i.succ) fun i ↦ hu i.succ)
    have hlog : HasElementaryIntegral D_F (D_F (u 0) / u 0) := by
      let a₀ : F := (u 0)⁻¹ * D_F (u 0)
      let D_rat : Derivation k (RatFunc F) (RatFunc F) := primRatFuncDerivation D_F a₀
      have hext : IsElementaryExtension D_F D_rat :=
        IsElementaryExtension.of_single_step (primRatFuncDerivation_extends D_F a₀)
          (RatFunc.adjoin_X (K := F)) (Or.inr (Or.inl ⟨u 0, hu 0, by
            dsimp only [D_rat]; rw [primRatFuncDerivation_X]⟩))
      refine HasElementaryIntegral.of_isElementaryExtension hext (g := RatFunc.X) ?_
      dsimp only [D_rat]
      rw [primRatFuncDerivation_X, div_eq_inv_mul]
    exact hlog.const_smul (c 0)

end MainTheorem

end Derivation
