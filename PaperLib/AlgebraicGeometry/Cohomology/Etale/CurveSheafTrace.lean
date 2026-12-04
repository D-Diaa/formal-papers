/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.BlasiusRogawskiEichlerShimura.FrobeniusSatakeRamanujan
public import PaperLib.AlgebraicGeometry.EtaleCohomology.SmoothPurityPair
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.MomentZeta

/-!
# Curve Local-System Cohomology, Coinvariants, and Trace Formulas

Following P. Deligne (*Cohomologie étale*, SGA 4½, LNM 569, Springer, 1977, *Rapport sur la
formule des traces* §3, *Fonctions $L$ modulo $\ell^n$ et modulo $p$*) and P. Deligne (*La
conjecture de Weil. I*, *Publ. Math. IHÉS* 43 (1974), 273–307, §§1.5, 3, 5–6), formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Mixed-characteristic good-reduction comparison (`ClosurePlace`), coinvariants `E_G(-1)`,
   symplectic tensor powers `E^{⊗ 2k}` with scalar `Frob_q` action `q^{kw+1}`, and excision
   `H⁰_c = 0` with the Galois-equivariant surjection `H¹_c(U, F) ↠ H¹(ℙ¹, j_* F)`.
2. Reversed characteristic polynomials, truncated exponential-trace identity matching
   `Dwork.expSeriesCoeff`, Grothendieck–Lefschetz curve trace formula and rational `L(U, F, t)`,
   and rationality of Lefschetz-pencil reduced middle-degree fiber traces.

Deligne's crude bound, self-power amplification, exact Weil purity, and concrete realizations
(`ℙ¹ \ {0, ∞}`, `Y^{2k}`) reside in the companion module `SheafRankAmplify`.
-/

public section
noncomputable section

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

open CategoryTheory Polynomial TensorProduct
open _root_.AlgebraicGeometry.EtaleCohomology
open scoped BigOperators TensorProduct

/-! ### Section 1: Good Reduction, Coinvariants, Symplectic Tensor Powers, and Excision -/


section CoinvariantsAndTateTwist

variable (K G : Type*) [Field K] [Group G]
  {E : Type*} [AddCommGroup E] [Module K E] (ρ : Representation K G E)

/-- The `G`-invariant subspace `E^G := {v ∈ E | ∀ g : G, ρ g v = v}`. -/
@[expose] def invariantsSubmodule : Submodule K E where
  carrier := {v : E | ∀ g : G, ρ g v = v}
  zero_mem' g := map_zero (ρ g)
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  smul_mem' _ _ ha g := by rw [map_smul, ha g]

/-- The coinvariant relation submodule `span_K {ρ g v - v | g ∈ G, v ∈ E}` and quotient `E_G`. -/
@[expose] def coinvariantSubmodule : Submodule K E :=
  Submodule.span K {x : E | ∃ (g : G) (v : E), ρ g v - v = x}

/-- The coinvariant quotient `E_G := E ⧸ span_K {ρ g v - v | g ∈ G, v ∈ E}`. -/
abbrev Coinvariants := E ⧸ coinvariantSubmodule K G ρ

/-- Quotient projection `E →ₗ[K] Coinvariants K G ρ`. -/
@[expose] def coinvariantsMk : E →ₗ[K] Coinvariants K G ρ := (coinvariantSubmodule K G ρ).mkQ

@[simp] theorem coinvariantsMk_rho (g : G) (v : E) :
    coinvariantsMk K G ρ (ρ g v) = coinvariantsMk K G ρ v := by
  rw [← sub_eq_zero]; change (coinvariantSubmodule K G ρ).mkQ (ρ g v - v) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact Submodule.subset_span ⟨g, v, rfl⟩

/-- **Coinvariant–Invariant Duality**: `(E_G)^* ≃ₗ[K] (E^*)^G`. -/
@[expose] def coinvariantsDualEquivInvariants :
    Module.Dual K (Coinvariants K G ρ) ≃ₗ[K] invariantsSubmodule K G ρ.dual where
  toFun φ := ⟨φ.comp (coinvariantsMk K G ρ), fun g ↦ LinearMap.ext fun v ↦ by
    change φ (coinvariantsMk K G ρ (ρ g⁻¹ v)) = φ (coinvariantsMk K G ρ v); rw [coinvariantsMk_rho]⟩
  invFun ψ := Submodule.liftQ (coinvariantSubmodule K G ρ) ψ.1 <| Submodule.span_le.mpr <| by
    rintro _ ⟨g, v, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    have hv := LinearMap.congr_fun (ψ.2 g) (ρ g v)
    simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
      Representation.inv_self_apply] at hv; exact sub_eq_zero.mpr hv.symm
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  left_inv φ := LinearMap.ext fun q ↦ by
    obtain ⟨v, rfl⟩ := (coinvariantSubmodule K G ρ).mkQ_surjective q; rfl
  right_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)

end CoinvariantsAndTateTwist

section CoinvariantEndAndTateTwist

/-- An endomorphism `F` normalizing `G` descends to `Coinvariants K G ρ`. -/
@[expose] def coinvariantEnd {K G E : Type*} [Field K] [Group G] [AddCommGroup E] [Module K E]
    {ρ : Representation K G E} (F : E →ₗ[K] E)
    (hnorm : ∀ g : G, ∃ g' : G, ∀ v : E, F (ρ g v) = ρ g' (F v)) :
    Coinvariants K G ρ →ₗ[K] Coinvariants K G ρ :=
  (coinvariantSubmodule K G ρ).mapQ (coinvariantSubmodule K G ρ) F <| Submodule.span_le.mpr <| by
    rintro _ ⟨g, v, rfl⟩; obtain ⟨g', hg'⟩ := hnorm g
    change F (ρ g v - v) ∈ coinvariantSubmodule K G ρ
    rw [map_sub, hg' v]; exact Submodule.subset_span ⟨g', F v, rfl⟩

@[simp] theorem coinvariantEnd_mk {K G E : Type*} [Field K] [Group G] [AddCommGroup E]
    [Module K E] {ρ : Representation K G E} (F : E →ₗ[K] E)
    (hnorm : ∀ g : G, ∃ g' : G, ∀ v : E, F (ρ g v) = ρ g' (F v)) (v : E) :
    coinvariantEnd F hnorm (coinvariantsMk K G ρ v) = coinvariantsMk K G ρ (F v) := rfl

/-- Geometric Frobenius action on the Tate twist `V(-1)` over `F_q`: multiplication by `q`. -/
@[expose] def tateTwistNegOne (K : Type*) [CommRing K] {V : Type*} [AddCommGroup V] [Module K V]
    (q : ℕ) (F : V →ₗ[K] V) : V →ₗ[K] V := (q : K) • F

@[simp] theorem tateTwistNegOne_apply (K : Type*) [CommRing K] {V : Type*} [AddCommGroup V]
    [Module K V] (q : ℕ) (F : V →ₗ[K] V) (v : V) : tateTwistNegOne K q F v = (q : K) • F v := rfl

end CoinvariantEndAndTateTwist

section SymplecticTensorPowers

private def linearEquivToEndUnit {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (F : E ≃ₗ[K] E) : (Module.End K E)ˣ :=
  ⟨F.toLinearMap, F.symm.toLinearMap, F.comp_symm, F.symm_comp⟩


/-- **Darboux Symplectic Basis Theorem**: any finite-dimensional space with a nondegenerate
alternating bilinear form `ω` admits a symplectic basis `(e, f) : Fin g → E`. -/
theorem exists_symplecticBasis_of_isAlt_nondegenerate {K E : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (ω : E →ₗ[K] E →ₗ[K] K) (halt : LinearMap.IsAlt ω) (hnd : LinearMap.Nondegenerate ω) :
    ∃ (g : ℕ) (e f : Fin g → E),
      (∀ i j, ω (e i) (f j) = if i = j then 1 else 0) ∧
      (∀ i j, ω (e i) (e j) = 0) ∧ (∀ i j, ω (f i) (f j) = 0) ∧
      Submodule.span K (Set.range e ∪ Set.range f) = ⊤ := by
  induction hd : Module.finrank K E using Nat.strong_induction_on generalizing E with
  | ind d ih =>
    by_cases h0 : Subsingleton E
    · exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        Submodule.eq_top_iff'.mpr fun v ↦ (Subsingleton.elim v 0).symm ▸ Submodule.zero_mem _⟩
    · rw [not_subsingleton_iff_nontrivial] at h0; obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
      obtain ⟨y, hy⟩ : ∃ y : E, ω e₀ y ≠ 0 := by
        by_contra! hall; exact he₀ (hnd.1 e₀ fun y ↦ by simpa using hall y)
      let f₀ : E := (ω e₀ y)⁻¹ • y
      have hef : ω e₀ f₀ = 1 := by simp [f₀, inv_mul_cancel₀ hy]
      have hfe : ω f₀ e₀ = -1 := by rw [← halt.neg e₀ f₀, hef]
      let H := Submodule.span K {e₀, f₀}; let W := LinearMap.BilinForm.orthogonal ω H
      have hW_mem : ∀ {w : E}, w ∈ W → ω e₀ w = 0 ∧ ω f₀ w = 0 := fun hw ↦
        ⟨hw e₀ (Submodule.subset_span (Set.mem_insert _ _)),
         hw f₀ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))⟩
      have h_bot : H ⊓ W = ⊥ := eq_bot_iff.mpr fun _ ⟨hxH, hxW⟩ ↦ by
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hxH; obtain ⟨hw1, hw2⟩ := hW_mem hxW
        simp only [map_add, map_smul, hef, hfe, halt.self_eq_zero, smul_eq_mul, mul_one,
          mul_neg_one, mul_zero, add_zero, zero_add, neg_eq_zero] at hw1 hw2; simp [hw1, hw2]
      have hR : (ω : LinearMap.BilinForm K E).IsRefl :=
        fun x y h ↦ by rw [← halt.neg x y, h, neg_zero]
      have hH_pos : 0 < Module.finrank K H := Module.finrank_pos_iff.mpr ⟨⟨⟨e₀,
        Submodule.subset_span (Set.mem_insert _ _)⟩, 0, fun h ↦ he₀ (congrArg Subtype.val h)⟩⟩
      have hH_le := Submodule.finrank_le H
      have hW_dim := LinearMap.BilinForm.finrank_orthogonal hnd H
      obtain ⟨g', e', f', hef', hee', hff', hspan'⟩ := ih _ (by
          change Module.finrank K W = _ at hW_dim; omega : Module.finrank K W < d)
        (LinearMap.BilinForm.restrict ω W) (fun ⟨x, _⟩ ↦ halt x)
        (LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal ω hR (by
          rw [LinearMap.BilinForm.orthogonal_orthogonal hnd hR H, disjoint_iff, inf_comm]
          exact h_bot)) rfl
      refine ⟨g' + 1, Fin.cons e₀ (fun i ↦ (e' i : E)), Fin.cons f₀ (fun i ↦ (f' i : E)),
        Fin.cases (Fin.cases (by simp [hef]) fun j ↦ by
            simp [(hW_mem (f' j).2).1, (Fin.succ_ne_zero j).symm]) fun i ↦ Fin.cases (by
            rw [Fin.cons_succ, Fin.cons_zero, ← halt.neg f₀ _, (hW_mem (e' i).2).2, neg_zero]
            simp)
          fun j ↦ by simpa [LinearMap.BilinForm.restrict_apply, Fin.succ_inj] using hef' i j,
        Fin.cases (Fin.cases (halt.self_eq_zero e₀) fun j ↦ by simp [(hW_mem (e' j).2).1]) fun i ↦
          Fin.cases (by rw [Fin.cons_succ, Fin.cons_zero, ← halt.neg e₀ _,
            (hW_mem (e' i).2).1, neg_zero]) fun j ↦ hee' i j,
        Fin.cases (Fin.cases (halt.self_eq_zero f₀) fun j ↦ by simp [(hW_mem (f' j).2).2]) fun i ↦
          Fin.cases (by rw [Fin.cons_succ, Fin.cons_zero, ← halt.neg f₀ _,
            (hW_mem (f' i).2).2, neg_zero]) fun j ↦ hff' i j,
        eq_top_iff.mpr fun v _ ↦ by
          obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.mp
            (((LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hR).mpr
              (disjoint_iff.mpr h_bot)).sup_eq_top ▸ Submodule.mem_top : v ∈ H ⊔ W)
          obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
          refine Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ a (Submodule.subset_span (Or.inl ⟨0, rfl⟩)))
            (Submodule.smul_mem _ b (Submodule.subset_span (Or.inr ⟨0, rfl⟩))))
            (Submodule.span_mono (fun _ ↦ ?_) (Submodule.apply_mem_span_image_of_mem_span W.subtype
              (hspan' ▸ Submodule.mem_top : ⟨w, hw⟩ ∈ _)))
          rintro ⟨_, (⟨i, rfl⟩ | ⟨i, rfl⟩), rfl⟩ <;>
            [exact Or.inl ⟨i.succ, rfl⟩; exact Or.inr ⟨i.succ, rfl⟩]⟩

/-- The symplectic group `Sp(E, ω)` of invertible linear automorphisms preserving `ω`. -/
@[expose] def symplecticSubgroup (K E : Type*) [Field K] [AddCommGroup E] [Module K E]
    (ω : E →ₗ[K] E →ₗ[K] K) : Subgroup (Module.End K E)ˣ where
  carrier := {g | ∀ u v : E, ω (g.1 u) (g.1 v) = ω u v}
  mul_mem' {a b} h₁ h₂ u v := by change ω (a.1 (b.1 u)) (a.1 (b.1 v)) = ω u v; rw [h₁, h₂]
  one_mem' _ _ := rfl
  inv_mem' {g} hg u v := by
    have hi : ∀ x : E, g.1 ((g⁻¹).1 x) = x := fun x ↦ by
      change (g.1 * (g⁻¹).1) x = x; rw [← Units.val_mul, mul_inv_cancel]; rfl
    simpa only [hi u, hi v] using (hg ((g⁻¹).1 u) ((g⁻¹).1 v)).symm

/-- Defining representation of `symplecticSubgroup K E ω` on `E`. -/
@[expose] def symplecticRep (K E : Type*) [Field K] [AddCommGroup E] [Module K E]
    (ω : E →ₗ[K] E →ₗ[K] K) : Representation K (symplecticSubgroup K E ω) E where
  toFun g := g.1.1; map_one' := rfl; map_mul' _ _ := rfl


private def sympBasisEquiv {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]
    (B : Module.Basis (Bool × ι) K E) (c₁ c₂ : K) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) : E ≃ₗ[K] E :=
  LinearEquiv.ofLinearMap (B.constr K fun p ↦ (if p.1 then c₁ else c₂) • B p)
    (B.constr K fun p ↦ (if p.1 then c₁⁻¹ else c₂⁻¹) • B p)
    (B.ext fun p ↦ by rcases p with ⟨_ | _, _⟩ <;> simp [B.constr_basis, smul_smul, hc₁, hc₂])
    (B.ext fun p ↦ by rcases p with ⟨_ | _, _⟩ <;> simp [B.constr_basis, smul_smul, hc₁, hc₂])

private lemma sympBasisEquiv_sim {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (ω : E →ₗ[K] E →ₗ[K] K) {g : ℕ} {bE bF : Fin g → E}
    (hEE : ∀ i j, ω (bE i) (bE j) = 0) (hFF : ∀ i j, ω (bF i) (bF j) = 0)
    (B : Module.Basis (Bool × Fin g) K E) (hBb : ∀ p, B p = if p.1 then bE p.2 else bF p.2)
    (c₁ c₂ : K) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (u v : E) :
    ω (sympBasisEquiv B c₁ c₂ hc₁ hc₂ u) (sympBasisEquiv B c₁ c₂ hc₁ hc₂ v) =
      (c₁ * c₂) * ω u v :=
  LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.BilinForm.ext_basis B
    (B := ω.compl₁₂ (sympBasisEquiv B c₁ c₂ hc₁ hc₂).toLinearMap
      (sympBasisEquiv B c₁ c₂ hc₁ hc₂).toLinearMap) (F₂ := (c₁ * c₂) • ω) fun p q' ↦ by
      change ω ((B.constr K fun r ↦ (if r.1 then c₁ else c₂) • B r) (B p))
        ((B.constr K fun r ↦ (if r.1 then c₁ else c₂) • B r) (B q')) = (c₁ * c₂) * ω (B p) (B q')
      rw [B.constr_basis, B.constr_basis]
      rcases p with ⟨_ | _, i⟩ <;> rcases q' with ⟨_ | _, j⟩ <;> simp [hBb, hEE, hFF] <;> ring) u) v


end SymplecticTensorPowers

section CurveExcision

universe v_loc

/-- Diagonal evaluation `E^G → ⨁_{s ∈ S} E^{I s}` is injective whenever `S` is nonempty. -/
theorem puncture_evaluation_injective_of_invariants {K G ι : Type*} [Field K] [Group G]
    {E : Type*} [AddCommGroup E] [Module K E] (ρ : Representation K G E)
    (I : ι → Subgroup G) (S : Finset ι) (hS : S.Nonempty) :
    Function.Injective
      ({ toFun := fun (v : invariantsSubmodule K G ρ) (s : S) ↦
            ⟨v.1, fun g ↦ v.2 ((I s.1).subtype g)⟩
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } :
        invariantsSubmodule K G ρ →ₗ[K]
          ∀ s : S, invariantsSubmodule K (I s.1) (ρ.comp (I s.1).subtype)) :=
  fun _ _ huv ↦ let ⟨s₀, hs₀⟩ := hS; Subtype.ext (congrArg (fun f ↦ (f ⟨s₀, hs₀⟩).1) huv)

private lemma surjective_baseChange {K H₁ H₂ : Type*} [Field K] [AddCommGroup H₁] [Module K H₁]
    [AddCommGroup H₂] [Module K H₂] [Algebra K ℂ] {π : H₁ →ₗ[K] H₂}
    (hπ : Function.Surjective π) : Function.Surjective (π.baseChange ℂ) := fun y ↦ by
  induction y using TensorProduct.inductionOn with
  | tmul c w => obtain ⟨v, rfl⟩ := hπ w; exact ⟨c ⊗ₜ[K] v, rfl⟩
  | add x y hx hy => obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, map_add _ a b⟩

private lemma hasEigenvalue_of_surjective {K H₁ H₂ : Type*} [Field K]
    [AddCommGroup H₁] [Module K H₁] [FiniteDimensional K H₁]
    [AddCommGroup H₂] [Module K H₂] [FiniteDimensional K H₂]
    (π : H₁ →ₗ[K] H₂) (hπ : Function.Surjective π)
    {F₁ : H₁ →ₗ[K] H₁} {F₂ : H₂ →ₗ[K] H₂} (hinter : π.comp F₁ = F₂.comp π)
    (γ : K) (hγ : Module.End.HasEigenvalue F₂ γ) : Module.End.HasEigenvalue F₁ γ := by
  let kerπ := LinearMap.ker π
  have hstab : ∀ z ∈ kerπ, F₁ z ∈ kerπ := fun z hz ↦ by
    rw [LinearMap.mem_ker] at hz ⊢
    simpa only [LinearMap.comp_apply, hz, map_zero] using LinearMap.congr_fun hinter z
  exact (Module.End.hasEigenvalue_shortExact_iff kerπ.injective_subtype hπ
    (Submodule.range_subtype kerπ) (rfl : kerπ.subtype.comp (F₁.restrict hstab) = _)
    hinter γ).mpr (Or.inr hγ)

/-- **Curve Excision `H⁰_c = 0`, 4-Term Exact Sequence, and Quotient Eigenvalue Inheritance**:
In `H⁰_c →[f₀] H⁰(ℙ¹, j_* F) →[ι₀] B →[δ] H¹_c →[π₁] H¹(ℙ¹, j_* F) → 0` with `ι₀` injective,
`H⁰_c = 0`, and when `H⁰(ℙ¹, j_* E_red) ≃ₗ E_red^G = ⊥`, `H⁰(ℙ¹, j_* E_red) = 0`, `δ` is
injective, and `π₁` is a Frobenius-equivariant surjection giving eigenvalue inheritance. -/
theorem curve_excision_H0c_subsingleton_and_surjection
    {K G : Type*} [Field K] [Group G] {E H0c H0j B H1c H1j : Type*}
    [AddCommGroup E] [Module K E] (ρ : Representation K G E)
    [AddCommGroup H0c] [Module K H0c] [AddCommGroup H0j] [Module K H0j]
    [AddCommGroup B] [Module K B]
    [AddCommGroup H1c] [Module K H1c] [FiniteDimensional K H1c]
    [AddCommGroup H1j] [Module K H1j] [FiniteDimensional K H1j]
    (f₀ : H0c →ₗ[K] H0j) (ι₀ : H0j →ₗ[K] B) (δ : B →ₗ[K] H1c) (π₁ : H1c →ₗ[K] H1j)
    (hf₀_inj : Function.Injective f₀) (hex₁ : LinearMap.range f₀ = LinearMap.ker ι₀)
    (hex₂ : LinearMap.range ι₀ = LinearMap.ker δ) (hex₃ : LinearMap.range δ = LinearMap.ker π₁)
    (hπ₁_surj : Function.Surjective π₁) (hι₀_inj : Function.Injective ι₀) :
    Subsingleton H0c ∧
      (LinearMap.ker ι₀ = ⊥ ∧ LinearMap.range ι₀ = LinearMap.ker δ ∧
        LinearMap.range δ = LinearMap.ker π₁ ∧ Function.Surjective π₁) ∧
      ((H0j ≃ₗ[K] invariantsSubmodule K G ρ) → invariantsSubmodule K G ρ = ⊥ →
        Subsingleton H0j ∧ Function.Injective δ ∧
        ∀ (F1c : H1c →ₗ[K] H1c) (F1j : H1j →ₗ[K] H1j),
          π₁.comp F1c = F1j.comp π₁ → ∀ [Algebra K ℂ] (γ : ℂ),
          Module.End.HasEigenvalue (F1j.baseChange ℂ) γ →
            Module.End.HasEigenvalue (F1c.baseChange ℂ) γ) := by
  refine ⟨⟨fun x y ↦ hf₀_inj (hι₀_inj
    ((LinearMap.mem_ker.mp (hex₁ ▸ LinearMap.mem_range_self f₀ x)).trans
      (LinearMap.mem_ker.mp (hex₁ ▸ LinearMap.mem_range_self f₀ y)).symm))⟩,
    ⟨LinearMap.ker_eq_bot.mpr hι₀_inj, hex₂, hex₃, hπ₁_surj⟩, fun e0 hbot ↦ ?_⟩
  have hsubI := (Submodule.subsingleton_iff_eq_bot (M := E)).mpr hbot
  have hsubH0j : Subsingleton H0j :=
    ⟨fun x y ↦ e0.injective (Subtype.ext (congrArg Subtype.val (hsubI.elim (e0 x) (e0 y))))⟩
  refine ⟨hsubH0j, LinearMap.ker_eq_bot.mp (by
      rw [← hex₂, eq_bot_iff]; rintro _ ⟨x, rfl⟩; rw [hsubH0j.elim x 0, map_zero]; rfl),
    fun F1c F1j hinter instKℂ γ hγ ↦ hasEigenvalue_of_surjective (π₁.baseChange ℂ)
      (surjective_baseChange hπ₁_surj)
      (by rw [← LinearMap.baseChange_comp, hinter, LinearMap.baseChange_comp]) γ hγ⟩


end CurveExcision

/-! ### Section 2: Trace Formulas, Rational L-Functions, and Lefschetz-Pencil Rationality -/

section TraceFormulaAndRationality

private lemma comp_pow_eq {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] {f : U →ₗ[K] W} {A : U →ₗ[K] U} {B : W →ₗ[K] W}
    (h : f.comp A = B.comp f) (m : ℕ) : f.comp (A ^ m) = (B ^ m).comp f := by
  induction m with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, h, ← LinearMap.comp_assoc]

private lemma smul_end_pow {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (c : K) (f : V →ₗ[K] V) (m : ℕ) : (c • f) ^ m = c ^ m • f ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_smul]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_eq_comp, ih, LinearMap.smul_comp, LinearMap.comp_smul,
      smul_smul, ← pow_succ]
    conv_rhs => rw [pow_succ f k, Module.End.mul_eq_comp]

/-- Reverse characteristic polynomial `det(I - X * F) := F.charpoly.reverse`. -/
@[expose] def recipCharpoly {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (F : V →ₗ[K] V) : K[X] := Polynomial.reverse F.charpoly

@[simp] theorem revCharpoly_eval_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (F : V →ₗ[K] V) : (recipCharpoly F).eval 0 = 1 := by
  rw [recipCharpoly, ← LinearMap.charpoly_toMatrix F (Module.Free.chooseBasis K V),
    Matrix.reverse_charpoly, Matrix.eval_charpolyRev]

private lemma revCharpoly_constantCoeff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (F : V →ₗ[K] V) :
    PowerSeries.constantCoeff (recipCharpoly F : PowerSeries K) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    Polynomial.coeff_zero_eq_eval_zero, revCharpoly_eval_zero]

private lemma reverse_X_sub_C {L : Type*} [Field L] (α : L) :
    Polynomial.reverse (X - C α) = 1 - C α * X := by
  rw [sub_eq_add_neg, ← C_neg, Polynomial.reverse_add_C, Polynomial.natDegree_X, pow_one,
    ← one_mul (X : L[X]), Polynomial.reverse_mul_X, ← C_1, Polynomial.reverse_C, C_neg, C_1]; ring

/-- Roots of `recipCharpoly F` are precisely reciprocals `t ≠ 0` of eigenvalues `t⁻¹` of `F`. -/
theorem revCharpoly_isRoot_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (F : V →ₗ[K] V) (t : K) :
    (recipCharpoly F).IsRoot t ↔ t ≠ 0 ∧ Module.End.HasEigenvalue F t⁻¹ := by
  by_cases ht : t = 0
  · subst ht; simp [Polynomial.IsRoot]
  · have : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
    have hrev := Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id K) t⁻¹ F.charpoly
    simp only [Polynomial.eval₂_id, invOf_eq_inv, inv_inv] at hrev
    rw [recipCharpoly, Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      Polynomial.IsRoot.def, hrev]; exact (and_iff_right ht).symm

/-- **Trace and Characteristic-Polynomial Short-Exact Additivity / Multiplicativity**:
Across `0 → U →[i] W →[p] Q → 0`, `Tr(F_W) = Tr(F_U) + Tr(F_Q)`,
`charpoly F_W = charpoly F_U * charpoly F_Q`, and
`recipCharpoly F_W = recipCharpoly F_U * recipCharpoly F_Q`. -/
theorem trace_and_charpoly_shortExact {K U W Q : Type*} [Field K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    {i : U →ₗ[K] W} {p : W →ₗ[K] Q} (hi : Function.Injective i) (hp : Function.Surjective p)
    (hexact : LinearMap.range i = LinearMap.ker p)
    {F_U : U →ₗ[K] U} {F_W : W →ₗ[K] W} {F_Q : Q →ₗ[K] Q}
    (hiF : i.comp F_U = F_W.comp i) (hpF : p.comp F_W = F_Q.comp p) :
    LinearMap.trace K W F_W = LinearMap.trace K U F_U + LinearMap.trace K Q F_Q ∧
      F_W.charpoly = F_U.charpoly * F_Q.charpoly ∧
      recipCharpoly F_W = recipCharpoly F_U * recipCharpoly F_Q := by
  let bU := Module.Free.chooseBasis K U; let bQ := Module.Free.chooseBasis K Q
  let s : Q →ₗ[K] W := bQ.constr K fun b ↦ Classical.choose (hp (bQ b))
  have hs : ∀ q, p (s q) = q := LinearMap.congr_fun <| (bQ.ext fun b ↦ by
    change p ((bQ.constr K fun b' ↦ Classical.choose (hp (bQ b'))) (bQ b)) = bQ b
    rw [bQ.constr_basis]; exact Classical.choose_spec (hp (bQ b)) : p.comp s = LinearMap.id)
  let toLin : U × Q →ₗ[K] W := i.comp (LinearMap.fst K U Q) + s.comp (LinearMap.snd K U Q)
  have hpto : ∀ z : U × Q, p (toLin z) = z.2 := fun z ↦ by
    simp [toLin, hs, LinearMap.mem_ker.mp (hexact ▸ LinearMap.mem_range_self i z.1)]
  let he : (U × Q) ≃ₗ[K] W := LinearEquiv.ofBijective toLin ⟨fun x y hxy ↦ by
    have h2 : x.2 = y.2 := (hpto x).symm.trans (congrArg p hxy |>.trans (hpto y))
    exact Prod.ext (hi <| by simpa [toLin, h2] using hxy) h2, fun w ↦ by
    obtain ⟨u, hu⟩ : w - s (p w) ∈ LinearMap.range i := by
      rw [hexact, LinearMap.mem_ker, map_sub, hs, sub_self]
    exact ⟨(u, p w), by simp [toLin, hu]⟩⟩
  let F' : U × Q →ₗ[K] U × Q := he.symm.conj F_W
  have hFU' : ∀ u, F' (u, 0) = (F_U u, 0) := fun u ↦ he.injective <| by
    have h1 := LinearMap.congr_fun hiF u; simp only [LinearMap.comp_apply] at h1
    rw [show he (F' (u, 0)) = F_W (he (u, 0)) from he.apply_symm_apply _]
    change F_W (toLin (u, 0)) = toLin (F_U u, 0); simpa [toLin] using h1.symm
  have hFQ' : ∀ q, (F' (0, q)).2 = F_Q q := fun q ↦ by
    have h1 := LinearMap.congr_fun hpF (s q)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hs] at h1
    rw [← hpto (F' (0, q)), show toLin (F' (0, q)) = F_W (he (0, q)) from he.apply_symm_apply _]
    change p (F_W (toLin (0, q))) = F_Q q; simpa [toLin] using h1
  let bP := bU.prod bQ
  let M₁₂ : Matrix (Module.Free.ChooseBasisIndex K U) (Module.Free.ChooseBasisIndex K Q) K :=
    fun a b ↦ bU.repr (F' (0, bQ b)).1 a
  have hM : LinearMap.toMatrix bP bP F' =
      Matrix.fromBlocks (LinearMap.toMatrix bU bU F_U) M₁₂ 0 (LinearMap.toMatrix bQ bQ F_Q) := by
    ext x y; rw [LinearMap.toMatrix_apply, Module.Basis.prod_apply]
    rcases y with a' | b' <;> rcases x with a | b <;>
      first | rfl | simp [bP, hFU', hFQ', LinearMap.toMatrix_apply]
  have hcp : F_W.charpoly = F_U.charpoly * F_Q.charpoly := by
    rw [← he.symm.charpoly_conj F_W, ← LinearMap.charpoly_toMatrix F' bP,
      ← LinearMap.charpoly_toMatrix F_U bU, ← LinearMap.charpoly_toMatrix F_Q bQ,
      hM, Matrix.charpoly_fromBlocks_zero₂₁]
  refine ⟨?_, hcp, ?_⟩
  · rw [← LinearMap.trace_conj' F_W he.symm, LinearMap.trace_eq_matrix_trace K bP,
      LinearMap.trace_eq_matrix_trace K bU, LinearMap.trace_eq_matrix_trace K bQ, hM]
    simp [Matrix.trace, Fintype.sum_sum_type]
  · rw [recipCharpoly, recipCharpoly, recipCharpoly, hcp, Polynomial.reverse_mul_of_domain]

private lemma trace_shortExact_pow {K U W Q : Type*} [Field K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    {i : U →ₗ[K] W} {p : W →ₗ[K] Q} (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p) {FU : U →ₗ[K] U} {FW : W →ₗ[K] W} {FQ : Q →ₗ[K] Q}
    (hiF : i.comp FU = FW.comp i) (hpF : p.comp FW = FQ.comp p) (r : ℕ) :
    LinearMap.trace K W (FW ^ r) = LinearMap.trace K U (FU ^ r) + LinearMap.trace K Q (FQ ^ r) :=
  (trace_and_charpoly_shortExact hi hp hex (comp_pow_eq hiF r) (comp_pow_eq hpF r)).1

/-- Over an algebraically closed field `L`, `recipCharpoly F = ∏_{α ∈ roots} (1 - α X)` and
`Tr(F ^ m) = ∑_{α ∈ roots} α ^ m` for every `m : ℕ`. -/
theorem revCharpoly_eq_prod_and_trace_pow_eq_sum_roots {L W : Type*} [Field L] [IsAlgClosed L]
    [AddCommGroup W] [Module L W] [FiniteDimensional L W] (F : W →ₗ[L] W) :
    recipCharpoly F = (F.charpoly.roots.map fun α ↦ 1 - C α * X).prod ∧
      ∀ m : ℕ, LinearMap.trace L W (F ^ m) = (F.charpoly.roots.map (· ^ m)).sum := by
  induction hd : Module.finrank L W generalizing W with
  | zero =>
    have : Subsingleton W := Module.finrank_zero_iff.mp hd
    have hc : F.charpoly = 1 := by rw [Subsingleton.elim F 0, LinearMap.charpoly_zero, hd, pow_zero]
    have h1 : (1 : L[X]).reverse = 1 := by
      rw [← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1]
    exact ⟨by simp [recipCharpoly, hc, h1], fun m ↦ by
      rw [Subsingleton.elim (F ^ m) 0, map_zero, hc, Polynomial.roots_one]; simp⟩
  | succ n ih =>
    have : Nontrivial W := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank L W)
    obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue F
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hα
    obtain ⟨v, hv_eig, hv_ne⟩ := hα
    have hv_eq : F v = α • v := Module.End.mem_eigenspace_iff.mp hv_eig
    let L₁ : Submodule L W := Submodule.span L {v}; let Q := W ⧸ L₁
    have hstab : ∀ x ∈ L₁, F x ∈ L₁ := fun x hx ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hv_eq, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    let T_U : L₁ →ₗ[L] L₁ := α • LinearMap.id; let T_Q : Q →ₗ[L] Q := L₁.mapQ L₁ F hstab
    have hiT : L₁.subtype.comp T_U = F.comp L₁.subtype := LinearMap.ext fun ⟨x, hx⟩ ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change α • (c • v) = F (c • v); rw [map_smul, hv_eq, smul_comm]
    have hU_dim : Module.finrank L L₁ = 1 := finrank_span_singleton hv_ne
    have hTU_char : T_U.charpoly = X - C α := by
      let bU := Module.finBasisOfFinrankEq L L₁ hU_dim; rw [← LinearMap.charpoly_toMatrix T_U bU]
      have hmat : LinearMap.toMatrix bU bU T_U = Matrix.diagonal (fun _ : Fin 1 ↦ α) := by
        ext i j; fin_cases i; fin_cases j; simp [T_U, LinearMap.toMatrix_apply, bU.repr_self]
      rw [hmat, Matrix.charpoly_diagonal, Fin.prod_univ_one]
    have hqT : L₁.mkQ.comp F = T_Q.comp L₁.mkQ := rfl
    have hex_sub := (Submodule.range_subtype L₁).trans (Submodule.ker_mkQ L₁).symm
    have hex_base := trace_and_charpoly_shortExact L₁.injective_subtype L₁.mkQ_surjective
      hex_sub hiT hqT
    have hTQ := ih T_Q (by
      have hsum := L₁.finrank_quotient_add_finrank
      change Module.finrank L Q + Module.finrank L L₁ = Module.finrank L W at hsum; omega)
    have hroots : F.charpoly.roots = α ::ₘ T_Q.charpoly.roots := by
      rw [hex_base.2.1, hTU_char, Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero α) (LinearMap.charpoly_monic T_Q).ne_zero),
        Polynomial.roots_X_sub_C, Multiset.singleton_add]
    refine ⟨by rw [hex_base.2.2, recipCharpoly, hTU_char, reverse_X_sub_C, hTQ.1, hroots,
      Multiset.map_cons, Multiset.prod_cons], fun m ↦ ?_⟩
    rw [trace_shortExact_pow L₁.injective_subtype L₁.mkQ_surjective hex_sub hiT hqT m,
      smul_end_pow, map_smul, ← Module.End.one_eq_id, one_pow, Module.End.one_eq_id,
      LinearMap.trace_id, hU_dim, Nat.cast_one, smul_eq_mul, mul_one, hTQ.2 m, hroots,
      Multiset.map_cons, Multiset.sum_cons]

private lemma X_mul_derivative_one_sub_C_mul_X {K : Type*} [Field K] (α : K) :
    PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C α * PowerSeries.X) =
      -(PowerSeries.mk fun m : ℕ ↦ if m = 0 then 0 else α ^ m) *
        (1 - PowerSeries.C α * PowerSeries.X) := by
  let S : PowerSeries K := PowerSeries.mk fun m : ℕ ↦ if m = 0 then 0 else α ^ m
  have hd1 : PowerSeries.derivative (1 - PowerSeries.C α * PowerSeries.X) = -PowerSeries.C α := by
    ext n; simp
  have hR : S * (1 - PowerSeries.C α * PowerSeries.X) = PowerSeries.C α * PowerSeries.X := by
    rw [show S * (1 - PowerSeries.C α * PowerSeries.X) = S - PowerSeries.C α * (PowerSeries.X * S)
      from by ring]
    ext n; rcases n with _ | _ | r <;>
      simp [S, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_succ_X_mul, pow_succ']
  rw [hd1, neg_mul, hR]; ring

private lemma X_mul_derivative_multiset_prod_one_sub {K : Type*} [Field K] (s : Multiset K) :
    PowerSeries.X * PowerSeries.derivative
        ((s.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod) =
      -(PowerSeries.mk fun m : ℕ ↦ if m = 0 then 0 else (s.map (· ^ m)).sum) *
        (s.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [show (PowerSeries.mk fun _ : ℕ ↦ (0 : K)) = 0 from by ext; simp]
  | cons α t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons,
      Dwork.X_mul_derivative_mul_eq (X_mul_derivative_one_sub_C_mul_X α) ih]
    congr 1; ext m; by_cases hm : m = 0 <;> simp [hm, add_comm]

private lemma revCharpoly_map {K L V : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (F : V →ₗ[K] V) :
    (recipCharpoly F).map (algebraMap K L) = recipCharpoly (F.baseChange L) := by
  rw [recipCharpoly, recipCharpoly, LinearMap.charpoly_baseChange]
  have hdeg := Polynomial.natDegree_map_eq_of_injective
    (FaithfulSMul.algebraMap_injective K L) (p := F.charpoly)
  ext n; rw [Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse, hdeg,
    Polynomial.coeff_map]

/-- **Logarithmic Derivative of `recipCharpoly`**: in `PowerSeries K` (`[Field K]`),
`X * d/dX (det(I - X * F)) = -(∑_{m ≥ 1} Tr(F ^ m) X^m) * det(I - X * F)`. -/
theorem X_mul_derivative_recipCharpoly {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (F : V →ₗ[K] V) :
    PowerSeries.X * PowerSeries.derivative (recipCharpoly F : PowerSeries K) =
      -(PowerSeries.mk fun m : ℕ ↦ if m = 0 then 0 else LinearMap.trace K V (F ^ m)) *
        (recipCharpoly F : PowerSeries K) := by
  let L := AlgebraicClosure K; let φ : K →+* L := algebraMap K L
  have hmap_rev : PowerSeries.map φ (recipCharpoly F : PowerSeries K) =
      (recipCharpoly (F.baseChange L) : PowerSeries L) := by
    ext m; rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe,
      ← Polynomial.coeff_map, revCharpoly_map F]
  apply PowerSeries.map_injective φ φ.injective
  rw [show PowerSeries.map φ (PowerSeries.X * PowerSeries.derivative (recipCharpoly F :
      PowerSeries K)) = PowerSeries.X * PowerSeries.derivative (PowerSeries.map φ
      (recipCharpoly F : PowerSeries K)) from by ext m; cases m <;>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative], hmap_rev, map_mul, map_neg, hmap_rev]
  obtain ⟨hprod, htrs⟩ := revCharpoly_eq_prod_and_trace_pow_eq_sum_roots (F.baseChange L)
  have htr_map : PowerSeries.map φ (PowerSeries.mk fun m ↦
        if m = 0 then 0 else LinearMap.trace K V (F ^ m)) = PowerSeries.mk fun m ↦
        if m = 0 then 0 else ((F.baseChange L).charpoly.roots.map (· ^ m)).sum := by
    ext m; by_cases hm : m = 0
    · simp [hm]
    · simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      rw [← htrs m, ← LinearMap.baseChange_pow, LinearMap.trace_baseChange]
  have hcoe : (recipCharpoly (F.baseChange L) : PowerSeries L) =
      ((F.baseChange L).charpoly.roots.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod := by
    rw [hprod, ← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun α _ ↦ by
      simp [Polynomial.coeToPowerSeries.ringHom_apply])
  rw [htr_map, hcoe]; exact X_mul_derivative_multiset_prod_one_sub _

private lemma X_mul_derivative_revCharpoly_subst_X_pow {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (F : V →ₗ[K] V) {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.X * PowerSeries.derivative
        (((recipCharpoly F).comp (Polynomial.X ^ d) : K[X]) : PowerSeries K) =
      -(PowerSeries.mk fun m : ℕ ↦
          if m ≠ 0 ∧ d ∣ m then (d : K) * LinearMap.trace K V (F ^ (m / d)) else 0) *
        (((recipCharpoly F).comp (Polynomial.X ^ d) : K[X]) : PowerSeries K) := by
  have hd0 : d ≠ 0 := by omega
  have hsub := PowerSeries.HasSubst.X_pow (R := K) hd0
  have hpoly_all : ∀ p : K[X], ((p.comp (Polynomial.X ^ d) : K[X]) : PowerSeries K) =
      (p : PowerSeries K).subst (PowerSeries.X ^ d) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.add_comp, Polynomial.coe_add, Polynomial.coe_add,
        ← PowerSeries.coe_substAlgHom hsub, map_add, PowerSeries.coe_substAlgHom hsub, hp, hq]
    | monomial n a => simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, ← PowerSeries.coe_substAlgHom hsub,
        map_mul, map_pow, PowerSeries.coe_substAlgHom hsub, PowerSeries.subst_C,
        PowerSeries.substAlgHom_X]; rfl
  rw [hpoly_all (recipCharpoly F), PowerSeries.derivative_subst hsub, PowerSeries.derivative_X_pow]
  have hmulX : PowerSeries.X * (PowerSeries.C (d : K) * (PowerSeries.X : PowerSeries K) ^ (d - 1)) =
      PowerSeries.C (d : K) * PowerSeries.X ^ d := by
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hd]
  have hcoeff : PowerSeries.C (d : K) * (PowerSeries.mk fun m : ℕ ↦
        if m = 0 then 0 else LinearMap.trace K V (F ^ m)).subst (PowerSeries.X ^ d) =
      PowerSeries.mk fun m : ℕ ↦ if m ≠ 0 ∧ d ∣ m then
        (d : K) * LinearMap.trace K V (F ^ (m / d)) else 0 := by
    ext m
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_subst_X_pow hd0, PowerSeries.coeff_mk]
    by_cases hdvd : d ∣ m <;> [by_cases hm0 : m = 0; skip]
    · subst hm0; simp
    · simp [hdvd, hm0, Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd⟩]
    · simp [hdvd]
  calc PowerSeries.X * ((PowerSeries.derivative (recipCharpoly F : PowerSeries K)).subst
          (PowerSeries.X ^ d) * (PowerSeries.C (d : K) * (PowerSeries.X : PowerSeries K) ^ (d - 1)))
      = PowerSeries.C (d : K) * (PowerSeries.X *
          PowerSeries.derivative (recipCharpoly F : PowerSeries K)).subst (PowerSeries.X ^ d) := by
          rw [← PowerSeries.coe_substAlgHom hsub, map_mul, PowerSeries.substAlgHom_X,
            PowerSeries.coe_substAlgHom hsub]
          linear_combination (PowerSeries.derivative (recipCharpoly F : PowerSeries K)).subst
            (PowerSeries.X ^ d) * hmulX
    _ = _ := by rw [X_mul_derivative_recipCharpoly F, ← PowerSeries.coe_substAlgHom hsub, map_mul,
          map_neg, PowerSeries.coe_substAlgHom hsub, ← hcoeff]; ring

/-- Recursive Taylor coefficients of `exp(∑_{m ≥ 1} S(m) X^m / m)` over a field `K`. -/
@[expose] def expTraceCoeff (K : Type*) [Field K] (S : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 => ((n + 1 : ℕ) : K)⁻¹ * ∑ j : Fin (n + 1), S (j.1 + 1) * expTraceCoeff K S (n - j.1)
termination_by n => n

@[simp] theorem expTraceCoeff_zero {K : Type*} [Field K] (S : ℕ → K) :
    expTraceCoeff K S 0 = 1 := by simp [expTraceCoeff]
theorem expTraceCoeff_succ {K : Type*} [Field K] (S : ℕ → K) (n : ℕ) :
    expTraceCoeff K S (n + 1) =
      ((n + 1 : ℕ) : K)⁻¹ * ∑ j : Fin (n + 1), S (j.1 + 1) * expTraceCoeff K S (n - j.1) := by
  rw [expTraceCoeff]

/-- Formal exponential generating series `exp(∑_{m ≥ 1} S(m) X^m / m)` in `PowerSeries K`. -/
@[expose] def expTracePowerSeries (K : Type*) [Field K] (S : ℕ → K) :
    PowerSeries K := PowerSeries.mk (expTraceCoeff K S)

@[simp] theorem coeff_expTracePowerSeries {K : Type*} [Field K] (S : ℕ → K) (n : ℕ) :
    PowerSeries.coeff n (expTracePowerSeries K S) = expTraceCoeff K S n :=
  PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_expTracePowerSeries {K : Type*} [Field K] (S : ℕ → K) :
    PowerSeries.constantCoeff (expTracePowerSeries K S) = 1 := by simp [expTracePowerSeries]

/-- On integer trace sequences `M : ℕ → ℤ`, `expTracePowerSeries` matches `Dwork.expSeriesCoeff`. -/
theorem coeff_expTracePowerSeries_int_eq_dwork {K : Type*} [Field K] [CharZero K]
    (M : ℕ → ℤ) (m : ℕ) :
    PowerSeries.coeff m (expTracePowerSeries K fun j ↦ (M j : K)) =
      algebraMap ℚ K (Dwork.expSeriesCoeff M m) := by
  rw [expTracePowerSeries, PowerSeries.coeff_mk]
  induction m using Nat.strong_induction_on with
  | ind m ih => cases m with
    | zero => simp [Dwork.expSeriesCoeff_zero]
    | succ r =>
      rw [expTraceCoeff_succ, Dwork.expSeriesCoeff_succ, map_mul, map_inv₀, map_natCast, map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
        rw [map_mul, map_intCast, ih (r - j.1) (by omega)])

private lemma X_mul_derivative_expTracePowerSeries {K : Type*} [Field K] [CharZero K] (S : ℕ → K) :
    PowerSeries.X * PowerSeries.derivative (expTracePowerSeries K S) =
      (PowerSeries.mk fun m ↦ if m = 0 then 0 else S m) * expTracePowerSeries K S := by
  ext m; cases m with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ r =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    simp only [PowerSeries.coeff_mk, ↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero,
      expTracePowerSeries, expTraceCoeff_succ]
    rw [mul_comm, ← Nat.cast_succ, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)),
      Fin.sum_univ_eq_sum_range (fun j ↦ S (j + 1) * expTraceCoeff K S (r - j)) (r + 1)]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 2; omega

private lemma coeff_eq_of_X_mul_derivative_mod {K : Type*} [Field K] [CharZero K]
    {F G L₁ L₂ : PowerSeries K} (h0 : PowerSeries.constantCoeff F = PowerSeries.constantCoeff G)
    (hF : PowerSeries.X * PowerSeries.derivative F = L₁ * F)
    (hG : PowerSeries.X * PowerSeries.derivative G = L₂ * G) (hL0 : PowerSeries.coeff 0 L₁ = 0)
    {N : ℕ} (hL : ∀ j ≤ N, PowerSeries.coeff j L₁ = PowerSeries.coeff j L₂) :
    ∀ k ≤ N, PowerSeries.coeff k F = PowerSeries.coeff k G := fun k ↦ by
  induction k using Nat.strong_induction_on with
  | ind k ih => intro hkN; cases k with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
    | succ r =>
      have heq : PowerSeries.coeff (r + 1) (PowerSeries.X * PowerSeries.derivative F) =
          PowerSeries.coeff (r + 1) (PowerSeries.X * PowerSeries.derivative G) := by
        rw [hF, hG, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        by_cases hj0 : j = 0
        · rw [hj0, ← hL 0 (Nat.zero_le N), hL0, zero_mul, zero_mul]
        · have hj_le : j ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : r + 1 - j < r + 1 := by omega
          rw [hL j (hj_le.trans hkN), ih (r + 1 - j) hsub (hsub.le.trans hkN)]
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, ← Nat.cast_succ] at heq
      exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)) heq

/-- **Curve Local-System Rational `L`-Function & Euler-Product Match (`SGA 4½` / `Weil I` §1.5)**:
1. Truncated Euler product matches `expTracePowerSeries K S_pts` modulo `t^{N+1}`.
2. If `S m = -Tr(F1c^m) + Tr(F2c^m)` (`m ≥ 1`), then
   `expTracePowerSeries K S * recipCharpoly F2c = recipCharpoly F1c`. -/
theorem curveLSeries_eulerApprox_and_rational {K ι H1c H2c : Type*} [Field K] [CharZero K]
    [AddCommGroup H1c] [Module K H1c] [FiniteDimensional K H1c]
    [AddCommGroup H2c] [Module K H2c] [FiniteDimensional K H2c]
    (U_pts : Finset ι) (deg : ι → ℕ) (hdeg : ∀ x ∈ U_pts, 1 ≤ deg x)
    (Fx : ι → Type*) [∀ x, AddCommGroup (Fx x)] [∀ x, Module K (Fx x)]
    [∀ x, FiniteDimensional K (Fx x)] (Frob_x : ∀ x, Fx x →ₗ[K] Fx x) (N : ℕ) :
    (let U_N := U_pts.filter fun x ↦ deg x ≤ N
     let S_pts : ℕ → K := fun m ↦ ∑ x ∈ U_pts,
       if deg x ∣ m then (deg x : K) * LinearMap.trace K (Fx x) (Frob_x x ^ (m / deg x)) else 0
     ∀ k ≤ N, PowerSeries.coeff k
       ((∏ x ∈ U_N, (((recipCharpoly (Frob_x x)).comp (Polynomial.X ^ deg x) : K[X]) :
           PowerSeries K)) * expTracePowerSeries K S_pts) =
         PowerSeries.coeff k (1 : PowerSeries K)) ∧
    (∀ (F1c : H1c →ₗ[K] H1c) (F2c : H2c →ₗ[K] H2c) (S : ℕ → K),
      (∀ m ≥ 1, S m = -LinearMap.trace K H1c (F1c ^ m) + LinearMap.trace K H2c (F2c ^ m)) →
      expTracePowerSeries K S * (recipCharpoly F2c : PowerSeries K) =
        (recipCharpoly F1c : PowerSeries K)) := by
  refine ⟨?_, fun F1c F2c S hS ↦ ?_⟩
  · dsimp only
    let U_N := U_pts.filter fun x ↦ deg x ≤ N
    let P_x (x : ι) : PowerSeries K :=
      (((recipCharpoly (Frob_x x)).comp (Polynomial.X ^ deg x) : K[X]) : PowerSeries K)
    let L_x (x : ι) : PowerSeries K := -(PowerSeries.mk fun m : ℕ ↦
      if m ≠ 0 ∧ deg x ∣ m then
        (deg x : K) * LinearMap.trace K (Fx x) (Frob_x x ^ (m / deg x)) else 0)
    let S_pts (m : ℕ) : K := ∑ x ∈ U_pts,
      if deg x ∣ m then (deg x : K) * LinearMap.trace K (Fx x) (Frob_x x ^ (m / deg x)) else 0
    have hH0 : PowerSeries.constantCoeff ((∏ x ∈ U_N, P_x x) * expTracePowerSeries K S_pts) = 1 :=
      by rw [map_mul, constantCoeff_expTracePowerSeries, mul_one, map_prod]
         exact Finset.prod_eq_one fun x hx ↦ by
           have hd1 := hdeg x (Finset.mem_filter.mp hx).1
           rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
             Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_pow,
             Polynomial.eval_X, zero_pow (by omega), revCharpoly_eval_zero]
    refine coeff_eq_of_X_mul_derivative_mod (L₂ := 0) (by simpa using hH0)
      (Dwork.X_mul_derivative_prod_eq U_N P_x L_x (fun x hx ↦
          X_mul_derivative_revCharpoly_subst_X_pow (Frob_x x) (hdeg x (Finset.mem_filter.mp hx).1))
        |> fun h ↦ Dwork.X_mul_derivative_mul_eq h (X_mul_derivative_expTracePowerSeries S_pts))
      (by simp) (by simp [L_x]) fun j hj ↦ ?_
    cases j with
    | zero => simp [L_x]
    | succ r =>
      simp only [map_add, map_sum, map_neg, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
        ne_eq, not_false_eq_true, true_and, S_pts, L_x, map_zero]
      rw [Finset.sum_neg_distrib, ← Finset.sum_filter_add_sum_filter_not U_pts (fun x ↦ deg x ≤ N),
        Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun hdvd ↦
          absurd ((Nat.le_of_dvd (Nat.succ_pos r) hdvd).trans hj) (Finset.mem_filter.mp hx).2,
        add_zero, show U_pts.filter (fun x ↦ deg x ≤ N) = U_N from rfl, neg_add_cancel]
  · let L₁ := PowerSeries.mk fun m ↦ if m = 0 then 0 else -LinearMap.trace K H1c (F1c ^ m)
    have hL_eq : PowerSeries.mk (fun m ↦ if m = 0 then 0 else S m) =
        L₁ + PowerSeries.mk fun m ↦ if m = 0 then 0 else LinearMap.trace K H2c (F2c ^ m) := by
      ext m; cases m <;> simp [L₁, hS]
    have hH_ode : PowerSeries.X * PowerSeries.derivative
          (expTracePowerSeries K S * (recipCharpoly F2c : PowerSeries K)) =
        L₁ * (expTracePowerSeries K S * (recipCharpoly F2c : PowerSeries K)) := by
      rw [Dwork.X_mul_derivative_mul_eq (X_mul_derivative_expTracePowerSeries S)
        (X_mul_derivative_recipCharpoly F2c), hL_eq]
      congr 1; rw [add_assoc, add_neg_cancel, add_zero]
    ext n; exact coeff_eq_of_X_mul_derivative_mod (by rw [map_mul,
      constantCoeff_expTracePowerSeries, one_mul, revCharpoly_constantCoeff,
      revCharpoly_constantCoeff]) hH_ode (by
        rw [X_mul_derivative_recipCharpoly F1c]; congr 1; ext m; cases m <;> simp [L₁])
      (by simp [L₁]) (fun _ _ ↦ rfl) n le_rfl

/-- **Closed-Point Orbit Trace Decomposition**: grouping geometric `Frob`-fixed points
`{y ∈ Ubar | σ^[m] y = y}` into closed-point `σ`-orbits `x ∈ orbs` of cardinality `deg x`. -/
theorem sum_closedPoint_trace_eq_sum_rationalPoints {K ι Ubar : Type*} [Field K]
    [DecidableEq ι] [Fintype Ubar] [DecidableEq Ubar]
    (orbs : Finset ι) (deg : ι → ℕ) (σ : Ubar ≃ Ubar) (orbOf : Ubar → ι)
    (horb_mem : ∀ y, orbOf y ∈ orbs)
    (horb_card : ∀ x ∈ orbs, (Finset.univ.filter fun y ↦ orbOf y = x).card = deg x)
    (horb_fix : ∀ y m, σ^[m] y = y ↔ deg (orbOf y) ∣ m) (trX : ι → ℕ → K) (m : ℕ) :
    ∑ x ∈ orbs, (if deg x ∣ m then (deg x : K) * trX x (m / deg x) else 0) =
      ∑ y ∈ Finset.univ.filter (fun y ↦ σ^[m] y = y), trX (orbOf y) (m / deg (orbOf y)) := by
  rw [← Finset.sum_filter]; symm
  have hmaps : ∀ y ∈ Finset.univ.filter (fun y ↦ σ^[m] y = y),
      orbOf y ∈ orbs.filter (fun x ↦ deg x ∣ m) := fun y hy ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨horb_mem y, (horb_fix y m).mp hy⟩
  rw [← Finset.sum_fiberwise_of_maps_to (f := fun y ↦ trX (orbOf y) (m / deg (orbOf y))) hmaps]
  refine Finset.sum_congr rfl fun x hx ↦ ?_; simp only [Finset.mem_filter] at hx
  have hfib : (Finset.univ.filter fun y ↦ σ^[m] y = y).filter (fun y ↦ orbOf y = x) =
      Finset.univ.filter fun y ↦ orbOf y = x := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hyx ↦ (horb_fix y m).mpr (hyx ▸ hx.2)
  rw [hfib, Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2],
    Finset.sum_const, horb_card x hx.1, nsmul_eq_mul]

private lemma trace_eq_of_conj_pow {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    (e : A ≃ₗ[K] B) {FA : A →ₗ[K] A} {FB : B →ₗ[K] B}
    (h : e.toLinearMap.comp FA = FB.comp e.toLinearMap) (r : ℕ) :
    LinearMap.trace K B (FB ^ r) = LinearMap.trace K A (FA ^ r) := by
  have hpow := comp_pow_eq h r
  have hconj : e.conj (FA ^ r) = FB ^ r := LinearMap.ext fun z ↦ by
    simpa only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using LinearMap.congr_fun hpow (e.symm z)
  rw [← hconj, LinearMap.trace_conj']

/-- **Genuine Cohomological Trace Formula for `ℙ¹ \ S` (Constant Sheaf `ℚ_ℓ`)**:
From `0 → H⁰(ℙ¹) →[ι₀] (S → K) →[δ] H¹_c → 0` and `H²_c ≃ₗ K(-1)`, derives
`((q^m + 1) - |S(𝔽_{q^m})| : K) = -Tr(F1c^m) + Tr(F2c^m)` for all `m ≥ 1`. -/
theorem puncturedProjLine_constant_traceFormula {K S H0j H1c H2c : Type*} [Field K]
    [Fintype S] [DecidableEq S]
    [AddCommGroup H0j] [Module K H0j] [FiniteDimensional K H0j]
    [AddCommGroup H1c] [Module K H1c] [FiniteDimensional K H1c]
    [AddCommGroup H2c] [Module K H2c]
    (q : ℕ) (σ_S : S ≃ S) (ι₀ : H0j →ₗ[K] (S → K)) (δ : (S → K) →ₗ[K] H1c)
    (hι₀_inj : Function.Injective ι₀) (hδ_surj : Function.Surjective δ)
    (hex : LinearMap.range ι₀ = LinearMap.ker δ)
    (e0 : H0j ≃ₗ[K] K) (e2 : H2c ≃ₗ[K] K) (F1c : H1c →ₗ[K] H1c) (F2c : H2c →ₗ[K] H2c)
    (hι₀_F : ι₀.comp (LinearMap.id : H0j →ₗ[K] H0j) =
      (LinearMap.funLeft K K (σ_S.symm : S → S)).comp ι₀)
    (hδ_F : δ.comp (LinearMap.funLeft K K (σ_S.symm : S → S)) = F1c.comp δ)
    (hF2c : e2.toLinearMap.comp F2c = ((q : K) • (LinearMap.id : K →ₗ[K] K)).comp e2.toLinearMap)
    (m : ℕ) :
    ((q : K) ^ m + 1 - (Finset.univ.filter fun s : S ↦ σ_S^[m] s = s).card : K) =
      -LinearMap.trace K H1c (F1c ^ m) + LinearMap.trace K H2c (F2c ^ m) := by
  let perm := LinearMap.funLeft K K (σ_S.symm : S → S)
  have hperm_m : ∀ (k : ℕ) (f : S → K) (s : S), (perm ^ k) f s = f (σ_S.symm^[k] s) := fun k ↦ by
    induction k with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro f s; rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]; exact ih f _
  have htr_ex := trace_shortExact_pow hι₀_inj hδ_surj hex hι₀_F hδ_F m
  have htr_perm : LinearMap.trace K (S → K) (perm ^ m) =
      (Finset.univ.filter fun s : S ↦ σ_S^[m] s = s).card := by
    let bS := Pi.basisFun K S
    rw [LinearMap.trace_eq_matrix_trace K bS]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, bS]
    have hcomp : ∀ s', σ_S^[m] (σ_S.symm^[m] s') = s' := by
      clear htr_ex; induction m with
      | zero => intro _; rfl
      | succ r ih => intro s'; rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
          σ_S.apply_symm_apply, ih s']
    have hdiag : ∀ s : S, (perm ^ m) (Pi.single s (1 : K)) s = if σ_S^[m] s = s then 1 else 0 :=
      fun s ↦ by
        have hiff : σ_S.symm^[m] s = s ↔ σ_S^[m] s = s :=
          ⟨fun h ↦ by conv_lhs => rw [← h]; exact hcomp s,
           fun h ↦ (σ_S.injective.iterate m) (by rw [hcomp s, h])⟩
        rw [hperm_m, Pi.single_apply]; simp [hiff]
    simp_rw [Pi.basisFun_repr, Pi.basisFun_apply, hdiag, Finset.sum_boole]
  have htr0 : LinearMap.trace K H0j ((LinearMap.id : H0j →ₗ[K] H0j) ^ m) = 1 := by
    rw [← Module.End.one_eq_id, one_pow, Module.End.one_eq_id, LinearMap.trace_id,
      LinearEquiv.finrank_eq e0, Module.finrank_self, Nat.cast_one]
  have htr2 : LinearMap.trace K H2c (F2c ^ m) = (q : K) ^ m := by
    rw [← trace_eq_of_conj_pow e2 hF2c m, smul_end_pow, map_smul, ← Module.End.one_eq_id, one_pow,
      Module.End.one_eq_id, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul,
      mul_one]
  rw [htr0, htr_perm] at htr_ex; rw [htr2]; linear_combination -htr_ex

private lemma dualMap_pow {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) (r : ℕ) : (f.dualMap) ^ r = (f ^ r).dualMap := by
  induction r with
  | zero => exact (LinearMap.dualMap_id (R := K) (M₁ := V)).symm
  | succ k ih =>
    rw [pow_succ, pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp, ih,
      ← LinearMap.dualMap_comp_dualMap]

/-- **Lefschetz-Pencil Reduced Fiber Trace Rationality (`Weil I` §6.1 / §6)**:
For middle-degree cohomology `V = H (2 * m - 1)` (`1 ≤ m`) with nondegenerate alternating `ω`,
Frobenius similitude `ω(F_V u, F_V v) = μ * ω u v` (`μ ∈ ℚ`), vanishing-cycle subspace
`E ≤ V`, `E^⊥ = V^G`, `E_rad = E ⊓ E^⊥`, `E_red = E ⧸ E_rad`:
combines `V ⧸ (E ⊔ E^⊥) ≃ₗ Dual K E_rad`, total point count `∑ (-1)^i Tr(F_i^r) = N_pts ∈ ℤ`,
and rationality on non-middle degrees and `E^⊥, E_rad⁻¹` to prove `Tr(F_red^r) ∈ ℚ` (`im = 0`). -/
theorem lefschetzPencil_reduced_trace_rat {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (hm : 1 ≤ m) (H : ℕ → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    [∀ i, FiniteDimensional K (H i)] (F_H : ∀ i, H i →ₗ[K] H i)
    (ω : H (2 * m - 1) →ₗ[K] H (2 * m - 1) →ₗ[K] K)
    (halt : LinearMap.IsAlt ω) (hnd : LinearMap.Nondegenerate ω)
    (F_mid : H (2 * m - 1) ≃ₗ[K] H (2 * m - 1)) (hF_mid : F_mid.toLinearMap = F_H (2 * m - 1))
    {μ : K} (hμ_rat : μ ∈ Set.range (algebraMap ℚ K))
    (hsim : ∀ u v, ω (F_mid u) (F_mid v) = μ * ω u v)
    (E : Submodule K (H (2 * m - 1))) (hE_stab : ∀ u ∈ E, F_mid u ∈ E) (r : ℕ) (N_pts : ℤ)
    (htot : (∑ i ∈ Finset.range (2 * (2 * m - 1) + 1),
        (-1 : K) ^ i * LinearMap.trace K (H i) (F_H i ^ r)) = (N_pts : K))
    (hnonmid : ∀ i ∈ Finset.range (2 * (2 * m - 1) + 1), i ≠ 2 * m - 1 →
      LinearMap.trace K (H i) (F_H i ^ r) ∈ Set.range (algebraMap ℚ K)) :
    let E_perp := LinearMap.BilinForm.orthogonal ω E
    let E_rad := E ⊓ E_perp; let E_rad_sub : Submodule K E := E_rad.comap E.subtype
    let E_red := E ⧸ E_rad_sub
    have hEp_stab : ∀ v ∈ E_perp, F_mid v ∈ E_perp := fun v hv e he ↦ by
      have hfE : Function.Surjective (F_mid.toLinearMap.restrict hE_stab) :=
        LinearMap.injective_iff_surjective.mp fun ⟨_, _⟩ ⟨_, _⟩ hxy ↦
          Subtype.ext (F_mid.injective (congrArg Subtype.val hxy))
      obtain ⟨⟨e', he'⟩, he_eq⟩ := hfE ⟨e, he⟩
      rw [← show F_mid e' = e from congrArg Subtype.val he_eq, hsim e' v, hv e' he', mul_zero]
    have hErad_stab : ∀ x ∈ E_rad, F_mid x ∈ E_rad :=
      fun x ⟨h1, h2⟩ ↦ ⟨hE_stab x h1, hEp_stab x h2⟩
    let F_E : E →ₗ[K] E := F_mid.toLinearMap.restrict hE_stab
    let F_perp : E_perp →ₗ[K] E_perp := F_mid.toLinearMap.restrict hEp_stab
    let F_rad_equiv : E_rad ≃ₗ[K] E_rad :=
      let f : E_rad →ₗ[K] E_rad := F_mid.toLinearMap.restrict hErad_stab
      have hi : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
        Subtype.ext (F_mid.injective (congrArg Subtype.val h))
      LinearEquiv.ofBijective f ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
    let F_red : E_red →ₗ[K] E_red :=
      E_rad_sub.mapQ E_rad_sub F_E fun ⟨x, _⟩ hxr ↦ hErad_stab x hxr
    (LinearMap.trace K E_perp (F_perp ^ r) ∈ Set.range (algebraMap ℚ K)) →
    (LinearMap.trace K E_rad ((F_rad_equiv.symm.toLinearMap) ^ r) ∈ Set.range (algebraMap ℚ K)) →
    LinearMap.trace K E_red (F_red ^ r) ∈ Set.range (algebraMap ℚ K) ∧
      ∀ ι : K →+* ℂ, (ι (LinearMap.trace K E_red (F_red ^ r))).im = 0 := by
  intro E_perp E_rad E_rad_sub E_red hEp_stab hErad_stab F_E F_perp F_rad_equiv F_red
    hperp_rat hrad_rat
  let V := H (2 * m - 1); let W := E ⊔ E_perp; let Q := V ⧸ W
  have hW_stab : ∀ w ∈ W, F_mid w ∈ W := fun w hw ↦ by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add]; exact Submodule.add_mem_sup (hE_stab u hu) (hEp_stab v hv)
  let F_W : W →ₗ[K] W := F_mid.toLinearMap.restrict hW_stab
  let F_Q : Q →ₗ[K] Q := W.mapQ W F_mid.toLinearMap hW_stab
  let q : V →ₗ[K] Module.Dual K E_rad := (E_rad.subtype).dualMap.comp ω
  have hW_ker : W ≤ LinearMap.BilinForm.orthogonal ω E_rad := fun w hw e he ↦ by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add, show ω e u = 0 by rw [← halt.neg u e, he.2 u hu, neg_zero], hv e he.1, add_zero]
  have hE_le : Module.finrank K E ≤ Module.finrank K V := Submodule.finrank_le E
  have hrad_le : Module.finrank K E_rad ≤ Module.finrank K V := Submodule.finrank_le E_rad
  have hW_le : Module.finrank K W ≤ Module.finrank K V := Submodule.finrank_le W
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq E E_perp
  have h2 := LinearMap.BilinForm.finrank_orthogonal hnd E
  have h3 := LinearMap.BilinForm.finrank_orthogonal hnd E_rad
  change Module.finrank K W + Module.finrank K E_rad =
    Module.finrank K E + Module.finrank K E_perp at h1
  change Module.finrank K E_perp = Module.finrank K V - Module.finrank K E at h2
  change Module.finrank K (LinearMap.BilinForm.orthogonal ω E_rad) =
    Module.finrank K V - Module.finrank K E_rad at h3
  have hker_q : LinearMap.ker q = W := by
    rw [Submodule.eq_of_le_of_finrank_eq hW_ker (by omega :
      Module.finrank K W = Module.finrank K (LinearMap.BilinForm.orthogonal ω E_rad))]; ext v
    simp only [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.ext_iff,
      LinearMap.comp_apply, LinearMap.dualMap_apply, Submodule.coe_subtype, LinearMap.zero_apply,
      Subtype.forall, q]; exact forall₂_congr fun e _ ↦ halt.eq_iff
  have hqbar_inj : Function.Injective (W.liftQ q (le_of_eq hker_q.symm)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker_q, Submodule.mkQ_map_self]
  have hdimQ : Module.finrank K Q = Module.finrank K (Module.Dual K E_rad) := by
    have hqsum := W.finrank_quotient_add_finrank
    change Module.finrank K Q + Module.finrank K W = Module.finrank K V at hqsum
    rw [Subspace.dual_finrank_eq]; omega
  let eQ : Q ≃ₗ[K] Module.Dual K E_rad := LinearEquiv.ofBijective (W.liftQ q (le_of_eq hker_q.symm))
    ⟨hqbar_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimQ).mp hqbar_inj⟩
  have htr_Q : LinearMap.trace K Q (F_Q ^ r) =
      μ ^ r * LinearMap.trace K E_rad (F_rad_equiv.symm.toLinearMap ^ r) := by
    have heQ_inter : eQ.toLinearMap.comp F_Q =
        (μ • F_rad_equiv.symm.toLinearMap.dualMap).comp eQ.toLinearMap := LinearMap.ext fun x ↦ by
      obtain ⟨v, rfl⟩ := W.mkQ_surjective x; ext ⟨e, he⟩
      change ω (F_mid v) e = μ * ω v (F_rad_equiv.symm ⟨e, he⟩ : V)
      have hinv_e : F_mid (F_rad_equiv.symm ⟨e, he⟩ : V) = e :=
        congrArg Subtype.val (F_rad_equiv.apply_symm_apply ⟨e, he⟩)
      conv_lhs => rhs; rw [← hinv_e]
      exact hsim v _
    rw [← trace_eq_of_conj_pow eQ heQ_inter r, smul_end_pow, dualMap_pow, map_smul, smul_eq_mul,
      LinearMap.dualMap_def, LinearMap.trace_transpose']
  have htr_V : LinearMap.trace K V (F_H (2 * m - 1) ^ r) =
      LinearMap.trace K W (F_W ^ r) + LinearMap.trace K Q (F_Q ^ r) := by
    rw [← hF_mid]; exact trace_shortExact_pow W.injective_subtype W.mkQ_surjective
      ((Submodule.range_subtype W).trans (Submodule.ker_mkQ W).symm) rfl rfl r
  let E_perp_in_W : Submodule K W := E_perp.comap W.subtype; let W_perp_quot := W ⧸ E_perp_in_W
  let F_W_quot := E_perp_in_W.mapQ E_perp_in_W F_W fun ⟨w, _⟩ hw ↦ hEp_stab w hw
  have hker_W : LinearMap.range (Submodule.inclusion (le_sup_right : E_perp ≤ W)) =
      LinearMap.ker E_perp_in_W.mkQ := by
    ext ⟨w, _⟩; simp only [LinearMap.mem_range, Submodule.inclusion_apply, Subtype.mk.injEq,
      Subtype.exists, LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      E_perp_in_W, Submodule.mem_comap, Submodule.coe_subtype]
    exact ⟨fun ⟨_, hv, hvw⟩ ↦ hvw ▸ hv, fun hw ↦ ⟨w, hw, rfl⟩⟩
  have htr_W : LinearMap.trace K W (F_W ^ r) =
      LinearMap.trace K E_perp (F_perp ^ r) + LinearMap.trace K W_perp_quot (F_W_quot ^ r) :=
    trace_shortExact_pow (Submodule.inclusion_injective le_sup_right) E_perp_in_W.mkQ_surjective
      hker_W rfl rfl r
  let φ : E →ₗ[K] W_perp_quot := E_perp_in_W.mkQ.comp (Submodule.inclusion (le_sup_left : E ≤ W))
  have hker_φ : LinearMap.ker φ = E_rad_sub := by
    ext ⟨e, he⟩; simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, Submodule.inclusion_apply,
      E_rad_sub, E_rad, Submodule.mem_inf, Submodule.mem_comap, Submodule.coe_subtype]
    change E_perp_in_W.mkQ ⟨e, (le_sup_left : E ≤ W) he⟩ = 0 ↔ e ∈ E ∧ e ∈ E_perp
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact ⟨fun h ↦ ⟨he, h⟩, fun h ↦ h.2⟩
  let eRed : E_red ≃ₗ[K] W_perp_quot := LinearEquiv.ofBijective
    (E_rad_sub.liftQ φ (le_of_eq hker_φ.symm))
    ⟨by rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker_φ, Submodule.mkQ_map_self], fun z ↦ by
      obtain ⟨⟨w, hw⟩, rfl⟩ := E_perp_in_W.mkQ_surjective z
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
      exact ⟨E_rad_sub.mkQ ⟨u, hu⟩, (Submodule.Quotient.eq E_perp_in_W).mpr
        (show u - (u + v) ∈ E_perp by rw [sub_add_cancel_left]; exact E_perp.neg_mem hv)⟩⟩
  have htr_mid : LinearMap.trace K V (F_H (2 * m - 1) ^ r) =
      LinearMap.trace K E_red (F_red ^ r) + LinearMap.trace K E_perp (F_perp ^ r) +
        μ ^ r * LinearMap.trace K E_rad (F_rad_equiv.symm.toLinearMap ^ r) := by
    rw [htr_V, htr_W, trace_eq_of_conj_pow eRed (FA := F_red) (FB := F_W_quot) (LinearMap.ext
      fun x ↦ by obtain ⟨⟨e, he⟩, rfl⟩ := E_rad_sub.mkQ_surjective x; rfl) r, htr_Q]; ring
  let n := 2 * (2 * m - 1) + 1
  rw [← Finset.add_sum_erase (Finset.range n)
      (fun i ↦ (-1 : K) ^ i * LinearMap.trace K (H i) (F_H i ^ r))
      (Finset.mem_range.mpr (by omega : 2 * m - 1 < n)),
    (Odd.neg_one_pow ⟨m - 1, by omega⟩ : (-1 : K) ^ (2 * m - 1) = -1), neg_one_mul, htr_mid] at htot
  obtain ⟨q_sum, hq_sum⟩ : (∑ i ∈ (Finset.range n).erase (2 * m - 1),
      (-1 : K) ^ i * LinearMap.trace K (H i) (F_H i ^ r)) ∈ Set.range (algebraMap ℚ K) :=
    Finset.sum_induction _ (fun x ↦ x ∈ Set.range (algebraMap ℚ K))
      (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb]⟩) ⟨0, map_zero _⟩ fun i hi ↦ by
      obtain ⟨hi_ne, hi_mem⟩ := Finset.mem_erase.mp hi; obtain ⟨qi, hqi⟩ := hnonmid i hi_mem hi_ne
      exact ⟨(-1 : ℚ) ^ i * qi, by rw [map_mul, map_pow, map_neg, map_one, hqi]⟩
  obtain ⟨q_perp, hq_perp⟩ := hperp_rat; obtain ⟨q_rad, hq_rad⟩ := hrad_rat
  obtain ⟨q_μ, hq_μ⟩ := hμ_rat
  let q_red : ℚ := q_sum - (N_pts : ℚ) - q_perp - q_μ ^ r * q_rad
  have hq_red : algebraMap ℚ K q_red = LinearMap.trace K E_red (F_red ^ r) := by
    simp only [q_red, map_sub, map_mul, map_pow, map_intCast, hq_sum, hq_perp, hq_rad, hq_μ]
    linear_combination htot
  exact ⟨⟨q_red, hq_red⟩, fun ι ↦ by rw [← hq_red, eq_ratCast (algebraMap ℚ K) q_red, map_ratCast,
    Complex.ratCast_im]⟩

end TraceFormulaAndRationality

end PaperLib.AlgebraicGeometry.Cohomology.Etale

end
