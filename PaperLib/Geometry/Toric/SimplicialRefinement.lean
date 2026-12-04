module

public import PaperLib.AlgebraicGeometry.Toric.IdealSubdivision
public import PaperLib.Geometry.Toric.SimplicialCone

import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Geometry.Convex.Cone.Face.Exposed

/-!
# Simplicial Refinements of Arbitrary Rational Polyhedral Fans

Every finite toric fan `Φ : Fan i` in an integral lattice `(N, V, i)` admits a simplicial
subdivision `Ψ : Fan i` (`Ψ.IsSubdivision Φ` and `Ψ.IsSimplicial`), and simpliciality of a finite
fan is preserved under arbitrary single-vector star subdivisions, proved under standard Lean
axioms:

1. **Ray-count monotonicity & option-basis extension (`Toric.*`)**: proper faces of salient
   finitely generated cones have strictly fewer rays (`Toric.card_toricRay_lt_of_isFaceOf`),
   adjoining a ray outside a face of a simplicial toric cone preserves linear independence of
   primitive generators (`Toric.hull_singleton_sup_option_basis`,
   `Toric.isSimplicialCone_hull_singleton_sup`), and joining any single ray adds at most one
   extreme ray (`Toric.card_toricRay_hull_singleton_sup_le`).
2. **Simplicial refinement & star-subdivision stability (`TauCeti.Toric.Fan.*`)**: star-subdividing
   at the sum of primitive ray generators of a minimal non-simplicial cone strictly decreases ray
   counts of non-simplicial cones in `Multiset.IsDershowitzMannaLT`, yielding
   `Fan.exists_isSimplicial_isSubdivision`, while `Fan.IsSimplicial.starSubdivisionAt` proves that
   star subdivisions preserve simpliciality.
3. **Rank-3 non-simplicial witness (`Toric.*`)**: explicit facet inequalities
   `Toric.mem_squarePyramidCone_iff`, explicit simplicial star subdivision of `squarePyramidCone`
   at `(1, 1, 2)` (`Toric.squarePyramidCone_starSubdivisionAt_isSubdivision_and_isSimplicial`),
   and instantiation of `Fan.exists_isSimplicial_isSubdivision` on `squarePyramidCone`
   (`Toric.squarePyramidCone_exists_isSimplicial_isSubdivision`).

## Main declarations

- `Toric.card_toricRay_lt_of_isFaceOf`, `Toric.hull_singleton_sup_option_basis`,
  `Toric.isSimplicialCone_hull_singleton_sup`, `Toric.card_toricRay_hull_singleton_sup_le`,
  `Toric.hull_singleton_sup_ray_card_and_sublattice`, `Toric.hull_omit_ray_face`,
  `Toric.isPrimitive_of_coneSublattice`, `Toric.nonempty_coneSublattice_linearEquiv_fin`.
- `TauCeti.Toric.Fan.exists_isSimplicial_isSubdivision`,
  `TauCeti.Toric.Fan.IsSimplicial.starSubdivisionAt`.
- `Toric.mem_squarePyramidCone_iff`,
  `Toric.squarePyramidCone_starSubdivisionAt_isSubdivision_and_isSimplicial`,
  `Toric.squarePyramidCone_exists_isSimplicial_isSubdivision`.
-/

public section

/-! ### 1. Ray-count monotonicity and simplicial cone join helpers -/

namespace Toric

open TauCeti TauCeti.Toric

section ConeHelpers

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private lemma natCard_option {α : Type*} [Finite α] : Nat.card (Option α) = Nat.card α + 1 := by
  let _ := Fintype.ofFinite α; simp [Nat.card_eq_fintype_card]

private lemma notMem_span_of_isFaceOf_of_notMem {σ τ : PointedCone ℝ V} (hσ : σ.FG)
    (hτ : τ.IsFaceOf σ) {x : V} (hxσ : x ∈ σ) (hxτ : x ∉ τ) :
    x ∉ Submodule.span ℝ (τ : Set V) := by
  obtain ⟨f, -, hf0⟩ := hτ.exists_nonneg_linear_zero_iff hσ
  have hle : Submodule.span ℝ (τ : Set V) ≤ LinearMap.ker f :=
    Submodule.span_le.2 fun y hy ↦ (hf0 y (hτ.le hy)).2 hy
  exact fun hxspan ↦ hxτ ((hf0 x hxσ).1 (hle hxspan))

private lemma span_hull_eq_span {S : Set V} :
    Submodule.span ℝ (PointedCone.hull ℝ S : Set V) = Submodule.span ℝ S :=
  le_antisymm (Submodule.span_le.2 (PointedCone.hull_le_span ℝ S))
    (Submodule.span_mono PointedCone.subset_hull)

private lemma linearIndependent_option_of_notMem_span {α : Type*} {v : α → V}
    (hv : LinearIndependent ℝ v) {w : V} (hw : w ∉ Submodule.span ℝ (Set.range v)) :
    LinearIndependent ℝ (fun x : Option α ↦ Option.elim x w v) := by
  classical
  rw [linearIndependent_iff']; intro s c hc x hx
  have hsum_some : ∀ t : Finset (Option α), none ∉ t →
      (∑ a ∈ t.preimage Option.some (fun _ _ _ _ h ↦ Option.some.inj h), c (some a) • v a) =
        ∑ y ∈ t, c y • Option.elim y w v := fun t ht ↦
    Finset.sum_bij (fun a _ ↦ some a) (fun _ ha ↦ Finset.mem_preimage.1 ha)
      (fun _ _ _ _ h ↦ Option.some.inj h)
      (fun y hy ↦ match y with
        | none => (ht hy).elim
        | some b => ⟨b, Finset.mem_preimage.2 hy, rfl⟩) (fun _ _ ↦ rfl)
  by_cases hnone : none ∈ s
  · have hc0 : c none = 0 := by
      by_contra hne
      have hs : c none • w + ∑ y ∈ s.erase none, c y • Option.elim y w v = 0 := by
        simpa [Option.elim] using
          (Finset.add_sum_erase s (fun y ↦ c y • Option.elim y w v) hnone).trans hc
      have hsum : w = (-(c none)⁻¹) • ∑ y ∈ s.erase none, c y • Option.elim y w v := by
        conv_lhs => rw [← inv_smul_smul₀ hne w, eq_neg_of_add_eq_zero_left hs]
        rw [smul_neg, neg_smul]
      refine hw (hsum ▸ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y hy ↦ ?_))
      cases y with
      | none => exact ((Finset.mem_erase.1 hy).1 rfl).elim
      | some a => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    cases x with
    | none => exact hc0
    | some a =>
      have hc' := (hsum_some (s.erase none) (Finset.notMem_erase _ _)).trans <| by
        simpa [hc0] using (Finset.add_sum_erase s (fun y ↦ c y • Option.elim y w v) hnone).trans hc
      exact (linearIndependent_iff'.1 hv) _ (fun a ↦ c (some a)) hc' a
        (Finset.mem_preimage.2 (Finset.mem_erase.2 ⟨by simp, hx⟩))
  · cases x with
    | none => exact (hnone hx).elim
    | some a =>
      exact (linearIndependent_iff'.1 hv) _ (fun a ↦ c (some a))
        ((hsum_some s hnone).trans hc) a (Finset.mem_preimage.2 hx)

private lemma hull_singleton_sup_eq_hull_insert {w : V} {S : Set V} :
    PointedCone.hull ℝ {w} ⊔ PointedCone.hull ℝ S = PointedCone.hull ℝ (insert w S) :=
  le_antisymm (sup_le (Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))
    (Submodule.span_mono (Set.subset_insert _ _))) (Submodule.span_le.2 fun _ hx ↦ hx.elim
      (fun h ↦ h ▸ Submodule.mem_sup_left (PointedCone.subset_hull rfl))
      (fun h ↦ Submodule.mem_sup_right (PointedCone.subset_hull h)))

/-- Every proper face `τ` of a salient finitely generated cone `σ` has strictly fewer extreme rays
than `σ`. -/
theorem card_toricRay_lt_of_isFaceOf {σ τ : PointedCone ℝ V} (hσ : σ.FG)
    (hsal : (σ : ConvexCone ℝ V).Salient) (hτ : τ.IsFaceOf σ) (hneq : τ ≠ σ) :
    Nat.card (ToricRay τ) < Nat.card (ToricRay σ) := by
  classical
  have : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
  let f := ToricRay.faceEmbedding hτ
  have : Finite (ToricRay τ) := Finite.of_injective f f.injective
  let _ : Fintype (ToricRay τ) := Fintype.ofFinite (ToricRay τ)
  obtain ⟨ρ₀, _, hρ₀⟩ := ToricRay.exists_mem_faceFinset_not_le_of_not_le
    (PointedCone.IsFaceOf.refl σ) hσ hsal (fun h ↦ hneq (le_antisymm hτ.le h))
  have hss : Finset.univ.map f ⊂ (Finset.univ : Finset (ToricRay σ)) :=
    Finset.ssubset_univ_iff.2 fun huniv ↦ hρ₀ <| by
      obtain ⟨ν, -, hν⟩ := Finset.mem_map.1 (huniv ▸ Finset.mem_univ ρ₀)
      have hm : ρ₀ ∈ Set.range f := ⟨ν, hν⟩
      rwa [ToricRay.range_faceEmbedding hτ, Set.mem_ofPred_eq] at hm
  simpa only [Nat.card_eq_fintype_card, Finset.card_map, Finset.card_univ] using
    Finset.card_lt_card hss

/-- For a face `τ` of a simplicial toric cone `σ` and a lattice vector `v` with `i v ∈ σ` and
`i v ∉ τ`, adjoining `i v` to the primitive ray generators of `τ` gives an `ℝ`-linearly
independent generating family of `PointedCone.hull ℝ {i v} ⊔ τ`. -/
theorem hull_singleton_sup_option_basis (hi : IsIntegralLattice i)
    {σ τ : PointedCone ℝ V} (hσ : IsSimplicialCone i σ) (hτ : τ.IsFaceOf σ)
    {v : N} (hvσ : i v ∈ σ) (hvτ : i v ∉ τ) :
    let uτ := primitiveGenerator hi (hσ.of_isFaceOf hτ).toIsToricCone
    let w : Option (ToricRay τ) → V := fun x ↦ Option.elim x (i v) (fun ν ↦ i (uτ ν))
    LinearIndependent ℝ w ∧ PointedCone.hull ℝ {i v} ⊔ τ = PointedCone.hull ℝ (Set.range w) := by
  let hτ_simp := hσ.of_isFaceOf hτ; let hτ_tor := hτ_simp.toIsToricCone
  let uτ := primitiveGenerator hi hτ_tor
  let w : Option (ToricRay τ) → V := fun x ↦ Option.elim x (i v) (fun ν ↦ i (uτ ν))
  have hspan_u : Submodule.span ℝ (Set.range (fun ν : ToricRay τ ↦ i (uτ ν))) =
      Submodule.span ℝ (τ : Set V) := by
    rw [show Set.range (fun ν : ToricRay τ ↦ i (uτ ν)) = i '' Set.range uτ by ext x; simp [uτ],
      ← span_hull_eq_span, hτ_tor.hull_primitiveGenerator hi]
  refine ⟨linearIndependent_option_of_notMem_span (hτ_simp.linearIndependent_primitiveGenerator hi)
    (hspan_u.symm ▸ notMem_span_of_isFaceOf_of_notMem hσ.fg hτ hvσ hvτ), ?_⟩
  have hr : Set.range w = insert (i v) (i '' Set.range uτ) := by
    ext x; constructor
    · rintro ⟨_ | ν, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨_, ⟨ν, rfl⟩, rfl⟩]
    · rintro (rfl | ⟨_, ⟨ν, rfl⟩, rfl⟩) <;> [exact ⟨none, rfl⟩; exact ⟨some ν, rfl⟩]
  rw [hr, ← hull_singleton_sup_eq_hull_insert, hτ_tor.hull_primitiveGenerator hi]

/-- Joining `PointedCone.hull ℝ {i v}` to a face `τ` of a simplicial toric cone `σ` not containing
`i v ∈ σ` produces a simplicial toric cone. -/
theorem isSimplicialCone_hull_singleton_sup (hi : IsIntegralLattice i)
    {σ τ : PointedCone ℝ V} (hσ : IsSimplicialCone i σ) (hτ : τ.IsFaceOf σ)
    {v : N} (hvσ : i v ∈ σ) (hvτ : i v ∉ τ) :
    IsSimplicialCone i (PointedCone.hull ℝ {i v} ⊔ τ) := by
  obtain ⟨hw, hC_eq⟩ := hull_singleton_sup_option_basis hi hσ hτ hvσ hvτ
  have : Finite (ToricRay τ) := ToricRay.finite_of_fg (hσ.of_isFaceOf hτ).fg
  have : Finite (Option (ToricRay τ)) := inferInstance
  exact ⟨⟨(isToricCone_hull_singleton i v).rational.sup (hσ.of_isFaceOf hτ).toIsToricCone.rational,
    hC_eq ▸ PointedCone.salient_hull_range hw⟩,
    ⟨Set.range _, Set.finite_range _, (linearIndepOn_id_range_iff hw.injective).2 hw, hC_eq.symm⟩⟩

/-- Joining a nonzero ray `PointedCone.hull ℝ {w}` to a toric cone `τ` inside a salient cone
increases the number of extreme rays by at most `1`. -/
theorem card_toricRay_hull_singleton_sup_le (hi : IsIntegralLattice i)
    {τ : PointedCone ℝ V} (hτ : IsToricCone i τ) {w : V} (hw : w ≠ 0)
    (hC_sal : ((PointedCone.hull ℝ {w} ⊔ τ : PointedCone ℝ V) : ConvexCone ℝ V).Salient) :
    Nat.card (ToricRay (PointedCone.hull ℝ {w} ⊔ τ)) ≤ Nat.card (ToricRay τ) + 1 := by
  classical
  let Sτ : Set V := i '' Set.range (primitiveGenerator hi hτ)
  have hC_eq : PointedCone.hull ℝ {w} ⊔ τ = PointedCone.hull ℝ (insert w Sτ) := by
    conv_lhs => rw [← hτ.hull_primitiveGenerator hi]; exact hull_singleton_sup_eq_hull_insert
  have hex : ∀ ρ : ToricRay (PointedCone.hull ℝ {w} ⊔ τ), w ∉ ρ →
      ∃ ν : ToricRay τ, i (primitiveGenerator hi hτ ν) ∈ ρ := fun ρ hwρ ↦ by
    by_contra hnone; push Not at hnone
    have hρeq := ρ.1.isFaceOf.eq_hull_inter_of_eq_hull hC_eq
    have hinter : insert w Sτ ∩ (ρ.toPointedCone : Set V) = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, SetLike.mem_coe,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | ⟨_, ⟨ν, rfl⟩, rfl⟩) <;> [exact hwρ; exact hnone ν]
    rw [hinter] at hρeq; exact ρ.toPointedCone_ne_bot (by simpa [PointedCone.hull] using hρeq)
  let f : ToricRay (PointedCone.hull ℝ {w} ⊔ τ) → Option (ToricRay τ) := fun ρ ↦
    if h : w ∈ ρ then none else some (Classical.choose (hex ρ h))
  have hinj : Function.Injective f := fun ρ₁ ρ₂ h12 ↦ by
    by_cases h₁ : w ∈ ρ₁ <;> by_cases h₂ : w ∈ ρ₂
    · exact ToricRay.toPointedCone_injective
        ((ρ₁.eq_hull_singleton (hC_sal.anti ρ₁.1.isFaceOf.le) h₁ hw).trans
         (ρ₂.eq_hull_singleton (hC_sal.anti ρ₂.1.isFaceOf.le) h₂ hw).symm)
    · simp [f, dite_eq_left h₁, dite_eq_right h₂] at h12
    · simp [f, dite_eq_right h₁, dite_eq_left h₂] at h12
    · simp only [f, dite_eq_right h₁, dite_eq_right h₂, Option.some.injEq] at h12
      have hm₁ := Classical.choose_spec (hex ρ₁ h₁)
      have hm₂ := h12 ▸ Classical.choose_spec (hex ρ₂ h₂)
      have hne0 : i (primitiveGenerator hi hτ (Classical.choose (hex ρ₁ h₁))) ≠ 0 := by
        simpa using hi.injective.ne (primitiveGenerator_ne_zero hi hτ _)
      exact ToricRay.toPointedCone_injective
        ((ρ₁.eq_hull_singleton (hC_sal.anti ρ₁.1.isFaceOf.le) hm₁ hne0).trans
         (ρ₂.eq_hull_singleton (hC_sal.anti ρ₂.1.isFaceOf.le) hm₂ hne0).symm)
  have : Finite (ToricRay τ) := ToricRay.finite_of_fg hτ.fg
  have : Finite (Option (ToricRay τ)) := inferInstance
  simpa [natCard_option] using Nat.card_le_card_of_injective f hinj

/-- Any vector `x ∈ coneSublattice i σ` that is primitive in `coneSublattice i σ` is primitive in
the ambient lattice `N`. -/
theorem isPrimitive_of_coneSublattice (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    {x : N} (hx : x ∈ coneSublattice i σ) (hprim : IsPrimitive (⟨x, hx⟩ : coneSublattice i σ)) :
    IsPrimitive x := by
  let _ := hi.free; by_cases hx0 : x = 0
  · subst hx0; exact (not_isPrimitive_zero (M := coneSublattice i σ) hprim).elim
  obtain ⟨d, w, hd, hw, hxw⟩ := exists_eq_zsmul_isPrimitive hx0
  have hw_mem : w ∈ coneSublattice i σ := mem_coneSublattice.2 <|
    ((hxw ▸ (by rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ,
      inv_smul_smul₀ (Int.cast_ne_zero.2 hd.ne')] : (d : ℝ)⁻¹ • i (d • w) = i w)).symm ▸
        Submodule.smul_mem _ _ (mem_coneSublattice.1 hx))
  lift d to ℕ using hd.le; rw [natCast_zsmul] at hxw
  obtain rfl := hprim.eq_one_of_eq_nsmul
    (Subtype.ext (by simpa using hxw) : (⟨x, hx⟩ : coneSublattice i σ) = d • ⟨w, hw_mem⟩)
  rw [one_nsmul] at hxw; exact hxw ▸ hw

private def toIntSubmoduleEquiv {M : Type*} [AddCommGroup M] (A : AddSubgroup M) :
    A.toIntSubmodule ≃ₗ[ℤ] A where
  toFun x := ⟨x.1, x.2⟩; invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- For any simplicial toric cone `σ`, its saturated sublattice `coneSublattice i σ` is
`ℤ`-linearly equivalent to `Fin (Nat.card (ToricRay σ)) → ℤ`. -/
theorem nonempty_coneSublattice_linearEquiv_fin (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsSimplicialCone i σ) :
    Nonempty (coneSublattice i σ ≃ₗ[ℤ] (Fin (Nat.card (ToricRay σ)) → ℤ)) := by
  let _ := hi.free; let _ := hi.finite
  obtain ⟨m, ⟨bSub⟩⟩ := Submodule.nonempty_basis_of_pid (Module.finBasis ℤ N)
    (coneSublattice i σ).toIntSubmodule
  let bC := bSub.map (toIntSubmoduleEquiv (coneSublattice i σ))
  have hm : m = Nat.card (ToricRay σ) := by
    rw [← hσ.finrank_coneSublattice hi, Module.finrank_eq_card_basis bC, Fintype.card_fin]
  exact ⟨bC.equivFun.trans (LinearEquiv.piCongrLeft ℤ (fun _ ↦ ℤ) (Fin.castOrderIso hm).toEquiv)⟩

/-- Joining `PointedCone.hull ℝ {i v}` (`i v ∈ σ`, `i v ∉ τ`) to a face `τ` of a simplicial toric
cone `σ` produces `Nat.card (ToricRay τ) + 1` rays, and when `v` is primitive its ray sublattice
is generated by `v` together with the primitive ray generators of `τ`. -/
theorem hull_singleton_sup_ray_card_and_sublattice (hi : IsIntegralLattice i)
    {σ τ : PointedCone ℝ V} (hσ : IsSimplicialCone i σ) (hτ : τ.IsFaceOf σ)
    {v : N} (hvσ : i v ∈ σ) (hvτ : i v ∉ τ)
    (hC : IsSimplicialCone i (PointedCone.hull ℝ {i v} ⊔ τ)) :
    Nat.card (ToricRay (PointedCone.hull ℝ {i v} ⊔ τ)) = Nat.card (ToricRay τ) + 1 ∧
      (IsPrimitive v → raySublattice hi hC.toIsToricCone =
        AddSubgroup.closure (insert v
          (Set.range (primitiveGenerator hi (hσ.of_isFaceOf hτ).toIsToricCone)))) := by
  obtain ⟨hw, hC_eq⟩ := hull_singleton_sup_option_basis hi hσ hτ hvσ hvτ
  let hτ_tor := (hσ.of_isFaceOf hτ).toIsToricCone; let uτ := primitiveGenerator hi hτ_tor
  let w : Option (ToricRay τ) → V := fun x ↦ Option.elim x (i v) (fun ν ↦ i (uτ ν))
  let e := toricRayEquivOfLinearIndependent w hw hC_eq
  have : Finite (ToricRay τ) := ToricRay.finite_of_fg hτ_tor.fg
  have : Finite (Option (ToricRay τ)) := inferInstance
  refine ⟨by rw [Nat.card_congr e, natCard_option], fun hv_prim ↦ ?_⟩
  have hgen (ρ : ToricRay (PointedCone.hull ℝ {i v} ⊔ τ)) :
      primitiveGenerator hi hC.toIsToricCone ρ = Option.elim (e ρ) v uτ := by
    have hm : w (e ρ) ∈ ρ :=
      (apply_mem_iff_toricRayEquivOfLinearIndependent w hw hC_eq ρ (e ρ)).2 rfl
    refine (IsPrimitiveGenerator.eq_primitiveGenerator (ρ := ρ) ?_ hi hC.toIsToricCone).symm
    cases hcase : e ρ with
    | none => exact isPrimitiveGenerator_iff.2 ⟨by simpa [w, hcase] using hm, hv_prim⟩
    | some ν =>
      exact isPrimitiveGenerator_iff.2
        ⟨by simpa [w, hcase] using hm, primitiveGenerator_isPrimitive hi hτ_tor ν⟩
  rw [raySublattice_def]; congr 1; ext x; simp only [Set.mem_range, Set.mem_insert_iff]
  refine ⟨fun ⟨ρ, hx⟩ ↦ ?_, ?_⟩
  · rw [← hx, hgen ρ]; cases e ρ with | none => exact Or.inl rfl | some ν => exact Or.inr ⟨ν, rfl⟩
  · rintro (rfl | ⟨ν, rfl⟩) <;> [exact ⟨e.symm none, by rw [hgen, Equiv.apply_symm_apply]; rfl⟩;
      exact ⟨e.symm (some ν), by rw [hgen, Equiv.apply_symm_apply]; rfl⟩]

/-- Omitting one ray `a₀` from the primitive ray generators of a simplicial toric cone `σ` cuts
out a facet `τ'` of `σ` with `Nat.card (ToricRay τ') + 1 = Nat.card (ToricRay σ)`. -/
theorem hull_omit_ray_face (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsSimplicialCone i σ) (a₀ : ToricRay σ) :
    let uσ := primitiveGenerator hi hσ.toIsToricCone
    let τ' := PointedCone.hull ℝ ((fun a ↦ i (uσ a)) '' {a : ToricRay σ | a ≠ a₀})
    ∃ hτ' : τ'.IsFaceOf σ, Set.range (ToricRay.faceEmbedding hτ') = {a : ToricRay σ | a ≠ a₀} ∧
      Nat.card (ToricRay τ') + 1 = Nat.card (ToricRay σ) := by
  classical
  let uσ := primitiveGenerator hi hσ.toIsToricCone
  let τ' := PointedCone.hull ℝ ((fun a ↦ i (uσ a)) '' {a : ToricRay σ | a ≠ a₀})
  have hσ_eq : σ = PointedCone.hull ℝ (Set.range (fun a : ToricRay σ ↦ i (uσ a))) := by
    rw [show Set.range (fun a : ToricRay σ ↦ i (uσ a)) = i '' Set.range uσ by ext x; simp [uσ]]
    exact (hσ.toIsToricCone.hull_primitiveGenerator hi).symm
  have hτ' : τ'.IsFaceOf σ :=
    PointedCone.isFaceOf_hull_image (hσ.linearIndependent_primitiveGenerator hi) hσ_eq {a | a ≠ a₀}
  have hrange : Set.range (ToricRay.faceEmbedding hτ') = {a : ToricRay σ | a ≠ a₀} := by
    rw [ToricRay.range_faceEmbedding hτ']; ext a; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    have ha_eq := a.eq_hull_singleton (hσ.salient.anti a.1.isFaceOf.le)
      (primitiveGenerator_mem hi hσ.toIsToricCone a)
      (by simpa using hi.injective.ne (primitiveGenerator_ne_zero hi hσ.toIsToricCone a))
    refine ⟨fun hle heq ↦ ?_, fun hne ↦ ha_eq ▸ Submodule.span_le.2 (Set.singleton_subset_iff.2
      (PointedCone.subset_hull ⟨a, hne, rfl⟩))⟩
    subst heq; have hu := hle (primitiveGenerator_mem hi hσ.toIsToricCone a)
    rw [PointedCone.apply_mem_hull_image_iff (hσ.linearIndependent_primitiveGenerator hi)] at hu
    exact hu rfl
  have : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
  have heqv : ToricRay τ' ≃ {a : ToricRay σ // a ≠ a₀} :=
    Equiv.ofBijective (fun ν ↦ ⟨ToricRay.faceEmbedding hτ' ν, by
      have hm : ToricRay.faceEmbedding hτ' ν ∈ Set.range (ToricRay.faceEmbedding hτ') := ⟨ν, rfl⟩
      rwa [hrange] at hm⟩)
      ⟨fun _ _ h ↦ (ToricRay.faceEmbedding hτ').injective (congrArg Subtype.val h),
       fun ⟨a, ha⟩ ↦ by
         have hm : a ∈ Set.range (ToricRay.faceEmbedding hτ') := by rwa [hrange]
         obtain ⟨ν, rfl⟩ := hm; exact ⟨ν, rfl⟩⟩
  refine ⟨hτ', hrange, ?_⟩
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simpa [Fintype.card_subtype_compl] using Nat.sub_add_cancel
    (show 1 ≤ Fintype.card (ToricRay σ) from Fintype.card_pos_iff.2 ⟨a₀⟩)

end ConeHelpers

end Toric

/-! ### 2. Stage 1: Simplicial refinement and star-subdivision stability on finite fans -/

namespace TauCeti.Toric.Fan

open TauCeti.Toric

section FanRefinement

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private lemma sum_eq_sum_comp_of_eq_zero {α β M : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid M] (f : α → β) (hf : Function.Injective f) (u : β → M)
    (hu : ∀ y, y ∉ Set.range f → u y = 0) : (∑ y : β, u y) = ∑ x : α, u (f x) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun y _ hy ↦
      hu y fun ⟨x, hx⟩ ↦ hy (Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx⟩),
    Finset.sum_image (fun _ _ _ _ h ↦ hf h)]

private lemma simplicial_step_ray_lt (Φ : Fan i) {σ₀ σ τ : PointedCone ℝ V}
    (hσ₀ : σ₀ ∈ Φ.cones) (hσ₀_ns : ¬ IsSimplicialCone i σ₀)
    (hmin : ∀ F ∈ Φ.cones, ¬ IsSimplicialCone i F →
      Nat.card (ToricRay σ₀) ≤ Nat.card (ToricRay F))
    (hσ : σ ∈ Φ.cones) (hτ : τ.IsFaceOf σ) {v₀ : N} (hv₀σ₀ : i v₀ ∈ σ₀)
    (hσ₀_le : ∀ F ∈ Φ.cones, i v₀ ∈ F → σ₀.IsFaceOf F) (hv₀σ : i v₀ ∈ σ) (hv₀τ : i v₀ ∉ τ) :
    Nat.card (ToricRay (PointedCone.hull ℝ {i v₀} ⊔ τ)) < Nat.card (ToricRay σ) := by
  classical
  have hσ₀σ : σ₀.IsFaceOf σ := hσ₀_le σ hσ hv₀σ
  have hv₀_ne : v₀ ≠ 0 := by rintro rfl; simp at hv₀τ
  have hC_le_tau := Toric.card_toricRay_hull_singleton_sup_le Φ.lattice
    (Φ.isToricCone (Φ.mem_of_isFaceOf hσ hτ)) (by simpa using Φ.lattice.injective.ne hv₀_ne)
    ((Φ.isToricCone hσ).salient.anti (sup_le (Submodule.span_le.2 (Set.singleton_subset_iff.2 hv₀σ))
      hτ.le))
  suffices hτ_lt : Nat.card (ToricRay τ) + 2 ≤ Nat.card (ToricRay σ) by omega
  let τ₀ := σ₀ ⊓ τ; have hτ_mem : τ ∈ Φ.cones := Φ.mem_of_isFaceOf hσ hτ
  have hτ₀σ₀ : τ₀.IsFaceOf σ₀ := Φ.inf_isFaceOf_left hσ₀ hτ_mem
  have hτ₀_mem : τ₀ ∈ Φ.cones := Φ.mem_of_isFaceOf hσ₀ hτ₀σ₀
  have hτ₀_ne : τ₀ ≠ σ₀ := fun h ↦ hv₀τ (h ▸ hv₀σ₀).2
  have hτ₀_lt := Toric.card_toricRay_lt_of_isFaceOf (Φ.isToricCone hσ₀).fg
    (Φ.isToricCone hσ₀).salient hτ₀σ₀ hτ₀_ne
  have hτ₀_simp : IsSimplicialCone i τ₀ := by
    by_contra hns; have := hmin τ₀ hτ₀_mem hns; omega
  obtain ⟨ν₁, -, hν₁⟩ := ToricRay.exists_mem_faceFinset_not_le_of_not_le
    (PointedCone.IsFaceOf.refl σ₀) (Φ.isToricCone hσ₀).fg (Φ.isToricCone hσ₀).salient
    (fun h ↦ hτ₀_ne (le_antisymm hτ₀σ₀.le h))
  by_contra hnot
  have : Finite (ToricRay σ) := ToricRay.finite_of_fg (Φ.isToricCone hσ).fg
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
  have : Finite (ToricRay τ) := ToricRay.finite_of_fg (Φ.isToricCone hτ_mem).fg
  let _ : Fintype (ToricRay τ) := Fintype.ofFinite (ToricRay τ)
  let Aτ : Finset (ToricRay σ) := Finset.univ.filter fun ρ ↦ ρ.toPointedCone ≤ τ
  have hAτ_eq : Aτ = Finset.univ.map (ToricRay.faceEmbedding hτ) := by
    ext ρ; simp only [Aτ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hle ↦ ?_, fun ⟨ν, h⟩ ↦ by
      rw [← h, ToricRay.toPointedCone_faceEmbedding]; exact ν.1.isFaceOf.le⟩
    have hm : ρ ∈ Set.range (ToricRay.faceEmbedding hτ) := by rwa [ToricRay.range_faceEmbedding hτ]
    obtain ⟨ν, rfl⟩ := hm; exact ⟨ν, rfl⟩
  have hdiff_le : (Finset.univ \ Aτ).card ≤ 1 := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Aτ)
    have h1 : Aτ.card = Nat.card (ToricRay τ) := by
      rw [hAτ_eq, Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card]
    have h2 : (Finset.univ : Finset (ToricRay σ)).card = Nat.card (ToricRay σ) := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    rw [h1, h2] at hsum; omega
  let ρ₁ := ToricRay.faceEmbedding hσ₀σ ν₁
  have hρ₁_diff : ρ₁ ∈ Finset.univ \ Aτ :=
    Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hm ↦ hν₁ <| by
      have hle := (Finset.mem_filter.1 hm).2; rw [ToricRay.toPointedCone_faceEmbedding] at hle
      exact le_inf ν₁.1.isFaceOf.le hle⟩
  have hall_le : ∀ ν : ToricRay σ₀, ν ≠ ν₁ → ν.toPointedCone ≤ τ₀ := fun ν hne ↦ by
    have hmem : ToricRay.faceEmbedding hσ₀σ ν ∈ Aτ := by
      by_contra hno; exact (fun h ↦ hne ((ToricRay.faceEmbedding hσ₀σ).injective h))
        (Finset.card_le_one.1 hdiff_le _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hno⟩) ρ₁ hρ₁_diff)
    have hle := (Finset.mem_filter.1 hmem).2; rw [ToricRay.toPointedCone_faceEmbedding] at hle
    exact le_inf ν.1.isFaceOf.le hle
  obtain ⟨f, -, hf0⟩ := hτ₀σ₀.exists_nonneg_linear_zero_iff (Φ.isToricCone hσ₀).fg
  let u₀ := primitiveGenerator Φ.lattice (Φ.isToricCone hσ₀)
  have hfν₁ : f (i (u₀ ν₁)) ≠ 0 := fun h0 ↦ hν₁ <| by
    have hu₁ := (hf0 (i (u₀ ν₁))
      (ν₁.1.isFaceOf.le (primitiveGenerator_mem Φ.lattice (Φ.isToricCone hσ₀) ν₁))).1 h0
    have hν₁_eq := ν₁.eq_hull_singleton ((Φ.isToricCone hσ₀).salient.anti ν₁.1.isFaceOf.le)
      (primitiveGenerator_mem Φ.lattice (Φ.isToricCone hσ₀) ν₁) (fun h ↦
        primitiveGenerator_ne_zero Φ.lattice (Φ.isToricCone hσ₀) ν₁
          (Φ.lattice.injective (by simpa using h)))
    exact hν₁_eq ▸ Submodule.span_le.2 (Set.singleton_subset_iff.2 hu₁)
  have hf_other : ∀ ν : ToricRay σ₀, ν ≠ ν₁ → f (i (u₀ ν)) = 0 := fun ν hne ↦
    (hf0 _ (hτ₀σ₀.le ((hall_le ν hne) (primitiveGenerator_mem Φ.lattice (Φ.isToricCone hσ₀) ν)))).2
      ((hall_le ν hne) (primitiveGenerator_mem Φ.lattice (Φ.isToricCone hσ₀) ν))
  have : Finite (ToricRay σ₀) := ToricRay.finite_of_fg (Φ.isToricCone hσ₀).fg
  let _ : Fintype (ToricRay σ₀) := Fintype.ofFinite (ToricRay σ₀)
  have : Finite (ToricRay τ₀) := ToricRay.finite_of_fg (Φ.isToricCone hτ₀_mem).fg
  let _ : Fintype (ToricRay τ₀) := Fintype.ofFinite (ToricRay τ₀)
  have hli : LinearIndependent ℝ fun ν : ToricRay σ₀ ↦ i (u₀ ν) := by
    rw [Fintype.linearIndependent_iff]; intro c hc ν
    have hc₁ : c ν₁ = 0 := by
      have hfc := congrArg f hc
      rw [map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ν₁)] at hfc
      have hsum0 : (∑ ν ∈ Finset.univ.erase ν₁, f (c ν • i (u₀ ν))) = 0 := Finset.sum_eq_zero
        fun ν hν ↦ by rw [map_smul, smul_eq_mul, hf_other ν (Finset.mem_erase.1 hν).1, mul_zero]
      rw [hsum0, add_zero, map_smul, smul_eq_mul, map_zero] at hfc
      exact (mul_eq_zero.1 hfc).resolve_right hfν₁
    by_cases hνeq : ν = ν₁
    · exact hνeq ▸ hc₁
    · have hc_rest : (∑ ν' : ToricRay τ₀, c (ToricRay.faceEmbedding hτ₀σ₀ ν') •
          i (primitiveGenerator Φ.lattice (Φ.isToricCone hτ₀_mem) ν')) = 0 := by
        have h1 : (∑ x : ToricRay σ₀, c x • i (u₀ x)) =
            ∑ ν' : ToricRay τ₀, c (ToricRay.faceEmbedding hτ₀σ₀ ν') •
              i (u₀ (ToricRay.faceEmbedding hτ₀σ₀ ν')) :=
          sum_eq_sum_comp_of_eq_zero (ToricRay.faceEmbedding hτ₀σ₀)
            (ToricRay.faceEmbedding hτ₀σ₀).injective _ fun x hx ↦ by
              have hxeq : x = ν₁ := by
                by_contra hne; apply hx
                rw [ToricRay.range_faceEmbedding hτ₀σ₀]; exact hall_le x hne
              rw [hxeq, hc₁, zero_smul]
        rw [hc] at h1
        exact (Finset.sum_congr rfl fun ν' _ ↦ by
          dsimp only [u₀]; rw [primitiveGenerator_faceEmbedding]).trans h1.symm
      have hm : ν ∈ Set.range (ToricRay.faceEmbedding hτ₀σ₀) := by
        rw [ToricRay.range_faceEmbedding hτ₀σ₀]; exact hall_le ν hνeq
      obtain ⟨ν', rfl⟩ := hm
      exact (Fintype.linearIndependent_iff.1 (hτ₀_simp.linearIndependent_primitiveGenerator
        Φ.lattice)) _ hc_rest ν'
  exact hσ₀_ns ((isSimplicialCone_iff_linearIndependent_primitiveGenerator Φ.lattice).2
    ⟨Φ.isToricCone hσ₀, hli⟩)

private lemma dershowitzManna_nonSimplicial_starSubdivisionAt {Φ : Fan i}
    (P : PointedCone ℝ V → Prop) [DecidablePred P] (score : PointedCone ℝ V → ℕ)
    {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones) (hP₀ : P σ₀) {v : N} (hvσ₀ : i v ∈ σ₀)
    (hstep : ∀ C ∈ (Φ.starSubdivisionAt v).cones, P C → ¬ (C ∈ Φ.cones ∧ i v ∉ C) →
      ∃ σ ∈ Φ.cones, P σ ∧ i v ∈ σ ∧ score C < score σ) :
    Multiset.IsDershowitzMannaLT
      (((Φ.starSubdivisionAt v).finite_cones.toFinset.filter P).val.map score)
      ((Φ.finite_cones.toFinset.filter P).val.map score) := by
  classical
  let Φ' := Φ.starSubdivisionAt v; let F := Φ.finite_cones.toFinset.filter P
  let F' := Φ'.finite_cones.toFinset.filter P
  let F_kept := F.filter fun σ ↦ i v ∉ σ; let F_rem := F.filter fun σ ↦ i v ∈ σ
  have hF_eq : F = F_kept.disjUnion F_rem (Finset.disjoint_filter.2 fun _ _ h₁ h₂ ↦ h₁ h₂) := by
    ext σ; simp only [F_kept, F_rem, Finset.mem_disjUnion, Finset.mem_filter]; tauto
  have hkept_sub : F_kept ⊆ F' := fun C hC ↦ by
    simp only [F_kept, F, F', Finset.mem_filter, Set.Finite.mem_toFinset] at hC ⊢
    exact ⟨Φ.mem_starSubdivisionAt_cones_of_notMem v hC.1.1 hC.2, hC.1.2⟩
  have hF'_eq : F' = F_kept.disjUnion (F' \ F_kept)
      (Finset.disjoint_left.2 fun _ h₁ h₂ ↦ (Finset.mem_sdiff.1 h₂).2 h₁) := by
    ext C; simp only [Finset.mem_disjUnion, Finset.mem_sdiff]
    exact ⟨fun hC ↦ if hCk : C ∈ F_kept then Or.inl hCk else Or.inr ⟨hC, hCk⟩,
      fun h ↦ h.elim (fun hCk ↦ hkept_sub hCk) (fun hC ↦ hC.1)⟩
  refine ⟨F_kept.val.map score, (F' \ F_kept).val.map score, F_rem.val.map score, ?_, ?_, ?_, ?_⟩
  · change F_rem.val.map score ≠ 0
    rw [← Multiset.card_pos, Multiset.card_map, Finset.card_val, Finset.card_pos]
    exact ⟨σ₀, Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨(Φ.finite_cones.mem_toFinset).2 hσ₀, hP₀⟩, hvσ₀⟩⟩
  · conv_lhs => change F'.val.map score; rw [hF'_eq, Finset.disjUnion_val, Multiset.map_add]
  · conv_lhs => change F.val.map score; rw [hF_eq, Finset.disjUnion_val, Multiset.map_add]
  · intro y hy; obtain ⟨C, hC_val, rfl⟩ := Multiset.mem_map.1 hy
    have hC_diff := Finset.mem_sdiff.1 hC_val
    have hC_cones := (Φ'.finite_cones.mem_toFinset).1 (Finset.mem_filter.1 hC_diff.1).1
    have hPC := (Finset.mem_filter.1 hC_diff.1).2
    have hnot : ¬ (C ∈ Φ.cones ∧ i v ∉ C) := fun ⟨hCΦ, hvC⟩ ↦ hC_diff.2 <| Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨(Φ.finite_cones.mem_toFinset).2 hCΦ, hPC⟩, hvC⟩
    obtain ⟨σ, hσ, hPσ, hvσ, hlt⟩ := hstep C hC_cones hPC hnot
    exact ⟨score σ, Multiset.mem_map.2 ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨(Φ.finite_cones.mem_toFinset).2 hσ, hPσ⟩, hvσ⟩, rfl⟩, hlt⟩

/-- **Stage 1 (Simplicial Refinement)**: every finite toric fan `Φ` in an integral lattice admits
a simplicial subdivision `Ψ`. -/
theorem exists_isSimplicial_isSubdivision (Φ : Fan i) :
    ∃ Ψ : Fan i, Ψ.IsSubdivision Φ ∧ Ψ.IsSimplicial := by
  classical
  let score : PointedCone ℝ V → ℕ := fun σ ↦ Nat.card (ToricRay σ)
  let P : PointedCone ℝ V → Prop := fun σ ↦ ¬ IsSimplicialCone i σ
  let nonSimpM : Fan i → Multiset ℕ := fun Φ ↦ (Φ.finite_cones.toFinset.filter P).val.map score
  let Motive : Multiset ℕ → Prop := fun M ↦
    ∀ Φ : Fan i, nonSimpM Φ = M → ∃ Ψ : Fan i, Ψ.IsSubdivision Φ ∧ Ψ.IsSimplicial
  suffices h : ∀ M, Motive M from h (nonSimpM Φ) Φ rfl
  intro M; refine WellFounded.induction (Multiset.wellFounded_isDershowitzMannaLT (α := ℕ)) M ?_
  intro M ih Φ hM
  by_cases hsimp : Φ.IsSimplicial
  · exact ⟨Φ, Fan.IsSubdivision.refl Φ, hsimp⟩
  have hne : (Φ.finite_cones.toFinset.filter P).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hsimp; rw [Fan.isSimplicial_iff]
    intro σ hσ; by_contra hns
    exact Finset.notMem_empty σ
      (hemp ▸ Finset.mem_filter.2 ⟨(Φ.finite_cones.mem_toFinset).2 hσ, hns⟩)
  obtain ⟨σ₀, hσ₀_mem, hσ₀_min⟩ := (Φ.finite_cones.toFinset.filter P).exists_min_image score hne
  have hσ₀ : σ₀ ∈ Φ.cones := (Φ.finite_cones.mem_toFinset).1 (Finset.mem_filter.1 hσ₀_mem).1
  have hσ₀_ns : ¬ IsSimplicialCone i σ₀ := (Finset.mem_filter.1 hσ₀_mem).2
  have hmin : ∀ F ∈ Φ.cones, ¬ IsSimplicialCone i F → score σ₀ ≤ score F := fun F hF hF_ns ↦
    hσ₀_min F (Finset.mem_filter.2 ⟨(Φ.finite_cones.mem_toFinset).2 hF, hF_ns⟩)
  let Rσ₀ := ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ₀) (Φ.isToricCone hσ₀).fg
  let v₀ : N := ∑ ρ ∈ Rσ₀, primitiveGenerator Φ.lattice (Φ.isToricCone hσ₀) ρ
  have hv₀σ₀ : i v₀ ∈ σ₀ := by
    dsimp [v₀]; rw [map_sum]
    exact Submodule.sum_mem _ fun ρ _ ↦ ρ.1.isFaceOf.le (primitiveGenerator_mem Φ.lattice _ ρ)
  have hv₀_ne : v₀ ≠ 0 := by
    obtain ⟨ρ₀⟩ := ToricRay.nonempty_of_ne_bot (Φ.isToricCone hσ₀).fg
      (Φ.isToricCone hσ₀).salient (fun h ↦ hσ₀_ns (h ▸ isSimplicialCone_bot i))
    intro hv₀0; have hiv₀0 : i v₀ = 0 := by simp [hv₀0]
    dsimp [v₀] at hiv₀0
    rw [map_sum, ← Finset.add_sum_erase Rσ₀ _ ((ToricRay.mem_faceFinset _ _).2 ρ₀.1.isFaceOf.le)]
      at hiv₀0
    exact (Φ.isToricCone hσ₀).salient _ (ρ₀.1.isFaceOf.le (primitiveGenerator_mem Φ.lattice _ ρ₀))
      (fun h0 ↦ primitiveGenerator_ne_zero Φ.lattice _ ρ₀ (Φ.lattice.injective (by simpa using h0)))
      (by rw [eq_neg_of_add_eq_zero_left hiv₀0, neg_neg]
          exact Submodule.sum_mem _ fun ρ _ ↦
            ρ.1.isFaceOf.le (primitiveGenerator_mem Φ.lattice _ ρ))
  have hσ₀_le : ∀ F ∈ Φ.cones, i v₀ ∈ F → σ₀.IsFaceOf F := fun F hF hv₀F ↦
    Φ.isFaceOf_of_le hF hσ₀ (((Φ.isToricCone hσ₀).le_of_isFaceOf_of_sum_primitiveGenerator_mem
      Φ.lattice (Φ.inf_isFaceOf_left hσ₀ hF) ⟨hv₀σ₀, hv₀F⟩).trans inf_le_right)
  have hDM := dershowitzManna_nonSimplicial_starSubdivisionAt P score hσ₀ hσ₀_ns hv₀σ₀
    fun C hC _ hnot ↦ by
      rcases (Φ.mem_starSubdivisionAt_cones v₀).1 hC with
        ⟨hCΦ, hv₀C⟩ | ⟨σ, hσ, hv₀σ, τ, hτ, hv₀τ, rfl⟩
      · exact (hnot ⟨hCΦ, hv₀C⟩).elim
      · exact ⟨σ, hσ, fun hσs ↦ hσ₀_ns (hσs.of_isFaceOf (hσ₀_le σ hσ hv₀σ)), hv₀σ,
          simplicial_step_ray_lt Φ hσ₀ hσ₀_ns hmin hσ hτ hv₀σ₀ hσ₀_le hv₀σ hv₀τ⟩
  subst hM
  obtain ⟨Ψ, hΨΦ', hΨ_simp⟩ :=
    ih (nonSimpM (Φ.starSubdivisionAt v₀)) (by convert hDM) (Φ.starSubdivisionAt v₀) rfl
  exact ⟨Ψ, hΨΦ'.trans (Φ.starSubdivisionAt_isSubdivision hv₀_ne), hΨ_simp⟩

/-- Star subdivision preserves simpliciality of any finite fan `Φ`. -/
theorem IsSimplicial.starSubdivisionAt {Φ : Fan i} (hΦ : Φ.IsSimplicial) (v : N) :
    (Φ.starSubdivisionAt v).IsSimplicial := by
  rw [Fan.isSimplicial_iff] at hΦ ⊢; intro C hC
  rcases (Φ.mem_starSubdivisionAt_cones v).1 hC with ⟨hCΦ, -⟩ | ⟨σ, hσ, hvσ, τ, hτ, hvτ, rfl⟩
  · exact hΦ C hCΦ
  · exact Toric.isSimplicialCone_hull_singleton_sup Φ.lattice (hΦ σ hσ) hτ hvσ hvτ

end FanRefinement

end TauCeti.Toric.Fan

/-! ### 3. Rank-3 non-simplicial square pyramid refinement witnesses -/

namespace Toric

open TauCeti.Toric

section PyramidWitness

/-- Explicit facet-inequality characterization of `squarePyramidCone` in `ℝ³`. -/
theorem mem_squarePyramidCone_iff {x : Fin 3 → ℝ} :
    x ∈ squarePyramidCone ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ≤ x 2 ∧ x 1 ≤ x 2 := by
  rw [squarePyramidCone_def]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl | rfl <;> norm_num
    | zero => norm_num
    | add a b _ _ ha hb =>
      simp only [Pi.add_apply]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    | smul r a _ ha =>
      have hr : (0 : ℝ) ≤ r := r.2
      simp only [← Nonneg.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg hr ha.1, mul_nonneg hr ha.2.1, by nlinarith, by nlinarith⟩
  · rintro ⟨h0, h1, h02, h12⟩
    rcases le_total (x 0) (x 1) with h01 | h10
    · let c₀ : Nonneg ℝ := ⟨x 2 - x 1, by linarith⟩
      let c₁ : Nonneg ℝ := ⟨x 1 - x 0, by linarith⟩
      let c₂ : Nonneg ℝ := ⟨x 0, h0⟩
      have hx_eq : x = c₀ • (![0, 0, 1] : Fin 3 → ℝ) + c₁ • ![0, 1, 1] + c₂ • ![1, 1, 1] := by
        ext j; fin_cases j
        · simp [c₀, c₁, c₂, ← Nonneg.coe_smul]
        · simp [c₀, c₁, c₂, ← Nonneg.coe_smul]
        · simp [c₀, c₁, c₂, ← Nonneg.coe_smul]
      rw [hx_eq]
      exact add_mem (add_mem (PointedCone.smul_mem _ c₀.2 (PointedCone.subset_hull (by simp)))
        (PointedCone.smul_mem _ c₁.2 (PointedCone.subset_hull (by simp))))
        (PointedCone.smul_mem _ c₂.2 (PointedCone.subset_hull (by simp)))
    · let c₀ : Nonneg ℝ := ⟨x 2 - x 0, by linarith⟩
      let c₁ : Nonneg ℝ := ⟨x 0 - x 1, by linarith⟩
      let c₂ : Nonneg ℝ := ⟨x 1, h1⟩
      have hx_eq : x = c₀ • (![0, 0, 1] : Fin 3 → ℝ) + c₁ • ![1, 0, 1] + c₂ • ![1, 1, 1] := by
        ext j; fin_cases j
        · simp [c₀, c₁, c₂, ← Nonneg.coe_smul]
        · simp [c₀, c₁, c₂, ← Nonneg.coe_smul]
        · simp [c₀, c₁, c₂, ← Nonneg.coe_smul]
      rw [hx_eq]
      exact add_mem (add_mem (PointedCone.smul_mem _ c₀.2 (PointedCone.subset_hull (by simp)))
        (PointedCone.smul_mem _ c₁.2 (PointedCone.subset_hull (by simp))))
        (PointedCone.smul_mem _ c₂.2 (PointedCone.subset_hull (by simp)))

private lemma isSimplicialCone_hull_triple_int {u v w : Fin 3 → ℤ}
    (hli : LinearIndependent ℝ ![(Int.castAddHom ℝ).compLeft (Fin 3) u,
      (Int.castAddHom ℝ).compLeft (Fin 3) v, (Int.castAddHom ℝ).compLeft (Fin 3) w]) :
    IsSimplicialCone ((Int.castAddHom ℝ).compLeft (Fin 3))
      (PointedCone.hull ℝ (Set.range ![(Int.castAddHom ℝ).compLeft (Fin 3) u,
        (Int.castAddHom ℝ).compLeft (Fin 3) v, (Int.castAddHom ℝ).compLeft (Fin 3) w])) := by
  let i₃ := (Int.castAddHom ℝ).compLeft (Fin 3)
  let g : Fin 3 → Fin 3 → ℝ := ![i₃ u, i₃ v, i₃ w]
  have hrat : IsLatticeRational i₃ (PointedCone.hull ℝ (Set.range g)) := by
    refine isLatticeRational_iff.2 ⟨{u, v, w}, ?_⟩
    congr 1; ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro ⟨k, hk⟩; rw [← hk]; fin_cases k <;> simp [g]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  exact ⟨⟨hrat, PointedCone.salient_hull_range hli⟩,
    ⟨Set.range g, Set.finite_range g, (linearIndepOn_id_range_iff hli.injective).2 hli, rfl⟩⟩

private lemma linearIndependent_triple_fin3 {a b c : Fin 3 → ℝ}
    (hdet : a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
      a 2 * (b 0 * c 1 - b 1 * c 0) ≠ 0) :
    LinearIndependent ℝ ![a, b, c] := by
  let d := a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)
  rw [Fintype.linearIndependent_iff]; intro t ht
  have h0 : t 0 * a 0 + t 1 * b 0 + t 2 * c 0 = 0 := by
    simpa [Fin.sum_univ_three] using congrFun ht 0
  have h1 : t 0 * a 1 + t 1 * b 1 + t 2 * c 1 = 0 := by
    simpa [Fin.sum_univ_three] using congrFun ht 1
  have h2 : t 0 * a 2 + t 1 * b 2 + t 2 * c 2 = 0 := by
    simpa [Fin.sum_univ_three] using congrFun ht 2
  have ht0 : t 0 = 0 := (mul_eq_zero.1 (show t 0 * d = 0 by
    dsimp [d]
    linear_combination (b 1 * c 2 - b 2 * c 1) * h0 - (b 0 * c 2 - b 2 * c 0) * h1 +
      (b 0 * c 1 - b 1 * c 0) * h2)).resolve_right hdet
  have ht1 : t 1 = 0 := (mul_eq_zero.1 (show t 1 * d = 0 by
    dsimp [d]
    linear_combination -(a 1 * c 2 - a 2 * c 1) * h0 + (a 0 * c 2 - a 2 * c 0) * h1 -
      (a 0 * c 1 - a 1 * c 0) * h2)).resolve_right hdet
  have ht2 : t 2 = 0 := (mul_eq_zero.1 (show t 2 * d = 0 by
    dsimp [d]
    linear_combination (a 1 * b 2 - a 2 * b 1) * h0 - (a 0 * b 2 - a 2 * b 0) * h1 +
      (a 0 * b 1 - a 1 * b 0) * h2)).resolve_right hdet
  intro k; fin_cases k <;> assumption

/-- **Explicit rank-3 simplicial refinement witness**: star-subdividing the non-simplicial
`squarePyramidCone` at `(1, 1, 2)` produces a simplicial subdivision. -/
theorem squarePyramidCone_starSubdivisionAt_isSubdivision_and_isSimplicial :
    let Φ := Fan.ofCone (isIntegralLattice_intCast 3) isToricCone_squarePyramidCone
    let Ψ := Φ.starSubdivisionAt ![1, 1, 2]
    ¬ Φ.IsSimplicial ∧ Ψ.IsSubdivision Φ ∧ Ψ.IsSimplicial := by
  let i₃ := (Int.castAddHom ℝ).compLeft (Fin 3); let hi₃ := isIntegralLattice_intCast 3
  let Φ := Fan.ofCone hi₃ isToricCone_squarePyramidCone; let v : Fin 3 → ℤ := ![1, 1, 2]
  refine ⟨not_isSimplicial_ofCone_squarePyramidCone,
    Φ.starSubdivisionAt_isSubdivision (fun h ↦ by simpa [v] using congrFun h 0), ?_⟩
  let p (j : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  let g : Fin 4 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ
    | 0 => p 0
    | 1 => p 1
    | 2 => p 2 - p 0
    | 3 => p 2 - p 1
  have hg_mem (x : Fin 3 → ℝ) : x ∈ squarePyramidCone ↔ ∀ k : Fin 4, 0 ≤ g k x := by
    rw [mem_squarePyramidCone_iff]
    refine ⟨fun ⟨h0, h1, h02, h12⟩ k ↦ ?_, fun h ↦ ?_⟩
    · fin_cases k <;> simp [g, p] <;> linarith
    · have h0 : 0 ≤ x 0 := h 0
      have h1 : 0 ≤ x 1 := h 1
      have h2 : 0 ≤ x 2 - x 0 := h 2
      have h3 : 0 ≤ x 2 - x 1 := h 3
      exact ⟨h0, h1, by linarith, by linarith⟩
  have hgv (k : Fin 4) : g k (i₃ v) = 1 := by
    fin_cases k <;> norm_num [g, p, i₃, v, AddMonoidHom.compLeft_apply]
  have hv_in : i₃ v ∈ squarePyramidCone := (hg_mem _).2 fun k ↦ by rw [hgv k]; norm_num
  let τ : Fin 4 → PointedCone ℝ (Fin 3 → ℝ) :=
    fun k ↦ squarePyramidCone ⊓ PointedCone.ofSubmodule (LinearMap.ker (g k))
  have hτ_face (k : Fin 4) : (τ k).IsFaceOf squarePyramidCone :=
    PointedCone.isFaceOf_inf_ker fun x hx ↦ (hg_mem x).1 hx k
  have hdom : ∀ F : PointedCone ℝ (Fin 3 → ℝ), F.IsFaceOf squarePyramidCone → i₃ v ∉ F →
      ∃ k : Fin 4, F ≤ τ k := fun F hF hvF ↦ by
    by_contra hnot; push Not at hnot
    have hex : ∀ k : Fin 4, ∃ x ∈ F, 0 < g k x := fun k ↦ by
      by_contra hall; push Not at hall
      exact hnot k fun x hx ↦ ⟨hF.le hx, le_antisymm (hall x hx) ((hg_mem x).1 (hF.le hx) k)⟩
    choose xk hxkF hxkg using hex
    let s : Fin 3 → ℝ := ∑ m : Fin 4, xk m
    have hsF : s ∈ F := Submodule.sum_mem F fun m _ ↦ hxkF m
    have hgs_pos : ∀ k : Fin 4, 0 < g k s := fun k ↦ by
      dsimp only [s]; rw [map_sum]
      exact Finset.sum_pos' (fun m _ ↦ (hg_mem _).1 (hF.le (hxkF m)) k)
        ⟨k, Finset.mem_univ k, hxkg k⟩
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k : Fin 4 ↦ g k s
    have hc_pos : 0 < c := (Finset.lt_inf'_iff _).2 fun k _ ↦ hgs_pos k
    have hrem : s - c • i₃ v ∈ squarePyramidCone := (hg_mem _).2 fun k ↦ by
      rw [map_sub, map_smul, smul_eq_mul, hgv k, mul_one, sub_nonneg]
      exact Finset.inf'_le _ (Finset.mem_univ k)
    exact hvF (hF.mem_of_smul_add_mem hv_in hrem hc_pos (by rw [add_sub_cancel]; exact hsF))
  let pairZ : Fin 4 → Fin 2 → Fin 3 → ℤ :=
    ![![![0, 0, 1], ![0, 1, 1]], ![![0, 0, 1], ![1, 0, 1]],
      ![![1, 0, 1], ![1, 1, 1]], ![![0, 1, 1], ![1, 1, 1]]]
  have hτ_le (k : Fin 4) :
      τ k ≤ PointedCone.hull ℝ (Set.range ![i₃ v, i₃ (pairZ k 0), i₃ (pairZ k 1)]) := by
    intro x hx
    obtain ⟨hxP, hxk⟩ := Submodule.mem_inf.1 hx
    rw [PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker] at hxk
    obtain ⟨h0, h1, h02, h12⟩ := mem_squarePyramidCone_iff.1 hxP
    have hmem1 : i₃ (pairZ k 0) ∈
        PointedCone.hull ℝ (Set.range ![i₃ v, i₃ (pairZ k 0), i₃ (pairZ k 1)]) :=
      PointedCone.subset_hull ⟨1, rfl⟩
    have hmem2 : i₃ (pairZ k 1) ∈
        PointedCone.hull ℝ (Set.range ![i₃ v, i₃ (pairZ k 0), i₃ (pairZ k 1)]) :=
      PointedCone.subset_hull ⟨2, rfl⟩
    fin_cases k
    · change x 0 = 0 at hxk
      let c₀ : Nonneg ℝ := ⟨x 2 - x 1, by linarith⟩; let c₁ : Nonneg ℝ := ⟨x 1, h1⟩
      have heq : x = c₀ • i₃ (pairZ 0 0) + c₁ • i₃ (pairZ 0 1) := by
        ext j; fin_cases j
        · simp [c₀, c₁, pairZ, i₃, ← Nonneg.coe_smul, AddMonoidHom.compLeft_apply, hxk]
        · simp [c₀, c₁, pairZ, i₃, ← Nonneg.coe_smul, AddMonoidHom.compLeft_apply]
        · simp [c₀, c₁, pairZ, i₃, ← Nonneg.coe_smul, AddMonoidHom.compLeft_apply]
      rw [heq]; exact add_mem (PointedCone.smul_mem _ c₀.2 hmem1)
        (PointedCone.smul_mem _ c₁.2 hmem2)
    · change x 1 = 0 at hxk
      let c₀ : Nonneg ℝ := ⟨x 2 - x 0, by linarith⟩; let c₁ : Nonneg ℝ := ⟨x 0, h0⟩
      have heq : x = c₀ • i₃ (pairZ 1 0) + c₁ • i₃ (pairZ 1 1) := by
        ext j; fin_cases j
        · simp [c₀, c₁, pairZ, i₃, ← Nonneg.coe_smul, AddMonoidHom.compLeft_apply]
        · simp [c₀, c₁, pairZ, i₃, ← Nonneg.coe_smul, AddMonoidHom.compLeft_apply, hxk]
        · simp [c₀, c₁, pairZ, i₃, ← Nonneg.coe_smul, AddMonoidHom.compLeft_apply]
      rw [heq]; exact add_mem (PointedCone.smul_mem _ c₀.2 hmem1)
        (PointedCone.smul_mem _ c₁.2 hmem2)
    · change x 2 - x 0 = 0 at hxk
      let c₀ : Nonneg ℝ := ⟨x 2 - x 1, by linarith⟩; let c₁ : Nonneg ℝ := ⟨x 1, h1⟩
      have heq : x = c₀ • i₃ (pairZ 2 0) + c₁ • i₃ (pairZ 2 1) := by
        ext j; fin_cases j
        · simp [c₀, c₁, pairZ, i₃, ← Nonneg.coe_smul, AddMonoidHom.compLeft_apply]; linarith
        · simp [c₀, c₁, pairZ, i₃, ← Nonneg.coe_smul, AddMonoidHom.compLeft_apply]
        · simp [c₀, c₁, pairZ, i₃, ← Nonneg.coe_smul, AddMonoidHom.compLeft_apply]
      rw [heq]; exact add_mem (PointedCone.smul_mem _ c₀.2 hmem1)
        (PointedCone.smul_mem _ c₁.2 hmem2)
    · change x 2 - x 1 = 0 at hxk
      let c₀ : Nonneg ℝ := ⟨x 2 - x 0, by linarith⟩; let c₁ : Nonneg ℝ := ⟨x 0, h0⟩
      have heq : x = c₀ • i₃ (pairZ 3 0) + c₁ • i₃ (pairZ 3 1) := by
        ext j; fin_cases j
        · simp [c₀, c₁, pairZ, i₃, ← Nonneg.coe_smul, AddMonoidHom.compLeft_apply]
        · simp [c₀, c₁, pairZ, i₃, ← Nonneg.coe_smul, AddMonoidHom.compLeft_apply]; linarith
        · simp [c₀, c₁, pairZ, i₃, ← Nonneg.coe_smul, AddMonoidHom.compLeft_apply]
      rw [heq]; exact add_mem (PointedCone.smul_mem _ c₀.2 hmem1)
        (PointedCone.smul_mem _ c₁.2 hmem2)
  have hCk_simp (k : Fin 4) :
      IsSimplicialCone i₃
        (PointedCone.hull ℝ (Set.range ![i₃ v, i₃ (pairZ k 0), i₃ (pairZ k 1)])) := by
    refine isSimplicialCone_hull_triple_int (linearIndependent_triple_fin3 ?_)
    fin_cases k <;> norm_num [v, pairZ, i₃, AddMonoidHom.compLeft_apply]
  have hCk_le (k : Fin 4) :
      PointedCone.hull ℝ (Set.range ![i₃ v, i₃ (pairZ k 0), i₃ (pairZ k 1)]) ≤
        squarePyramidCone := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨m, rfl⟩
    fin_cases m
    · exact hv_in
    · fin_cases k <;>
        exact mem_squarePyramidCone_iff.2 (by norm_num [pairZ, i₃, AddMonoidHom.compLeft_apply])
    · fin_cases k <;>
        exact mem_squarePyramidCone_iff.2 (by norm_num [pairZ, i₃, AddMonoidHom.compLeft_apply])
  have hτ_simp (k : Fin 4) : IsSimplicialCone i₃ (τ k) := by
    have hface_Ck : (τ k).IsFaceOf
        (PointedCone.hull ℝ (Set.range ![i₃ v, i₃ (pairZ k 0), i₃ (pairZ k 1)])) := by
      have h1 := (hτ_face k).inf_of_le (hCk_le k)
      rwa [inf_eq_right.2 (hτ_le k)] at h1
    exact (hCk_simp k).of_isFaceOf hface_Ck
  rw [Fan.isSimplicial_iff]; intro C hC
  rcases (Φ.mem_starSubdivisionAt_cones v).1 hC with ⟨hCΦ, hvC⟩ | ⟨σ', hσ', -, F, hF, hvF, rfl⟩
  · obtain ⟨k, hk⟩ := hdom C ((Fan.mem_ofCone_cones hi₃ _).1 hCΦ) hvC
    exact (hτ_simp k).of_isFaceOf
      ((PointedCone.IsFaceOf.isFaceOf_iff_le ((Fan.mem_ofCone_cones hi₃ _).1 hCΦ) (hτ_face k)).2 hk)
  · have hF_pyr : F.IsFaceOf squarePyramidCone := hF.trans ((Fan.mem_ofCone_cones hi₃ _).1 hσ')
    obtain ⟨k, hk⟩ := hdom F hF_pyr hvF
    have hF_Ck : F.IsFaceOf
        (PointedCone.hull ℝ (Set.range ![i₃ v, i₃ (pairZ k 0), i₃ (pairZ k 1)])) := by
      have h1 := hF_pyr.inf_of_le (hCk_le k)
      rwa [inf_eq_right.2 (hk.trans (hτ_le k))] at h1
    exact isSimplicialCone_hull_singleton_sup hi₃ (hCk_simp k) hF_Ck
      (PointedCone.subset_hull ⟨0, rfl⟩) hvF

/-- **Stage 1 non-simplicial witness**: `squarePyramidCone` is not simplicial, and
`Fan.exists_isSimplicial_isSubdivision` produces a simplicial subdivision of its face fan. -/
theorem squarePyramidCone_exists_isSimplicial_isSubdivision :
    let Φ := Fan.ofCone (isIntegralLattice_intCast 3) isToricCone_squarePyramidCone
    ¬ Φ.IsSimplicial ∧
      ∃ Ψ : Fan ((Int.castAddHom ℝ).compLeft (Fin 3)),
        Ψ.IsSubdivision Φ ∧ Ψ.IsSimplicial :=
  ⟨not_isSimplicial_ofCone_squarePyramidCone,
   (Fan.ofCone (isIntegralLattice_intCast 3)
     isToricCone_squarePyramidCone).exists_isSimplicial_isSubdivision⟩

end PyramidWitness

end Toric
