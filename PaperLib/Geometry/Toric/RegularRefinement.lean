module

public import PaperLib.Geometry.Toric.SimplicialRefinement

import PaperLib.Geometry.Toric.FultonSubdivision
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Regular Refinements of Arbitrary Rational Polyhedral Fans

Every finite toric fan `Φ : Fan i` in an integral lattice `(N, V, i)` admits a regular
subdivision `Ψ : Fan i` (`Ψ.IsSubdivision Φ` and `Ψ.IsRegular`), proved under standard Lean
axioms:

1. **Multiplicity divisibility & integral bases (`Toric.*`)**: multiplicity divides along faces of
   simplicial cones (`Toric.coneMultiplicity_dvd_of_isFaceOf`), and a regular cone with
   `finrank ℤ N` rays has generators forming a `ℤ`-basis
   (`Toric.exists_basis_primitiveGenerator_of_card_eq`).
2. **Simplicial & general regular refinement (`TauCeti.Toric.Fan.*`)**: star-subdividing at a
   primitive fundamental-parallelepiped point of a minimal non-regular cone decreases
   multiplicities `> 1` in `Multiset.IsDershowitzMannaLT`
   (`Fan.IsSimplicial.exists_isRegular_isSubdivision`), yielding
   `Fan.exists_isRegular_isSubdivision`.
3. **Maximal cones & orthants (`TauCeti.Toric.Fan.*`)**: maximal cones in fans with
   `Φ.support ⊆ closure (interior Φ.support)` span `V`; regular maximal cones on the positive
   orthant have `n` rays forming a `ℤ`-basis (`Fan.IsRegular.card_toricRay_eq_of_isMaximal`,
   `Fan.IsRegular.exists_basis_primitiveGenerator_of_isMaximal`).
4. **Witnesses (`Toric.*`)**: regular subdivisions of `quadricCone`, `singularQuadricCone`, and
   `squarePyramidCone`, plus an orthant basis witness on `positiveQuadrantCone`.

## Main declarations

- `Toric.coneMultiplicity_dvd_of_isFaceOf`, `Toric.exists_basis_primitiveGenerator_of_card_eq`.
- `TauCeti.Toric.Fan.IsSimplicial.exists_isRegular_isSubdivision`,
  `TauCeti.Toric.Fan.exists_isRegular_isSubdivision`.
- `TauCeti.Toric.Fan.finrank_span_eq_of_maximal_of_subset_closure_interior`,
  `TauCeti.Toric.Fan.finrank_span_eq_of_maximal_of_convex_interior_nonempty`,
  `TauCeti.Toric.Fan.finrank_span_eq_of_maximal_of_isComplete`,
  `TauCeti.Toric.Fan.finrank_span_eq_of_isMaximal_of_support_eq_orthant`,
  `TauCeti.Toric.Fan.IsRegular.card_toricRay_eq_of_isMaximal`,
  `TauCeti.Toric.Fan.IsRegular.exists_basis_primitiveGenerator_of_isMaximal`.
- `Toric.quadricCone_starSubdivisionAt_isSubdivision_and_isRegular`,
  `Toric.singularQuadricCone_starSubdivisionAt_isSubdivision_and_isRegular`,
  `Toric.squarePyramidCone_exists_isRegular_isSubdivision`,
  `Toric.positiveQuadrantCone_maximal_orthant_witness`.
-/

public section

private lemma sum_eq_sum_comp_of_eq_zero {α β M : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid M] (f : α → β) (hf : Function.Injective f) (u : β → M)
    (hu : ∀ y, y ∉ Set.range f → u y = 0) : (∑ y : β, u y) = ∑ x : α, u (f x) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun y _ hy ↦
      hu y fun ⟨x, hx⟩ ↦ hy (Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx⟩),
    Finset.sum_image (fun _ _ _ _ h ↦ hf h)]

/-! ### 1. Sublattice divisibility on faces and full-rank integral bases -/

namespace Toric

open TauCeti TauCeti.Toric PaperLib.Toric

section MultiplicityAndBasis

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private lemma span_hull_eq_span {S : Set V} :
    Submodule.span ℝ (PointedCone.hull ℝ S : Set V) = Submodule.span ℝ S :=
  le_antisymm (Submodule.span_le.2 (PointedCone.hull_le_span ℝ S))
    (Submodule.span_mono PointedCone.subset_hull)

private lemma coneSublattice_mono {σ τ : PointedCone ℝ V} (h : σ ≤ τ) :
    coneSublattice i σ ≤ coneSublattice i τ :=
  fun _ hx ↦ mem_coneSublattice.2 (Submodule.span_mono h (mem_coneSublattice.1 hx))

private lemma raySublattice_inf_coneSublattice_eq (hi : IsIntegralLattice i)
    {C C' : PointedCone ℝ V} (hC' : IsSimplicialCone i C') (hCC' : C.IsFaceOf C') :
    raySublattice hi hC'.toIsToricCone ⊓ coneSublattice i C =
      raySublattice hi (hC'.of_isFaceOf hCC').toIsToricCone := by
  classical
  let hC := hC'.of_isFaceOf hCC'
  refine le_antisymm ?_ (le_inf ?_ (raySublattice_le_coneSublattice hi hC.toIsToricCone))
  · intro n ⟨hn_ray, hn_cone⟩
    have : Finite (ToricRay C') := ToricRay.finite_of_fg hC'.fg
    let _ : Fintype (ToricRay C') := Fintype.ofFinite (ToricRay C')
    let c := (hC'.rayBasis hi).repr ⟨n, hn_ray⟩
    have hn_eq : n = ∑ ρ' : ToricRay C', c ρ' • primitiveGenerator hi hC'.toIsToricCone ρ' := by
      have h1 := congrArg (raySublattice hi hC'.toIsToricCone).subtype
        ((hC'.rayBasis hi).sum_repr ⟨n, hn_ray⟩)
      simpa only [AddSubgroup.coe_subtype, map_sum, AddSubgroupClass.coe_zsmul,
        IsSimplicialCone.coe_rayBasis_apply, c] using h1.symm
    have hin_eq : i n = ∑ ρ' : ToricRay C',
        (c ρ' : ℝ) • i (primitiveGenerator hi hC'.toIsToricCone ρ') := by
      simpa only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul ℝ] using congrArg i hn_eq
    have hC_span : Submodule.span ℝ (C : Set V) = Submodule.span ℝ (Set.range fun ρ : ToricRay C ↦
        i (primitiveGenerator hi hC'.toIsToricCone (ToricRay.faceEmbedding hCC' ρ))) := by
      conv_lhs => rw [← hC.toIsToricCone.hull_primitiveGenerator hi]
      rw [span_hull_eq_span, ← Set.range_comp]; congr 1; ext ρ
      simp [primitiveGenerator_faceEmbedding]
    obtain ⟨r, hr⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
      (hC_span ▸ mem_coneSublattice.1 hn_cone)
    have : Finite (ToricRay C) := ToricRay.finite_of_fg hC.fg
    let _ : Fintype (ToricRay C) := Fintype.ofFinite (ToricRay C)
    let r' : ToricRay C' → ℝ := Function.extend (ToricRay.faceEmbedding hCC') r 0
    have hr'_sum :
        ∑ ρ' : ToricRay C', r' ρ' • i (primitiveGenerator hi hC'.toIsToricCone ρ') = i n := by
      rw [sum_eq_sum_comp_of_eq_zero (ToricRay.faceEmbedding hCC')
        (ToricRay.faceEmbedding hCC').injective _ (fun ρ' hnot ↦ by
          simp [r', Function.extend_apply' _ _ _ hnot])]
      simp only [r', Function.Injective.extend_apply (ToricRay.faceEmbedding hCC').injective]
      rw [← hr, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hc0 (ρ' : ToricRay C') (hnot : ρ' ∉ Set.range (ToricRay.faceEmbedding hCC')) :
        c ρ' = 0 := by
      have h1 := sub_eq_zero.1 <|
        (Fintype.linearIndependent_iff.1 (hC'.linearIndependent_primitiveGenerator hi))
          (fun x ↦ (c x : ℝ) - r' x)
          (by simp_rw [sub_smul, Finset.sum_sub_distrib, ← hin_eq, hr'_sum, sub_self]) ρ'
      simpa only [r', Function.extend_apply' _ _ _ hnot, Pi.zero_apply, Int.cast_eq_zero] using h1
    have hn_sub : n = ∑ ρ : ToricRay C,
        c (ToricRay.faceEmbedding hCC' ρ) • primitiveGenerator hi hC.toIsToricCone ρ := by
      rw [hn_eq, sum_eq_sum_comp_of_eq_zero (ToricRay.faceEmbedding hCC')
        (ToricRay.faceEmbedding hCC').injective _ (fun ρ' hnot ↦ by rw [hc0 ρ' hnot, zero_smul])]
      exact Finset.sum_congr rfl fun ρ _ ↦
        congrArg (c _ • ·) (primitiveGenerator_faceEmbedding hi hC'.toIsToricCone hCC' ρ)
    exact hn_sub ▸ sum_mem fun ρ _ ↦
      zsmul_mem (primitiveGenerator_mem_raySublattice hi hC.toIsToricCone ρ) _
  · rw [raySublattice_def, AddSubgroup.closure_le]
    rintro _ ⟨ρ, rfl⟩; rw [← primitiveGenerator_faceEmbedding hi hC'.toIsToricCone hCC' ρ]
    exact primitiveGenerator_mem_raySublattice hi hC'.toIsToricCone _

/-- For any face `C` of a simplicial toric cone `C'`, `coneMultiplicity C` divides
`coneMultiplicity C'`. -/
theorem coneMultiplicity_dvd_of_isFaceOf (hi : IsIntegralLattice i)
    {C C' : PointedCone ℝ V} (hC' : IsSimplicialCone i C') (hCC' : C.IsFaceOf C') :
    coneMultiplicity hi (hC'.of_isFaceOf hCC').toIsToricCone ∣
      coneMultiplicity hi hC'.toIsToricCone := by
  let hC := hC'.of_isFaceOf hCC'
  let φ := (QuotientAddGroup.mk'
    ((raySublattice hi hC'.toIsToricCone).addSubgroupOf (coneSublattice i C'))).comp
      (AddSubgroup.inclusion (coneSublattice_mono hCC'.le))
  have hker : φ.ker = (raySublattice hi hC.toIsToricCone).addSubgroupOf (coneSublattice i C) := by
    ext ⟨n, hn⟩; simp only [φ, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
      AddSubgroup.coe_inclusion]
    have hinf := raySublattice_inf_coneSublattice_eq hi hC' hCC'
    exact ⟨fun h ↦ hinf ▸ ⟨h, hn⟩, fun h ↦ (hinf.ge h).1⟩
  have hcard1 : coneMultiplicity hi hC.toIsToricCone = Nat.card φ.range := by
    rw [coneMultiplicity_def, AddSubgroup.relIndex, AddSubgroup.index, ← hker]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  have hdvd : Nat.card φ.range ∣ Nat.card (coneSublattice i C' ⧸
      (raySublattice hi hC'.toIsToricCone).addSubgroupOf (coneSublattice i C')) :=
    ⟨φ.range.index, (AddSubgroup.card_mul_index φ.range).symm⟩
  rw [hcard1]; simpa only [coneMultiplicity_def, AddSubgroup.relIndex, AddSubgroup.index] using hdvd

/-- If a regular cone `σ` in `(N, V, i)` has `finrank ℤ N` rays, its generators form a `ℤ`-basis. -/
theorem exists_basis_primitiveGenerator_of_card_eq (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsRegularCone i σ)
    (hcard : Nat.card (ToricRay σ) = Module.finrank ℤ N) :
    ∃ b : Module.Basis (ToricRay σ) ℤ N,
      ∀ ρ : ToricRay σ, b ρ = primitiveGenerator hi hσ.toIsToricCone ρ := by
  let _ := hi.free; let _ := hi.finite
  obtain ⟨l, bSum, hbSum⟩ := hσ.exists_basis_sum
  have : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  have hrank : Nat.card (ToricRay σ) + l = Module.finrank ℤ N := by
    simpa [Nat.card_sum] using (Module.finrank_eq_nat_card_basis bSum).symm
  obtain rfl : l = 0 := by omega
  refine ⟨bSum.reindex (Equiv.sumEmpty (ToricRay σ) (Fin 0)), fun ρ ↦ ?_⟩
  simp only [Module.Basis.reindex_apply]; exact (hbSum ρ).eq_primitiveGenerator hi hσ.toIsToricCone

end MultiplicityAndBasis

end Toric

/-! ### 2. Regular refinement of simplicial and general finite fans -/

namespace TauCeti.Toric.Fan

open TauCeti TauCeti.Toric

section RegularRefinement

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private lemma hull_singleton_sup_eq_hull_insert {w : V} {S : Set V} :
    PointedCone.hull ℝ {w} ⊔ PointedCone.hull ℝ S = PointedCone.hull ℝ (insert w S) :=
  le_antisymm (sup_le (Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))
    (Submodule.span_mono (Set.subset_insert _ _))) (Submodule.span_le.2 fun _ hx ↦ hx.elim
      (fun h ↦ h ▸ Submodule.mem_sup_left (PointedCone.subset_hull rfl))
      (fun h ↦ Submodule.mem_sup_right (PointedCone.subset_hull h)))

private lemma isPrimitive_subtype_of_isPrimitive {A : AddSubgroup N} {x : N} (hx : x ∈ A)
    (hprim : IsPrimitive x) : IsPrimitive (⟨x, hx⟩ : A) := by
  obtain ⟨f, hf⟩ := isPrimitive_def.1 hprim
  exact isPrimitive_def.2 ⟨f.comp A.subtype.toIntLinearMap, hf⟩

private def toIntSubmoduleEquiv {M : Type*} [AddCommGroup M] (A : AddSubgroup M) :
    A.toIntSubmodule ≃ₗ[ℤ] A where
  toFun x := ⟨x.1, x.2⟩; invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma isNondegenerate_of_linearIndependent_vec {k : ℕ} (C : LatticeCone k k)
    (hli : LinearIndependent ℤ C.vec) : C.IsNondegenerate := fun hdet ↦ by
  rw [LatticeCone.det_def, ← Matrix.exists_mulVec_eq_zero_iff] at hdet
  obtain ⟨v, hv0, hmul⟩ := hdet
  have hsum : (∑ j : Fin k, v j • C.vec j) = 0 := funext fun r ↦ by
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hmul r
  exact hv0 (funext ((Fintype.linearIndependent_iff.1 hli) v hsum))

private lemma addSubgroupOf_closure_eq_closure {A : AddSubgroup N} {S : Set A} :
    (AddSubgroup.closure ((A.subtype : A →+ N) '' S)).addSubgroupOf A = AddSubgroup.closure S := by
  rw [← AddMonoidHom.map_closure A.subtype S]
  ext x; simp [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map]

private lemma coneMultiplicity_eq_det_of_equiv (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsSimplicialCone i σ) {k : ℕ} (e_idx : Fin k ≃ ToricRay σ)
    (e : coneSublattice i σ ≃ₗ[ℤ] (Fin k → ℤ)) (C : LatticeCone k k)
    (hC_vec : ∀ j, C.vec j = e ⟨primitiveGenerator hi hσ.toIsToricCone (e_idx j),
      raySublattice_le_coneSublattice hi hσ.toIsToricCone
        (primitiveGenerator_mem_raySublattice hi hσ.toIsToricCone (e_idx j))⟩)
    (hC_nd : C.IsNondegenerate) : C.det.natAbs = coneMultiplicity hi hσ.toIsToricCone := by
  let S : Set (coneSublattice i σ) := Set.range fun j : Fin k ↦
    ⟨primitiveGenerator hi hσ.toIsToricCone (e_idx j), raySublattice_le_coneSublattice hi
      hσ.toIsToricCone (primitiveGenerator_mem_raySublattice hi hσ.toIsToricCone (e_idx j))⟩
  have himg_S : ((coneSublattice i σ).subtype : coneSublattice i σ →+ N) '' S =
      Set.range (primitiveGenerator hi hσ.toIsToricCone) := by
    ext x
    simp only [S, Set.mem_image, Set.mem_range, exists_exists_eq_and, AddSubgroup.coe_subtype]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨e_idx j, hj⟩, fun ⟨ρ, hρ⟩ ↦ ⟨e_idx.symm ρ, by simpa using hρ⟩⟩
  have hmap_sub : AddSubgroup.map e.toAddMonoidHom
      ((raySublattice hi hσ.toIsToricCone).addSubgroupOf (coneSublattice i σ)) = C.sublattice := by
    rw [raySublattice_def, ← himg_S, addSubgroupOf_closure_eq_closure,
      AddMonoidHom.map_closure, LatticeCone.sublattice_def]
    congr 1; ext w; simp only [S, Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact exists_congr fun j ↦ by change e ⟨_, _⟩ = w ↔ C.vec j = w; rw [hC_vec j, eq_comm]
  let q := (QuotientAddGroup.mk' C.sublattice).comp e.toAddEquiv.toAddMonoidHom
  have hq_ker : q.ker = (raySublattice hi hσ.toIsToricCone).addSubgroupOf (coneSublattice i σ) := by
    ext x; simp only [q, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, AddEquiv.coe_toAddMonoidHom, ← hmap_sub, AddSubgroup.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [← LatticeCone.card_quotientGroup hC_nd, coneMultiplicity_def, AddSubgroup.relIndex,
    AddSubgroup.index, ← hq_ker]
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective q
    ((QuotientAddGroup.mk'_surjective _).comp e.surjective)).toEquiv).symm

private lemma latticeCone_of_simplicialCone (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsSimplicialCone i σ) :
    ∃ (k : ℕ) (_ : k = Nat.card (ToricRay σ)) (e_idx : Fin k ≃ ToricRay σ)
      (e : coneSublattice i σ ≃ₗ[ℤ] (Fin k → ℤ)) (C : LatticeCone k k),
      (∀ j, C.vec j = e ⟨primitiveGenerator hi hσ.toIsToricCone (e_idx j),
        raySublattice_le_coneSublattice hi hσ.toIsToricCone
          (primitiveGenerator_mem_raySublattice hi hσ.toIsToricCone (e_idx j))⟩) ∧
      C.IsNondegenerate ∧ C.det.natAbs = coneMultiplicity hi hσ.toIsToricCone ∧
      (∀ (n : N) (hn : n ∈ coneSublattice i σ),
        i n = ∑ j : Fin k, (C.dualCoordRat (e ⟨n, hn⟩) j : ℝ) •
          i (primitiveGenerator hi hσ.toIsToricCone (e_idx j))) := by
  have : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
  let k := Nat.card (ToricRay σ)
  let e_idx : Fin k ≃ ToricRay σ := (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)).symm
  obtain ⟨e⟩ := Toric.nonempty_coneSublattice_linearEquiv_fin hi hσ
  let v_fn : Fin k → Fin k → ℤ := fun j ↦ e ⟨primitiveGenerator hi hσ.toIsToricCone (e_idx j),
    raySublattice_le_coneSublattice hi hσ.toIsToricCone
      (primitiveGenerator_mem_raySublattice hi hσ.toIsToricCone (e_idx j))⟩
  have hprim : ∀ j, IsPrimitiveLatticeVector (v_fn j) := fun j ↦
    isPrimitiveLatticeVector_iff_isPrimitive.2 <| (LinearEquiv.isPrimitive_iff e).2 <|
      isPrimitive_subtype_of_isPrimitive (raySublattice_le_coneSublattice hi hσ.toIsToricCone
        (primitiveGenerator_mem_raySublattice hi hσ.toIsToricCone (e_idx j)))
        (primitiveGenerator_isPrimitive hi hσ.toIsToricCone (e_idx j))
  let C : LatticeCone k k := ⟨v_fn, hprim⟩
  have hli : LinearIndependent ℤ C.vec :=
    (LinearIndependent.of_comp (coneSublattice i σ).subtype.toIntLinearMap
      (v := fun j ↦ (⟨primitiveGenerator hi hσ.toIsToricCone (e_idx j),
        raySublattice_le_coneSublattice hi hσ.toIsToricCone
          (primitiveGenerator_mem_raySublattice hi hσ.toIsToricCone (e_idx j))⟩ :
        coneSublattice i σ))
      ((hσ.linearIndependent_int_primitiveGenerator hi).comp e_idx e_idx.injective)).map'
        e.toLinearMap (LinearMap.ker_eq_bot.2 e.injective)
  have hC_nd := isNondegenerate_of_linearIndependent_vec C hli
  have hmult := coneMultiplicity_eq_det_of_equiv hi hσ e_idx e C (fun _ ↦ rfl) hC_nd
  have hexp : ∀ (n : N) (hn : n ∈ coneSublattice i σ),
      i n = ∑ j : Fin k, (C.dualCoordRat (e ⟨n, hn⟩) j : ℝ) •
        i (primitiveGenerator hi hσ.toIsToricCone (e_idx j)) := by
    intro n hn; let w := e ⟨n, hn⟩; have hCdetR : (C.det : ℝ) ≠ 0 := Int.cast_ne_zero.2 hC_nd
    have hm_int : ∀ j : Fin k, ∃ m : ℤ, (C.det : ℚ) * C.dualCoordRat w j = (m : ℚ) := fun j ↦ by
      rw [LatticeCone.dualCoordRat_def, Finset.mul_sum]
      refine ⟨∑ r : Fin k, C.generatorMatrix.adjugate j r * w r, ?_⟩
      push_cast; exact Finset.sum_congr rfl fun r _ ↦ by
        rw [← mul_assoc, LatticeCone.det_mul_dualBasisRat hC_nd j r]
    choose m hm using hm_int
    have hw_eq : C.det • w = ∑ j : Fin k, m j • C.vec j := by
      ext r; apply Int.cast_injective (α := ℚ)
      have h1 := congrArg ((C.det : ℚ) * ·) (LatticeCone.sum_dualCoordRat_smul_vec hC_nd w r)
      rw [Finset.mul_sum, show (∑ j : Fin k, (C.det : ℚ) * (C.dualCoordRat w j *
        (C.vec j r : ℚ))) = ∑ j : Fin k, (m j : ℚ) * (C.vec j r : ℚ) from
          Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, hm j]] at h1
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul] using h1.symm
    have hsub := e.injective (by simpa [w, map_zsmul, map_sum, v_fn, C] using hw_eq :
      e (C.det • ⟨n, hn⟩) = e (∑ j : Fin k, m j • (⟨primitiveGenerator hi hσ.toIsToricCone
        (e_idx j), raySublattice_le_coneSublattice hi hσ.toIsToricCone
        (primitiveGenerator_mem_raySublattice hi hσ.toIsToricCone (e_idx j))⟩ :
        coneSublattice i σ)))
    have hin_V : (C.det : ℝ) • i n =
        ∑ j : Fin k, (m j : ℝ) • i (primitiveGenerator hi hσ.toIsToricCone (e_idx j)) := by
      simpa [map_zsmul, map_sum, Int.cast_smul_eq_zsmul ℝ] using
        congrArg (fun x ↦ i ((coneSublattice i σ).subtype x)) hsub
    calc i n = (C.det : ℝ)⁻¹ • ((C.det : ℝ) • i n) := by rw [inv_smul_smul₀ hCdetR]
      _ = ∑ j : Fin k, (C.dualCoordRat w j : ℝ) •
          i (primitiveGenerator hi hσ.toIsToricCone (e_idx j)) := by
        rw [hin_V, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmjR : (C.det : ℝ) * (C.dualCoordRat w j : ℝ) = (m j : ℝ) := by exact_mod_cast hm j
        rw [smul_smul, ← hmjR, inv_mul_cancel_left₀ hCdetR]
  exact ⟨k, rfl, e_idx, e, C, fun _ ↦ rfl, hC_nd, hmult, hexp⟩

private lemma regular_step_mult_lt {Φ : Fan i} (hΦ : Φ.IsSimplicial)
    {σ₀ σ τ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones) [Fintype (ToricRay σ₀)]
    {v₀ : N} (hv₀_prim : IsPrimitive v₀) {q : ToricRay σ₀ → ℚ} (hq_pos : ∀ ρ, 0 < q ρ)
    (hq_lt : ∀ ρ, q ρ < 1) (hv₀_exp : i v₀ = ∑ ρ : ToricRay σ₀, (q ρ : ℝ) •
      i (primitiveGenerator Φ.lattice (Φ.isToricCone hσ₀) ρ))
    (hσ : σ ∈ Φ.cones) (hτ : τ.IsFaceOf σ) (hv₀σ : i v₀ ∈ σ) (hv₀τ : i v₀ ∉ τ) :
    coneMultiplicity Φ.lattice
        ((Toric.isSimplicialCone_hull_singleton_sup Φ.lattice ((Fan.isSimplicial_iff.1 hΦ) σ hσ)
          hτ hv₀σ hv₀τ).toIsToricCone) <
      coneMultiplicity Φ.lattice (Φ.isToricCone hσ) := by
  classical
  have hσ_simp := (Fan.isSimplicial_iff.1 hΦ) σ hσ
  have hσ_tor := hσ_simp.toIsToricCone; have hσ₀_tor := Φ.isToricCone hσ₀
  have hv₀σ₀ : i v₀ ∈ σ₀ := hv₀_exp ▸ Submodule.sum_mem _ fun ρ _ ↦
    PointedCone.smul_mem _ (Rat.cast_nonneg.2 (hq_pos ρ).le)
      (ρ.1.isFaceOf.le (primitiveGenerator_mem Φ.lattice hσ₀_tor ρ))
  have hσ₀_le_σ : σ₀ ≤ σ := by
    have hinf := Φ.inf_isFaceOf_left hσ₀ hσ
    have hsum : (∑ ρ : ToricRay σ₀, (q ρ : ℝ) • i (primitiveGenerator Φ.lattice hσ₀_tor ρ)) ∈
        σ₀ ⊓ σ := ⟨hv₀_exp ▸ hv₀σ₀, hv₀_exp ▸ hv₀σ⟩
    rw [← hσ₀_tor.hull_primitiveGenerator Φ.lattice]; refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
    exact (hinf.mem_of_sum_smul_mem (fun ρ' ↦ ρ'.1.isFaceOf.le (primitiveGenerator_mem Φ.lattice
      hσ₀_tor ρ')) (fun ρ' ↦ Rat.cast_nonneg.2 (hq_pos ρ').le) hsum ρ (Rat.cast_pos.2 (hq_pos ρ))).2
  have hσ₀σ : σ₀.IsFaceOf σ := Φ.isFaceOf_of_le hσ hσ₀ hσ₀_le_σ
  obtain ⟨ρ₀, ha₀_nmem⟩ :
      ∃ ρ₀ : ToricRay σ₀, ¬ (ToricRay.faceEmbedding hσ₀σ ρ₀).toPointedCone ≤ τ := by
    by_contra hall; push Not at hall; apply hv₀τ; refine (?_ : σ₀ ≤ τ) hv₀σ₀
    rw [← hσ₀_tor.hull_primitiveGenerator Φ.lattice]; refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
    exact (ToricRay.toPointedCone_faceEmbedding hσ₀σ ρ ▸ hall ρ)
      (primitiveGenerator_mem Φ.lattice hσ₀_tor ρ)
  let a₀ : ToricRay σ := ToricRay.faceEmbedding hσ₀σ ρ₀
  let uσ := primitiveGenerator Φ.lattice hσ_tor
  let τ' := PointedCone.hull ℝ ((fun a : ToricRay σ ↦ i (uσ a)) '' {a : ToricRay σ | a ≠ a₀})
  obtain ⟨hτ'σ, hτ'_range, hτ'_card⟩ := Toric.hull_omit_ray_face Φ.lattice hσ_simp a₀
  have hτ_le_τ' : τ ≤ τ' := by
    rw [← (hσ_tor.of_isFaceOf hτ).hull_primitiveGenerator Φ.lattice]; refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨ν, rfl⟩, rfl⟩
    have hne : ToricRay.faceEmbedding hτ ν ≠ a₀ := fun h ↦ ha₀_nmem <| by
      have hle : ν.toPointedCone ≤ τ := ν.1.isFaceOf.le
      rwa [← ToricRay.toPointedCone_faceEmbedding hτ ν, h] at hle
    rw [← primitiveGenerator_faceEmbedding Φ.lattice hσ_tor hτ ν]
    exact PointedCone.subset_hull ⟨ToricRay.faceEmbedding hτ ν, hne, rfl⟩
  have hττ' : τ.IsFaceOf τ' := (PointedCone.IsFaceOf.isFaceOf_iff_le hτ hτ'σ).2 hτ_le_τ'
  have hv₀_exp_σ : i v₀ = ∑ ρ : ToricRay σ₀, (q ρ : ℝ) • i (uσ (ToricRay.faceEmbedding hσ₀σ ρ)) :=
    hv₀_exp.trans (Finset.sum_congr rfl fun ρ _ ↦ by
      dsimp only [uσ]; rw [primitiveGenerator_faceEmbedding])
  have : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ_tor.fg
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
  let q' : ToricRay σ → ℝ := Function.extend (ToricRay.faceEmbedding hσ₀σ) (fun ρ ↦ (q ρ : ℝ)) 0
  have hq'_sum : ∑ a : ToricRay σ, q' a • i (uσ a) = i v₀ := by
    rw [sum_eq_sum_comp_of_eq_zero (ToricRay.faceEmbedding hσ₀σ)
      (ToricRay.faceEmbedding hσ₀σ).injective _ (fun a hm ↦ by
        simp [q', Function.extend_apply' _ _ _ hm])]
    exact (Finset.sum_congr rfl fun ρ _ ↦ by
      simp [q', Function.Injective.extend_apply (ToricRay.faceEmbedding hσ₀σ).injective]).trans
        hv₀_exp_σ.symm
  have hv₀τ' : i v₀ ∉ τ' := fun hmem ↦ by
    obtain ⟨c, hc_supp, -, hc_eq⟩ := PointedCone.mem_hull_image_iff_linearCombination.1 hmem
    have hc_sum : ∑ a : ToricRay σ, c a • i (uσ a) = i v₀ := by
      rw [← hc_eq, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hdiff_sum : (∑ a : ToricRay σ, (q' a - c a) • i (uσ a)) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hq'_sum, hc_sum, sub_self]
    have ha₀_eq := sub_eq_zero.1 <| (Fintype.linearIndependent_iff.1
      (hσ_simp.linearIndependent_primitiveGenerator Φ.lattice)) (fun a ↦ q' a - c a) hdiff_sum a₀
    have hca₀ : c a₀ = 0 := by
      by_contra hne; exact (Finsupp.mem_supported ℝ c).1 hc_supp (Finsupp.mem_support_iff.2 hne) rfl
    simp only [q', a₀, Function.Injective.extend_apply (ToricRay.faceEmbedding hσ₀σ).injective,
      hca₀] at ha₀_eq
    exact (Rat.cast_pos.2 (hq_pos ρ₀)).ne' ha₀_eq
  let C := PointedCone.hull ℝ {i v₀} ⊔ τ; let C' := PointedCone.hull ℝ {i v₀} ⊔ τ'
  have hC'_simp := Toric.isSimplicialCone_hull_singleton_sup Φ.lattice hσ_simp hτ'σ hv₀σ hv₀τ'
  have hC_face_C' : C.IsFaceOf C' := by
    obtain ⟨hw', hC'_eq⟩ :=
      Toric.hull_singleton_sup_option_basis Φ.lattice hσ_simp hτ'σ hv₀σ hv₀τ'
    let hτ'_tor := (hσ_simp.of_isFaceOf hτ'σ).toIsToricCone
    let w' : Option (ToricRay τ') → V :=
      fun x ↦ Option.elim x (i v₀) (fun ν ↦ i (primitiveGenerator Φ.lattice hτ'_tor ν))
    let A : Set (Option (ToricRay τ')) :=
      insert none (Option.some '' Set.range (ToricRay.faceEmbedding hττ'))
    have himg : w' '' A = insert (i v₀) (i '' Set.range (primitiveGenerator Φ.lattice
        (hσ_tor.of_isFaceOf hτ))) := by
      ext x; refine ⟨?_, ?_⟩
      · rintro ⟨_ | ν, hmem, rfl⟩
        · exact Or.inl rfl
        · obtain ⟨ν₀, hν₀⟩ : ν ∈ Set.range (ToricRay.faceEmbedding hττ') := by
            simpa only [A, Set.mem_insert_iff, Set.mem_image, Option.some.injEq,
              reduceCtorEq, false_or, exists_eq_right] using hmem
          exact Or.inr ⟨_, ⟨ν₀, rfl⟩, hν₀ ▸
            congrArg i (primitiveGenerator_faceEmbedding Φ.lattice hτ'_tor hττ' ν₀).symm⟩
      · rintro (rfl | ⟨_, ⟨ν₀, rfl⟩, rfl⟩)
        · exact ⟨none, Set.mem_insert _ _, rfl⟩
        · exact ⟨some (ToricRay.faceEmbedding hττ' ν₀), Set.mem_insert_of_mem _ ⟨_, ⟨ν₀, rfl⟩, rfl⟩,
            congrArg i (primitiveGenerator_faceEmbedding Φ.lattice hτ'_tor hττ' ν₀)⟩
    exact (show C = PointedCone.hull ℝ (w' '' A) by
      change PointedCone.hull ℝ {i v₀} ⊔ τ = _
      rw [himg, ← hull_singleton_sup_eq_hull_insert,
        (hσ_tor.of_isFaceOf hτ).hull_primitiveGenerator Φ.lattice]) ▸
      PointedCone.isFaceOf_hull_image hw' hC'_eq A
  have hle_mult : coneMultiplicity Φ.lattice ((Toric.isSimplicialCone_hull_singleton_sup Φ.lattice
      hσ_simp hτ hv₀σ hv₀τ).toIsToricCone) ≤ coneMultiplicity Φ.lattice hC'_simp.toIsToricCone :=
    Nat.le_of_dvd (hC'_simp.coneMultiplicity_pos Φ.lattice)
      (Toric.coneMultiplicity_dvd_of_isFaceOf Φ.lattice hC'_simp hC_face_C')
  suffices hlt_C' : coneMultiplicity Φ.lattice hC'_simp.toIsToricCone <
      coneMultiplicity Φ.lattice hσ_tor from lt_of_le_of_lt hle_mult hlt_C'
  obtain ⟨k, -, e_idx, e, C_σ, hC_σ_vec, hC_σ_nd, hC_σ_mult, hexp⟩ :=
    latticeCone_of_simplicialCone Φ.lattice hσ_simp
  let j₀ : Fin k := e_idx.symm a₀
  have hv₀_cone : v₀ ∈ coneSublattice i σ :=
    mem_coneSublattice.2 (Submodule.span_mono hσ₀σ.le (Submodule.subset_span hv₀σ₀))
  let w₀' : Fin k → ℤ := e ⟨v₀, hv₀_cone⟩
  have hw₀'_prim : IsPrimitiveLatticeVector w₀' := isPrimitiveLatticeVector_iff_isPrimitive.2 <|
    (LinearEquiv.isPrimitive_iff e).2 (isPrimitive_subtype_of_isPrimitive hv₀_cone hv₀_prim)
  have hdual_j₀ : C_σ.dualCoordRat w₀' j₀ = q ρ₀ := by
    have hv₀_dual := hexp v₀ hv₀_cone
    have hsum_q : ∑ j : Fin k, q' (e_idx j) • i (uσ (e_idx j)) = i v₀ :=
      (Equiv.sum_comp e_idx (fun a ↦ q' a • i (uσ a))).trans hq'_sum
    have hdiff_sum :
        (∑ j : Fin k, ((C_σ.dualCoordRat w₀' j : ℝ) - q' (e_idx j)) • i (uσ (e_idx j))) = 0 := by
      dsimp only [w₀', uσ] at hsum_q ⊢
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hv₀_dual, hsum_q, sub_self]
    have hj₀ := sub_eq_zero.1 <| (Fintype.linearIndependent_iff.1
      ((hσ_simp.linearIndependent_primitiveGenerator Φ.lattice).comp e_idx e_idx.injective))
      (fun j ↦ (C_σ.dualCoordRat w₀' j : ℝ) - q' (e_idx j)) hdiff_sum j₀
    simp only [q', j₀, Equiv.apply_symm_apply, a₀,
      Function.Injective.extend_apply (ToricRay.faceEmbedding hσ₀σ).injective] at hj₀
    exact Rat.cast_injective hj₀
  let C_rep := C_σ.replaceRay j₀ w₀' hw₀'_prim
  have hC_rep_nd := (LatticeCone.isNondegenerate_replaceRay_iff hC_σ_nd j₀ w₀' hw₀'_prim).2
    (hdual_j₀ ▸ (hq_pos ρ₀).ne')
  have hdet_lt := LatticeCone.natAbs_det_replaceRay_lt hC_σ_nd hw₀'_prim
    (hdual_j₀ ▸ (hq_pos ρ₀).le) (hdual_j₀ ▸ hq_lt ρ₀)
  obtain ⟨hcard_C', hray_C'⟩ :=
    Toric.hull_singleton_sup_ray_card_and_sublattice Φ.lattice hσ_simp hτ'σ hv₀σ hv₀τ' hC'_simp
  have hspan_C'_eq : Submodule.span ℝ (C' : Set V) = Submodule.span ℝ (σ : Set V) := by
    have := Φ.lattice.finiteDimensional
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (sup_le (Submodule.span_le.2
      (Set.singleton_subset_iff.2 hv₀σ)) hτ'σ.le)) ?_
    rw [hC'_simp.finrank_span, hσ_simp.finrank_span, hcard_C', hτ'_card]
  have hsub_C'_eq : coneSublattice i C' = coneSublattice i σ := by
    ext n; simp [mem_coneSublattice, hspan_C'_eq]
  let e' : coneSublattice i C' ≃ₗ[ℤ] (Fin k → ℤ) :=
    ((toIntSubmoduleEquiv _).symm.trans ((LinearEquiv.ofEq _ _
      (congrArg AddSubgroup.toIntSubmodule hsub_C'_eq)).trans (toIntSubmoduleEquiv _))).trans e
  let f_rep : Fin k → coneSublattice i C' := fun j ↦
    if hj : j = j₀ then ⟨v₀, hsub_C'_eq ▸ hv₀_cone⟩
    else ⟨uσ (e_idx j), hsub_C'_eq ▸ raySublattice_le_coneSublattice Φ.lattice hσ_tor
      (primitiveGenerator_mem_raySublattice Φ.lattice hσ_tor (e_idx j))⟩
  have hS'_img : ((coneSublattice i C').subtype : coneSublattice i C' →+ N) '' Set.range f_rep =
      insert v₀ (Set.range
        (primitiveGenerator Φ.lattice (hσ_simp.of_isFaceOf hτ'σ).toIsToricCone)) := by
    rw [← Set.range_comp]; ext x; simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, rfl⟩; by_cases hj : j = j₀
      · simp [f_rep, hj]
      · obtain ⟨ν, hν⟩ : e_idx j ∈ Set.range (ToricRay.faceEmbedding hτ'σ) := by
          rw [hτ'_range]; exact fun h ↦ hj (e_idx.injective (by simp [j₀, h]))
        refine Or.inr ⟨ν, ?_⟩; simp only [f_rep, hj, ↓reduceDIte, AddSubgroup.coe_subtype, ← hν]
        exact (primitiveGenerator_faceEmbedding Φ.lattice hσ_tor hτ'σ ν).symm
    · rintro (rfl | ⟨ν, rfl⟩)
      · exact ⟨j₀, by simp [f_rep]⟩
      · have hm : ToricRay.faceEmbedding hτ'σ ν ≠ a₀ := by
          have h := Set.mem_range_self (f := ToricRay.faceEmbedding hτ'σ) ν; rwa [hτ'_range] at h
        refine ⟨e_idx.symm (ToricRay.faceEmbedding hτ'σ ν), ?_⟩
        simp only [f_rep, show e_idx.symm (ToricRay.faceEmbedding hτ'σ ν) ≠ j₀ from
          fun h ↦ hm (e_idx.symm.injective h), ↓reduceDIte, AddSubgroup.coe_subtype,
          Equiv.apply_symm_apply]
        exact primitiveGenerator_faceEmbedding Φ.lattice hσ_tor hτ'σ ν
  have hmap_rep : AddSubgroup.map e'.toAddMonoidHom
      ((raySublattice Φ.lattice hC'_simp.toIsToricCone).addSubgroupOf (coneSublattice i C')) =
      C_rep.sublattice := by
    rw [hray_C' hv₀_prim, ← hS'_img, addSubgroupOf_closure_eq_closure,
      AddMonoidHom.map_closure, LatticeCone.sublattice_def]
    congr 1; ext w; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    refine exists_congr fun j ↦ ?_; by_cases hj : j = j₀
    · simp only [f_rep, hj, ↓reduceDIte]; change e ⟨v₀, hv₀_cone⟩ = w ↔ C_rep.vec j₀ = w
      simp [C_rep, w₀', eq_comm]
    · simp only [f_rep, hj, ↓reduceDIte]; change e ⟨uσ (e_idx j), _⟩ = w ↔ C_rep.vec j = w
      rw [LatticeCone.replaceRay_vec_of_ne C_σ hj, hC_σ_vec j, eq_comm]
  let q' := (QuotientAddGroup.mk' C_rep.sublattice).comp e'.toAddEquiv.toAddMonoidHom
  have hq'_ker : q'.ker =
      (raySublattice Φ.lattice hC'_simp.toIsToricCone).addSubgroupOf (coneSublattice i C') := by
    ext x; simp only [q', AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, AddEquiv.coe_toAddMonoidHom, ← hmap_rep, AddSubgroup.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ e'.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [← hC_σ_mult, show coneMultiplicity Φ.lattice hC'_simp.toIsToricCone = C_rep.det.natAbs by
    rw [← LatticeCone.card_quotientGroup hC_rep_nd, coneMultiplicity_def, AddSubgroup.relIndex,
      AddSubgroup.index, ← hq'_ker]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective q'
      ((QuotientAddGroup.mk'_surjective _).comp e'.surjective)).toEquiv]
  exact hdet_lt

private noncomputable def hasMultGtOne (Φ : Fan i) (σ : PointedCone ℝ V) : Prop :=
  ∃ hσ : σ ∈ Φ.cones, 1 < coneMultiplicity Φ.lattice (Φ.isToricCone hσ)

private noncomputable def coneMult (Φ : Fan i) (σ : PointedCone ℝ V) : ℕ := by
  classical exact if hσ : σ ∈ Φ.cones then coneMultiplicity Φ.lattice (Φ.isToricCone hσ) else 0

private lemma dershowitzManna_starSubdivisionAt {Φ : Fan i} (P₁ P₂ : PointedCone ℝ V → Prop)
    [DecidablePred P₁] [DecidablePred P₂] (score₁ score₂ : PointedCone ℝ V → ℕ)
    {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones) (hP₂₀ : P₂ σ₀) {v : N} (hvσ₀ : i v ∈ σ₀)
    (hkept : ∀ C ∈ Φ.cones, i v ∉ C → (P₁ C ↔ P₂ C) ∧ (P₁ C → score₁ C = score₂ C))
    (hstep : ∀ C ∈ (Φ.starSubdivisionAt v).cones, P₁ C → ¬ (C ∈ Φ.cones ∧ i v ∉ C) →
      ∃ σ ∈ Φ.cones, P₂ σ ∧ i v ∈ σ ∧ score₁ C < score₂ σ) :
    Multiset.IsDershowitzMannaLT
      (((Φ.starSubdivisionAt v).finite_cones.toFinset.filter P₁).val.map score₁)
      ((Φ.finite_cones.toFinset.filter P₂).val.map score₂) := by
  classical
  let Φ' := Φ.starSubdivisionAt v; let F := Φ.finite_cones.toFinset.filter P₂
  let F' := Φ'.finite_cones.toFinset.filter P₁
  let F_kept := F.filter fun σ ↦ i v ∉ σ; let F_rem := F.filter fun σ ↦ i v ∈ σ
  have hF_eq : F = F_kept.disjUnion F_rem (Finset.disjoint_filter.2 fun _ _ h₁ h₂ ↦ h₁ h₂) := by
    ext σ; simp only [F_kept, F_rem, Finset.mem_disjUnion, Finset.mem_filter]; tauto
  have hkept_sub : F_kept ⊆ F' := fun C hC ↦ by
    simp only [F_kept, F, F', Finset.mem_filter, Set.Finite.mem_toFinset] at hC ⊢
    exact ⟨Φ.mem_starSubdivisionAt_cones_of_notMem v hC.1.1 hC.2, (hkept C hC.1.1 hC.2).1.2 hC.1.2⟩
  have hF'_eq : F' = F_kept.disjUnion (F' \ F_kept)
      (Finset.disjoint_left.2 fun _ h₁ h₂ ↦ (Finset.mem_sdiff.1 h₂).2 h₁) := by
    ext C; simp only [Finset.mem_disjUnion, Finset.mem_sdiff]
    exact ⟨fun hC ↦ if hCk : C ∈ F_kept then Or.inl hCk else Or.inr ⟨hC, hCk⟩,
      fun h ↦ h.elim (fun hCk ↦ hkept_sub hCk) (fun hC ↦ hC.1)⟩
  refine ⟨F_kept.val.map score₂, (F' \ F_kept).val.map score₁, F_rem.val.map score₂, ?_, ?_, ?_, ?_⟩
  · change F_rem.val.map score₂ ≠ 0
    rw [← Multiset.card_pos, Multiset.card_map, Finset.card_val, Finset.card_pos]
    exact ⟨σ₀, Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨(Φ.finite_cones.mem_toFinset).2 hσ₀, hP₂₀⟩, hvσ₀⟩⟩
  · conv_lhs => change F'.val.map score₁; rw [hF'_eq, Finset.disjUnion_val, Multiset.map_add]
    congr 1; refine Multiset.map_congr rfl fun C hC ↦ ?_
    have hC' := Finset.mem_filter.1 hC
    have hCΦ := (Φ.finite_cones.mem_toFinset).1 (Finset.mem_filter.1 hC'.1).1
    exact (hkept C hCΦ hC'.2).2 ((hkept C hCΦ hC'.2).1.2 (Finset.mem_filter.1 hC'.1).2)
  · conv_lhs => change F.val.map score₂; rw [hF_eq, Finset.disjUnion_val, Multiset.map_add]
  · intro y hy; obtain ⟨C, hC_val, rfl⟩ := Multiset.mem_map.1 hy
    have hC_diff := Finset.mem_sdiff.1 hC_val
    have hC_cones := (Φ'.finite_cones.mem_toFinset).1 (Finset.mem_filter.1 hC_diff.1).1
    have hP₁C := (Finset.mem_filter.1 hC_diff.1).2
    have hnot : ¬ (C ∈ Φ.cones ∧ i v ∉ C) := fun ⟨hCΦ, hvC⟩ ↦ hC_diff.2 <| Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨(Φ.finite_cones.mem_toFinset).2 hCΦ, (hkept C hCΦ hvC).1.1 hP₁C⟩, hvC⟩
    obtain ⟨σ, hσ, hP₂σ, hvσ, hlt⟩ := hstep C hC_cones hP₁C hnot
    exact ⟨score₂ σ, Multiset.mem_map.2 ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨(Φ.finite_cones.mem_toFinset).2 hσ, hP₂σ⟩, hvσ⟩, rfl⟩, hlt⟩

/-- Every simplicial finite fan `Φ` in an integral lattice admits a regular subdivision `Ψ`. -/
theorem IsSimplicial.exists_isRegular_isSubdivision {Φ : Fan i} (hΦ : Φ.IsSimplicial) :
    ∃ Ψ : Fan i, Ψ.IsSubdivision Φ ∧ Ψ.IsRegular := by
  classical
  let nonRegM : Fan i → Multiset ℕ := fun Φ ↦
    (Φ.finite_cones.toFinset.filter (hasMultGtOne Φ)).val.map (coneMult Φ)
  let Motive : Multiset ℕ → Prop := fun M ↦
    ∀ Φ : Fan i, Φ.IsSimplicial → nonRegM Φ = M → ∃ Ψ : Fan i, Ψ.IsSubdivision Φ ∧ Ψ.IsRegular
  suffices h : ∀ M, Motive M from h (nonRegM Φ) Φ hΦ rfl
  intro M; refine WellFounded.induction (Multiset.wellFounded_isDershowitzMannaLT (α := ℕ)) M ?_
  intro M ih Φ hΦ hM; by_cases hreg : Φ.IsRegular
  · exact ⟨Φ, Fan.IsSubdivision.refl Φ, hreg⟩
  have hne : (Φ.finite_cones.toFinset.filter (hasMultGtOne Φ)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hreg
    rw [Fan.isRegular_iff_isSimplicial_and_coneMultiplicity_eq_one]; refine ⟨hΦ, fun σ hσ ↦ ?_⟩
    have := ((Fan.isSimplicial_iff.1 hΦ) σ hσ).coneMultiplicity_pos Φ.lattice
    by_contra hne1; exact Finset.notMem_empty σ (hemp ▸ Finset.mem_filter.2
      ⟨(Φ.finite_cones.mem_toFinset).2 hσ, ⟨hσ, by omega⟩⟩)
  obtain ⟨σ₀, hσ₀_mem, hσ₀_min⟩ :=
    (Φ.finite_cones.toFinset.filter (hasMultGtOne Φ)).exists_min_image
      (fun σ ↦ Nat.card (ToricRay σ)) hne
  have hσ₀ : σ₀ ∈ Φ.cones := (Φ.finite_cones.mem_toFinset).1 (Finset.mem_filter.1 hσ₀_mem).1
  have hσ₀_gt : 1 < coneMultiplicity Φ.lattice (Φ.isToricCone hσ₀) :=
    (Finset.mem_filter.1 hσ₀_mem).2.2
  have hmin : ∀ F ∈ Φ.cones, Nat.card (ToricRay F) < Nat.card (ToricRay σ₀) → IsRegularCone i F :=
    fun F hF hF_lt ↦ by
      by_contra hF_nr; have hF_simp := (Fan.isSimplicial_iff.1 hΦ) F hF
      have := hF_simp.coneMultiplicity_pos Φ.lattice
      have hF_ne : coneMultiplicity Φ.lattice (Φ.isToricCone hF) ≠ 1 := fun h1 ↦ hF_nr
        ((isRegularCone_iff_isSimplicialCone_and_coneMultiplicity_eq_one Φ.lattice).2 ⟨hF_simp, h1⟩)
      have := hσ₀_min F (Finset.mem_filter.2 ⟨(Φ.finite_cones.mem_toFinset).2 hF, ⟨hF, by omega⟩⟩)
      omega
  obtain ⟨k₀, -, e_idx₀, e₀, C₀, hC₀_vec, hC₀_nd, hC₀_mult, hexp₀⟩ :=
    latticeCone_of_simplicialCone Φ.lattice ((Fan.isSimplicial_iff.1 hΦ) σ₀ hσ₀)
  obtain ⟨w₀, hw₀_prim, hw₀_P⟩ :=
    LatticeCone.exists_primitive_mem_fundamentalParallelepiped_of_one_lt_natAbs_det
      hC₀_nd (hC₀_mult.symm ▸ hσ₀_gt)
  let v₀ : N := (e₀.symm w₀ : N); have hv₀_cone : v₀ ∈ coneSublattice i σ₀ := (e₀.symm w₀).2
  have hv₀_sub_eq : (⟨v₀, hv₀_cone⟩ : coneSublattice i σ₀) = e₀.symm w₀ := Subtype.ext rfl
  have he₀_apply : e₀ ⟨v₀, hv₀_cone⟩ = w₀ := by rw [hv₀_sub_eq, LinearEquiv.apply_symm_apply]
  have hv₀_prim : IsPrimitive v₀ := Toric.isPrimitive_of_coneSublattice Φ.lattice hv₀_cone <| by
    rw [hv₀_sub_eq]; exact (LinearEquiv.isPrimitive_iff e₀.symm).2
      (isPrimitiveLatticeVector_iff_isPrimitive.1 hw₀_prim)
  have : Finite (ToricRay σ₀) := ToricRay.finite_of_fg (Φ.isToricCone hσ₀).fg
  let _ : Fintype (ToricRay σ₀) := Fintype.ofFinite (ToricRay σ₀)
  let q : ToricRay σ₀ → ℚ := fun ρ ↦ C₀.dualCoordRat w₀ (e_idx₀.symm ρ)
  have hq_nonneg : ∀ ρ, 0 ≤ q ρ := fun ρ ↦ (hw₀_P (e_idx₀.symm ρ)).1
  have hq_lt : ∀ ρ, q ρ < 1 := fun ρ ↦ (hw₀_P (e_idx₀.symm ρ)).2
  have hv₀_exp : i v₀ = ∑ ρ : ToricRay σ₀, (q ρ : ℝ) •
      i (primitiveGenerator Φ.lattice (Φ.isToricCone hσ₀) ρ) := by
    have hexp := hexp₀ v₀ hv₀_cone; rw [he₀_apply] at hexp; rw [hexp]
    exact Finset.sum_bij (fun j _ ↦ e_idx₀ j) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ e_idx₀.injective h) (fun ρ _ ↦ ⟨e_idx₀.symm ρ, Finset.mem_univ _,
        Equiv.apply_symm_apply _ _⟩) (fun j _ ↦ by simp [q])
  have hq_pos : ∀ ρ : ToricRay σ₀, 0 < q ρ := fun ρ₀ ↦
    lt_of_le_of_ne (hq_nonneg ρ₀) fun hq0 ↦ hw₀_prim.1 <| by
      let u₀ := primitiveGenerator Φ.lattice (Φ.isToricCone hσ₀)
      let F := PointedCone.hull ℝ ((fun ρ : ToricRay σ₀ ↦ i (u₀ ρ)) '' {ρ : ToricRay σ₀ | ρ ≠ ρ₀})
      obtain ⟨hFσ₀, _, _⟩ :=
        Toric.hull_omit_ray_face Φ.lattice ((Fan.isSimplicial_iff.1 hΦ) σ₀ hσ₀) ρ₀
      have hF_mem : F ∈ Φ.cones := Φ.mem_of_isFaceOf hσ₀ hFσ₀
      have hF_ne : F ≠ σ₀ := fun h ↦ by
        have hmem : i (u₀ ρ₀) ∈ F := h ▸ ρ₀.1.isFaceOf.le (primitiveGenerator_mem Φ.lattice _ ρ₀)
        rw [PointedCone.apply_mem_hull_image_iff (((Fan.isSimplicial_iff.1 hΦ) σ₀
          hσ₀).linearIndependent_primitiveGenerator Φ.lattice)] at hmem; exact hmem rfl
      have hF_reg := hmin F hF_mem (Toric.card_toricRay_lt_of_isFaceOf (Φ.isToricCone hσ₀).fg
        (Φ.isToricCone hσ₀).salient hFσ₀ hF_ne)
      have hv₀_in_F : i v₀ ∈ F := hv₀_exp ▸ Submodule.sum_mem _ fun ρ _ ↦
        if hρ : ρ = ρ₀ then by subst hρ; simp [← hq0]
        else PointedCone.smul_mem _ (Rat.cast_nonneg.2 (hq_nonneg ρ))
          (PointedCone.subset_hull ⟨ρ, hρ, rfl⟩)
      have hF_simp := (Fan.isSimplicial_iff.1 hΦ) F hF_mem
      have hv₀_ray_F : v₀ ∈ raySublattice Φ.lattice (Φ.isToricCone hF_mem) :=
        ((hF_simp.coneMultiplicity_eq_one_iff Φ.lattice).1
          (hF_reg.coneMultiplicity_eq_one Φ.lattice)) ▸
          mem_coneSublattice.2 (Submodule.subset_span hv₀_in_F)
      have : Finite (ToricRay F) := ToricRay.finite_of_fg (Φ.isToricCone hF_mem).fg
      let _ : Fintype (ToricRay F) := Fintype.ofFinite (ToricRay F)
      let cF := (hF_simp.rayBasis Φ.lattice).repr ⟨v₀, hv₀_ray_F⟩
      have hv₀_sum_F : v₀ = ∑ ν : ToricRay F,
          cF ν • primitiveGenerator Φ.lattice (Φ.isToricCone hF_mem) ν := by
        have h1 := congrArg (raySublattice Φ.lattice (Φ.isToricCone hF_mem)).subtype
          ((hF_simp.rayBasis Φ.lattice).sum_repr ⟨v₀, hv₀_ray_F⟩)
        simpa only [AddSubgroup.coe_subtype, map_sum, AddSubgroupClass.coe_zsmul,
          IsSimplicialCone.coe_rayBasis_apply, cF] using h1.symm
      have hw₀_sum : w₀ = ∑ ν : ToricRay F, cF ν •
          C₀.vec (e_idx₀.symm (ToricRay.faceEmbedding hFσ₀ ν)) := by
        have hv₀_sub : (⟨v₀, hv₀_cone⟩ : coneSublattice i σ₀) = ∑ ν : ToricRay F,
            cF ν • (⟨u₀ (ToricRay.faceEmbedding hFσ₀ ν), raySublattice_le_coneSublattice Φ.lattice
              (Φ.isToricCone hσ₀) (primitiveGenerator_mem_raySublattice Φ.lattice
                (Φ.isToricCone hσ₀) (ToricRay.faceEmbedding hFσ₀ ν))⟩ : coneSublattice i σ₀) :=
          Subtype.ext (by
            change (v₀ : N) = (coneSublattice i σ₀).subtype (∑ ν : ToricRay F, cF ν • _)
            rw [map_sum]; simpa only [u₀, map_zsmul, AddSubgroup.coe_subtype,
              primitiveGenerator_faceEmbedding] using hv₀_sum_F)
        rw [← he₀_apply, hv₀_sub, map_sum]
        exact Finset.sum_congr rfl fun ν _ ↦ by rw [map_zsmul, hC₀_vec, Equiv.apply_symm_apply]
      apply LatticeCone.eq_zero_of_forall_dualCoordRat_eq_zero hC₀_nd; intro j
      let z : ℤ := ∑ ν : ToricRay F,
        if j = e_idx₀.symm (ToricRay.faceEmbedding hFσ₀ ν) then cF ν else 0
      have hz : C₀.dualCoordRat w₀ j = (z : ℚ) := by
        rw [hw₀_sum, LatticeCone.dualCoordRat_def]
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
          Finset.mul_sum]; rw [Finset.sum_comm]; dsimp only [z]; push_cast
        exact Finset.sum_congr rfl fun ν _ ↦ by
          have h1 := LatticeCone.dualCoordRat_vec hC₀_nd
            (e_idx₀.symm (ToricRay.faceEmbedding hFσ₀ ν)) j
          rw [LatticeCone.dualCoordRat_def] at h1
          calc ∑ r : Fin k₀, C₀.dualBasisRat j r * ((cF ν : ℚ) *
                (C₀.vec (e_idx₀.symm (ToricRay.faceEmbedding hFσ₀ ν)) r : ℚ))
              = (cF ν : ℚ) * ∑ r : Fin k₀, C₀.dualBasisRat j r *
                  (C₀.vec (e_idx₀.symm (ToricRay.faceEmbedding hFσ₀ ν)) r : ℚ) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = if j = e_idx₀.symm (ToricRay.faceEmbedding hFσ₀ ν) then (cF ν : ℚ) else 0 := by
                rw [h1]; split_ifs <;> simp
      have hzj := hw₀_P j; rw [hz] at hzj
      have hz_ge : (0 : ℤ) ≤ z := by exact_mod_cast hzj.1
      have hz_lt : z < (1 : ℤ) := by exact_mod_cast hzj.2
      rw [hz, show z = 0 by omega, Int.cast_zero]
  have hv₀σ₀ : i v₀ ∈ σ₀ := hv₀_exp ▸ Submodule.sum_mem _ fun ρ _ ↦
    PointedCone.smul_mem _ (Rat.cast_nonneg.2 (hq_pos ρ).le)
      (ρ.1.isFaceOf.le (primitiveGenerator_mem Φ.lattice (Φ.isToricCone hσ₀) ρ))
  let Φ' := Φ.starSubdivisionAt v₀
  have hDM := dershowitzManna_starSubdivisionAt (hasMultGtOne Φ') (hasMultGtOne Φ)
    (coneMult Φ') (coneMult Φ) hσ₀ ⟨hσ₀, hσ₀_gt⟩ hv₀σ₀
    (fun C hCΦ hv₀C ↦ by
      have hCΦ' := Φ.mem_starSubdivisionAt_cones_of_notMem v₀ hCΦ hv₀C
      exact ⟨⟨fun ⟨_, h⟩ ↦ ⟨hCΦ, h⟩, fun ⟨_, h⟩ ↦ ⟨hCΦ', h⟩⟩,
        fun _ ↦ by dsimp only [coneMult]; rw [dite_eq_left hCΦ', dite_eq_left hCΦ]⟩)
    fun C hC ⟨hCΦ', hCgt⟩ hnot ↦ by
      rcases (Φ.mem_starSubdivisionAt_cones v₀).1 hC with
        ⟨hCΦ, hv₀C⟩ | ⟨σ, hσ, hv₀σ, τ, hτ, hv₀τ, rfl⟩
      · exact (hnot ⟨hCΦ, hv₀C⟩).elim
      · have hlt := regular_step_mult_lt hΦ hσ₀ hv₀_prim hq_pos hq_lt hv₀_exp hσ hτ hv₀σ hv₀τ
        have hlt' : coneMult Φ' (PointedCone.hull ℝ {i v₀} ⊔ τ) < coneMult Φ σ := by
          dsimp only [coneMult]; rwa [dite_eq_left hCΦ', dite_eq_left hσ]
        have h1 : coneMult Φ σ = coneMultiplicity Φ.lattice (Φ.isToricCone hσ) := by
          dsimp only [coneMult]; rw [dite_eq_left hσ]
        have h2 : 1 < coneMult Φ' (PointedCone.hull ℝ {i v₀} ⊔ τ) := by
          dsimp only [coneMult]; rwa [dite_eq_left hCΦ']
        exact ⟨σ, hσ, ⟨hσ, by omega⟩, hv₀σ, hlt'⟩
  subst hM
  obtain ⟨Ψ, hΨΦ', hΨ_reg⟩ := ih (nonRegM Φ') (by convert hDM) Φ' (hΦ.starSubdivisionAt v₀) rfl
  exact ⟨Ψ, hΨΦ'.trans (Φ.starSubdivisionAt_isSubdivision hv₀_prim.ne_zero), hΨ_reg⟩

/-- **General Regular Refinement Theorem**: every finite toric fan `Φ` in an integral lattice
admits a regular subdivision `Ψ`. -/
theorem exists_isRegular_isSubdivision (Φ : Fan i) :
    ∃ Ψ : Fan i, Ψ.IsSubdivision Φ ∧ Ψ.IsRegular := by
  obtain ⟨Φ₁, hΦ₁, hΦ₁_simp⟩ := Φ.exists_isSimplicial_isSubdivision
  obtain ⟨Ψ, hΨ, hΨ_reg⟩ := hΦ₁_simp.exists_isRegular_isSubdivision
  exact ⟨Ψ, hΨ.trans hΦ₁, hΨ_reg⟩

end RegularRefinement

/-! ### 3. Maximal cones, full-dimensionality, and standard orthant refinements -/

section MaximalCones

private lemma isClosed_of_fg_normed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : PointedCone ℝ V} (hC : C.FG) : IsClosed (C : Set V) := by
  obtain ⟨s, hs⟩ := hC.cone_dualFG
  rw [show (C : Set V) = ⋂ f ∈ (s : Set (Module.Dual ℝ V)), {v : V | 0 ≤ f v} from
    by rw [← hs]; ext v; simp [PointedCone.mem_dual]]
  exact isClosed_biInter fun f _ ↦ isClosed_le continuous_const f.continuous_of_finiteDimensional

private lemma span_eq_top_of_ball_subset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {y : V} {r : ℝ} (hr : 0 < r) (hball : Metric.ball y r ⊆ S) :
    Submodule.span ℝ S = ⊤ := by
  rw [_root_.eq_top_iff]; intro z _
  have hy : y ∈ Submodule.span ℝ S := Submodule.subset_span (hball (Metric.mem_ball_self hr))
  by_cases hz : z = 0; · subst hz; exact zero_mem _
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
  let t : ℝ := r / (2 * ‖z‖); have ht : 0 < t := by positivity
  have hmem : y + t • z ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]; rw [show r / (2 * ‖z‖) * ‖z‖ = r / 2 by field_simp]; linarith
  exact (inv_smul_smul₀ ht.ne' z).symm ▸
    Submodule.smul_mem _ t⁻¹ (by simpa using sub_mem (Submodule.subset_span (hball hmem)) hy)

/-- Maximal cones of a finite fan with `Φ.support ⊆ closure (interior Φ.support)` span `V`. -/
theorem finrank_span_eq_of_maximal_of_subset_closure_interior
    {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}
    (Φ : Fan i) (hsupp : Φ.support ⊆ closure (interior Φ.support))
    {σ : PointedCone ℝ V} (hmax : Maximal (· ∈ Φ.cones) σ) :
    Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = Module.finrank ℝ V := by
  classical
  have := Φ.lattice.finiteDimensional; have hσ : σ ∈ Φ.cones := hmax.prop
  suffices hspan : Submodule.span ℝ (σ : Set V) = ⊤ by rw [hspan, finrank_top]
  by_cases hbot : σ = ⊥
  · have hsub_zero : Φ.support ⊆ ({0} : Set V) := fun x hx ↦ by
      obtain ⟨τ, hτ, hxτ⟩ := Φ.mem_support.1 hx
      rwa [(hmax.eq_of_le hτ (hbot ▸ bot_le)).symm.trans hbot] at hxτ
    obtain ⟨y, -, hy⟩ :=
      mem_closure_iff.1 (hsupp (Φ.zero_mem_support hσ)) Set.univ isOpen_univ trivial
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
    exact span_eq_top_of_ball_subset hr (y := 0) (by
      have h0 := (hball.trans interior_subset).trans hsub_zero
      obtain rfl : y = 0 := h0 (Metric.mem_ball_self hr); exact h0.trans (by simp [hbot]))
  · have : Finite (ToricRay σ) := ToricRay.finite_of_fg (Φ.isToricCone hσ).fg
    let _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
    let x₀ : V := ∑ ρ : ToricRay σ, i (primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ)
    have hx₀σ : x₀ ∈ σ := Submodule.sum_mem _ fun ρ _ ↦
      ρ.1.isFaceOf.le (primitiveGenerator_mem Φ.lattice (Φ.isToricCone hσ) ρ)
    have hx₀_nmem : ∀ τ ∈ Φ.cones, τ ≠ σ → x₀ ∉ τ := fun τ hτ hne hx₀τ ↦ by
      have hfin : (∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ) (Φ.isToricCone hσ).fg,
          i (primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ)) = x₀ :=
        Finset.sum_subset (Finset.subset_univ _) fun ρ _ hρ ↦
          (hρ ((ToricRay.mem_faceFinset _ _).2 ρ.1.isFaceOf.le)).elim
      have hx₀_sum : i (∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ)
          (Φ.isToricCone hσ).fg, primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ) ∈ σ ⊓ τ :=
        by rw [map_sum, hfin]; exact ⟨hx₀σ, hx₀τ⟩
      exact hne (hmax.eq_of_le hτ (((Φ.isToricCone hσ).le_of_isFaceOf_of_sum_primitiveGenerator_mem
        Φ.lattice (Φ.inf_isFaceOf_left hσ hτ) hx₀_sum).trans inf_le_right)).symm
    let K : Set V := ⋃ τ ∈ Φ.finite_cones.toFinset.erase σ, (τ : Set V)
    have hK_closed : IsClosed K := (Φ.finite_cones.toFinset.erase σ).finite_toSet.isClosed_biUnion
      fun τ hτ ↦ isClosed_of_fg_normed
        (Φ.isToricCone ((Φ.finite_cones.mem_toFinset).1 (Finset.mem_erase.1 hτ).2)).fg
    have hx₀_nmem_K : x₀ ∉ K := by
      simp only [K, Set.mem_iUnion, Finset.mem_erase, Set.Finite.mem_toFinset, exists_prop,
        not_exists, not_and]; exact fun τ hτ ↦ hx₀_nmem τ hτ.2 hτ.1
    obtain ⟨y, hyU, hyint⟩ := mem_closure_iff.1 (hsupp (Φ.subset_support hσ hx₀σ))
      (Kᶜ) hK_closed.isOpen_compl hx₀_nmem_K
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hK_closed.isOpen_compl y hyU
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.1 isOpen_interior y hyint
    refine span_eq_top_of_ball_subset (lt_min hr₁ hr₂) (y := y) fun z hz ↦ ?_
    obtain ⟨τ, hτ, hzτ⟩ := Φ.mem_support.1
      (interior_subset (hball₂ (Metric.ball_subset_ball (min_le_right _ _) hz)))
    by_cases hτσ : τ = σ; · exact hτσ ▸ hzτ
    exact (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz)
      (Set.mem_biUnion (Finset.mem_erase.2 ⟨hτσ, (Φ.finite_cones.mem_toFinset).2 hτ⟩) hzτ)).elim

/-- Every maximal cone of a finite fan whose support is convex with nonempty interior spans the
ambient space. -/
theorem finrank_span_eq_of_maximal_of_convex_interior_nonempty
    {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}
    (Φ : Fan i) (hconv : Convex ℝ Φ.support) (hint : (interior Φ.support).Nonempty)
    {σ : PointedCone ℝ V} (hmax : Maximal (· ∈ Φ.cones) σ) :
    Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = Module.finrank ℝ V :=
  Φ.finrank_span_eq_of_maximal_of_subset_closure_interior
    (subset_closure.trans (hconv.closure_interior_eq_closure_of_nonempty_interior hint).symm.subset)
    hmax

/-- Every maximal cone of a complete finite fan spans the ambient space. -/
theorem finrank_span_eq_of_maximal_of_isComplete
    {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}
    (Φ : Fan i) (hcomp : Φ.IsComplete) {σ : PointedCone ℝ V} (hmax : Maximal (· ∈ Φ.cones) σ) :
    Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = Module.finrank ℝ V :=
  Φ.finrank_span_eq_of_maximal_of_subset_closure_interior (by
    rw [show Φ.support = Set.univ from Set.eq_univ_iff_forall.2 fun x ↦
      Φ.mem_support.2 (Φ.isComplete_iff.1 hcomp x), interior_univ, closure_univ]) hmax

private lemma orthant_subset_closure_interior (n : ℕ) :
    ({v : Fin n → ℝ | ∀ j, 0 ≤ v j} : Set (Fin n → ℝ)) ⊆
      closure (interior {v : Fin n → ℝ | ∀ j, 0 ≤ v j}) := by
  intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
  let δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε; let y : Fin n → ℝ := fun j ↦ x j + δ
  refine ⟨y, mem_interior.2 ⟨Metric.ball y δ, fun z hz j ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hδ⟩, ?_⟩
  · have hnorm : |z j - y j| < δ :=
      lt_of_le_of_lt (norm_le_pi_norm (z - y) j) (Metric.mem_ball.1 hz)
    have hxj := hx j; linarith [(abs_lt.1 hnorm).1]
  · rw [dist_eq_norm, pi_norm_lt_iff hε]; intro j
    simp only [Pi.sub_apply, Real.norm_eq_abs, y, sub_add_cancel_left, abs_neg, abs_of_pos hδ]
    dsimp [δ]; linarith

/-- Maximal cones of a finite fan on `ℤ^n ↪ ℝ^n` supporting `{v | ∀ j, 0 ≤ v j}` span `ℝ^n`. -/
theorem finrank_span_eq_of_isMaximal_of_support_eq_orthant {n : ℕ}
    {Φ : Fan ((Int.castAddHom ℝ).compLeft (Fin n))}
    (hsupp : Φ.support = {v : Fin n → ℝ | ∀ j, 0 ≤ v j})
    {σ : PointedCone ℝ (Fin n → ℝ)} (hmax : Maximal (· ∈ Φ.cones) σ) :
    Module.finrank ℝ (Submodule.span ℝ (σ : Set (Fin n → ℝ))) = n := by
  simpa [Module.finrank_fin_fun] using Φ.finrank_span_eq_of_maximal_of_subset_closure_interior
    (hsupp ▸ orthant_subset_closure_interior n) hmax

/-- Maximal cones of a regular fan on `ℤ^n ↪ ℝ^n` supporting `{v | ∀ j, 0 ≤ v j}` have `n` rays. -/
theorem IsRegular.card_toricRay_eq_of_isMaximal {n : ℕ}
    {Φ : Fan ((Int.castAddHom ℝ).compLeft (Fin n))} (hΦ : Φ.IsRegular)
    (hsupp : Φ.support = {v : Fin n → ℝ | ∀ j, 0 ≤ v j})
    {σ : PointedCone ℝ (Fin n → ℝ)} (hmax : Maximal (· ∈ Φ.cones) σ) :
    Nat.card (ToricRay σ) = n := by
  rw [← ((Fan.isSimplicial_iff.1 hΦ.isSimplicial) σ hmax.prop).finrank_span]
  exact Φ.finrank_span_eq_of_isMaximal_of_support_eq_orthant hsupp hmax

/-- Primitive ray generators of any maximal cone of a regular fan on `ℤ^n ↪ ℝ^n` supporting
`{v | ∀ j, 0 ≤ v j}` form a `ℤ`-basis of `Fin n → ℤ`. -/
theorem IsRegular.exists_basis_primitiveGenerator_of_isMaximal {n : ℕ}
    {Φ : Fan ((Int.castAddHom ℝ).compLeft (Fin n))} (hΦ : Φ.IsRegular)
    (hsupp : Φ.support = {v : Fin n → ℝ | ∀ j, 0 ≤ v j})
    {σ : PointedCone ℝ (Fin n → ℝ)} (hmax : Maximal (· ∈ Φ.cones) σ) :
    ∃ (e : Fin n ≃ ToricRay σ) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)),
      ∀ j : Fin n, b j = primitiveGenerator Φ.lattice (Φ.isToricCone hmax.prop) (e j) := by
  have : Finite (ToricRay σ) := ToricRay.finite_of_fg (Φ.isToricCone hmax.prop).fg
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
  have hcard : Nat.card (ToricRay σ) = n := hΦ.card_toricRay_eq_of_isMaximal hsupp hmax
  obtain ⟨bRay, hbRay⟩ := Toric.exists_basis_primitiveGenerator_of_card_eq Φ.lattice
    ((Fan.isRegular_iff.1 hΦ) σ hmax.prop) (by simpa [Module.finrank_fin_fun] using hcard)
  let e : Fin n ≃ ToricRay σ :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hcard])).symm
  exact ⟨e, bRay.reindex e.symm, fun j ↦ by simp [hbRay]⟩

end MaximalCones

end TauCeti.Toric.Fan

/-! ### 4. Rank-2 and rank-3 regular-subdivision and orthant witnesses -/

namespace Toric

open TauCeti TauCeti.Toric PaperLib.Toric

private lemma hull_singleton_sup_eq_hull_insert {V : Type*} [AddCommGroup V] [Module ℝ V]
    {w : V} {S : Set V} :
    PointedCone.hull ℝ {w} ⊔ PointedCone.hull ℝ S = PointedCone.hull ℝ (insert w S) :=
  le_antisymm (sup_le (Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))
    (Submodule.span_mono (Set.subset_insert _ _))) (Submodule.span_le.2 fun _ hx ↦ hx.elim
      (fun h ↦ h ▸ Submodule.mem_sup_left (PointedCone.subset_hull rfl))
      (fun h ↦ Submodule.mem_sup_right (PointedCone.subset_hull h)))

private lemma realCharacter_fin2Char_apply (a b : ℤ) (x : Fin 2 → ℝ) :
    (isIntegralLattice_intCast 2).realCharacter (fin2Char a b) x = a * x 0 + b * x 1 := by
  let φ : Module.Dual ℝ (Fin 2 → ℝ) :=
    (a : ℝ) • LinearMap.proj (R := ℝ) (0 : Fin 2) + (b : ℝ) • LinearMap.proj (R := ℝ) (1 : Fin 2)
  rw [← (isIntegralLattice_intCast 2).eq_realCharacter (φ := φ) fun n ↦ by simp [φ]]; simp [φ]

private lemma mem_quadricCone_iff (x : Fin 2 → ℝ) : x ∈ quadricCone ↔ 0 ≤ x 1 ∧ x 1 ≤ 2 * x 0 := by
  rw [quadricCone_def, Submodule.mem_span_pair]; constructor
  · rintro ⟨a, b, rfl⟩; have ha : (0 : ℝ) ≤ a := a.2; have hb : (0 : ℝ) ≤ b := b.2
    simp only [← Nonneg.coe_smul, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero]; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; refine ⟨⟨x 0 - x 1 / 2, by linarith⟩, ⟨x 1 / 2, by linarith⟩, ?_⟩
    ext j; fin_cases j <;> simp [Nonneg.mk_smul]

private lemma eq_hull_singleton_of_le_of_ne_bot {V : Type*} [AddCommGroup V] [Module ℝ V]
    {τ : PointedCone ℝ V} {w : V} (hle : τ ≤ PointedCone.hull ℝ {w}) (hne : τ ≠ ⊥) :
    τ = PointedCone.hull ℝ {w} := by
  refine le_antisymm hle (Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_))
  obtain ⟨x, hxτ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨c, hc, hcw⟩ := PointedCone.mem_hull_singleton.1 (hle hxτ)
  have hc0 : c ≠ 0 := fun h0 ↦ hx0 (by simpa [h0] using hcw.symm)
  exact (by rw [← hcw, inv_smul_smul₀ hc0] : w = c⁻¹ • x) ▸
    PointedCone.smul_mem _ (inv_nonneg.2 hc) hxτ

private lemma isRegularCone_hull_pair_of_det {u v : Fin 2 → ℤ} (hdet : u 0 * v 1 - u 1 * v 0 = 1) :
    IsRegularCone ((Int.castAddHom ℝ).compLeft (Fin 2))
      (PointedCone.hull ℝ {(Int.castAddHom ℝ).compLeft (Fin 2) u,
        (Int.castAddHom ℝ).compLeft (Fin 2) v}) := by
  let b : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ) := Module.Basis.ofEquivFun
    ({ toFun := fun n j ↦ if j = 0 then v 1 * n 0 - v 0 * n 1 else u 0 * n 1 - u 1 * n 0
       invFun := fun m j ↦ m 0 * u j + m 1 * v j
       left_inv := fun n ↦ funext fun j ↦ by
         fin_cases j <;> simp <;> [linear_combination n 0 * hdet; linear_combination n 1 * hdet]
       right_inv := fun m ↦ funext fun j ↦ by
         fin_cases j <;> simp <;> [linear_combination m 0 * hdet; linear_combination m 1 * hdet]
       map_add' := fun _ _ ↦ funext fun j ↦ by fin_cases j <;> simp <;> ring
       map_smul' := fun _ _ ↦ funext fun j ↦ by fin_cases j <;> simp <;> ring } :
      (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ))
  have hb0 : b 0 = u := by ext j; fin_cases j <;> simp [b, Module.Basis.ofEquivFun]
  have hb1 : b 1 = v := by ext j; fin_cases j <;> simp [b, Module.Basis.ofEquivFun]
  have hset : (Int.castAddHom ℝ).compLeft (Fin 2) '' (b '' Set.univ) =
      {(Int.castAddHom ℝ).compLeft (Fin 2) u, (Int.castAddHom ℝ).compLeft (Fin 2) v} := by
    ext z; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨k, -, rfl⟩, rfl⟩; fin_cases k <;> simp [hb0, hb1]
    · rintro (rfl | rfl) <;>
        [exact ⟨_, ⟨0, trivial, rfl⟩, by rw [hb0]⟩; exact ⟨_, ⟨1, trivial, rfl⟩, by rw [hb1]⟩]
  exact hset ▸ isRegularCone_hull_image_basis (isIntegralLattice_intCast 2) b Set.univ

/-- **Rank-2 simplicial desingularization witness**: star-subdividing `quadricCone` (`mult = 2`)
at `(1, 1)` produces a regular subdivision. -/
theorem quadricCone_starSubdivisionAt_isSubdivision_and_isRegular :
    let Φ := Fan.ofCone (isIntegralLattice_intCast 2) isSimplicialCone_quadricCone.toIsToricCone
    let Ψ := Φ.starSubdivisionAt ![1, 1]
    Ψ.IsSubdivision Φ ∧ Ψ.IsRegular := by
  let i₂ := (Int.castAddHom ℝ).compLeft (Fin 2); let hi₂ := isIntegralLattice_intCast 2
  let Φ := Fan.ofCone hi₂ isSimplicialCone_quadricCone.toIsToricCone; let v : Fin 2 → ℤ := ![1, 1]
  refine ⟨Φ.starSubdivisionAt_isSubdivision (fun h ↦ by simpa [v] using congrFun h 0), ?_⟩
  let f₁ := hi₂.realCharacter (fin2Char 0 1); let f₂ := hi₂.realCharacter (fin2Char 2 (-1))
  have hf₁ (x : Fin 2 → ℝ) : f₁ x = x 1 := by simp [f₁, realCharacter_fin2Char_apply]
  have hf₂ (x : Fin 2 → ℝ) : f₂ x = 2 * x 0 - x 1 := by
    simp [f₂, realCharacter_fin2Char_apply]; ring
  have hmem (x : Fin 2 → ℝ) : x ∈ quadricCone ↔ 0 ≤ f₁ x ∧ 0 ≤ f₂ x := by
    rw [mem_quadricCone_iff, hf₁, hf₂]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨a, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨a, by linarith⟩⟩
  let τ₁ := quadricCone ⊓ PointedCone.ofSubmodule (LinearMap.ker f₁)
  let τ₂ := quadricCone ⊓ PointedCone.ofSubmodule (LinearMap.ker f₂)
  let C₁ := PointedCone.hull ℝ {i₂ v} ⊔ τ₁; let C₂ := PointedCone.hull ℝ {i₂ v} ⊔ τ₂
  have hv_in : i₂ v ∈ quadricCone := (hmem _).2 ⟨by simp [hf₁, i₂, v], by simp [hf₂, i₂, v]⟩
  have hτ₁_eq : τ₁ = PointedCone.hull ℝ {![1, 0]} :=
    eq_hull_singleton_of_le_of_ne_bot (fun x hx ↦ by
      rw [Submodule.mem_inf, PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker, hf₁,
        mem_quadricCone_iff] at hx
      exact PointedCone.mem_hull_singleton.2 ⟨x 0, by linarith [hx.1.2], by
        ext j; fin_cases j <;> simp [hx.2]⟩) fun h ↦
      one_ne_zero (congrFun ((Submodule.mem_bot ℝ).1
        (h.le (x := (![1, 0] : Fin 2 → ℝ))
          ⟨(mem_quadricCone_iff ![1, 0]).2 (by norm_num), by simp [hf₁]⟩)) 0)
  have hτ₂_eq : τ₂ = PointedCone.hull ℝ {![1, 2]} :=
    eq_hull_singleton_of_le_of_ne_bot (fun x hx ↦ by
      rw [Submodule.mem_inf, PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker, hf₂,
        mem_quadricCone_iff] at hx
      exact PointedCone.mem_hull_singleton.2 ⟨x 0, by linarith [hx.1.1, hx.1.2], by
        ext j; fin_cases j <;> [simp; (simp; linarith [hx.2])]⟩) fun h ↦
      one_ne_zero (congrFun ((Submodule.mem_bot ℝ).1
        (h.le (x := (![1, 2] : Fin 2 → ℝ))
          ⟨(mem_quadricCone_iff ![1, 2]).2 (by norm_num), by simp [hf₂]⟩)) 0)
  have hC₁_reg : IsRegularCone i₂ C₁ :=
    (show C₁ = PointedCone.hull ℝ {i₂ ![1, 0], i₂ v} by
      change PointedCone.hull ℝ {i₂ v} ⊔ τ₁ = _
      rw [hτ₁_eq, show (![1, 0] : Fin 2 → ℝ) = i₂ ![1, 0] from by ext j; fin_cases j <;> simp [i₂],
        hull_singleton_sup_eq_hull_insert, Set.pair_comm]) ▸
      isRegularCone_hull_pair_of_det (u := ![1, 0]) (v := v) (by norm_num [v])
  have hC₂_reg : IsRegularCone i₂ C₂ :=
    (show C₂ = PointedCone.hull ℝ {i₂ v, i₂ ![1, 2]} by
      change PointedCone.hull ℝ {i₂ v} ⊔ τ₂ = _
      rw [hτ₂_eq, show (![1, 2] : Fin 2 → ℝ) = i₂ ![1, 2] from by ext j; fin_cases j <;> simp [i₂],
        hull_singleton_sup_eq_hull_insert]) ▸
      isRegularCone_hull_pair_of_det (u := v) (v := ![1, 2]) (by norm_num [v])
  have hface_of_sup : ∀ {f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ}, (∀ x ∈ quadricCone, 0 ≤ f x) →
      let τ := quadricCone ⊓ PointedCone.ofSubmodule (LinearMap.ker f)
      τ.IsFaceOf (PointedCone.hull ℝ {i₂ v} ⊔ τ) := fun {f} hf ↦ by
    let τ := quadricCone ⊓ PointedCone.ofSubmodule (LinearMap.ker f)
    have h1 := (PointedCone.isFaceOf_inf_ker hf).inf_of_le
      (sup_le (Submodule.span_le.2 (Set.singleton_subset_iff.2 hv_in)) inf_le_left :
        PointedCone.hull ℝ {i₂ v} ⊔ τ ≤ quadricCone)
    have hinf : (PointedCone.hull ℝ {i₂ v} ⊔ τ) ⊓ τ = τ := inf_eq_right.2 le_sup_right
    change ((PointedCone.hull ℝ {i₂ v} ⊔ τ) ⊓ τ).IsFaceOf _ at h1; rwa [hinf] at h1
  have hdom : ∀ F : PointedCone ℝ (Fin 2 → ℝ), F.IsFaceOf quadricCone → i₂ v ∉ F →
      F ≤ τ₁ ∨ F ≤ τ₂ := fun F hF hvF ↦ by
    by_contra hnot; push Not at hnot; obtain ⟨h1, h2⟩ := hnot
    have hex {f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ} (hf : ∀ x ∈ quadricCone, 0 ≤ f x)
        (hn : ¬ F ≤ quadricCone ⊓ PointedCone.ofSubmodule (LinearMap.ker f)) : ∃ x ∈ F, 0 < f x :=
      by by_contra hall; push Not at hall
         exact hn fun x hx ↦ ⟨hF.le hx, le_antisymm (hall x hx) (hf x (hF.le hx))⟩
    obtain ⟨x, hxF, hx1⟩ := hex (fun z hz ↦ ((hmem z).1 hz).1) h1
    obtain ⟨y, hyF, hy2⟩ := hex (fun z hz ↦ ((hmem z).1 hz).2) h2
    have hw₁ : 0 < f₁ (i₂ v) := by simp [hf₁, i₂, v]
    have hw₂ : 0 < f₂ (i₂ v) := by norm_num [hf₂, i₂, v]
    have hxy1 : 0 < f₁ (x + y) := by rw [map_add]; linarith [((hmem y).1 (hF.le hyF)).1]
    have hxy2 : 0 < f₂ (x + y) := by rw [map_add]; linarith [((hmem x).1 (hF.le hxF)).2]
    let c := min (f₁ (x + y) / f₁ (i₂ v)) (f₂ (x + y) / f₂ (i₂ v))
    have hrem : (x + y) - c • i₂ v ∈ quadricCone := (hmem _).2 ⟨by
      rw [map_sub, map_smul, smul_eq_mul, sub_nonneg, ← le_div_iff₀ hw₁]; exact min_le_left _ _, by
      rw [map_sub, map_smul, smul_eq_mul, sub_nonneg, ← le_div_iff₀ hw₂]; exact min_le_right _ _⟩
    exact hvF (hF.mem_of_smul_add_mem hv_in hrem (lt_min (div_pos hxy1 hw₁) (div_pos hxy2 hw₂))
      (by rw [add_sub_cancel]; exact add_mem hxF hyF))
  have hray_reg : IsRegularCone i₂ (PointedCone.hull ℝ {i₂ v}) :=
    isRegularCone_hull_singleton hi₂ (isPrimitive_def.2 ⟨LinearMap.proj 0, by simp [v]⟩)
  rw [Fan.isRegular_iff]; intro F hF
  rcases (Φ.mem_starSubdivisionAt_cones v).1 hF with ⟨hFΦ, hvF⟩ | ⟨σ', hσ', -, τ, hτ, hvτ, rfl⟩
  · by_cases hbot : F = ⊥; · subst hbot; exact isRegularCone_bot hi₂
    rcases hdom F ((Fan.mem_ofCone_cones hi₂ _).1 hFΦ) hvF with h1 | h2
    · rw [eq_hull_singleton_of_le_of_ne_bot (h1.trans hτ₁_eq.le) hbot, ← hτ₁_eq]
      exact hC₁_reg.of_isFaceOf (hface_of_sup fun x hx ↦ ((hmem x).1 hx).1)
    · rw [eq_hull_singleton_of_le_of_ne_bot (h2.trans hτ₂_eq.le) hbot, ← hτ₂_eq]
      exact hC₂_reg.of_isFaceOf (hface_of_sup fun x hx ↦ ((hmem x).1 hx).2)
  · by_cases hbot : τ = ⊥; · subst hbot; simpa using hray_reg
    rcases hdom τ (hτ.trans ((Fan.mem_ofCone_cones hi₂ _).1 hσ')) hvτ with h1 | h2
    · rw [eq_hull_singleton_of_le_of_ne_bot (h1.trans hτ₁_eq.le) hbot, ← hτ₁_eq]; exact hC₁_reg
    · rw [eq_hull_singleton_of_le_of_ne_bot (h2.trans hτ₂_eq.le) hbot, ← hτ₂_eq]; exact hC₂_reg

/-- **Rank-2 singular quadric witness**: star-subdividing `singularQuadricCone` at `(1, 0)`. -/
theorem singularQuadricCone_starSubdivisionAt_isSubdivision_and_isRegular :
    let Φ := Fan.ofCone (isIntegralLattice_intCast 2) isToricCone_singularQuadricCone
    (Φ.starSubdivisionAt (Pi.single 0 1 : Fin 2 → ℤ)).IsSubdivision Φ ∧
      (Φ.starSubdivisionAt (Pi.single 0 1 : Fin 2 → ℤ)).IsRegular :=
  ⟨(Fan.ofCone (isIntegralLattice_intCast 2)
      isToricCone_singularQuadricCone).starSubdivisionAt_isSubdivision (by simp),
   isRegular_starSubdivisionAt_singularQuadricCone⟩

/-- **Rank-3 non-simplicial witness**: `squarePyramidCone` admits a regular subdivision. -/
theorem squarePyramidCone_exists_isRegular_isSubdivision :
    ∃ Ψ : Fan ((Int.castAddHom ℝ).compLeft (Fin 3)), Ψ.IsSubdivision
      (Fan.ofCone (isIntegralLattice_intCast 3) isToricCone_squarePyramidCone) ∧ Ψ.IsRegular :=
  (Fan.ofCone (isIntegralLattice_intCast 3)
    isToricCone_squarePyramidCone).exists_isRegular_isSubdivision

/-- **Orthant maximal-cone witness**: on `ℤ² ⊆ ℝ²`, `positiveQuadrantCone` spans `ℝ²`, has `2` rays,
and its primitive generators form a `ℤ`-basis of `Fin 2 → ℤ`. -/
theorem positiveQuadrantCone_maximal_orthant_witness :
    let Φ := Fan.ofCone (isIntegralLattice_intCast 2)
      isRegularCone_positiveQuadrantCone.toIsToricCone
    Φ.IsRegular ∧ Φ.support = {v : Fin 2 → ℝ | ∀ j, 0 ≤ v j} ∧
      Maximal (· ∈ Φ.cones) positiveQuadrantCone ∧
      Module.finrank ℝ (Submodule.span ℝ (positiveQuadrantCone : Set (Fin 2 → ℝ))) = 2 ∧
      Nat.card (ToricRay positiveQuadrantCone) = 2 ∧
      ∃ (e : Fin 2 ≃ ToricRay positiveQuadrantCone) (b : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ)),
        ∀ j : Fin 2, b j = primitiveGenerator Φ.lattice
          (Φ.isToricCone ((Fan.mem_ofCone_cones _ _).2 (PointedCone.IsFaceOf.refl _))) (e j) := by
  let Φ := Fan.ofCone (isIntegralLattice_intCast 2)
    isRegularCone_positiveQuadrantCone.toIsToricCone
  have hΦ := Fan.isRegular_ofCone (isIntegralLattice_intCast 2) isRegularCone_positiveQuadrantCone
  have hsupp : Φ.support = {v : Fin 2 → ℝ | ∀ j, 0 ≤ v j} := by
    rw [Fan.support_ofCone]; ext v; rw [SetLike.mem_coe, mem_positiveQuadrantCone_iff]
    exact ⟨fun ⟨h0, h1⟩ j ↦ by fin_cases j <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩
  have hmax : Maximal (· ∈ Φ.cones) positiveQuadrantCone :=
    ⟨(Fan.mem_ofCone_cones _ _).2 (PointedCone.IsFaceOf.refl _),
      fun τ hτ _ ↦ ((Fan.mem_ofCone_cones _ _).1 hτ).le⟩
  exact ⟨hΦ, hsupp, hmax, Φ.finrank_span_eq_of_isMaximal_of_support_eq_orthant hsupp hmax,
    hΦ.card_toricRay_eq_of_isMaximal hsupp hmax,
    hΦ.exists_basis_primitiveGenerator_of_isMaximal hsupp hmax⟩

end Toric
