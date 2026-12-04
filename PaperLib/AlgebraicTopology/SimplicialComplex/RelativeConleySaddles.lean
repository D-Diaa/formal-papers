/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialConleyHomology

/-!
# Isolated-Simplex Conley Saddles and Two-Component Witnesses

This module complements `PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialConleyHomology`
with explicit isolated-simplex relative homology computations and concrete Morse-saddle and
direct-sum witnesses, proved under standard Lean axioms.

## Main definitions

- `PreAbstractSimplicialComplex.relHomologyEquivSelfOfUniqueSimplex`: when a simplicial pair
  `(L, J)` has a unique relative `n`-simplex and empty relative `(n + 1)`- and `(n - 1)`-simplices,
  `H_n(L, J; R) ≃ₗ[R] R`, sending the homology class of a cycle to its coefficient on the unique
  relative `n`-simplex.
- `PreAbstractSimplicialComplex.twoEdgeComplex`, `PreAbstractSimplicialComplex.twoEdgeBoundary`,
  `PreAbstractSimplicialComplex.twoEdgeMorseComponentEquivBool`: a disconnected two-edge pair on
  `Fin 4` whose Morse components are indexed by `Bool`.

## Main results

- `PreAbstractSimplicialComplex.isMorseSaddle_simplex_pair`,
  `PreAbstractSimplicialComplex.isMorseSaddle_simplex_fin_two_one`: any nondegenerate edge
  `{a, b}` relative to its boundary `{a} ⊔ {b}` is a Morse `1`-saddle over any division ring `𝔽`.
- `PreAbstractSimplicialComplex.twoEdge_component_isMorseSaddle`,
  `PreAbstractSimplicialComplex.twoEdgePair_relHomology_finrank_one`,
  `PreAbstractSimplicialComplex.twoEdgePair_relHomology_subsingleton_of_ne_one`: each Morse
  component of `(twoEdgeComplex, twoEdgeBoundary)` is a `1`-saddle, with
  `dim_𝔽 H_1(twoEdgeComplex, twoEdgeBoundary; 𝔽) = 2` and `H_k = 0` for `k ≠ 1`.

## References

- C. Conley, *Isolated Invariant Sets and the Morse Index*, CBMS Reg. Conf. Ser. Math. 38, AMS
  (1978), doi:10.1090/cbms/038.
- R. Forman, *Morse Theory for Cell Complexes*, Adv. Math. 134 (1998), 90–145,
  doi:10.1006/aima.1997.1650.
- D. N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms Comput. Math. 21, Springer-Verlag,
  Berlin (2007), doi:10.1007/978-3-540-71962-5.
- M. Mrozek, *Conley–Morse–Forman Theory for Combinatorial Multivector Fields on Lefschetz
  Complexes*, Found. Comput. Math. 17 (2017), 1585–1633, doi:10.1007/s10208-016-9330-z.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Finsupp

universe u v

namespace PreAbstractSimplicialComplex

section UniqueSimplexAndSaddles

variable {ι : Type u} [LinearOrder ι]

private lemma relHomology_range_eq_bot (R : Type v) [Ring R]
    {L J : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hsucc : IsEmpty (RelSimplex L J (n + 1))) :
    LinearMap.range ((relOrderedChainComplex R L J).sc n).moduleCatToCycles = ⊥ := by
  let S := (relOrderedChainComplex R L J).sc n
  have hprev_eq : (ComplexShape.down ℕ).prev n = n + 1 := by simp
  have : Subsingleton S.X₁ := by
    change Subsingleton ((relOrderedChainComplex R L J).X ((ComplexShape.down ℕ).prev n))
    rw [hprev_eq, relOrderedChainComplex_X]
    exact inferInstanceAs (Subsingleton (RelOrderedChain L J R (n + 1)))
  rw [eq_bot_iff]; rintro _ ⟨x, rfl⟩; rw [Subsingleton.elim x 0, map_zero, Submodule.mem_bot]

private lemma relHomology_ker_eq_top (R : Type v) [Ring R]
    {L J : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hprev : ∀ m : ℕ, (ComplexShape.down ℕ).Rel n m → IsEmpty (RelSimplex L J m)) :
    LinearMap.ker ((relOrderedChainComplex R L J).sc n).g.hom = ⊤ := by
  let S := (relOrderedChainComplex R L J).sc n
  have hg0 : S.g = 0 := by
    change (relOrderedChainComplex R L J).d n ((ComplexShape.down ℕ).next n) = 0
    by_cases hrel : (ComplexShape.down ℕ).Rel n ((ComplexShape.down ℕ).next n)
    · have := hprev ((ComplexShape.down ℕ).next n) hrel
      have : Subsingleton ((relOrderedChainComplex R L J).X ((ComplexShape.down ℕ).next n)) := by
        rw [relOrderedChainComplex_X]
        exact inferInstanceAs (Subsingleton (RelOrderedChain L J R _))
      exact Limits.zero_of_target_iso_zero _ (ModuleCat.isZero_iff_subsingleton.mpr this).isoZero
    · exact (relOrderedChainComplex R L J).shape n _ hrel
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
  change S.g.hom x = 0
  rw [hg0]
  rfl

/-- Isolated-simplex relative homology isomorphism: when `(L, J)` has a unique `n`-simplex and
empty `(n + 1)`- and `(n - 1)`-simplices, `H_n(L, J; R) ≃ₗ[R] R`. -/
def relHomologyEquivSelfOfUniqueSimplex (R : Type v) [Ring R]
    {L J : PreAbstractSimplicialComplex ι} {n : ℕ} (hunq : Unique (RelSimplex L J n))
    (hsucc : IsEmpty (RelSimplex L J (n + 1)))
    (hprev : ∀ m : ℕ, (ComplexShape.down ℕ).Rel n m → IsEmpty (RelSimplex L J m)) :
    ((relOrderedChainComplex R L J).homology n : Type (max u v)) ≃ₗ[R] R :=
  let S := (relOrderedChainComplex R L J).sc n
  (((S.moduleCatHomologyIso.toLinearEquiv.trans
    (Submodule.quotEquivOfEqBot _ (relHomology_range_eq_bot R hsucc))).trans
    (LinearEquiv.ofTop _ (relHomology_ker_eq_top R hprev))).trans
    (eqToIso (relOrderedChainComplex_X R L J n)).toLinearEquiv).trans
    ((Finsupp.linearEquivFunOnFinite R R (RelSimplex L J n)).trans
      (LinearEquiv.funUnique (RelSimplex L J n) R R))

/-- Evaluating `relHomologyEquivSelfOfUniqueSimplex` on the homology class of a cycle `z`
recovers the coefficient of `z` on the unique relative `n`-simplex `hunq.default`. -/
theorem relHomologyEquivSelfOfUniqueSimplex_apply_homologyπ (R : Type v) [Ring R]
    {L J : PreAbstractSimplicialComplex ι} {n : ℕ} (hunq : Unique (RelSimplex L J n))
    (hsucc : IsEmpty (RelSimplex L J (n + 1)))
    (hprev : ∀ m : ℕ, (ComplexShape.down ℕ).Rel n m → IsEmpty (RelSimplex L J m))
    (z : ((relOrderedChainComplex R L J).sc n).cycles) :
    relHomologyEquivSelfOfUniqueSimplex R hunq hsucc hprev
        (((relOrderedChainComplex R L J).sc n).homologyπ.hom z) =
      ((eqToIso (relOrderedChainComplex_X R L J n)).toLinearEquiv
        (((relOrderedChainComplex R L J).sc n).iCycles.hom z)) hunq.default := by
  let S := (relOrderedChainComplex R L J).sc n
  have h0 : relHomologyEquivSelfOfUniqueSimplex R hunq hsucc hprev (S.homologyπ.hom z) =
      ((Finsupp.linearEquivFunOnFinite R R (RelSimplex L J n)).trans
        (LinearEquiv.funUnique (RelSimplex L J n) R R))
        ((eqToIso (relOrderedChainComplex_X R L J n)).toLinearEquiv
          ((LinearEquiv.ofTop (LinearMap.ker S.g.hom) (relHomology_ker_eq_top R hprev))
            ((Submodule.quotEquivOfEqBot _ (relHomology_range_eq_bot R hsucc))
              (S.moduleCatHomologyIso.toLinearEquiv (S.homologyπ.hom z))))) := rfl
  have h1 : S.moduleCatHomologyIso.toLinearEquiv (S.homologyπ.hom z) =
      Submodule.Quotient.mk (S.moduleCatLeftHomologyData.cyclesIso.hom.hom z) := by
    have hcomm := S.moduleCatLeftHomologyData.homologyπ_comp_homologyIso_hom
    exact congrArg (fun m ↦ m.hom z) hcomm
  have h2 : (LinearEquiv.ofTop (LinearMap.ker S.g.hom) (relHomology_ker_eq_top R hprev))
      ((Submodule.quotEquivOfEqBot _ (relHomology_range_eq_bot R hsucc))
        (S.moduleCatHomologyIso.toLinearEquiv (S.homologyπ.hom z))) =
      S.iCycles.hom z := by
    rw [h1]
    have hcomm := S.moduleCatLeftHomologyData.cyclesIso_hom_comp_i
    exact congrArg (fun m ↦ m.hom z) hcomm
  rw [h0, h2]
  rfl

/-- Evaluation characterization of `relHomologyEquivSelfOfUniqueSimplex` on cycle homology
classes. -/
theorem relHomologyEquivSelfOfUniqueSimplex_eq (R : Type v) [Ring R]
    {L J : PreAbstractSimplicialComplex ι} {n : ℕ} (hunq : Unique (RelSimplex L J n))
    (hsucc : IsEmpty (RelSimplex L J (n + 1)))
    (hprev : ∀ m : ℕ, (ComplexShape.down ℕ).Rel n m → IsEmpty (RelSimplex L J m))
    (z : ((relOrderedChainComplex R L J).sc n).cycles) :
    relHomologyEquivSelfOfUniqueSimplex R hunq hsucc hprev
        (((relOrderedChainComplex R L J).sc n).homologyπ.hom z) =
      ((eqToIso (relOrderedChainComplex_X R L J n)).toLinearEquiv
        (((relOrderedChainComplex R L J).sc n).iCycles.hom z)) hunq.default :=
  relHomologyEquivSelfOfUniqueSimplex_apply_homologyπ R hunq hsucc hprev z

/-- For any `a, b : ι`, `(simplex {a, b}, simplexBoundary {a, b})` has Morse difference
`{({a, b} : Finset ι)}`. -/
theorem morseDifference_simplex_pair (a b : ι) :
    morseDifference (simplex ({a, b} : Finset ι)) (simplexBoundary ({a, b} : Finset ι)) =
      {({a, b} : Finset ι)} := by
  ext σ
  simp only [mem_morseDifference_iff, mem_simplex, mem_simplexBoundary_iff_mem_simplex_ne,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨h, hnot⟩ ↦ by_contra fun hne ↦ hnot ⟨h, hne⟩, fun h ↦ ?_⟩
  subst h; exact ⟨⟨⟨a, Finset.mem_insert_self a {b}⟩, Finset.Subset.rfl⟩, fun ⟨_, hn⟩ ↦ hn rfl⟩

/-- The closure subcomplex of `{({a, b} : Finset ι)}` in `simplex {a, b}` is `simplex {a, b}`. -/
theorem closureSubcomplex_simplex_pair (a b : ι) :
    closureSubcomplex (simplex ({a, b} : Finset ι)) {({a, b} : Finset ι)} =
      simplex ({a, b} : Finset ι) :=
  le_antisymm (closureSubcomplex_le_self _ _) fun _ hσ ↦
    let h := mem_simplex.mp hσ
    mem_closureSubcomplex_iff.mpr
      ⟨h.1, {a, b}, Set.mem_singleton _, self_mem_simplex.mpr ⟨a, Finset.mem_insert_self a {b}⟩,
        h.2⟩

/-- The Morse link of `{({a, b} : Finset ι)}` in `(simplex {a, b}, simplexBoundary {a, b})` is
`simplexBoundary {a, b}`. -/
theorem morseLink_simplex_pair (a b : ι) :
    morseLink (simplex ({a, b} : Finset ι)) (simplexBoundary ({a, b} : Finset ι))
        {({a, b} : Finset ι)} = simplexBoundary ({a, b} : Finset ι) := by
  rw [morseLink_def, closureSubcomplex_simplex_pair]
  exact inf_of_le_right simplexBoundary_le_simplex

/-- `{({a, b} : Finset ι)}` in `(simplex {a, b}, simplexBoundary {a, b})` for `a ≠ b` is a
Morse `1`-saddle over any division ring `𝔽`. -/
theorem isMorseSaddle_simplex_pair (𝔽 : Type v) [DivisionRing 𝔽] {a b : ι} (hab : a ≠ b) :
    IsMorseSaddle 𝔽 (simplex ({a, b} : Finset ι)) (simplexBoundary ({a, b} : Finset ι))
      {({a, b} : Finset ι)} 1 := by
  rw [isMorseSaddle_iff_linearEquiv]
  have hcl := closureSubcomplex_simplex_pair a b; have hlk := morseLink_simplex_pair a b
  have hrel_iff : ∀ k (σ : RelSimplex (simplex ({a, b} : Finset ι))
      (simplexBoundary ({a, b} : Finset ι)) k), σ.1 = {a, b} ∧ k = 1 := fun k σ ↦ by
    have hmem : σ.1 ∈ morseDifference (simplex ({a, b} : Finset ι))
        (simplexBoundary ({a, b} : Finset ι)) := mem_morseDifference_iff.mpr ⟨σ.2.1.1, σ.2.1.2⟩
    rw [morseDifference_simplex_pair a b, Set.mem_singleton_iff] at hmem
    have hcard := σ.2.2; rw [hmem, Finset.card_pair hab] at hcard; exact ⟨hmem, by omega⟩
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [conleyIndex_def, conleyChainComplex_def, hcl, hlk]
    have hunq : Unique (RelSimplex (simplex ({a, b} : Finset ι))
        (simplexBoundary ({a, b} : Finset ι)) 1) :=
      { default := ⟨{a, b}, ⟨self_mem_simplex.mpr ⟨a, Finset.mem_insert_self a {b}⟩,
          self_notMem_simplexBoundary⟩, Finset.card_pair hab⟩
        uniq := fun σ ↦ RelSimplex.ext (hrel_iff 1 σ).1 }
    have hprev : ∀ m : ℕ, (ComplexShape.down ℕ).Rel 1 m →
        IsEmpty (RelSimplex (simplex ({a, b} : Finset ι))
          (simplexBoundary ({a, b} : Finset ι)) m) := fun m hm ↦ by
      rw [ComplexShape.down_Rel] at hm; exact ⟨fun σ ↦ by have := (hrel_iff m σ).2; omega⟩
    exact ⟨relHomologyEquivSelfOfUniqueSimplex 𝔽 hunq
      ⟨fun σ ↦ by have := (hrel_iff 2 σ).2; omega⟩ hprev⟩
  · rw [conleyIndex_def, conleyChainComplex_def, hcl, hlk]
    exact subsingleton_relHomology_of_isEmpty 𝔽 ⟨fun σ ↦ hk (hrel_iff k σ).2⟩

/-- Positive witness `(Δ¹, {0} ⊔ {1})` on `Fin 2`: `{0, 1}` is a Morse `1`-saddle. -/
theorem isMorseSaddle_simplex_fin_two_one (𝔽 : Type v) [DivisionRing 𝔽] :
    IsMorseSaddle 𝔽 (simplex (Finset.univ : Finset (Fin 2)))
      (simplexBoundary (Finset.univ : Finset (Fin 2))) {(Finset.univ : Finset (Fin 2))} 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv]; exact isMorseSaddle_simplex_pair 𝔽 (by decide : (0 : Fin 2) ≠ 1)

/-- Degree-`1` Conley index isomorphism `Con_1(Δ¹, {0} ⊔ {1}) ≅ ModuleCat.of 𝔽 𝔽`. -/
theorem nonempty_conleyIndex_simplex_fin_two_one_iso (𝔽 : Type v) [DivisionRing 𝔽] :
    Nonempty (conleyIndex 𝔽 (simplex (Finset.univ : Finset (Fin 2)))
      (simplexBoundary (Finset.univ : Finset (Fin 2)))
      {(Finset.univ : Finset (Fin 2))} 1 ≅ ModuleCat.of 𝔽 𝔽) :=
  (isMorseSaddle_iff_iso.mp (isMorseSaddle_simplex_fin_two_one 𝔽)).1

/-- Degree-`0` Conley index of `(Δ¹, {0} ⊔ {1})` vanishes (`Con_0 = 0`). -/
theorem subsingleton_conleyIndex_simplex_fin_two_zero (𝔽 : Type v) [DivisionRing 𝔽] :
    Subsingleton (conleyIndex 𝔽 (simplex (Finset.univ : Finset (Fin 2)))
      (simplexBoundary (Finset.univ : Finset (Fin 2)))
      {(Finset.univ : Finset (Fin 2))} 0) :=
  (isMorseSaddle_iff.mp (isMorseSaddle_simplex_fin_two_one 𝔽)).2 0 (by decide)

end UniqueSimplexAndSaddles

section TwoEdgeWitness

/-- Disconnected two-edge complex on `Fin 4`: `simplex {0, 1} ⊔ simplex {2, 3}`. -/
def twoEdgeComplex : PreAbstractSimplicialComplex (Fin 4) :=
  simplex ({0, 1} : Finset (Fin 4)) ⊔ simplex ({2, 3} : Finset (Fin 4))

/-- Definitional unfolding of `twoEdgeComplex`. -/
theorem twoEdgeComplex_def :
    twoEdgeComplex = simplex ({0, 1} : Finset (Fin 4)) ⊔ simplex ({2, 3} : Finset (Fin 4)) := by
  rfl

/-- Exit boundary of `twoEdgeComplex` consisting of `{0}, {1}, {2}, {3}`. -/
def twoEdgeBoundary : PreAbstractSimplicialComplex (Fin 4) :=
  simplexBoundary ({0, 1} : Finset (Fin 4)) ⊔ simplexBoundary ({2, 3} : Finset (Fin 4))

/-- Definitional unfolding of `twoEdgeBoundary`. -/
theorem twoEdgeBoundary_def :
    twoEdgeBoundary =
      simplexBoundary ({0, 1} : Finset (Fin 4)) ⊔ simplexBoundary ({2, 3} : Finset (Fin 4)) := by
  rfl

private lemma mem_sup_iff {κ : Type u} {K L : PreAbstractSimplicialComplex κ} {σ : Finset κ} :
    σ ∈ K ⊔ L ↔ σ ∈ K ∨ σ ∈ L := Iff.rfl

/-- The Morse difference of `(twoEdgeComplex, twoEdgeBoundary)` is `{{0, 1}, {2, 3}}`. -/
theorem twoEdge_morseDifference_eq :
    morseDifference twoEdgeComplex twoEdgeBoundary =
      {({0, 1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))} := by
  ext σ
  simp only [mem_morseDifference_iff, twoEdgeComplex, twoEdgeBoundary, mem_sup_iff, mem_simplex,
    mem_simplexBoundary_iff_mem_simplex_ne, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨h, hn⟩ ↦ h.elim (fun h ↦ by_contra fun e ↦ hn (Or.inl ⟨h, fun h0 ↦ e (Or.inl h0)⟩))
      fun h ↦ by_contra fun e ↦ hn (Or.inr ⟨h, fun h2 ↦ e (Or.inr h2)⟩), ?_⟩
  rintro (rfl | rfl)
  · refine ⟨Or.inl ⟨⟨0, Finset.mem_insert_self 0 {1}⟩, Finset.Subset.rfl⟩, ?_⟩
    rintro (⟨_, hne⟩ | ⟨⟨_, hsub⟩, _⟩) <;> [exact hne rfl; exact absurd hsub (by decide)]
  · refine ⟨Or.inr ⟨⟨2, Finset.mem_insert_self 2 {3}⟩, Finset.Subset.rfl⟩, ?_⟩
    rintro (⟨⟨_, hsub⟩, _⟩ | ⟨_, hne⟩) <;> [exact absurd hsub (by decide); exact hne rfl]

private lemma twoEdge_morseRel_eq {τ σ : morseDifference twoEdgeComplex twoEdgeBoundary} :
    morseRel twoEdgeComplex twoEdgeBoundary τ σ ↔ τ = σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ morseRel_refl τ⟩
  rw [morseRel_iff] at h
  induction h with
  | rel a b hab =>
    rw [morseFaceStep_iff] at hab
    let sa : Finset (Fin 4) := a.1; let sb : Finset (Fin 4) := b.1
    have ha : sa ∈ morseDifference twoEdgeComplex twoEdgeBoundary := a.2
    have hb : sb ∈ morseDifference twoEdgeComplex twoEdgeBoundary := b.2
    rw [twoEdge_morseDifference_eq] at ha hb
    have hab' : sa ⊆ sb := hab
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Subtype.ext (ha.trans hb.symm)
    · rw [ha, hb] at hab'; exact absurd hab' (by decide)
    · rw [ha, hb] at hab'; exact absurd hab' (by decide)
    · exact Subtype.ext (ha.trans hb.symm)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The pair `(twoEdgeComplex, twoEdgeBoundary)` has two Morse components indexed by `Bool`. -/
def twoEdgeMorseComponentEquivBool :
    MorseComponent twoEdgeComplex twoEdgeBoundary ≃ Bool where
  toFun c := MorseComponent.lift (fun σ ↦ decide (σ.1 = {2, 3}))
    (fun _ _ h ↦ by rw [twoEdge_morseRel_eq.mp h]) c
  invFun b := cond b
    (morseComponentOf twoEdgeComplex twoEdgeBoundary
      (by rw [twoEdge_morseDifference_eq]; exact Set.mem_insert_of_mem _ rfl))
    (morseComponentOf twoEdgeComplex twoEdgeBoundary
      (by rw [twoEdge_morseDifference_eq]; exact Set.mem_insert _ _))
  left_inv c := by
    revert c
    refine MorseComponent.ind fun {σ} hσ ↦ ?_
    have hσ' : σ ∈ ({({0, 1} : Finset (Fin 4)), {2, 3}} : Set (Finset (Fin 4))) := by
      rw [← twoEdge_morseDifference_eq]; exact hσ
    dsimp only
    rw [MorseComponent.lift_morseComponentOf]
    rcases hσ' with h | h
    · have hd : decide (σ = {2, 3}) = false := by rw [h]; decide
      rw [hd]
      exact (morseComponentOf_eq_iff _ _).mpr (twoEdge_morseRel_eq.mpr (Subtype.ext h.symm))
    · have hd : decide (σ = {2, 3}) = true := by rw [h]; decide
      rw [hd]
      exact (morseComponentOf_eq_iff _ _).mpr (twoEdge_morseRel_eq.mpr (Subtype.ext h.symm))
  right_inv b := by
    cases b
    · dsimp only [cond]
      rw [MorseComponent.lift_morseComponentOf]
      decide
    · dsimp only [cond]
      rw [MorseComponent.lift_morseComponentOf]
      decide

/-- Forward evaluation of `twoEdgeMorseComponentEquivBool` on a canonical component
representative. -/
@[simp]
theorem twoEdgeMorseComponentEquivBool_apply {σ : Finset (Fin 4)}
    (hσ : σ ∈ morseDifference twoEdgeComplex twoEdgeBoundary) :
    twoEdgeMorseComponentEquivBool (morseComponentOf twoEdgeComplex twoEdgeBoundary hσ) =
      decide (σ = {2, 3}) := by
  dsimp only [twoEdgeMorseComponentEquivBool]
  exact MorseComponent.lift_morseComponentOf _ _ hσ

/-- Evaluation characterization of `twoEdgeMorseComponentEquivBool` on canonical component
representatives. -/
theorem twoEdgeMorseComponentEquivBool_eq {σ : Finset (Fin 4)}
    (hσ : σ ∈ morseDifference twoEdgeComplex twoEdgeBoundary) :
    twoEdgeMorseComponentEquivBool (morseComponentOf twoEdgeComplex twoEdgeBoundary hσ) =
      decide (σ = {2, 3}) :=
  twoEdgeMorseComponentEquivBool_apply hσ

/-- Inverse evaluation of `twoEdgeMorseComponentEquivBool` at `false` (edge `{0, 1}`). -/
@[simp]
theorem twoEdgeMorseComponentEquivBool_symm_false :
    twoEdgeMorseComponentEquivBool.symm false =
      morseComponentOf twoEdgeComplex twoEdgeBoundary (σ := ({0, 1} : Finset (Fin 4)))
        (by rw [twoEdge_morseDifference_eq]; exact Set.mem_insert _ _) := by
  rfl

/-- Inverse evaluation of `twoEdgeMorseComponentEquivBool` at `true` (edge `{2, 3}`). -/
@[simp]
theorem twoEdgeMorseComponentEquivBool_symm_true :
    twoEdgeMorseComponentEquivBool.symm true =
      morseComponentOf twoEdgeComplex twoEdgeBoundary (σ := ({2, 3} : Finset (Fin 4)))
        (by rw [twoEdge_morseDifference_eq]; exact Set.mem_insert_of_mem _ rfl) := by
  rfl

private def twoEdgePair (b : Bool) : Finset (Fin 4) := cond b {2, 3} {0, 1}

private lemma twoEdge_morseComponent_eq (b : Bool) :
    morseComponent twoEdgeComplex twoEdgeBoundary
        (twoEdgeMorseComponentEquivBool.symm b) = {twoEdgePair b} := by
  ext σ; simp only [mem_morseComponent_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hσ, hq⟩
    have hσ' : σ ∈ ({({0, 1} : Finset (Fin 4)), {2, 3}} : Set (Finset (Fin 4))) := by
      rw [← twoEdge_morseDifference_eq]; exact hσ
    have hq' := congrArg twoEdgeMorseComponentEquivBool hq
    rw [twoEdgeMorseComponentEquivBool.apply_symm_apply, twoEdgeMorseComponentEquivBool_apply]
      at hq'
    cases b <;> rcases hσ' with rfl | rfl <;> first | rfl | exact absurd hq' (by decide)
  · rintro rfl
    have hσ : twoEdgePair b ∈ morseDifference twoEdgeComplex twoEdgeBoundary := by
      cases b <;> simp [twoEdgePair, twoEdge_morseDifference_eq]
    refine ⟨hσ, twoEdgeMorseComponentEquivBool.injective ?_⟩
    rw [twoEdgeMorseComponentEquivBool.apply_symm_apply, twoEdgeMorseComponentEquivBool_apply]
    simp only [twoEdgePair]
    cases b <;> [exact decide_eq_false (by decide); exact decide_eq_true rfl]

private lemma closureSubcomplex_twoEdge_eq (b : Bool) :
    closureSubcomplex twoEdgeComplex (morseComponent twoEdgeComplex twoEdgeBoundary
        (twoEdgeMorseComponentEquivBool.symm b)) = simplex (twoEdgePair b) := by
  rw [twoEdge_morseComponent_eq]
  refine le_antisymm (fun _ hτ ↦ ?_) (fun τ hτ ↦ ?_)
  · rcases mem_closureSubcomplex_iff.mp hτ with ⟨hτne, _, hσS, _, hτσ⟩
    exact mem_simplex.mpr ⟨hτne, (Set.mem_singleton_iff.mp hσS) ▸ hτσ⟩
  · have h := mem_simplex.mp hτ
    refine mem_closureSubcomplex_iff.mpr ⟨h.1, twoEdgePair b, Set.mem_singleton _, ?_, h.2⟩
    cases b <;> [exact Or.inl (self_mem_simplex.mpr (by decide));
      exact Or.inr (self_mem_simplex.mpr (by decide))]

private lemma morseLink_twoEdge_eq (b : Bool) :
    morseLink twoEdgeComplex twoEdgeBoundary (morseComponent twoEdgeComplex twoEdgeBoundary
        (twoEdgeMorseComponentEquivBool.symm b)) = simplexBoundary (twoEdgePair b) := by
  rw [morseLink_def, closureSubcomplex_twoEdge_eq]
  have hdisj : Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} := by decide
  refine le_antisymm ?_ ?_
  · rintro τ ⟨hτ, (hτ01 | hτ23)⟩ <;> cases b
    · exact hτ01
    · obtain ⟨v, hv⟩ := (mem_simplex.mp hτ).1
      exact (Finset.disjoint_right.mp hdisj ((mem_simplex.mp hτ).2 hv)
        ((mem_simplexBoundary.mp hτ01).2.subset hv)).elim
    · obtain ⟨v, hv⟩ := (mem_simplex.mp hτ).1
      exact (Finset.disjoint_left.mp hdisj ((mem_simplex.mp hτ).2 hv)
        ((mem_simplexBoundary.mp hτ23).2.subset hv)).elim
    · exact hτ23
  · cases b
    · exact le_inf simplexBoundary_le_simplex le_sup_left
    · exact le_inf simplexBoundary_le_simplex le_sup_right

/-- Each of the two Morse components of `(twoEdgeComplex, twoEdgeBoundary)` is a `1`-saddle. -/
theorem twoEdge_component_isMorseSaddle (𝔽 : Type v) [DivisionRing 𝔽] (b : Bool) :
    IsMorseSaddle 𝔽 twoEdgeComplex twoEdgeBoundary
      (morseComponent twoEdgeComplex twoEdgeBoundary (twoEdgeMorseComponentEquivBool.symm b))
      1 := by
  have hcl : ∀ (a c : Fin 4) (S : Set (Finset (Fin 4))),
      closureSubcomplex twoEdgeComplex S = simplex {a, c} →
      morseLink twoEdgeComplex twoEdgeBoundary S = simplexBoundary {a, c} → a ≠ c →
      IsMorseSaddle 𝔽 twoEdgeComplex twoEdgeBoundary S 1 := fun a c S hC hL hac ↦ by
    rw [isMorseSaddle_iff_linearEquiv]
    have hs := isMorseSaddle_iff_linearEquiv.mp (isMorseSaddle_simplex_pair 𝔽 hac)
    refine ⟨?_, fun k hk ↦ ?_⟩
    · obtain ⟨e⟩ := hs.1
      rw [conleyIndex_def, conleyChainComplex_def, closureSubcomplex_simplex_pair,
        morseLink_simplex_pair] at e
      rw [conleyIndex_def, conleyChainComplex_def, hC, hL]; exact ⟨e⟩
    · have hsub := hs.2 k hk
      rw [conleyIndex_def, conleyChainComplex_def, closureSubcomplex_simplex_pair,
        morseLink_simplex_pair] at hsub
      rw [conleyIndex_def, conleyChainComplex_def, hC, hL]; exact hsub
  cases b
  · exact hcl 0 1 _ (closureSubcomplex_twoEdge_eq false) (morseLink_twoEdge_eq false) (by decide)
  · exact hcl 2 3 _ (closureSubcomplex_twoEdge_eq true) (morseLink_twoEdge_eq true) (by decide)

/-- Direct-sum computation for `(twoEdgeComplex, twoEdgeBoundary)`:
`dim_𝔽 H_1(twoEdgeComplex, twoEdgeBoundary; 𝔽) = 2` via `finrank_relHomology_eq_sum_conleyIndex`.
-/
theorem twoEdgePair_relHomology_finrank_one (𝔽 : Type v) [DivisionRing 𝔽] :
    Module.finrank 𝔽
        ((relOrderedChainComplex 𝔽 twoEdgeComplex twoEdgeBoundary).homology 1) = 2 := by
  have hfin : twoEdgeComplex.faces.Finite := Set.toFinite _
  let _ : Fintype (MorseComponent twoEdgeComplex twoEdgeBoundary) := Fintype.ofFinite _
  rw [finrank_relHomology_eq_sum_conleyIndex 𝔽 hfin twoEdgeBoundary 1,
    Fintype.sum_equiv twoEdgeMorseComponentEquivBool _ (fun b ↦ Module.finrank 𝔽
      (conleyIndex 𝔽 twoEdgeComplex twoEdgeBoundary
        (morseComponent twoEdgeComplex twoEdgeBoundary (twoEdgeMorseComponentEquivBool.symm b))
        1)) fun c ↦ by rw [Equiv.symm_apply_apply],
    Fintype.sum_bool, (twoEdge_component_isMorseSaddle 𝔽 true).finrank_eq 1,
    (twoEdge_component_isMorseSaddle 𝔽 false).finrank_eq 1]
  simp

/-- In degree `k ≠ 1`, the relative homology of `(twoEdgeComplex, twoEdgeBoundary)` vanishes. -/
theorem twoEdgePair_relHomology_subsingleton_of_ne_one (𝔽 : Type v) [DivisionRing 𝔽]
    {k : ℕ} (hk : k ≠ 1) :
    Subsingleton ((relOrderedChainComplex 𝔽 twoEdgeComplex twoEdgeBoundary).homology k) := by
  have hfin : twoEdgeComplex.faces.Finite := Set.toFinite _
  let _ : Fintype (MorseComponent twoEdgeComplex twoEdgeBoundary) := Fintype.ofFinite _
  have hsub : ∀ c : MorseComponent twoEdgeComplex twoEdgeBoundary,
      Subsingleton (conleyIndex 𝔽 twoEdgeComplex twoEdgeBoundary
        (morseComponent twoEdgeComplex twoEdgeBoundary c) k) := fun c ↦ by
    have hc := twoEdge_component_isMorseSaddle 𝔽 (twoEdgeMorseComponentEquivBool c)
    rw [Equiv.symm_apply_apply] at hc; exact (isMorseSaddle_iff.mp hc).2 k hk
  have : Subsingleton (∀ c : MorseComponent twoEdgeComplex twoEdgeBoundary,
      conleyIndex 𝔽 twoEdgeComplex twoEdgeBoundary
        (morseComponent twoEdgeComplex twoEdgeBoundary c) k) := Pi.instSubsingleton
  exact (conleyIndexPiLinearEquivOfFinite 𝔽 hfin twoEdgeBoundary k).symm.injective.subsingleton

end TwoEdgeWitness

end PreAbstractSimplicialComplex
